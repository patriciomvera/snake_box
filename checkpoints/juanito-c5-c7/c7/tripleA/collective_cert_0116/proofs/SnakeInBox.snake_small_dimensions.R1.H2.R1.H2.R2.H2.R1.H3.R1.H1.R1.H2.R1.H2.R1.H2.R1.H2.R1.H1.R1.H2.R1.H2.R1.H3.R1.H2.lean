import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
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

def mult (z : Nat) := (adjacent 6 z).toNat + (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 40 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [6,40,48] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [6,40,48], 2 ≤ w.countP (adjacent x) := by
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
  have bound (x : Nat) (hx : x ∈ [6,40,48]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 6 (by decide)
  have h1 := bound 40 (by decide)
  have h2 := bound 48 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 6) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 40) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 48) (by decide)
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
def ports : List Nat := [6,40,48]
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


namespace TripleALeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x2023fc788e1)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x18220420839) (leaf 0xdedb624c)) (leaf 0x1de33c6588f))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0xb1d5c2b6)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0xd219c31827) (leaf 0x10a60d264)) (leaf 0x1f23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x620b414825)) (.fork (leaf 0x13e2744d893) (leaf 0x1576a754c))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xf45e13c0)) (leaf 0x1fa3846e8d5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xc9d8c240)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x11fe3846e)) (leaf 0x1f23dc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1a626c4a893) (leaf 0x146685286))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xe95cb252)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0xbcd722e2)) (leaf 0x1ea2e45a8b3)) (.fork (.fork (leaf 0x10716f) (leaf 0x11462126a)) (leaf 0x1fe3c47786f)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x19231444885)) (.fork (leaf 0x1c22844e891) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0xfddf425e)) (leaf 0x20238468861))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xd55a3344)) (leaf 0x1aa32462885)) (.fork (.fork (leaf 0x1fe1fc3b86f) (leaf 0x12b64f278)) (leaf 0x1fa3ec5d87b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 128 [127, 120, 112] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 64, 96] (by decide)),(inc h 13 3 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(prev h 0 4 (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 25 6 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(cycle h [18, 20, 22, 24] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 47 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 19 4 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(prev h 31 7 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 16 3 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(prev h 3 5 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩,⟨⟨(bitC h 54 0 3 (by decide)),(inc h 28 5 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 22 2 (by decide))⟩,(up h 112 [104, 128, 48] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 10 5 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩,⟨⟨(up h 63 [59, 55, 127] (by decide)),(inc h 35 2 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x5602c)) (.fork (leaf 0x1922a444809) (leaf 0x13be704de))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xe3dc024e)) (leaf 0x1ae34c49853))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xb7567236)) (leaf 0x1822c454831)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x10e615428)) (leaf 0x1de3ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x19231c24847)) (.fork (leaf 0x1ba2744d895) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1b21e42c819) (leaf 0xf8dea25a)) (leaf 0x1fe3846f89f))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xd0d9a244)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1021f43d83d) (leaf 0x126e46274)) (leaf 0x1f23d46c879))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x12223c0880f)) (.fork (leaf 0x1aa2744a885) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xa213424811) (leaf 0xefdd8256)) (leaf 0x1f23846c859))) (.fork (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0xc2d7e23c)) (leaf 0x1722dc59837)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x11ae2e26e)) (leaf 0x1fa3e47a8e5)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x2023e4608b9)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1c21842f851) (leaf 0x104e02262)) (leaf 0x1d2394718a5))) (.fork (.fork (.fork (leaf 0xfe1041f81f) (leaf 0xd9dac356)) (leaf 0x1ce32463847)) (.fork (.fork (leaf 0x1021f43c841) (leaf 0x12fe584ae)) (leaf 0x1fe3ec778df))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 14 6 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 2 1 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(prev h 26 7 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [60, 12, 108] (by decide)),(inc h 20 6 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 9 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 62 [61, 64, 30] (by decide)),(inc h 33 7 (by decide))⟩,(up h 124 [122, 108, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(inc h 18 2 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(inc h 5 3 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 30 4 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(cycle h [92, 96, 124, 128] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 112] (by decide)),(inc h 24 2 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 15, 63] (by decide)),(prev h 11 7 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩,⟨⟨(up h 64 [62, 60, 32] (by decide)),(prev h 36 4 (by decide))⟩,(up h 127 [125, 119, 111] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x2023f4708c1)) (.fork (leaf 0x19222443885) (leaf 0x13866927e))) (.fork (.fork (leaf 0x18a12422805) (leaf 0xe0dba24c)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0xb45612c0)) (.fork (leaf 0x1762ac5182b) (leaf 0x2bf))) (.fork (.fork (leaf 0xd219424829) (leaf 0x10c611420)) (leaf 0x1e23a4648a9)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1b62744d81b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x12d8aa)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0x720dc14819) (leaf 0xcd593242)) (leaf 0x1f23045c899)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x13a844)) (leaf 0x1f23dc7a8d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x11221404805)) (.fork (leaf 0x13a2644a893) (leaf 0x1458da))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xecdd2254)) (leaf 0x1f23846c8d5))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xbfd7823a)) (leaf 0x1ea2e45a835)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x116e2626c)) (leaf 0x1e23b4748b1)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1722d4548a5)) (.fork (leaf 0x1c62cc538a3) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x1015fb260)) (leaf 0x400708de1b8360680a0))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xd7da834e)) (leaf 0x10f1c5)) (.fork (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x12d6534a4)) (leaf 0x2023f47a8ed))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 13 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(prev h 1 2 (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(prev h 26 3 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 12] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 124 [123, 122, 108] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 17 3 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 4 4 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 29 3 (by decide))⟩,(up h 120 [118, 116, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [82, 84, 90, 92] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 23 2 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(prev h 11 3 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(prev h 35 6 (by decide))⟩,(up h 126 [128, 122, 118] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x6604c)) (.fork (leaf 0x13a23445885) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xe6dc6250)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x11c808)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x111e1c268)) (leaf 0x1fa3c47686d)))) (.fork (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0x1c237c3085f)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xfb5ef3dc)) (leaf 0x1c237c68861))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x123816)) (leaf 0x400608be1782c050040)) (.fork (.fork (leaf 0x1fe2043f87b) (leaf 0x12964b276)) (leaf 0x4007c8f61e83a06c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x13a2540e815)) (.fork (leaf 0x16e27c4b817) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0xf1ddc3b6)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0xc6585308)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xf21dc3a859) (leaf 0x11de34466)) (leaf 0x1ea3946a8b5)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2023f4788ed)) (.fork (leaf 0x16e2a453827) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x1328b4)) (leaf 0x1de39c718c7))) (.fork (.fork (.fork (leaf 0x1821041f821) (leaf 0xdc5b124a)) (leaf 0x1b63346584b)) (.fork (.fork (leaf 0x14621441803) (leaf 0x13e8cc)) (leaf 0x4007f8fa1ec3b85f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 15 5 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 27 7 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(cycle h [47, 48, 111, 112] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 21 4 (by decide))⟩,(up h 112 [111, 104, 48] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 63 [64, 61, 127] (by decide)),(inc h 34 5 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(prev h 18 6 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(prev h 6 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 60 [59, 58, 44] (by decide)),(prev h 31 3 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 96] (by decide)),(inc h 12 5 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩,⟨⟨(up h 65 [66, 81, 1] (by decide)),(pinD h 37 1 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x2023f47c8e1)) (.fork (leaf 0x14e23c43883) (leaf 0x13666527e))) (.fork (.fork (leaf 0xca13424845) (leaf 0xdfdb824c)) (leaf 0x1e2384688cf))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x11a804)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x2b7))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x133836)) (leaf 0x1f23a4728a9)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xf21a41c829)) (.fork (leaf 0x13a26c4981b) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xf55e33c4)) (leaf 0x1fa3846e89d))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xcbd90240)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x121e3c272)) (leaf 0x1fe3dc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1a626c49883) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xeb5cf252)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x620b414811) (leaf 0x11d88a)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x11562326a)) (leaf 0x1e23bc748b1)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1d232454889)) (.fork (leaf 0x1c629c528a3) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0xffdf825e)) (leaf 0x400708de1b834050060))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xd65a5348)) (leaf 0x1ca33462885)) (.fork (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x12c6514a0)) (leaf 0x2023f47d8f5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 13 5 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [20, 28, 52, 60] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 19 6 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 7 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 32 4 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 16 7 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 8] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(inc h 28 7 (by decide))⟩,(up h 120 [119, 116, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 22 6 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(prev h 35 4 (by decide))⟩,(up h 126 [125, 128, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x60040)) (.fork (leaf 0x15623c4688b) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xe55c3250)) (leaf 0x1ba35469895))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0xb8d6a2d2)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x10fe18268)) (leaf 0x1fa3b4758cd)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xfa5ed25c)) (leaf 0x1c237c6e861))) (.fork (.fork (.fork (leaf 0x1721041c819) (leaf 0xd259d244)) (leaf 0x1822e458841)) (.fork (.fork (leaf 0x1fa2043e83d) (leaf 0x128649276)) (leaf 0x4007c8f61d03605c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x3205c0a813)) (.fork (leaf 0x16e2644b893) (leaf 0x1478de))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xf0dda3b2)) (leaf 0x1be36c698cb))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0xc458123c)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x138840)) (leaf 0x1f23d45a875)))) (.fork (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x2023e4708d9)) (.fork (leaf 0x15229c51827) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1c21842c821) (leaf 0x106605262)) (leaf 0x1ea394718a5))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0xdb5af24a)) (leaf 0x3a06c0d019231044048)) (.fork (.fork (leaf 0x12622c42883) (leaf 0x130e5a4b2)) (leaf 0x3fc7d0f61dc3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 15 2 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(prev h 2 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 27 3 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 21 2 (by decide))⟩,(up h 112 [111, 110, 48] (by decide))⟩⟩,⟨⟨⟨(up h 28 [32, 12, 92] (by decide)),(inc h 9 6 (by decide))⟩,(up h 96 [92, 88, 32] (by decide))⟩,⟨⟨(up h 62 [64, 30, 126] (by decide)),(inc h 34 3 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 18 4 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(inc h 5 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 122 [124, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 16, 112] (by decide)),(inc h 24 5 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(inc h 12 3 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 65 [66, 69, 73] (by decide)),(prev h 36 6 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x2023e4708c1)) (.fork (leaf 0x19226444885) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0xe1dbc24e)) (leaf 0x1e238468851))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xb65652c8)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x10d613424)) (leaf 0x1f63b4758e3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x820fc1e83b)) (.fork (leaf 0x1422744d895) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xf21842c819) (leaf 0xf7de825a)) (leaf 0x1c237c6b8cf))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xcf597242)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x124e42482)) (leaf 0x1f23dc5c879))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1322240c809)) (.fork (leaf 0x16a2744c895) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xee5d5254)) (leaf 0x1f23846c8c9))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x11e80c)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x118e2a26c)) (leaf 0x400788ee1d834058070)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1f23a45c8a9)) (.fork (leaf 0x16a2a4528a3) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1be1fc2f81f) (leaf 0x1035ff260)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xd8daa352)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x1021fc3c861) (leaf 0x13d8ca)) (leaf 0x4007e8fa1d83705e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(inc h 14 2 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 1 6 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(prev h 26 5 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(inc h 20 4 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 8 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(prev h 33 3 (by decide))⟩,(up h 124 [123, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 17 6 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 29 7 (by decide))⟩,(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(cycle h [84, 92, 116, 124] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 47 [63, 15, 111] (by decide)),(inc h 23 6 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 11 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(up h 64 [63, 60, 48] (by decide)),(pinD h 36 1 (by decide))⟩,(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x7c078)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xe7dc838e)) (leaf 0x1be35c698c7))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0xbbd70238)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x11361f26a)) (leaf 0x1e23bc738cf)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0xf21d434865)) (.fork (leaf 0x1c22844f89d) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0xfc5f13e0)) (leaf 0x1c237468861))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xd45a1340)) (leaf 0x400608be1782e0580a0)) (.fork (.fork (leaf 0x1fe2043f83f) (leaf 0x12a64d276)) (leaf 0x1fe3f47d8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x14226410819)) (.fork (leaf 0x1b22e44c895) (leaf 0x148860))) (.fork (.fork (leaf 0xba15429815) (leaf 0xf35df258)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xc8589310)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x11ee3646a)) (leaf 0x1fe3e47b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x119882)) (.fork (leaf 0x1622a4538a5) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x10960b264)) (leaf 0x1ce38c638a7))) (.fork (.fork (.fork (leaf 0x1821041e831) (leaf 0xdd5b324a)) (leaf 0x1da3344684d)) (.fork (.fork (leaf 0x18a29446885) (leaf 0x133e6027c)) (leaf 0x2023fc7e8f1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(filled h 59 (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(prev h 15 7 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(inc h 3 3 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(inc h 28 3 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(prev h 21 6 (by decide))⟩,(up h 112 [110, 104, 48] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 10 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨⟨(up h 63 [64, 31, 127] (by decide)),(inc h 34 7 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 76 [74, 92, 108] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 19 2 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(prev h 31 5 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(pinD h 0 1 (by decide))⟩,⟨(up h 84 [83, 82, 88] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 25 4 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 96] (by decide)),(inc h 12 7 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩,⟨⟨(up h 66 [70, 82, 98] (by decide)),(inc h 37 5 (by decide))⟩,(up h 128 [127, 126, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x2023fc708c1)) (.fork (leaf 0x12e23c44887) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0xdf5b724c)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xb2d5e2ba)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x2b3))) (.fork (.fork (leaf 0xee19c31827) (leaf 0x10ae0e264)) (leaf 0x1e23a4728c9)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x720dc14827)) (.fork (leaf 0x13a26c4988b) (leaf 0x157ea854e))) (.fork (.fork (leaf 0xb215c24819) (leaf 0xf4de23c2)) (leaf 0x1fa3846e8cd))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xcad8e240)) (leaf 0x1f23045c8b5)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x120e3a272)) (leaf 0x1fe3dc738d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1a626c4b893) (leaf 0x1448d8))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xea5cd252)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xbdd742e6)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x114e2226a)) (leaf 0x1e23bc768d1)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x19a31446885)) (.fork (leaf 0x1822844e821) (leaf 0x151872))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0xfedf625e)) (leaf 0x400708dc1b034050060))) (.fork (.fork (.fork (leaf 0x820f41a82d) (leaf 0xd5da4346)) (leaf 0x19231442845)) (.fork (.fork (leaf 0x1fe1fc3b85f) (leaf 0x12be5049e)) (leaf 0x1fe3ec5d87b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(inc h 13 4 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(prev h 0 6 (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 25 7 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(cycle h [19, 20, 27, 28] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(prev h 19 5 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 32 2 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 16 5 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 3 7 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(inc h 28 6 (by decide))⟩,(up h 120 [119, 118, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 22 4 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 22] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(up h 63 [59, 47, 127] (by decide)),(prev h 35 3 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x5b036)) (.fork (leaf 0x110189) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x128820)) (leaf 0x1ba3646a8d3))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xb8569236)) (leaf 0x1e230458891)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x1348b8)) (leaf 0x1f63ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x19a32c2684b)) (.fork (leaf 0x1422744a88d) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xf95eb3d4)) (leaf 0x1c237c4f85f))) (.fork (.fork (.fork (leaf 0xf21041c829) (leaf 0xd1d9c244)) (leaf 0x1822e4588a1)) (.fork (.fork (leaf 0x1fa1f43d875) (leaf 0x13b8c6)) (leaf 0x1f23645c879))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x15e23c1780f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xf05d93b0)) (leaf 0x1be3746d8d3))) (.fork (.fork (.fork (leaf 0x10a133) (leaf 0xc3d8023c)) (leaf 0x1ee2e45b837)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x11be3026e)) (leaf 0x1fa3e47a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f23a46c8c9)) (.fork (leaf 0x1ca2d452885) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1c22043085d) (leaf 0x105603404)) (leaf 0x1da394718c5))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x12589a)) (leaf 0x1ce31c43847)) (.fork (.fork (leaf 0x1021e430841) (leaf 0x1306594b0)) (leaf 0x1fe3ec6f87f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(filled h 26 (by decide))⟩,⟨(bitC h 3 1 1 (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [96, 72, 120] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 20 7 (by decide))⟩,(up h 111 [112, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 28 [32, 20, 60] (by decide)),(inc h 9 5 (by decide))⟩,(up h 96 [92, 88, 80] (by decide))⟩,⟨⟨(up h 62 [61, 58, 126] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 124 [108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 18 3 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 4 (by decide)),(inc h 5 5 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 30 6 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 112] (by decide)),(prev h 24 3 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 99 [115, 67, 35] (by decide))⟩,⟨⟨(up h 64 [60, 48, 32] (by decide)),(prev h 36 5 (by decide))⟩,(up h 127 [125, 111, 63] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x2023e4788c1)) (.fork (leaf 0x19224444885) (leaf 0x1408d0))) (.fork (.fork (leaf 0xca13422805) (leaf 0x12781e)) (leaf 0x1e2384688c9))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xb55632c4)) (leaf 0x1622bc5588f)) (.fork (.fork (leaf 0x1d21e434829) (leaf 0x10ce12422)) (leaf 0x1f23a4648a9)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0xf21dc1c837)) (.fork (leaf 0x17626c4981b) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xc216424819) (leaf 0xf75e725a)) (leaf 0x1fe3846f8db))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xce595242)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x124641274)) (leaf 0x1f23dc74879))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x11e21c07807)) (.fork (leaf 0x16a2744a893) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xed5d3254)) (leaf 0x1f23646a8c9))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xc0d7a2f2)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0x117e2826c)) (leaf 0x400788ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1822e4588a9)) (.fork (leaf 0x1c62cc558a3) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x1025fd260)) (leaf 0x1d639471863))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0e81a01c) (leaf 0xd85a9350)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0x1021fc3e861) (leaf 0x12de544a6)) (leaf 0x4007e8f41d83705e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 68 [66, 72, 100] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(prev h 1 4 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨⟨(up h 52 [60, 20, 116] (by decide)),(prev h 26 4 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(cycle h [27, 28, 59, 60] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(inc h 20 3 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(inc h 8 5 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(inc h 33 2 (by decide))⟩,(up h 124 [123, 116, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 17 4 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(prev h 4 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(inc h 29 5 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [84, 88, 92, 96] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 23 4 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩,⟨⟨⟨(low h 30 [29, 32, 26, 14, 62, 94] (by decide)),(prev h 11 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(up h 64 [63, 62, 48] (by decide)),(prev h 35 7 (by decide))⟩,(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x73)) (.fork (leaf 0x19a27446885) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xe75c738c)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0xbad6e238)) (leaf 0x16a2cc51893)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x1358ba)) (leaf 0x1e23bc7586f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ce38c33863)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0xfbdf03de)) (leaf 0x1c23746c8a1))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xd3da0246)) (leaf 0x400608be1782e058040)) (.fork (.fork (leaf 0x1021fc2f83f) (leaf 0x129e4c276)) (leaf 0x1fe3f47d8eb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x13225c0c817)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xb215429815) (leaf 0x12c828)) (leaf 0x1c23746d8cd))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xc758730c)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xf21dc34859) (leaf 0x11e635468)) (leaf 0x10f1f5)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x2023f47c8f5)) (.fork (leaf 0x16e29c51827) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1c619431823) (leaf 0x108e0a264)) (leaf 0x1ee39c718c7))) (.fork (.fork (.fork (leaf 0x820f418821) (leaf 0xdcdb224a)) (leaf 0x1da3446684d)) (.fork (.fork (leaf 0x18a23442883) (leaf 0x13365f27c)) (leaf 0x4007f8fa1ec3b86f0be))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(prev h 15 6 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(inc h 3 1 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(prev h 21 5 (by decide))⟩,(up h 112 [110, 108, 80] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(inc h 10 2 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨⟨(up h 63 [64, 47, 31] (by decide)),(inc h 34 6 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 60 [59, 52, 44] (by decide)),(prev h 31 4 (by decide))⟩,(bitC h 57 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(inc h 25 3 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 16] (by decide)),(inc h 12 6 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩,⟨⟨(up h 66 [65, 70, 98] (by decide)),(inc h 37 4 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x2023f4788e1)) (.fork (leaf 0x13222443885) (leaf 0x13766727e))) (.fork (.fork (leaf 0x18a13424845) (leaf 0xe05b924c)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0xb3d60234)) (.fork (leaf 0x1762bc5582b) (leaf 0x2bb))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x10be10266)) (leaf 0x1f23c4748a9)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x820f41882d)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xf5de43c6)) (leaf 0x1fa3746a89d))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x121892)) (leaf 0x1822e454899)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x122e3e272)) (leaf 0x3ec3e07b8f21cc3585b076))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x3205404805)) (.fork (leaf 0x1a62cc49883) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12a8a4)) (leaf 0x1b235c64899))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xbed7623a)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x1368bc)) (leaf 0x1e23bc688b1)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1822e450899)) (.fork (leaf 0x1c62cc528a3) (leaf 0x1528f4))) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x130830)) (leaf 0x3846f0dc1b034050060))) (.fork (.fork (.fork (leaf 0xfa1041e81d) (leaf 0xd75a7248)) (leaf 0x1ca35462885)) (.fork (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x12ce524a2)) (leaf 0x1fa3ec7a8dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 13 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(inc h 1 1 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 26 2 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(cycle h [22, 24, 30, 32] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 19 7 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 32 6 (by decide))⟩,(low h 123 [124, 121, 115, 107, 91, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 4 2 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 120 [119, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 14, 62] (by decide)),(inc h 11 2 (by decide))⟩,(up h 98 [106, 114, 66] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(prev h 35 5 (by decide))⟩,(up h 126 [125, 122, 110] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0xc3)) (.fork (leaf 0x15623c45883) (leaf 0x1428d4))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xe5dc4386)) (leaf 0x1ea35469895))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0xb9d6c2d6)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x110e1a268)) (leaf 0x1e23b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b634c2d853)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xfadee3da)) (leaf 0x1c237c6c861))) (.fork (.fork (.fork (leaf 0x1721e41c829) (leaf 0xd2d9e244)) (leaf 0x2023045c841)) (.fork (.fork (leaf 0x1fa1f43a83d) (leaf 0x128e4a276)) (leaf 0x4007c8f61e83605c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x420740c815)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xf15db3b4)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0xc4d82302)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x11d633270)) (leaf 0x1fa3d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023fc708df)) (.fork (leaf 0x16e2a453887) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1c218428821) (leaf 0x107607262)) (leaf 0x1ee3a4738e3))) (.fork (.fork (.fork (leaf 0x820fc1e821) (leaf 0xdbdb024a)) (leaf 0x3a0680c918c31044048)) (.fork (.fork (leaf 0x14624c42883) (leaf 0x13165b4b4)) (leaf 0x4007f8fa1dc3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 15 3 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(prev h 2 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 27 5 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 21 3 (by decide))⟩,(up h 112 [111, 108, 48] (by decide))⟩⟩,⟨⟨⟨(up h 28 [20, 60, 92] (by decide)),(inc h 9 7 (by decide))⟩,(up h 96 [92, 128, 32] (by decide))⟩,⟨⟨(up h 62 [58, 30, 126] (by decide)),(inc h 34 4 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 18 5 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(prev h 5 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(inc h 31 2 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 48 [40, 16, 112] (by decide)),(inc h 24 7 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 16] (by decide)),(inc h 12 4 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨⟨(up h 65 [66, 73, 81] (by decide)),(prev h 36 7 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x42004)) (.fork (leaf 0x1922a444885) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0xe2dbe24e)) (leaf 0x1aa34c49853))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x11b806)) (leaf 0x1e2304588af)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x10de14426)) (leaf 0x1da3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1021fc2083f)) (.fork (leaf 0x1ba2844e89b) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0xf85e925a)) (leaf 0x1c237c6b85f))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x122894)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0x125e44274)) (leaf 0x1f23d474879))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x11e22c0780b)) (.fork (leaf 0x16a2644a885) (leaf 0x1468dc))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x12b826)) (leaf 0x1c236464859))) (.fork (.fork (.fork (leaf 0x6e0cc11813) (leaf 0xc1d7c23c)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x119e2c26e)) (leaf 0x400788ee1d83a068070)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x16a29451885) (leaf 0x1548f8))) (.fork (.fork (leaf 0xc217c2e821) (leaf 0x131832)) (leaf 0x1d638c51863))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0xd95ab354)) (leaf 0x1ae32463847)) (.fork (.fork (leaf 0x1021fc30841) (leaf 0x12f6574ac)) (leaf 0x4007e8fa1e83b05e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 14 4 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [87, 96, 120] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(prev h 26 6 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(cycle h [31, 32, 63, 64] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(inc h 20 5 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(inc h 33 5 (by decide))⟩,(up h 124 [122, 116, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 9] (by decide)),(inc h 5 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(inc h 30 2 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(prev h 11 6 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩,⟨⟨(up h 64 [63, 48, 32] (by decide)),(prev h 36 3 (by decide))⟩,(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x7f07e)) (.fork (leaf 0x1622444788d) (leaf 0x145683286))) (.fork (.fork (leaf 0x1961ac2580b) (leaf 0x1298a2)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xbc571238)) (leaf 0x1722d4598a5)) (.fork (.fork (leaf 0x1de1fc3782f) (leaf 0x113e2026a)) (leaf 0x1fe3c4778cf)))) (.fork (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x1021fc3c877)) (.fork (leaf 0x1c22844e899) (leaf 0x150870))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x12f82e)) (leaf 0x2023846c8a1))) (.fork (.fork (.fork (leaf 0xfa1041e83b) (leaf 0xd4da2342)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0x1fe1fc3d877) (leaf 0x13c848)) (leaf 0x1fa3ec758bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x1422741081d)) (.fork (leaf 0x1b22844c819) (leaf 0x156ea654a))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xf3de03be)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x120890)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0x11f63746c)) (leaf 0x1f23dc738d7)))) (.fork (.fork (.fork (.fork (leaf 0x107127) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1d22a452889) (leaf 0x158880))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x109e0c264)) (leaf 0x1e23a4738c9))) (.fork (.fork (.fork (leaf 0x1821041e821) (leaf 0x12681c)) (leaf 0x3b06e0cd1943104604c)) (.fork (.fork (leaf 0x3105209411821441004) (leaf 0x13466127c)) (leaf 0x2023fc7e8c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 72 [71, 70, 88] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [53, 5, 101] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 3 4 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨⟨(up h 55 [63, 23, 119] (by decide)),(inc h 28 4 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(cycle h [59, 60, 63, 64] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 62] (by decide)),(prev h 10 4 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(up h 63 [61, 59, 127] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(prev h 47 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 19 3 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(prev h 31 6 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 3 (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 25 5 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 16, 96] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 37 6 (by decide))⟩,(up h 128 [127, 126, 96] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x2023fc788c1)) (.fork (leaf 0x3105209411822042882) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x18210418821) (leaf 0xdedb636a)) (leaf 0x1de33c6388f))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xb255d2b8)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xde19c31827) (leaf 0x10a60d418)) (leaf 0x1f23c4748e5)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x7a0d416825)) (.fork (leaf 0x17627c4e89b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xf4de2258)) (leaf 0x1c23746a89d))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xca58d240)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x139842)) (leaf 0x1f23dc5b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1a62cc4a893) (leaf 0x144858))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xe9dcc252)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xbd5732e4)) (leaf 0x1722d459835)) (.fork (.fork (leaf 0x108a0f) (leaf 0x114621440)) (leaf 0x1e23bc768e9)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x13a25446885)) (.fork (leaf 0x1c23045089d) (leaf 0x173ee05be))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xfe5f525e)) (leaf 0x1c234450861))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xd5da4246)) (leaf 0x1ca32462885)) (.fork (.fork (leaf 0xfe1dc2f83f) (leaf 0x12be50278)) (leaf 0x1fe3ec6d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 98] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(prev h 13 3 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 0 5 (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(prev h 25 6 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 19 5 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 16 4 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(prev h 3 6 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(prev h 28 5 (by decide))⟩,(up h 120 [119, 118, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(prev h 55 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 22 3 (by decide))⟩,(up h 112 [104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩,⟨⟨(up h 63 [59, 47, 31] (by decide)),(inc h 35 3 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x5a034)) (.fork (leaf 0x3103204c09011221842008) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1921a424809) (leaf 0xe45c124e)) (leaf 0x1b634c49853))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xb7d68236)) (leaf 0x1e22c454891)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x134838)) (leaf 0x1de3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0xf21a42c849)) (.fork (leaf 0x1ba2744d88d) (leaf 0x14d86a))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xf8dea3d2)) (leaf 0x1fe3846f85f))) (.fork (.fork (.fork (leaf 0x820e414819) (leaf 0xd159b244)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0xfa1ec3a83d) (leaf 0x13b846)) (leaf 0x1f23d45c879))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x13e23c0f80f)) (.fork (leaf 0x13a25442815) (leaf 0x15069928c))) (.fork (.fork (leaf 0xc214426811) (leaf 0xf05d9256)) (leaf 0x1f236464859))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0xc357f2fc)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x11b62f26e)) (leaf 0x1fa3e47a8d5)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1c2364688c9)) (.fork (leaf 0x16a2a452825) (leaf 0x15587a))) (.fork (.fork (leaf 0x1c21842f821) (leaf 0x105603262)) (leaf 0x1ea3b4728e3))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x12581a)) (leaf 0x19231c43847)) (.fork (.fork (leaf 0x1021f430841) (leaf 0x13065927a)) (leaf 0x1fe3ec7787f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 68 [67, 66, 72, 76, 100, 4] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [52, 4, 100] (by decide)),(inc h 14 7 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [84, 72, 120] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 20 6 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 28 [32, 20, 12] (by decide)),(inc h 9 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 62 [61, 58, 30] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 124 [122, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 18 3 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(prev h 5 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(inc h 30 5 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 16, 112] (by decide)),(inc h 24 3 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨⟨(up h 64 [62, 48, 32] (by decide)),(inc h 36 5 (by decide))⟩,(up h 127 [125, 119, 63] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a0940a805) (leaf 0x2023e4788e1)) (.fork (leaf 0x15224444885) (leaf 0x140850))) (.fork (.fork (leaf 0xaa13422805) (leaf 0xe0dba372)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0xb4d622c2)) (.fork (leaf 0x1d62ec5582b) (leaf 0x63e))) (.fork (.fork (leaf 0xf21a424829) (leaf 0x10ce12266)) (leaf 0x1e23a454869)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xf21d41c835)) (.fork (leaf 0x17626c4988b) (leaf 0x14b866))) (.fork (.fork (leaf 0xf21842c849) (leaf 0xf6de625a)) (leaf 0x1fa3744e85d))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xcdd94242)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x13a8c4)) (leaf 0x1f23dc7a8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x9a11406805)) (.fork (leaf 0x13a25449885) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xecdd23a2)) (leaf 0x1c23646a859))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xc057923a)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x11762726c)) (leaf 0x1e23b4688b1)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1722dc548a7)) (.fork (leaf 0x1c629c51883) (leaf 0x153876))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x101dfc260)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xd85a9248)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0x1021fc3e879) (leaf 0x12de54278)) (leaf 0x1fa3d4768dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 18, 66] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 68 [66, 72, 84] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(prev h 13 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(prev h 1 3 (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(finish h)⟩⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 26 4 (by decide))⟩,(up h 116 [120, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [26, 28, 58, 60] (by decide))⟩,⟨(up h 77 [73, 69, 93] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(inc h 20 2 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 124 [123, 122, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 17 3 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 4 5 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(inc h 29 4 (by decide))⟩,(up h 120 [118, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 23 3 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 11 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(up h 64 [63, 62, 60] (by decide)),(inc h 35 7 (by decide))⟩,(up h 126 [122, 118, 110] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x78070)) (.fork (leaf 0x19a2744688b) (leaf 0x14267d284))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xe75c7250)) (leaf 0x1b235c698c7))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x11c888)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x1da1f43682d) (leaf 0x13583a)) (leaf 0x1fe3c4778eb)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ca38c32863)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14f86e))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0xfbdf025c)) (leaf 0x1c237c50861))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x123896)) (leaf 0x400608be1782e050040)) (.fork (.fork (leaf 0x1fe2043f86f) (leaf 0x12964b494)) (leaf 0x4007c8f61e83a06c0b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x720dc0c817)) (.fork (leaf 0x16e25c43817) (leaf 0x153ea053e))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xf25dd3b8)) (leaf 0x3e86f0dc1b63284d05a))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xc6d8630a)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x11e635270)) (leaf 0x3e83e07a8f21c83505a074)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x2023fc788ef)) (.fork (leaf 0x1ce2a453827) (leaf 0x15787e))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x108609264)) (leaf 0x1de39c718a7))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0xdc5b1360)) (leaf 0x1d632c4584b)) (.fork (.fork (leaf 0x11a22442883) (leaf 0x132e5e27c)) (leaf 0x4007f8fa1ec3b86f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(filled h 55 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 15 6 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 54 [62, 22, 118] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(inc h 21 5 (by decide))⟩,(up h 112 [111, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨⟨(up h 63 [64, 55, 127] (by decide)),(prev h 34 5 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(cycle h [11, 12, 27, 28] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(prev h 18 7 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 6 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(inc h 31 4 (by decide))⟩,(low h 122 [121, 124, 114, 106, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 25 2 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 12 5 (by decide))⟩,(up h 101 [117, 69, 37] (by decide))⟩,⟨⟨(up h 66 [65, 68, 70] (by decide)),(inc h 37 3 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x2023f47c8c1)) (.fork (leaf 0x18e25c47887) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x9a12422805) (leaf 0xdfdb836e)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x11a884)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x2b9))) (.fork (.fork (leaf 0xd219c24829) (leaf 0x1338b6)) (leaf 0x1f23c4748c9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1762744d88b) (leaf 0x14a864))) (.fork (.fork (leaf 0xf21842c855) (leaf 0xf5de4258)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x121812)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x12263d272)) (leaf 0x1fe3dc5b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0x10a20c02803)) (.fork (leaf 0x1a62cc4d893) (leaf 0x14968b288))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x12a824)) (leaf 0x1f23646b8c9))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xbe57523a)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x115623444)) (leaf 0x2023c4778b1)))) (.fork (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1c62ac528a3) (leaf 0x152874))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x1005f925e)) (leaf 0x400708de1b836050060))) (.fork (.fork (.fork (leaf 0xfa1041e82d) (leaf 0x124898)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x12ce52278)) (leaf 0x1fa3ec7a8ed))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(up h 67 [71, 75, 99] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(prev h 13 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(pinD h 1 1 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(inc h 19 7 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(inc h 32 5 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 4 1 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(prev h 28 7 (by decide))⟩,(up h 120 [119, 128, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 22 7 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 62] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 35 5 (by decide))⟩,(up h 126 [125, 122, 118] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x43)) (.fork (leaf 0x19623c4688b) (leaf 0x142854))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0xe5dc4250)) (leaf 0x1ea354698c5))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0xb956b2d4)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x110619268)) (leaf 0x1fa3c4768e5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ae34c2b853)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14e86c))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0xfadee25c)) (leaf 0x1c237c6c8a1))) (.fork (.fork (.fork (leaf 0xf20e414819) (leaf 0xd259d338)) (leaf 0x1822e450841)) (.fork (.fork (leaf 0xfa1d43683d) (leaf 0x128649490)) (leaf 0x3e47b0f41d03605c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x1a624c29813)) (.fork (leaf 0x16e2644b887) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1a615429813) (leaf 0xf15db256)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0xc4581300)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x10c177) (leaf 0x1388c0)) (leaf 0x1fa3d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1c237c6e8db)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15687c))) (.fork (.fork (leaf 0x1c220430851) (leaf 0x106e06262)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0x820fc1e831) (leaf 0xdb5af35c)) (leaf 0x3a06c0d019231844048)) (.fork (.fork (leaf 0x11621441803) (leaf 0x13165b27a)) (leaf 0x4007f8f61dc3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 15 3 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(prev h 2 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 27 4 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(inc h 21 3 (by decide))⟩,(up h 112 [111, 108, 80] (by decide))⟩⟩,⟨⟨⟨(up h 28 [20, 12, 60] (by decide)),(prev h 9 6 (by decide))⟩,(up h 96 [92, 80, 32] (by decide))⟩,⟨⟨(up h 62 [58, 54, 30] (by decide)),(prev h 34 3 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 18 5 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(prev h 5 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(bitC h 58 0 5 (by decide)),(pinD h 31 1 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 112] (by decide)),(inc h 24 6 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 24] (by decide)),(prev h 12 3 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 65 [66, 69, 1] (by decide)),(inc h 36 7 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x2023c4708c1)) (.fork (leaf 0x13222442809) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x107145) (leaf 0xe25bd24e)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0xb6d662ca)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x10de14266)) (leaf 0x1da3ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1021f42083d)) (.fork (leaf 0x1422744d88d) (leaf 0x14c868))) (.fork (.fork (leaf 0xf216424819) (leaf 0xf7de83ce)) (leaf 0x1fe3846f8d7))) (.fork (.fork (.fork (leaf 0x720d414819) (leaf 0x122814)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x1f61f43d83b) (leaf 0x125643274)) (leaf 0x1f23d4748b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0xd212414809)) (.fork (leaf 0x1aa2744c895) (leaf 0x14685c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xeedd63aa)) (leaf 0x1c236464899))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x11e88c)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x1378be)) (leaf 0x3c4770ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x2023c4608b1)) (.fork (leaf 0x15229451885) (leaf 0x154878))) (.fork (.fork (leaf 0x10aa13) (leaf 0x103e00260)) (leaf 0x1ce38c51863))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xd95ab248)) (leaf 0x1ae32463887)) (.fork (.fork (leaf 0x1021fc3c841) (leaf 0x12f65727a)) (leaf 0x4007e8fa1e83705e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(inc h 14 3 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(prev h 1 7 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 26 6 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(cycle h [30, 32, 62, 64] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(prev h 20 4 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 12] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 61 [62, 29, 125] (by decide)),(inc h 33 4 (by decide))⟩,(up h 124 [122, 116, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 17 7 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [88, 96, 120, 128] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 23 7 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩,⟨⟨(up h 64 [63, 60, 32] (by decide)),(inc h 36 3 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x7e07c)) (.fork (leaf 0x10f18d) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1961ac2d84b) (leaf 0x129822)) (leaf 0x1ee37c6b8d3))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0xbbd702de)) (leaf 0x1762cc51893)) (.fork (.fork (leaf 0x1de1fc3784f) (leaf 0x11361f43c)) (leaf 0x1e23bc7386f)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x1021f43c875)) (.fork (leaf 0x1822844e899) (leaf 0x1706d95b0))) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0xfcdf225c)) (leaf 0x1c236468861))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xd4da2246)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0xfe1ec3b83f) (leaf 0x12a64d498)) (leaf 0x1fe3f47d87b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1b22e450899) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf3de0258)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x120810)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0xf21d434859) (leaf 0x11f637270)) (leaf 0x1fe3e47b877)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0xb0559232)) (.fork (leaf 0x1622a452889) (leaf 0x18c711620))) (.fork (.fork (leaf 0xd219431845) (leaf 0x10960b414)) (leaf 0x1f23c4748e7))) (.fork (.fork (.fork (leaf 0x1021041e821) (leaf 0xdd5b3364)) (leaf 0x3b06e0d019a3104604c)) (.fork (.fork (leaf 0x3105209411822042804) (leaf 0x133e604be)) (leaf 0x2023fc7e8e1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(filled h 61 (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 101] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩,⟨⟨(up h 55 [63, 39, 119] (by decide)),(prev h 28 3 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 54 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(inc h 21 7 (by decide))⟩,(up h 112 [108, 104, 48] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 63 [61, 59, 31] (by decide)),(prev h 34 7 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 76 [80, 92, 108] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 19 3 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 60 [58, 52, 44] (by decide)),(inc h 31 6 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(inc h 0 1 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 62 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(prev h 25 4 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 16, 64] (by decide)),(prev h 12 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(prev h 37 5 (by decide))⟩,(up h 128 [127, 126, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x2023f47c8f1)) (.fork (leaf 0x18e23c44887) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xdf5b736c)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0xb355f2bc)) (.fork (leaf 0x3a0580a914c29044028) (leaf 0x2b5))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x10ae0e41a)) (leaf 0x1e23a4728a9)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x15229c14827)) (.fork (leaf 0x1762744d893) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xf55e3258)) (leaf 0x1c23746689d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xcb58f240)) (leaf 0x1822e45a839)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x12163b272)) (leaf 0x1fe3dc738b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1a62cc4b893) (leaf 0x148689288))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xeadce252)) (leaf 0x1f23846c8d7))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x11d80a)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x114e22442)) (leaf 0x1e23bc768b1)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x16a2944a885)) (.fork (leaf 0x1c22844e821) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0xff5f725e)) (leaf 0x400708de1b034050060))) (.fork (.fork (.fork (leaf 0xfa1041e835) (leaf 0xd65a5246)) (leaf 0x1aa33462885)) (.fork (.fork (leaf 0x1fe1fc3b83f) (leaf 0x12c651278)) (leaf 0x110a1f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 13 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(prev h 0 7 (by decide))⟩,⟨(low h 84 [83, 82, 88, 68, 116, 20] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 25 7 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 19 6 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 32 3 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 16 6 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(prev h 28 6 (by decide))⟩,(up h 120 [119, 118, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(inc h 22 5 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 62] (by decide)),(inc h 10 7 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨⟨(up h 63 [59, 31, 127] (by decide)),(inc h 35 4 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x5d03a)) (.fork (leaf 0x13623c4688b) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1288a0)) (leaf 0x1ea3646a8d3))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0xb85692d0)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x10f617268)) (leaf 0x1fa3c4768eb)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0xc21742884d)) (.fork (leaf 0x1422744a81d) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x12e8ac)) (leaf 0x1c237c6e8d9))) (.fork (.fork (.fork (leaf 0xf21041c819) (leaf 0xd1d9c336)) (leaf 0x2023045c8b1)) (.fork (.fork (leaf 0x1fa1f43d83d) (leaf 0x127e48276)) (leaf 0x4007c8f41d03605c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x19e23c2780f)) (.fork (leaf 0x1aa2d44a885) (leaf 0x14785e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xf0dda256)) (leaf 0x1f63746d8d3))) (.fork (.fork (.fork (leaf 0x10b133) (leaf 0xc3d802fe)) (leaf 0x16e2cc53897)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x11c63126e)) (leaf 0x1fa3e47a875)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x2023c4708d1)) (.fork (leaf 0x16e2a4538a3) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1c21842e821) (leaf 0x105e04262)) (leaf 0x1da394718a5))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xdadae24a)) (leaf 0x1b232463889)) (.fork (.fork (leaf 0x12621c42883) (leaf 0x130e5a27a)) (leaf 0x1fe3dc6f87f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(prev h 2 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 27 2 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 112 [111, 110, 108] (by decide))⟩⟩,⟨⟨⟨(up h 28 [32, 12, 60] (by decide)),(prev h 9 5 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩,⟨⟨(up h 62 [61, 30, 126] (by decide)),(inc h 34 2 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 18 4 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 5 (by decide)),(prev h 5 5 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(inc h 30 7 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [104, 112, 120, 128] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 16, 112] (by decide)),(inc h 24 4 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 12 2 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨⟨(up h 65 [66, 67, 73] (by decide)),(inc h 36 6 (by decide))⟩,(up h 127 [123, 111, 63] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x2023e478881)) (.fork (leaf 0x15226444885) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x12789e)) (leaf 0x1e238468891))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xb5d642c6)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x10d613266)) (leaf 0x1de3b4758e3)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0xf75e73cc)) (leaf 0x1c237c6d85f))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xced96242)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x124e42274)) (leaf 0x1f23dc6c8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0xb21240c809)) (.fork (leaf 0x16a25449885) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xeddd4254)) (leaf 0x1b235464899))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xc157b2f4)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x11862926c)) (leaf 0x400788ee1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x1e23a4588a9)) (.fork (leaf 0x1c62ac51883) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1be1fc2f84f) (leaf 0x102dfe260)) (leaf 0x1ca38c51863))) (.fork (.fork (.fork (leaf 0x10813d) (leaf 0xd8daa248)) (leaf 0x19e32463847)) (.fork (.fork (leaf 0x1021fc3e841) (leaf 0x13d84a)) (leaf 0x3f47d0f41d83705e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 104 [112, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(prev h 1 5 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 26 5 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(prev h 20 3 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 8 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(inc h 33 3 (by decide))⟩,(up h 124 [123, 108, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 17 5 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(prev h 4 7 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(inc h 29 6 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 111] (by decide)),(inc h 23 5 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 3 (by decide)),(inc h 11 5 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨⟨(up h 64 [63, 62, 32] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xf3)) (.fork (leaf 0x13a2344280d) (leaf 0x143856))) (.fork (.fork (leaf 0x1961342580b) (leaf 0xe7dc8250)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0xbb56f238)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x112e1e26a)) (leaf 0x1fe3c4778e7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0x1d638c35863)) (.fork (leaf 0x1be27c4d88f) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xfc5f125c)) (leaf 0x1c23746c861))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xd45a1246)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x1fe2043f85f) (leaf 0x129e4c496)) (leaf 0x1fe3f47d8db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xc216410819)) (.fork (leaf 0x13225444819) (leaf 0x1546a1540))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x12c8a8)) (leaf 0x1fa3846e8db))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xc7d8830e)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x1f21e43b869) (leaf 0x11ee36270)) (leaf 0x1fe3e47b8e7)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x119802)) (.fork (leaf 0x1ce2dc53827) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x108e0a412)) (leaf 0x1ee39c718a7))) (.fork (.fork (.fork (leaf 0x1021041e831) (leaf 0xdcdb2362)) (leaf 0x1a23344684d)) (.fork (.fork (leaf 0x14a23444885) (leaf 0x13365f4bc)) (leaf 0x2023fc7e8f9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 15 7 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(inc h 3 2 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(inc h 28 2 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 21 6 (by decide))⟩,(up h 112 [110, 108, 48] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 10 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 63 [64, 47, 127] (by decide)),(prev h 34 6 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩,⟨(up h 76 [74, 68, 12] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 60 [59, 52, 124] (by decide)),(inc h 31 5 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(prev h 25 3 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 64] (by decide)),(prev h 12 6 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩,⟨⟨(up h 66 [68, 70, 82] (by decide)),(prev h 37 4 (by decide))⟩,(up h 128 [127, 126, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x2023f4788c1)) (.fork (leaf 0x15222443885) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xaa12422805) (leaf 0xe05b9370)) (leaf 0x1e2384688cd))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xb4561234)) (.fork (leaf 0x1762ac5188b) (leaf 0x2bd))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x10c611266)) (leaf 0x1f23c474869)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0xfa1b41e82d)) (.fork (leaf 0x1762744d81b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xb215424819) (leaf 0x12d82a)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0xf21041c837) (leaf 0xccd92242)) (leaf 0x1f23045c8a9)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x12363f272)) (leaf 0x1101f7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0x5209404805)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x14585a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xec5d1254)) (leaf 0x1c23646a8c9))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xbf57723a)) (leaf 0x1722d44a835)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x11662526c)) (leaf 0x1e23b4748d1)))) (.fork (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x1c23745089d)) (.fork (leaf 0x1c62ac538a3) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x1308b0)) (leaf 0x400708de1b836068060))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xd7da8248)) (leaf 0x3883906a0c818a30842044)) (.fork (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x12d653278)) (leaf 0x1fa3ec768dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(prev h 13 6 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 1 2 (by decide))⟩,⟨(up h 85 [81, 93, 69] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 26 3 (by decide))⟩,(up h 116 [120, 124, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(cycle h [22, 30, 54, 62] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 60] (by decide)),(inc h 8 2 (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(inc h 32 7 (by decide))⟩,(bitC h 58 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 17 2 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 4 3 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 29 2 (by decide))⟩,(up h 120 [118, 116, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(cycle h [78, 80, 110, 112] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 11 3 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 35 6 (by decide))⟩,(up h 126 [125, 118, 110] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x64048)) (.fork (leaf 0x19626c4788b) (leaf 0x14167b284))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xe65c5250)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0xba56d2d8)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x11161b268)) (leaf 0x1fa3c4768cd)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1021e430859)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xfb5ef25c)) (leaf 0x1c237c688a1))) (.fork (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0xd2d9e33a)) (leaf 0x400608bc1702c050040)) (.fork (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x128e4a492)) (leaf 0x4007c8f61e83a05c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1322540c815)) (.fork (leaf 0x16e25c49817) (leaf 0x15369f53c))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0xf1ddc256)) (leaf 0x1f636c698cb))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0xc5d84306)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0x11de34270)) (leaf 0x1fa3d45a875)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x2023e4788e9)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1c220430821) (leaf 0x132834)) (leaf 0x1ee3bc738e3))) (.fork (.fork (.fork (leaf 0x1821041f83d) (leaf 0xdbdb035e)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0x12621441803) (leaf 0x13e84c)) (leaf 0x4007f8fa1ec3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 15 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(prev h 2 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 27 6 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(cycle h [44, 48, 60, 64] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 21 4 (by decide))⟩,(up h 112 [111, 104, 80] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 21] (by decide)),(prev h 9 7 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(prev h 34 4 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(prev h 46 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 18 6 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(prev h 6 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(inc h 31 3 (by decide))⟩,(up h 122 [126, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 48 [64, 16, 112] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 96] (by decide)),(prev h 12 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(up h 65 [66, 73, 1] (by decide)),(pinD h 37 0 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x54028)) (.fork (leaf 0x15222442809) (leaf 0x13be70280))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0xe35bf24e)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x11b886)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x10e615266)) (leaf 0x1f63bc758e3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0xa213424845)) (.fork (leaf 0x13a26c4a88d) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1b216424819) (leaf 0xf85e93d0)) (leaf 0x1fe3846f8cf))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xd0599244)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x126645274)) (leaf 0x1f23d46c8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x7a0b40e80d)) (.fork (leaf 0x16a2744a885) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xc214426849) (leaf 0x12b8a6)) (leaf 0x1f23846c899))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0xc257d23c)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x11a62d26e)) (leaf 0x400788ee1d83a0680b0)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x1f23d45c8b5)) (.fork (leaf 0x16a2a452885) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xc217c28821) (leaf 0x1318b2)) (leaf 0x1da3a4728e3))) (.fork (.fork (.fork (leaf 0xfe1041f82f) (leaf 0xd9dac248)) (leaf 0x1ce32463887)) (.fork (.fork (leaf 0x1021f43c861) (leaf 0x12fe5827a)) (leaf 0x4007e8fa1e83b06e0bc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(filled h 19 (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(inc h 14 5 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 26 7 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(prev h 20 5 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 9 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(inc h 33 6 (by decide))⟩,(up h 124 [122, 108, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(inc h 5 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 30 3 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(cycle h [90, 92, 122, 124] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 63] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩,⟨⟨(up h 64 [62, 60, 48] (by decide)),(inc h 36 4 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1a625c4a893) (leaf 0x145e84286))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xe8dca252)) (leaf 0x1ee35c698c7))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xbc5712e0)) (leaf 0x1722d459895)) (.fork (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0x113e2043e)) (leaf 0x1fe3c4778af)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822844e891) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12f8ae)) (leaf 0x1c236450861))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xd55a3246)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0xfe1dc3783f) (leaf 0x13c8c8)) (leaf 0x1fa3ec6d8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x1c628c31823)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xf45e1258)) (leaf 0x1fa3746d89d))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0xc958b240)) (leaf 0x1f23045c8b7)) (.fork (.fork (leaf 0x1021e434859) (leaf 0x11fe38270)) (leaf 0x1f23dc738b7)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0xb155b2b4)) (.fork (leaf 0x1622a444829) (leaf 0x158900))) (.fork (.fork (leaf 0xde1a433863) (leaf 0x109e0c416)) (leaf 0x1e23a4738a9))) (.fork (.fork (.fork (leaf 0x1822042083d) (leaf 0xde5b524c)) (leaf 0x3b06e0d019a3286208c)) (.fork (.fork (leaf 0x3105209411021441004) (leaf 0x1346614c0)) (leaf 0x2023fc7c8f1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(inc h 16 2 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(prev h 3 4 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩,⟨⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(prev h 28 4 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 112 [108, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(up h 63 [59, 55, 31] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 19 4 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(inc h 7 2 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨⟨(up h 60 [64, 52, 44] (by decide)),(inc h 31 7 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 84 [88, 68, 20] (by decide)),(pinD h 63 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 25 5 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 64, 96] (by decide)),(inc h 13 2 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(prev h 37 6 (by decide))⟩,(up h 128 [127, 124, 120] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x25644ad8e7f886e207402388209cf339f473c8a489cfb28ec7248a3c9cf339e473b8e73146e28947418e7d13b6270c4e289b1134a02144cd4e7d9cea39e47358e6f1a3a39cc7348a371d0628e45108e81141a27d473e896112e639fc4c18993134d3a0e5138a2510f2272a740ca27144a21f44fe4e7f9cd639bc68e8e69144e27d44fb89e513ae270473e896112e6260c4c989a30932267273ec9e5144e126c4ad4e799cea39e45114e75942a390450b4e799cf239cc73b8a11142627f473a89a5138a346c4fa8e7b93c621ec4f24d1b9a36276a73ac9fd133621c44ce4e779ce639dc4d54e739ce639a44ca4e739ce634744c24e739cde39cc4ba4e799cd639e2737ce6b1cde258a735ce6b1c7a253a735ce6b1c76399c49c893b126224cc491890f121221444854e799cf239bc7398e771cd234744fd8d1b13b627e44f2896312ea26144ca89ab138a26944d3899d1326260c4b98961093e256a68dce771cd638f47378e731a3a39a47368d1b1ce226a449c89c3129e27744b189bf12ea26944c289949cef39dc73489969cef39dc68e89869cef39cc73b89769ce739bc73989669cdf39bc71e89509cdf39ac737893e9cd738ec73589249c77247471d891e9ce339c44e54e799cf239a468e8e771ce638f473789df13c2272c73689c31a3626a44cb898712ee259c4a8893d1ce324c442c89329a37272c4cd886f133939b64e589b110ea26ca73cce791ce639dc7348d1d1c7a39ac4e389c9136226cc736895112ce25dc4c38997135226ac4cd8995130a25d44b1894f1a36249449c80871261346e48e8d1b123d39b67378e6b127a24fc49989251b06247a73cce791cd2347473b8e731c7a39bc7358e67135a26bc4cd8997130e25dc4b2896712b2254449e893f1262249c0088909121d39ce71e8e7312a538f64a38e3d129139e67348e79133139a64c58e47131939e668e8e79131134764bd8e3f12f939e673b8e7912f139de73b8e7312d225ac4ac8953128e34744a44e799cf239dc4b64e799cf239a44ab4e799cf239b44a24e799cf239c44974e799cf239d448d4e799a22343c4834e779cd239cc4aa4e699cda39a44a14e6d9ce239b44964e719cea39c448c4e759a1e34344824e739cd239bc4a04e699cda39a44954e6d9ce239b448b4e719a1a342c4814e6f9cd239ac4944e699cda39a448a4e6d9a1634244804e6b9cd2399c4894e699a12341c47f4e679a0e341447e4e639cc63322732ccc71cc720d46624e579cae2e3a730ce571719397e72b8b8a9cbb395c5c44e5b9cae2e1a72ccb851caf20ac5c14e55801222dc0054e53801222d40054e51801222cc0054e4f800a22b40034e4d800a22ac0034e4b800a22a40034e49801221fc0054e47800a21ac0034e458002219c0014e43800221940014e418002218c0014e3f800221840014e3d800221740014e3b800221540014e39906e20b44244e37906a20ac4234e35905a20dc4224e33905620d44214e318e4a002a717c723001538b6390800a9c571c7c0054e298e3a002a713c71b0015389638c800a9c471c5c0054e218df2002a70fc6f70015387637a800a9c371bcc0054e198de2002a70bc6ef00153856376800a9c271ba40054e118dce002a707c6e500153836371800a9c171b840054e098dbe002a703c00b0dba0022702c00b0db60022701c00b0db20022700c00b0dae00226ffc00b0daa00226fec00b0da600226fdc671000d37e633780069bef19b40034df58cd6001a6f9c669000d37c633380069bdf19940034ded8c86001a6f5c641000d37a631f80069bcf18f40034de58c76001a6f1c639000d378631b80069bbf18d40034ddd8c66001a6edc631000d376631680069baf18ac0034dd58c52001a6e9c627000d374631280069b9f001c31180049b9b001c31080049b97001c30f80049b93001c30e80049b8f001c30d80049b8b18140014dc38c06000a6e0c601000536fe28d80029b7b14640014dbb8a2e000a6dcc515000536de26b800a9b6b13540054db389a6002a6d8c4d1001536be267800a9b5b13340054dab8996002a6d4c4c90015369e25b80029b4b11340034da38896001a6d0c449000d367e22380069b3b11140034d9b8886001a6ccc441000d365e21f80069b2b10f40014d93885e000a6c8c42d0005363e21580029b1b10a40014d8b884e000a6c4c40b0005361e20480029b0b101c0014d83880a000a6c0c325001135fe19180089afb0c840044d7b863e00226bcc31d001135de18d80089aeb0c640044d73862e00226b8c305001135be18180089adb0c040044d6b85fe00226b4c2fb0011359e00482f90015359600482f70015358e00482f50015358600482f30015357e15280049abb0a8c0024d5b850200126acc27f0009355e13e80049aab09e40024d5384ee00126a8c2750009353e13980049a9b001413880069a97001413780069a93001413680069a8f001413580069a8b001413480069a87001413380069a8309640004d3f8282000269ec13f000134ee06280089a73030c0044d378182002269ac0bf001134ce05480009a63029c0004d2f80b60012696c059000934ae02b80049a53000402980029a4f000402880029a4b000402780029a47000402680029a43000402580029a3f00f40004d1d8076000268dc0210001346600f80009a2f00740004d158036) (q (ReplayFast.packedGroup 6 0x17c04b503790520f740ee8204a06b20e440387b0a067174c2ed8fcca063193432b8e34a05f009403880909ecf026c7b38e32a05b1b246ed86c4a05703b4077883ea05320947fd818700f203b441f502788ae14c42ab5025903a100446083fca04700a402f8090a00f401c3c58824a04320940ad8186a03f183c30c901d849a20c280dc58520330a6441c501781f238da80ac83900f601cc719834705220e1a7dacfb51049404e02f901180d238ca807d00f073e20f2807c7bb0f8a20ec1cd8826a01b20ec39387dca017093c41850098f5e20e2803cf1306c620e2802c8251ff614cc0ad8826a00720e43318fe6a0031e9c41c4fff8c2620c27fec08f109a024a7fdc18510493fe61c388b907053fde1c188389feb20946968d2b03093fce39788329de70d2c77988389fe3207c2bc88390052041c74b830f061234d471b4fef9062093c45382529fdb20f40ee835b1df93fae32786451c693fa625888c3095d3f9e41c870b0f4d3f96032805d1c653f8e41285270add3f860ee81d9107a209c3dc87f09d3320e42c48e989fbf20f43dc87fd0fe13f7614d82a1105e18542f54fdb844a20ba7ecc4b1119612ca7ebc7370e6638e27eac6c50d8e1a0c34d8e349fa70d241a585549fa3060c4124fcf904e122c2578d8d0b313f36241848b10813f2e7b88e35090e12c278ec4e71e393f2626184c71f8f22341024fc5906620ec397875d0fc21f627e1c6c511da1b327e0ce8900ce15727dfc81d086a16f41fd4fbd8e761cd471c4fbb8e1a1c3c7d94fb981ae138c40f4fb181a23ec27dbc1db1ee63ed629388269f67042440f4fb181a6035c40e8faf88be155277dc8251df615ba7d6c8390eca20243d34fab88be137c2ae4fa98cc63e9e14f882e9f4b06044124fa3875e20ea7d0c687098612aa756c831105e16fc7564f939f2630f27cfcf9318753e467c88c969f3b3e4c61f4f9b9f2631027cccf9119313e5e33c8f95891a12ba7c9cc371c9a30e27c8cc931ca632527c7cf711c6a14ac2ae4f8d83ba20940ee81db104e3e2e293856c9ea33d4462a4f899ea2314a7c3cf5118ad3e167a88c589f07319c1688c689f033cfc28f8e969bb312ac2578dd91b3238d27bfcf711c6a121c2564f7d903e051c74b4f7b898e12f404b4f7983a2208a7bbce5105f93dd6419860d0e5e147c3aa4f738b3a209a7b8c45508ca38d27b7c18910493db6349869110760b044184f6b9c960d1c13d4f698216207a7b3c48f013a209a7b2c829097616ba7b1c1a91052161c0d088229ec320a426188190b5d3d7e26188190d0e3d7630586c49eb70a3c1428e329eb30a544174ef59dea1e9c70a87031c713d5e14682831c653a5641c880b1d293aa641388250a723aa27aac4f101ee20927a9c6770d0238d27a8cc4f1c9e31427a7c3531e9b1dbc4114eff8a223bfa6bbc3c91aee0f327a5c3150e26207a7a4c7ad1071388e41984fb09c213643ab87551c2e388c71c4f47903a019c06f80149e8b1a7471a4f438cfa1a2c71a4f41903e032c0738e969e7f052c290881e9b7f20f43f887ef1b7e37144204f3d8fde20f279dc8231e73149c2ad4f319ca21cb47984d6f9ade38da79bc4350bf53cd632a864b1c693cce016841f10393cc62e486ea9e5f207c796c3131e5700d40834f298eae20ca793cde71e4b365c71a4f239bce38d2790c6951c693c7e71a852b08d215b277dcefb1e3b13bc71c4f1b88de15b278cc7010e1238e278bc89904093c5634a86790d953c4e3c1877b104a0d9c41e4f118052019c0464f0f8fba20ea786c29905421b1a785c74110653c261ca87c510793c1e08c811f1c6d3c1641e883b0f6a1ff43f88e230fb93c0e330865f0cb2023401a882e9e030f3c41e4eff8a26047471c8e531c6d3bf61e6883c9df7209427385290add3be619988209def16bc4144ef590721eb447787aa9de71da41aa88229de3340c6894eef9a02344a722ce4518213bb67228c0e9dd739146064ee99c8a302a773ce451811346e68d8aca9dcb346c5644ee39a362b1a770cd1b15893b7e68d8ac29dbb346c5604e799cf2296a73ece7d148d3b6e73e8a449db339f45214ed79cfa290276ace7d147d39d673a8a209da739d450f4ed19cea2872767ce7514353b3673a8a189cef39dc5074ecb9cee2832739ce7313e53b2673989f09cdf39bc4de4ec79cde26ea745ce8b13413b16745899e9cd339a44c84ec39cd2263a68ecd1d13013b0668e897e9cd739ac4b84e859d0a257a75fce8512b938f671e894c9d7b38f44a54e3b9c76248a75dce3b1241399e73389109d73399c4874eb79a0a23ea75ac8370f193ace41b87729d6320b42e74eaf906a0da2756c82b04313aae41a81609d5320d40af4dd58d8a1b1c6ea88eb1c693a9e2da88289d4b006440e4ea38a4e3a7c750c35b10493a7e29385331d3b061c4124e9b9072161474cc7650f5d3a5e088881e9d2b1d943d34e93904e12343df85989d2313a42798e389d1f20bc30786191062082c1124e8d8f721f62722cc051c8a301a68dcabd1c862afa73bce7313ee39dc68d4e8780fa01fc4128e3308ea392c71a4e739cde39cc7434e779ce639dc4e24e6f9d1639bc4d14e739cde39cc4d34e8b93362674744c46300d62072743c9c113ae276473689ba9cdf39bc73489929cdf39bc68e89829cdf39ac73789729cd73a1473589609d0b) (ReplayFast.packedGroup 6 0x474e2cc8826a3a3166c41351cf870220e28e6c7eb1079472e3f4883ca393005c40e51c7821e207a8e2c10d103d470e083881ea3831ea441c51bf8f6220e28dec59f104d46ee2b48824a37315c441251b78ade20928dac56b104946ce2ad8822a363156441151af8faa20ea757cf131d5d46b67278672a35717f441851a99c8e113a743c0751d0d390672080aaa34f0f2c41e51a587a220f28d1c5ef105d394672886eaa3431f5c41d519f82e6208a71fce3f00a946761028828a33704f441051998a12207a8cbc38b107146561c28838a3270e2441c51918a06207a8c7c50b103d4636280881ea317141440f5189880220728c3c557104546162aa8822a307141c40f518184a220c28bfce4b04f53ad67898eb4a2fb005440e517b8eb620ca8bcc5eb105d45de2f6882ea2eb17a441750df9c5e437a8b9c68922e3130c2584eff824a3bfa8b7c1550a7220928b6c8271b5e36c42cf516b905220648b4c829098616ca8b3c739108145962fd8830a2c7019c8b0c02b01193c268078f09104d457e41d88090eca1f528aec07300f638ca824ce4b0c5d357e0ec81dd104e1ee441e4d5d9aba357c824515b83b207744138e8d1079456639e873f1081455e41c83db22ab0d6c87c50df9c36437a803c81f0aea3c742844f139e26401a721ce43028538ee71d8936a18b43145685153a18a2b4a8a8d0c515a9430e8618b28a29f430c595514da1862c9a8a5cb4d16a145265a68b52a28f2d345a7514596b62d7a8a1cb5b16c145065ad8b5ca1834304618513fa18230ba85fd0bf18c144f685f8c5ea17b42f464750bba176327a85cd0b9194d426e84d8ccea113422466b5087a10e339a89dd0c515ad44e68628ad8a26f430c5965135a1862cba899d0c3166144c65a68b54a25f2d345ab512d969a2d62895cb5b16c544a65ad8b64a24f43046195125a18230d2891d0bf18c5448685f8c64a23f42f4648511da176328288dd0b9195144668628adaa22f2d6c5b35115a10e33a273ece7d14b1444e84d8cd0a223422466c4e799cf229ca887c30901e2043a789c35d1e2620e2886c337067238da885ce7f0092010c418881d0b7a1a142fd5109806a00dc2f45105903e02248825107903e025c882c1770221440e32e88e51e9643ca880c147104143fe744845f011a00a440e50d58ff6435274cc7f71d3143f626f881ca1f720f46ed8ddf0fdd43e61c38838a1ef139426e8e389d33069c0cc818d0346208c412881f0ef23a627a5cf4b106543d6031808c9b53207c2818da90a0143ce41c81a7070143c63aa8832a1df19fc82e50e18d1e4382876ce7f009212aa875c8230b123eba874ce1b1c71439e70d8db31c7143960368e32a1c71b2425584af1bee3dc2870c72f0fbd437e6d78e38a1bb1cbc41850db9e3a15aa86ccf1d0a15435e2468f72a1ab1a5436450d390463f5c75c90d18a521572867ce2f1c7143361c98826a19739dc25890c99b363dca6cfcd9d1b3e3dca863c5270ab9407e307901f1d97082c4184e77890e123471a4eb989c213647eb4e6787fe2072741c839034a0c4c1c04e75832e06944118765107138f634287fb20a53a16113822f107d3a06411855d11be155a738ce7113a539e673c8e7d9cfa3a047378e8b1cd234747358e851c7a38ec49b89311cea28cc5128ec7011226c2740ce811ce639d45198e8313a53a0673a8a351da628cc7408a089ce339c47368ec713a939c67388e3b126e38f47428e6b1a3a39a47458e6d136d38ee71d8e671d6e23e447b8eb91212212c4854e759cea39dc76489e513c63b2c43d89fca18b20845668f3f159d430e5918f63164943066158e4b185942fe62e8f6d18b542f66458e51191942ee64e88331e96326a85ccca31caa3292843d087104e42e441d8ce51e12338a85ccce319ca421c6c3c7c1104d421e672900f19c5426e665909b1072421c41d8f4f1999426e6658ccd210e1d9c41d508999a633548449007a00e20f2844d089213620e26c8cd911b0e210285bcb910b7e2e4a85acba3174a178c2eb8840a16700a408350b180ee01e441f50af80be01a482350ab805242aa856d0431f6542ae0c89040a1530e2c44a8380a14f15b441250a5904e1254851c5311ee542368468826a143393c71a509f83260e241ad906aa13b14b40ad8824a137334c1ae8cd4a1331574411509799ea33e284ac19306b60e22849c1cb104142467db8824a11f149c412508d8a4e3dca7d8c0d11f62208a845c0bd098a20a2844ccd31e263352843cccb1de63332842c83b0d1e414a841c839053206ac1c150819072064c1af8384a0ff03a4072883ea0fb03ac07a8e369fff09947ff507ba0aa235c3ae507987ca20e283bc1a5107141d6037827aa0e729742788a5ea0e313b4420506f852a00d4046506d87f62072835c83d200e418a834c70d103d3d2e3878f4b1071419e71e8e84a0cb20e414c819f070d418e3f8883ca0c32e442e58b92a0bf16f440e505d88d211b471a505b8fe620f279fc14d1e7e20a282cc1cb098620a282bc7ed107941563ac8832a0a71f6441d50518fda20f2827c7db1075413640d904b8c2a1b12824c83104a2214c12a5047858a0b247194faf89be3eba822d0391eae4106820807b011d410e07880e71c6d41067fe808d10d2404281fc839035a15cc80d8825207b0d6c1c1503b8cea1a5c364503980e6))) (q (q (ReplayFast.packedGroup 6 0x486679f881f1f02216c8e3521786c243e2735c28723293b5e3638de51ba9447614e866110713b9e7738c16a1732f0c5f050bb97862f6a72ccb9717513b067608bae9cbb2e5c5d75141a28239727cdcf9b1cb145368a08e58a29f2bd48a7513da27a45327c8caf5229943168628ae2a17f29ec54a511794f62a6a8a3ca5114c53b565288a68a137426c76a4ecd9d9a3b5288cd119228e45168a28ec19d82445c7cdcf9b1f0b3e1489ed13d217e3e447cccf99217642e488e50e3a05a438a85cd0b91dad3fc67b18ff0a17342e484dce71213538ee71d8e6aa40338ec9004e6f9c7639ba901ce3b2405446671d9118a28f38ec8a351459c764512760ce3b1d81445e71d91169f3738ec7cd4f859c763e1289ece3b227942fe71d90be9f2338ec7c84f999c763e6285dce3b2175447671d911c9daf38ec76b50b99c7642e284dce3b2135419e71d9066a22738ec8894e719c7639c2902ce3b24093b1e71d8ec6a42b1f1c3ba52138f8e1742908c7c70875483e0f4836aa41b0b6c041520b868604a2904c34301f9481e1a183409ce70d0c10d4e6f9cde39ca901ce6f13d9481673792049d8f3b1c90152019d8e4802833d06713d1444e88989e89cd739ac4f45205a0ce27ba901d11313dd480673589ee9ce339ac7385115a22a33c2731ccb91cc53b1665d8ec49d7f32e4762511fa23e32c2745ce8b196144968928ebe9dbb3b7475f51ffa24a31d28fecedd18e939165f68e44a2a72fb48a951fb97d6454a8fccbbb17a547de5dc8bd2a25b2eec5ea4e579cae2e828a1d143174144ce899912c9f133e248964f9fa2663e7a8facf891f3d361e5768b04a2372bb45834d1b954a346a73cce7915193b4e73c8a8a9d933b247694e739ce6446a833d067139d39ae73589cea22739ac8894eb799e633e275dc9091d753af64858ebaa22324248884ec39216444285ed0bd195d449e8938ec29d7f449c63b513fa24e31c2860d0c1227d34768608c6c9d874304639513fa27e31ba734d13f18d539ae73589b69cdf39ac73750679cd6419a88acce12229421e66f90869cc7330c7314ec59982398a732ccbf1cc9447e642911e9d17320c88f51259842449276ecc1f224939166018e44a2a730047224eed97fe3bb28a8cbfd1dd93bae5fd8eeaa2772fe47754ee997ee3ba289ccbf51dd13b9e5f98ee6a23344645ee5147a28e2f1288cd147178145168a28baaa28f45145d34ec19d822e628a2cec11729395e5c08e56a2872dfc72b4e6196fa3982895cb7b1cc1397e5bc8e5ea2532ddc72f4e5d96ea397272dcb731cb9445e88b8e5a9cb32dbc72d4ec19d82396288bcec116e144b65a5912c9f3f2d24896512f968e44ba7c9cb45225d44c65a191309f3b2d048985149967e45228a5cb3d22913e6e7cd914aa2832ce48a54ec19d8245027cdcec1167544ce59091329f132c7c8995135963a44d27a8cb1b226944de58c91369f0f2c5c89b514f962a453a861cb13229d3e167c290c2a29b2c3c8614ec19d8245327c2cb111d833b04579513d95ee3b067608ae0a17f3b045724d1b9576346a772cab91dc9448e55b8ee49dc72ad4771512195663b8a770cab11dc13b7e5578ee09f233e4476f50c595563b7a760cec121893e465568ec19d822a4a7ccca971d833b0453c50bb94fa3b067608a60a23b2994760cec1149d3b5e7608a529db728c476d4ed9945e3b6285cd0b91dad3b565158ed69d833b0476a50b99d8228b2769ca0b1da5446e5048ed29da3281c7684ecf940a3b4284dd09b1d9d3b365008ece9d833b04766509b94063b0676089e69ce33b044f54e6f9cde39c2763cec71ce13b0676089cca2272744760cec11369419e76089b89c7738ec8334eef99fa3bba844ccff1ddd3aee47b8ebaa22323e475d4e639cc64442732ce652111398e73191129ccb399484d511fa23e446a85ed0bd2171447e88f911ca17b42f485d511fa23e3e6285ed0bd1f21447e644911ea17b321c85e5125a24a4482893d1272245430686090bea27f44fc89e5125a24a3e12893d1271f0d43068608f50a27f44fc7c45125a24a3132893d127189543068608c48a27f44fc6235125a24a3e6a893d1271f3943068608f92a27f44fc7cf512598524492893cc27224d430661290c0a27f308c89f4e5996da3962896d12d222d44be8979128a26344c48955149a292450a8a5d14b228945068a08b37228d4536586914c9a37346c88c4ee59dca44e2771cee322753b8677091509dbf3b7c8a950c5a18a2aa476e4ed594523b52766c9ff1d9939ae7358e8a9d833b047624e6b9cd639a2760cec11d8539ae7358d1c9d833b044b78ebf126a3af275dcebb1d6e2432807d00f1b0d47ce14b91f18cba20ba8f7c7671de73bcc41d4ef199f63bc467b8cf519e63bbc67f88bf19f9427e84f88389fe315d47f84f8f9f1e208a8add15b107544164399104a07f161481f501590e640527eacf151fa93bd677a88389c4713f4711510fa21e207a83ace4b20e943fe22c90fe9c7b38f441d5027a04e208a8f6c5b310513ebe7d788229f573eac41151eb839620a28f4c1bb1051479e73f84389b233a3441d4e8f8c2a3a3a6decdbd1b2142a685488389ff33fe441c51e58b6a20a26bbcd771079478e72782a6a3c3395419351df8372209a8eec5a1104d476e2d98828a3b31d7441951d78b6e20a28eac5b11051) (ReplayFast.packedGroup 6 0x44441f58eba9eef036c1888f76a40b18549824ec79d8e39b49025353903a4d46105917ca69f402c44f91809df33be4398883aa69b279424a89e29b4b36846d28f72a6973c8497b8e38a6934a5c8db53479c8e1a547f552579c12495a9a2ce291e394d0e1af8e9ca68305448cf533f9046191c3288f711c6a4cf629891b0a6770a6c74153399bca3e3297ec30f25f9428e41180d725f23ec2988c83b0e561a2441e88270f724a4498890a31ee641442978fd6a62320ec344883d0f724a443b69310a66f1b2447186caa66b12ac6cc84aea667461c46891b0a66312ac2578d991bee3faa77dd10d1e014b9e9738efaa65f15d42938efaa3ff06dc8de523f976e2f3c8a992b118f22ecc9908bcb17b22f5c5f4823522a238dc60e923f23fd4cb636487e123b13c2e65a8f0b196543a66af81d921d14c8663c9320a31f1dac8c752bd85624af293fcfe324fd4cae5d288a117454ca65c882171725408673b84aca5eb208c97a881ea3ff2eb48ff8bc71d162f94810531d86be4c72993c9e5091e278a7aaca5f1eaa2972992ca911dfe2a3a991c2a923c5387e6338c6922db0b541698e32a1d343a48b68fe11c3e38e2990d2b124454c7e4d8807d1365428e4138689107a1db498890a31e4141ee83d8832a63b0c1c8ca531b95f2430a969c03325a54c665ec88a517ad4c5e35084b90d914c5679086c8a62720f471c8fd70f0e418a988c83d090e39dc79090fb261f41443a286cea61b44441f78ebaa6172e442e28b92a61320cc71c8fd70dfa4762983c7050b863942746ce8d10754c1679093039fd61b3a980cbd917ae08dc115883ea5ff034c8be52fd861238da97dc03525b54be646e9186a5ef414470b8f3ca1b3436440f52f58aea401c84c852925dd4bce1b08ffaa5e3173472852ef8dfe1c1c71c52ed94be3a4452e52eb904e1cdc7eb92590a5e46f2974cba5043a2e8a973c575104948a641385312451463e40f8575200e3c74464918ea1b315d486c52e5a2da38e295fd2bf10753a1e2378e86a5c744441f88ebaa5c33ee441052df903e460c469918c9ad735ac6bd8e36a5bb11bc71a518ba31e235c8c552c795f24b1a87ec833103e3ccc87e918d105e3ae430a8f28a5b70a6c04652d9855e0afc71952818f7a1ed494050e9a2da43a296bc14710414b5627084d91c714b4e1308e3ea1fb207c799802b21fa4632968ce7f095537ce6f9869717b2319c91152cf97b208d45eb52cd9c9e38ca965c9b108de26ca964d28f1fd14b1e861914aa58b392488652c3904a45747fd83651c654b060a38820a57f1ee482752bd855238ca8b2c8310c1645927aace911caa3d52955d2ab107136f66de91baa577104442052b98df61dfc80450b381b242ca95bc5c120914ad601a8f5b01194ace01f8041107d4ac663386a318d14abe03f8e32a55b3c8479e52ab9e9223648df50a188ea4284719529789ee4a5a954d0df23754a669018ecf1db2295494c52a7804a023c952cd191d2d4a46948883aa5472f641188bd69c270a3c70952a19cfe0124256529f88a6118471a5237904e39dc91b8e34a2cf0fb41f483e722ce38e2945c83125164a4c44f900a9c37209c70d90df1c7248de29d91dc9b6b20f47b991d11b6a48da94ecbb317962fa48a88c1d23fe3a2c63f913f183644ec5f18be517b22f5c5e38231175a38cc5d28221174536766fb8d9ca537319c63482c7059638ca91ac035246a470a94cca671daa297c7668563136638ea94bc4f51c7145962de9164a52b182c32c86c4a52720c48c0901d040e4a2a948c7b9209d4a0e941883aa51f191c3288e76a3a705540a791d2a2b3207c7eb84db22b14a360aa814f1ee5456686f850f22b14a2e03c80771d0a45728acd1830826103c8ac5289996a4434659528788be2072942ce351cee114c25952839abe413a940c83d24ff076c413527d8cb2412a93dc09310ae025a93cce771fd149de41186510c8e38d47b891b11b4612c293ac3ed235149ce24884891c6949c640e802b041601147a3526f906618243648dc523b149b6393872b1e3949ae75f9114a4d32e441068b92a4cf2a440908a8ea4cb20cc291861721e1498e105804522f94986411852909b246ca92fcdf71c6941c62759070a4bb13ac2768fcca04344ec63f8c1b227d3cfe79f88209d3f3a7c8108826a4b703540639043246a3eca7bbc2091eed496628985111c713ee67dc80e11045495e70690009c27081c8bf4da9a31a36a470952559e421b2a856c84f01ba42b2929cd2b1ab638ca928c2031ded493e73b84b2a49b39dc7ec524b996a32cc19e833b107d492649880371265491e56e909d15bd491665a8fbd1965490e52f80f314b947168e188852389405e06880d701a6461422e881c9e431a6c7904f559eaa405a920c9e50132278a91fcba5043e2e8a791cfd720d5384e7098fd69b3b36747914e419c8240aa8c4c81d1cce23148c4523d8b7a45d291dcfd723b138568008e151e9148e6206881ca46f38e47eb877720c548d6188830b1c6d48ce65a8741196548c63068830a0ab200c7eb9054a45f3f5c828522d8bbe1754420522b904e48a677f91bca44f3544719522597b217c45eb5223976e2ecc8fd8bcf17962f9c5f191512276307460d91ff227e31fc745522186c23fda90ed21d103d487e08a8e36a43b410c0c991c6a437207c8e288891d2d)) (q (ReplayFast.packedGroup 6 0x39dc4088ded1065507e3058feb0da137b641d88310d0e183c39786c90da2457c8b28649107220bc0d5906ea82720c4343888310463c8441e8f45282620bc6f6883b283e38d46f28de72846207c069881d282e072441488111066183c397902d22be46bc41c937503560f641898293239d508e6f686871106208c4199421907620f4307872f101a457c8d79053205a20e43b5900f07b250640dd8fed104e20943de85270aea436aa0cd4191051507e6f6883b1bea20cc397880d27a5507622f8435096937b6a0d88329e8b1a5c7a254139e4220f4a0988310c161a1c44188231066506c41d872f101a457c8b293d323b243c441c881d201e37d407180d3019e38d47f5881f221a40b434e8de51bce147c1ec91a71052076c7c68ded104d506e34388831046072c0e988291036505c40e80d3103e506628f85811ded505e22f9415886a12aaa09c8310d0e220c41188330e22207c069881d08be459421a872f0956074c41d5411903e503e069881ca81b208c22a90990a62368c41381c11fb142de99490b71061502e8278593104d502625d84590955501e4078832a80b1efc7b8540389861a1c3624e0f9c22383c8365401903e00d4078830b1ed13cae40f80d11e554ffe79086d0a5674acc8cd53fd81163f427a6d00f1e1d4dd69ba8f4ca7f7347464053f990721c542c79000a7ef403c82753f5a06e20927dec7271065405e40f8147202e470a962d2c51f794fce4108045233542ce40f819b21654fc656e916f15bd46e6148835122fd3c968db8f2523714fbe5de932b1cb14fb641e82cf03ce3bf29f0c825252e4f829f5c04910414fa633d9052a193366486453e79c3245e29f2ceed275e306c9f1d13b1dd64c645ef53e1904a41748dc53df907619ec76453dd9c8e38ca9edc8270f7246f29bbc839033a4ddc8e753d990720a648e74f37906216f479b52a7a54e207a9ebce191c3a418a6f6c8210e8e1d343a581c5104615d441281cb10764f4c344900f0f721b4436288b11fd93cb63238f2d107146de8db8ded23714f560e581c5107646bc3b688229b0b45d46c291a2a7a720ec3449052a7a346fc46f91c09b0711cc6c19179006a0a540474db59b6a1ffc41e5125898644929e7d15d1eb6023a9e6cf33011d35668e78d5923253d3e7a7876523254f2e34486caa24b1a2425551fba3f62f9c8a88c1d17c644ec60d912517be44e460c9127223e31fc6408c791f06347283ac35105160ac41099074a79327944f193271ece209a9e3cb3322994f1663d93c3a17a32da9e0c81d1d7a0034761537d936201d44d94ed99db24df29dfc64d0cae11e49b753bd842e20729d7cc1d224a44fc9d753b7a76e2e929ddc45b1c694ee641280b9206d4ede2f08ba2a76b009474b53b38a5e3a029d8c6470ca238d2934ce77104d408694f9020a6534ca4934881ca75f31fc74553ad898646729d5cf13214d4ea652f929714b94e9e41e87b9255943d601490f4a74b0eb47a7904ea747197432c8ff6a7431e143fa539f8d12130c362524795ba2b7c9238533104d4e7629791b2a7370d7c8c950cfa5ee433c828539983ba1fec41e539798fe3b1463d90bca72b1db482e5393974a17745d1539185263a0a940d053235e4a043b590e8a4630cc49188832a71f11b44125031890e1234818538da6ea0d248d7538ba2de467a9c4c61510654e1e30c8832a70b0d6c41e53839e8612ba6b7cd351add4a167cb929f250a1a0c255525f895e4cd492f5381852a00ac04a537f9e960df48004edb8056410268dc8290b1e3bda94cc1dd23b54c2e41d888f1f4548fe3dc8f3ca4930724410535da6ba492491f5321a6ba49249905223a4924d749114df3a6ba49246f9529da6ba492494e52e1a5c24c2c94c5127a6ba449a860d35d218139a69ae8e68a2334c2c9709118a28b4b8498591449f0b4b849858f849f334c2c9708f989da73b4c68d4e3ba61638ea900d30b2401419e9859066a2274c2c8894e71a61639c2763d30b1d8d3b569708ed4a1374c2c84d4e6f9cde3b6a901d30b24053b769ae8edc9d834b849858ec0a24b4d74892511fa492447a8a3d2e1228d3a2e9248e8aa17b492485e51fda6ba47f289fd35d227d34769ae8d1ca27b4b84985913c9f374c2c9708f9aa6fb4b8452a537ba5c2295a73ece7d14e1437615b90dd26f543a678e90e910494dee15d82b9235d3eae41185750a4e3eaa9bcc5410b26413a8b2c831086a45929bbc29d23e13d763428f5ca6eb47bc1a988389e5b207c3228f2d105d497e362902d0d92194492f4f339e6600dc40f4f1b9e3620929b9cf33005246429b8c4590aee46c29b7ce7709613ffe12f8fff22e94db641c86fb0efa40d29b5c7f910794da628f85b89adf35ec6b7521f822e487a9b3c0c701aa38da9b2c5bb20914d8e89c8ee926c34c6485d535f8cfe3b263df90529cf71a242588e799b3a1b2a8b7c15722de209a769ce7d1da629dc53a8e7914ba221c52f4e6fa61639bc4fe8e7b1d914c665f7931917e14d76621935d105e4474622535d988619746225249906632b477c8caa9cfb39f4970ca4b25c22932985c933261620bc924881f084224c2985c933007224c273cca6f1cf13b269018ec8a4d349a4985882e9be337c471a535ba38e216c74b5325a4ce4c9441353599146464a9abcb9104222e4a9aacd5f10493aee14d91cea223) (ReplayFast.packedGroup 6 0x4f3c93d8d2d1ff53ea632c8fa9105e00d40474d83a46243c277ccef910653d6e81c8f5aa31b00a4799918c9b1336246c15281a50220ea85ed0bd1d8939f673e8a88a6f739f45434e6f9cde4dea824c15b029e461a9bfc4c5017620a292dd25b103d4efe23d93bea147034485153318d4e4cc2856d0ad103d48d691a881ea433147c90c5055a0aa20ca863d0c710453efe0148fbea6bf4d7c41d5371a6e2208a99dd33b107146e603691b8a3df47bc9bf53d1a7a220e29add35b103d47168e2881ea5c74b8c40e518ba316207a9eac35f1c6d41664098832a7eb14bc8c34ded906237b434593f520b2130c41d88291066203439793d4a84f1cbc8d753f5a7ea20c46f68f630d16220c41184651f72509c41485830b02207c069881d1f7e505c2e381d30142028c41d808d0eda194c82454278d16220c41184651f72072c0e481bb10763f64413876d230e4de44068832a7eb37b4441882308ca3ee48c2876d1076072c9fa942710654fd66f68883104611947dc91850eda416441d4ded9106208c7dc88311bda11549fa940d213214c441381bb098620a29fac883104611546e693f50396074c0e18829104e130c926541d8f723dcaa08c17f23294fd641d868f1106208c9fa88270376070441484c30b02505ca0853f590761a3c441882308aa373c6e68fb90a62121c740883927ea3f2ca0e81c9103a20a40698581103d4fd641d868f1106208c09984c3098e20a40e481bb27ea3dfc21a8f73103a357c06988250aea207a6f6c883104604cc7dc88311bda130c263868720b220a441d81bb104e422c40f94390b1215d441c882527ea07746af883d286620caa1cc82710761a1c26384c3104650e49fa88390eca457c8d987290a5e3c64404883b104620e43b2904f0f7e4cfc80053f59052069c9fa919ca873209c41d84c310521a1c411943921d2461484c876b0a4e14bc41281dd1abe456c41e8729269543a6413883b1046126487485270a8e4a0c41250e9904e208c8d98f730ed6357c3de87bf21d23c92a1cc4c31052208c3fd883d03ba20942938f3b21321f2424c8fb6a11737b484584c3105206ec41381c920b220ec41886871106208c7dc80d30346207422f8435095a1234a1c8fb121324dd43b28527107220949fa933b1f9220bc0ee8f74a87337b426188290392220c41180d3103a117c4188687086a12b40dd882720b220ec7dc9439107220249bc8e80a87337b426188290376209c441882301a6207422f88310d0e416441d93f5287220942bc90a326ea4cec741882e9eeb182c8b2883d0fa24c129fac83b07b620cc41e880d0e5e3a32a1cc4c31052068c41d86871f9207746af883d286620ca845cded20b2422a9f7cbc717924fbc5df541f85560acc8ae54379052147c40a91e49f7f3ccc01a8fbf105d455641c829922a9422e6f6908b1106208c099883b286e20f4a0f87652872207c7d88f630b0a15e49fa54399076220c411941f0eca50e4a1b883d1bda422c0998fb90b1246cc7ba88290376209c29394229eeb1c54418883b10163dd2a0fd439286e20f441d8ded106220e474188331f72220c411881f283e033c07183d910761a3c84581330e5e1834388942520a646bca17851f0ebe0a64a1a8e2b231e2092a17c83b104620a4a1d81bb2856209ca1793df1c69509640794249d0720c434780d310662074a1ec72f0c1a3cdaa1cd437107a20ec6f6908b1106208c0998831105e50e441c883307b20a4ca1e880f105250ec4129425103e3a0c0d2876f21fe428aa12c1332876209441481bb104e220c7dc8fab103a038c0679424a87720a40c79036a84b208c414942b07b22094a178f3b1cee1f240d39424a87b20ec4188133105e50dc41e9439107220cc397829307b21a3c6f6888310463ee482991af0ed64dd4a1e881f2876207407180cf21523d2c1838e371caa4bd4414851f200e50d441252f590761a3c8d793751072208c0dd942b104e4f7c71a942f031e455a854c82f10720f64149883b10621a3c39791af26ea50f4411876b20a6473c85491971ec63c4c1ac83571c6e395497a943110514bd6412881f1e3a2074417908b104612ec25f851f25ea43640158e890a8e12949c091b508ea11cc03a8e350846393c6fc84251c6646ac909820f1d6150f641c83130356473aa1dc831086a220c411845f0d1e04cc7dc943b039206eca1584ad104e164c84c543b904620a42c0851f23c950e641d868f1106208c3b288330e5e201c8d75437906220ec34794370376209c3dc9433106550de6f684c3105150d61ad8195285150ce41d872f0ff2414aa18c83907ca069c9ec542f87ba208c4128f3b0a4e1dac84c8e8908b202e40d382992852024c789835708ea38dc8da942d9caa3c72a15cf630b0215d49dc50099bbe4022a09d413104937768bb8ddd22e94cbe9978824a8531d949ba90f8a84f20a48ed88db23ad509681b90912339508e4129421831a40daa0fc81d08be10747df541ba34e225c8d24ded906237b441d941b106537b66f6880d1065504e29391b69bdb37b440f941310621a1c44188231066183ca0d94190d921b4441d81c9037647cc3979417104e457c40e93df1d1a20e471a941f107a37846ef8649105e508401590af05c6069c0464deda82620c434388831046034c40e9417283a074c0e080a10146072441d88271052)))) (q (q (q (ReplayFast.packedGroup 6 0x43928b0c8230eca15e48b053afa44e2edc5d98bd117ce454472293af2446306ca12945ea9030d6c74e547f81624b4a7ddd4611f7551f632c91bea8f719647f34f8598f24ac49f251119da639bc73e90b726ae491c550912315d62c049018ecf1db229b45418a9d22422ba457e91351f2644ac5cf8a6714fe2a6476f8ae715f244dc7ce9129173a4b6c6c38f9f1cae47e440e8e3b1d9a451c85f90c5229e452c72d8b9b17662f2c5f48e4527ca2f1c5d68e5d216a45348888f84a0d32eb4830cbc727cb489c9f253b3a766208a9bdc4c3103616e2972ce2125c94d8e85c9362a7cb2f949f25329a79238ea769ce7d154e3b4a73ece6f1cfa29ac994882526f6490c53a53299cde39f4535937b27e341cc53b5247a48e4fc441150b7a16e20bc994906110614e268e28f4125f93ef63d0865d21f13b2e27f80372389492612e8263107d39be7379357944e4dfc5125061a0c24d5c40e53719046149c9b85263a4c6207286fcf1d21be38a48bd51618a5646c2a0ed41d104d43ae6f28e34a50320ec3de9052a1a3208c26c90d0a127209c2938e771ee53af675e800f1d85405e6338f4518d136c624b8826a5b72edc5e78bd1177a4cac5d8547195fa3e1a9e2d13f1a3a31fc9e250fd98fe31ec88a93c31de239948438ceea5af1dac2729306a06f20cc306872f21e13bee6af87b9201e3bec41e4fada30236048cd53bd8b8a4ef2a39d26b1065489e60a938718253fd67fa9226a817502c0d394730d76068c40f8fad1076072c4104fad9ec6208c41c8fad0e1a20caa05d40b206e20f436086b924a62082a05d40b25ae40dca3988230d621b0405c93750eca20e41f2829921fa4ceca3850fd903e16042ba882528523c4c6d4919d111a20826d4cd5f1e79502e96b903728e6208c35886c10172502c9ba87650ed620e4a1883e505325174a148f13107a208c4198615105e0c4c40f91cd0e9a3f5c6d490fd25b63ae48cc8db12131502e35c86c1206e20f44109253839606ec95f8826a5af20ec0e58820a06f40dc4109479839620ea705c31328e140de41983dd28e6208c81b8e0b28f24b5c41c82990d821b0c05c86150c32183c4178831062600d499d945b28ea3f6c9ba835b040e2094929940b202e208281bce0b028e2082705c8331c16183c4188615105e207ca3c92d710720a641ee947310461b0436186b9017240dc412940b28523c4ca37919d24fe49b48499280a817502c41381db28de4672a05c8230a4e3cec8d88fb909be3a2440e88210056498a81bd4790d821b0c05c90370a3e16e2705c88d104151e696b883905320f74a398823017220cc30a86190c1e20c4a3a9479103e382ca155479905e20e4189803528b63f6c1ad8207104a15dc9294e0b911a208296bd473104602e496b8e0b105e18544194e0ba8e6208c705947908be2072a3cd47310461d94a3c940b1c1643ac14c802b1d1e20ca875c299104602e4189881f21d611648b0881c9c17502ca3c947310461d9436186b9230a3ee470584df103a00ac92488330956183c73f8ecaa81751e4a3988230eca1b0436186b91d1246c48c28e0b09be208440e80630962072c0dd940a9c173ee440f8f2f028e2082a3cd47310461d9405c86bb0d821ae4a3c8e8925ae400470a91b1230a382c6d68e3928ca3ef43ef87bd037a209a96bc5890af2161440f882525ae40daa3cd473104602e4a3c85890b16207c8379389105d51e6a3988230eca02e435d86c128f220bc14a883320023d2c41190690e1a023480b8820a8f3185441954778bb238e2a3ac2a9058a0bc2a39c1c5104151c6a348832a47f48fc41e546f8a3e15ec2dc546d90121b3aa35c81f238620cc18994698c2a20baa33cf131e961e548c94fb99f722082a32d1af1c4a413aa31c18b28195186385870d105e00d440f545f975a44ec5e68be2a8bb3d2c3ce91ce9f4f19747d3527f83ba49fa96dce8908ee4b6a779c83b102246ba79cc5731e71494e0469253011d4dd69ba8ef2a8b720e414d9212a123077484854598c1e1b12a2bce2f1c5646f2a2ac8251ede225c7e85453823a38da718ce3123b9458e14a91629d972074765917ca8a34dfc05c8ef6a4a34dfc79f9250a89f207c821935aa0d320e4800803520d1422e40f802f21155136014808ca5eb4bd483e544b88be00a440e5449a6fe07c48ed52879cfe012402292872249511e0e28822a88b0f6441e54438afe1e048e052dd80fa37ac96e8824a88320443429052a87f22448cf4f0383363c0a758c4bb0b71484e41c83131fed46ae01a8090a4d720f475b923324d54d3e4188d751b024d3a6c1cef91b05472e41e8f3d11e6472a7e9d1851fa64dd441d53819f7e20c286cc67f26dd401e406868920954bd672a9296a85f39fca175349a38e4d24412518fa1d215444198821231e203c0e291daa1533cfc0a38ef6a31f20840e8883aa85f3db405284aaa103420471b5425977e4cac5de54238e8e3a0e7ef8de520a13dd68079052a2bf457c4134fc9907619dc3db9052a697181c8bc50e9a1d2071441050e9898620a299fd1551049435e41387bf21ad4b9e0e88820a70b1ef43dc938525cd457e3dc8f72a873207c20c841b105e422e18991c29eaf0d6487c4ec59d8a2092a06d40d00da01848ae8f57011d5036046809700e63d5a762c475214d3fee014905fa0be4422696c82522ba) (ReplayFast.packedGroup 6 0x2ccca55914b2971545e7c9912aa42b48543c755158c1e517a97dd29325f5536671d94d8a9fb475446a91daa5274a4c41952fb9042072441492fb29fa147c41955138c8e20ec9d88f532a231efc827535180564d42a87c08d10e60252a2cc68528b1495632492549d4f3a9c46691d4aa1b20c45f89301275d542e52f92f514b9542611691e2aa0f3cfc8ea4f298dfa3ca294ecbf122a64a2475f88311c3e4a729abc21329b93b3e7679356a347468c4609178aa0b4a8c9d7550385b24c02a80ce1f1c96405a6cdcbc7244d529641d872f29493cae40f819b1e554bee97d8823039e20826cccd991b364772a7fcd43010153f625391d4a53b52f494e8e36a47b48f440e54f78afe476a91ec0351e66518491e882ea5f720cc94992faa803207c0c89400a94352848a35293a526203441d5293902e20e41f0881b10514b6670e8ba4a7d72a64a7ad4a315f142864d889b300fe4282a77cf4b29053b5e41c86591dad4bee97d81d31041520e40f802929055046a0880909ed3207c7d988811ed14bee4198459103e3a2441d92fb016602c4056882929de3d8c2c2857310722094a7a80350536024403d807327d61cbc4188821250e4b64a7c53eba9de3d8c22c92fb016620a42c2883929ea0a6c744881f006a02442b988250a9a02b405891af294a3db441893eb104253e641880791072207c189829b006a53e40a288811ed205fc8ca94fb25164a4c103834d04b6402ca7b9042a9f70cbc1959042a9f320c403c881f006a3ecca7880ed06564a2c949820704b6402ca7bc233107d53d697d80b3105253bc2b988250b0a20e42a6853f1ec602d49bf883b1066207c41794f51df21cbc418882123aa3cfca7b904f266e412c6fa8feb08ae366440e802901a64fcc9c481c125ff04948ee54f78ea220843978831250e20bc30a8e890cee1f3ca7b8f531fd61b1c6f1917923464ef4460881d1e664bfaa7bc1c1219153d6a77854d095246baa79d2011d9e4d5c5338a7f1532445c54891470b2a3b344f28e3aa9e3207c7d991c301aa410aa77d2fb01664dfc8ed4ec9907619dc76452fb90764bec41c8833103e53bc3978831104253c42c281c9105153c64108049107620e43b2947b105e00d4744845f1f624d4aa77c83b25f620e43b284a9235d53867448fb9118e498aa3dd47b10714bee25488331d12116440f92fb105e1854a70854d209e53bc41e83d908aa1194253945ea9df06ac22a8465094e43fc7908f0ca9c33a2422c881f25f620bc8b483db07ca538441e54ed9f4e4e7aa75ceff233553a66f487f4a21720c4397910aa2232ef441789cb14ee207c98f9243222149ee0c8927b00e64ad2a73c8290ae6476aa72c17f012139ae1b08e6aa9c7207c01280ef1f655386253845508ca12a4a6fcf21266d53367a994cd1c6942864d889b325964df485054dd9c3e391c80b54d99d9a5362a6bd4d72299536e8628f90a9b345348a394d79b0e3e42768d3571da253569938e3aa0bf06aca68905f011944ee89d948aa9a73b348a352fb83564beaa68c1ab28993b5e41c88130e16185476b93d09ed7084c7b554cfa09e43ac365500d8f7a4032a66c7b7209d353e8c98d4f1fed49ae9358832a997206c41954bd97e220c46b392cf251252f2a64d1312959531e3a3906aa98b0cac197921ca9872a4408e8a8e9f5b2084418832b1f59530610a917ca97342fc72d90c529323e445d9914d297152fe41e87fb274d4e5e89f8d1d272d52ee72d9129229a52eaa5ed3af1d7d52eea479499176e2ecc89694b997a252de72e8bcd216e52d65f494b49d7b3af440e54b59c8a4f92920d2411c6952ce89c9496a9633b045e354af9f3a52b6894948ea9572a4492c8a8ea0d320bc5de90b520d14b1ea4c8edf1cb6526c96354a98eca20e41ad81931e9d529e41c81ab27b141a65e59068a94b20ec3428ef29a2f207c68b881ca9473b7ca4d549fa252396ca47949ea15b207c0c990aca94338ec766539d89b24e72a09c35b03263fda83ed07d28253a9672d94989a2f008c90d8d171d49527ea4c93ae9f6b357c0ed8fb4a93b445c76f949b15f2430c8989129291e4ebca4c8e5b2293452c8a48b331f22499c6c3d0bf2189446678e8f24a3f73d2c8785391a72220e276ccd85108140de81b882ea7df183441750bd9cba2f3485b8be327c62f7ca459139227e525c63f8d1d18f632f485e54679e2620e49ac946722f13ede0ee88251bee37d47db50b7a16e4fba9abd3571db1489e91391faa6bb489c9ae5321a44e4c826f9d2271be54a76913929ca5c34d5c9705247a16e491c9ab9118a28b491c9ab90b722893e669ab8f989dcf489c773509ba6ae426a766d3571d99395e85b8e569cb342dc72c4edda44e3b72760d24726ae3b0272ed0b71cb947f691391fca27b4d5c923913c9f37491c9ab8f9aa28742dc8a150c5a48e4312769ced3248e361a88dd2471da6446aa4dd24715cd526685b8b9aa92f489c60c4e7d9cfa2a82737ce6f14d9525673e8aa2a927491c5745491a48e2baaa47d0b71739523685b8b9ea917489c60d5489a44e3072a43ce6f14d536c665a9484a4d732f4935506197962eb45f49060a6b34d6487c524193ca49046d85485997a3afa875cdf521d540ee81d8efca907034c8e1545f8d9240b46fa8e34a88320ec3979440a62b200498a5223907a1e248e550e580c2)) (q (ReplayFast.packedGroup 6 0x1fd480e900b076e0ee47908d1f1a8242948588e40aad3523cab18585107220f41ec953ca88b20840e484c3101e511479f91d4a88b523c40784c3295220840e08827201a20bcab18573104a16142c0881f1ec6520c40e94452abe4b5c413911d2746504c789883d297e3f7c3dc90c90e6e54faa22d4a910420704413880f288a1a2495f5445a91e20bcab18581103e20f481f953ca9534dd4a4795630b0a20e47b18821101e07240e0882729524474aa591951e2622f47ef883d23aa1d1c74686a71e7952a6410948f2ac6070441385851072203ca549445106220840e4880f2ad23cfc8ea5569a95220840e0882710be558ca4785410ed620bc30a8573104a161441c85811ec6203ca4194c5103a466cab4883d0f724f6c92c86fd27ae468aab4d563291e161441c83d92a795116397868528b23a34a2254a99042070441381c9291e1dac9ba95630ae620942c288390b02207c7b1880f29523d3c9ec883d1e2651643dc906323aa20c479f9122a7eb20bc96b93f5105e185440786fd2346386479455678f724baaab2d3bd2211558e410880f098607248ed55618c1e1b22aafc4672a35544635a95111fd551dea3b85d91ea551de82794650f7e51daaaed4831039556e6f491a29d8307044105029819e038c71b55559062209440f882100523d049c4921b01220caca5e81772aaa319c16b9028a2234c7c53b8bbd139644447609016aab3070441053e7a7ce38e278fcfb901a24262917c83d0a5e14c4917538f9e260d6c853938f1e3d448e4108049291e448ca629557a5d6466aaaac82102024bf4091919aa32f1d949ba91972851422e40f80d32115448e0e08820a32f22248cb4ec1a61a3b0489152c3904a064496155498b0a20e42c0881f0b063d8c1898035232a552404752b9a57220e2aa9c581103e160c7b180352a9246aaaa8cf13297d4bce412819525e53bee1ad8efaaa9f06ac87a554da3f6529a7a6c3a71e993c7e78f88249c5b38b48bb554ba6ea1d948e74fd38b02137c7e955498b0215cc7b4817f1049551e7dc84df2385551626186d0aa8337a470e9540aa87546caa0ce352a7f43dc71c8535230d468e8d1882ea8ef51dc71a53f5a1ee4fd471c553d901e18549cf4e2d9c3238b284ed09d104d54ee8e28824aa73207c0c894f0aa6f078c41e5261a4c23c62a9ac0352a1d54ce40e802922f954c629391b09c5b38b487b50379e960c4c81b552f9e7a20f2844d0892299546689595189ddf445484b535da6ba3bba935d26b1ddd51cea398eeea12f425c7774eb79d6e3bbaa96d00f283554ae9e0909aaa53454489455279066184429290f09e7b1ee479e50899f22426c6c34e459c8a209a9fcd3f9105d3bbe77792932111549654e94949cdf299c7374f57850e3d5a907c19f033220e440c8828a3e342e48f84eaf9d523abc9078166a56b1d348e64d47a9ee2092957c9b113664df495753199052130c8ed4e45a4b2049a860cbbf176e2f3c8a98bb321814b1696291a4a183387c8605461a8c2470a91ec029247942de72e90b6a927208c06493409a37147c68d5491a602489a860d0612181523e41181cf104152367528b332295522e5ec823b17ad522626191d4a6bb20f49ae926aa9333a94a5e5123978e4514772cbe521723bb48f8ceeb1d1631fc8939361a9664d847744f5d9eba20ba88ed11d23e145b68b68e471e89525e9408e38a23f502c36850c19c66387ca825351a6a220728fed13f29664fee9fd91fc9dcf3b9c8604e699dce39a276ecedd223d47f68fe911e9d173b747454ee99dd2525aa4ad4951dc939f673e9122a28f52548914e6f9cde2a1276ace6f1505521ea438a829d9b3b3476a509ba136451a8a0d14129313bb677694889dd73baca454e619cc2523272fce5f291d3b967729490a247448ca484ee39dc6524a890d121292553e643994f8a97b3584a5e53cfa09620ca9c2cf13270936262358d88a99b533441d4edf8b1a3b7a9c4c1932711544e47495129f53197c7d450aba6fe42aa9e2d3c5105139ae0ca8e6aa9ef53dc4145413a82620e29ced39d10453ef69ba8fbc9b5307746d44fd39fa6208aa21d443107150e620b9438a6631aac99854fda9fa20a2753cea710514b5e39592d69d973cfc7655359a6b220e2a0dd41b107951769ba945c9d674dd4759542790761a3ca135113952204945475061905e2efc9749060aa472be453f9522a78b12ec8ed549b979e4b6c5df4ee19dc2526a72dc51f26f53b7e9498eb10a3e20ca917cf21245d536e55394daa7d31edc9f45151a2a25222895d12b291944a67ce9129291e445c76f949b15f2430c8a58e5b29322ecc76991f522862edc896949d217a3afc8a68cb519663e4439d90ada18a52ac85f54b5978e52d2986d30d10393dde1978f76a7133d049c492fd21594d8e32d84bd200d4d0e4129043268638da9f1d3e326c64f126dfc6a11b7d49064f1934d248139b6a6990bea0cf419c7369112a47348e44205517aa2e5232979c07b25e549ee6a2803524f601749e7551b8c9e546a8a9d1531c8a4c645f3550590622fc4a82541190da50426a2cd451a8e019495a52cba59638d44d884751365548e54c94a2a273397485b8bcd17ca2f7c9f19139278b522ca4b93c4aa430b9463c4f2990661854794551f9d7e54769448e492489546e34092b6aa3347e4a4e54b9904e) (ReplayFast.packedGroup 6 0x20e41ad83d9232a44747e150f5a6ea55649f387b9101e4f4a9f3d48f2ac615cc412858510723d8c41e835b07b2465488e953caab3523cab1858526ea3d8caa593d9223a54f2a54c82103a6523cab18581103e130c410880f29523cfc0a391d4a95333aca4795630b0a20e42c0881f295232f41898bbd105e0c3c7058f4b09862a9c53b8573104a490ca43914715de2c0488d8b0b1ea244cc2c189cb263e480466e8821101e217caac882716663b447c98a671cae29fc54f912115fa3e1c7ce8e6123f24f9c87a94450b5248a45b4883d212e52b41ec91151c323be4395919b264a3bfc54c94a315f2430c8a58ea526ae193c3228f53209e517c2988e7723b943d6a478aef098652a49f395630b0a20e42c0881f1042217c1879559101e511487a9229904e403441087b9257e3c3c3408ef90e561d1c8cd922b24523d4c2978f21274238e287ad48f2ac6161441c8581103e52a41898bbd154e29dc2b988252486521c8a38aef1602446c5858f5122662084417885f061e55645998f931cae160c4e5931f2402209c7688a6714fe2a7c8908afd1f0e3e7473091f9101e130ca2285a916d252b49f394a519d632f47058f4b19ba3d8c41e9097222a43d470c8ef90e56466c9928eff1532528c57c90c322963a949ab864f0c8a3d4c827945f0a6239dc8ee4f538f9e48a47a95357904220bc42f8ef923361cac63c948f101e209c80694a52ac615cc41285851072160482686810f9e4d5c91d91a29c331a248d753579062207c40e802900c64e248be9357297943d640f8821062620bc42f830f2ab2209c418900d291e02d414c90dd21ea4a9c40e92d72abe386477c919b1dfe38bc32286b7209e1efc7f585311cee4772717c309061e487c189882f2abe20f41ad8e0b1e96468c91d900f0f9e4fb436882d105e246949248d7b02364bf291dc8271dfe46f4914852f28ee38e270cc83d061e382c1898f4b1e9a46bc8ec86b72346386471c8e4925fa44347d682e1283551160e491d4a7cf523cab185851072160440f882110be0c3caac88270ed615047058f4b101e4f9c3dc9441245620c48cd8ef90656476497e8e491fad4f9ea4795630b0a20e42c0881f10420c4c417885f061e5564413876d1ec615cc412876b0a8233ac5998b0b154e29dc921858313964c7c9008ed114ce29fc9928a9929462be4861914b290e2a7c8908afd1f0e3e7472f914716023d447c98e6125b62ef488d91331cae47e48a993e70392511491d8e2f0c8a490463c85250a3a2da4752837306fe152c2a68cbd1c163d2c66e880f107a425ca8e91151d7e53144188bf11be600a4031954f1d2e4e2404880ad016252f40bd955518d137ce53b881f2486521c8a38b011ea22ccc7c989cb263e48044138ed114ce29fc54f912115fa3e1c7ce8e61062620bc54c94a315f2430c8a58e5f25b62ef47528bb317962fa48a88c79223644cc72b91f922a61a2499b8df31fd64c3484d90bf218a3e448a690b7296e2f9491391f118ce2f645eb92cf1cb21a9497e93b7216a39242f98e38a98b523cab185830ae6209498f89cb18f22c2c553858114ee207c9219487228e2c047a88b331f2648044138ed114ce29fc54f912115fa3e1c7ce8e61105e2a64a518af92186452c72f92db177a20840e48b691d4a2ecc88d91331cae47e47b1880f0e5e1a14a2091d925024cdca2f80a1139643d440e930d213642fc8628f91229a52dc63394dd0d4a01948b3808d006e462291dc827061e382c7a58821101e0f6417582e5107a1ee4a20922b1f5a466c97e8ef91c9248eaa22c80f23a94f9ea4795631042217caac81c90a821db43b5882719d6161441c8581103e0c4c5de882f0ae6209466e8f63101e2da47528bb317962fa4a7c851d0a4a4a2c63c8e2f223a3ef4a1a8f13107a49ac79e94bf2562457c350849320d138be40f8313105e0c3c7058f4b1042203c82694590fa61f3441891d9237a48ac717919b065653ec97e8e971c9200dc9f3528ba6ea20e44079155053220f48cb87b91e2641ac79e87470d52414aa7cc80f23a949ee80d904ca95320840e9948f2ac615cc41285851072160440f85831ec62084a548f2f053600d40a481451ed250449ba94a510620124a7d8d45055e0afc93d915d10da0242a08cf63291e160440f8583006a3da42c28839053615cc41294112a91351641c829b103e351443680ad29f246aa6a2c0351a8a4a2c0474f298e6e3ca2a54c4c31042203c0e494a91e7e4752a54c0a1291e130ca54882f2ac616047b1882129062074aaf944525f6203c0e088271666072455394c50c8a4904a718689257d538e41785811ec6160ca41881d2abe4b5c40f91c3006215cc41291c701da538c5de8a772486521c8a38aef1602446c5858f5122662da48a18f93225647e44e5931f24023b445338a7f153e448457e8f871f3a52b496d9153101e4034a528bf110621854675858519ba20e441e909707b2445465e8c7923aa1a2499b904f235e517c3a3953f261a32d49db909b1d7e2ec488b8bcb29462fa457c90c322963a945d68bc727ca489ca818c66a98b523c26194a9105e558c2c08f631042520c40e955f25ae529441880490ae620942c28839298a466c40f91c3006200dc8e380ed288a4bec40781c1104e403430a93f52ad24afc3dc8f6d0cee3c3c8918751234645d4aa093bd1fbe))) (q (q (ReplayFast.packedGroup 6 0x1b1aa60c81d01ba5302a58d4b117bd558e80d8832a5f752cc85b8bdea71f4d9c90e4f5da23a0a6c7ae51198f7a1efc88c4ea19e2614c42938ea1297d39b6861914f161643148398e6ca07b065481e508fa11e4e3a80dc821039e20840e9882120360704413501ba0364beca4795630b02207c41094a901a620742c288392ab20c4c41792d7018e4bf472a8e0b1e963ee44078ed12abe409c8c3852f1d8238e4599947725b6468c32294cc9da3208476881c116653b46ab1948f0a821db42c288390b02207caac8313177a2a9c53b8573104a490ca43914715de2c0488d8b0b1ea244cc41094a9018e4bf48898a9d22422bf47c3912f1cae160c4e5931f24023b445338a7f1532528c57c90c3226239848fc901b06e60dfc675882f2216034c40e92d7197a040c07f888119ba3d8c8a58e5f25b64ac43dc91ff288220c45f8832b259e07245b48ea51f4a51cc9d793212a4202d4175808f2a1e460403d822d1fc93e9641283b307720ec47d28e4323c201ec119822d04523f9485880b101194b6ea4795630ae62c2c553858114ee207c4129243290e451c5778b011ea220842c288392952031caac92fd22262a748908afd1f0e44bc2c189cb263e48047688a6714fe2a64a518af9218644c47308313105e452c72f92db177a446c8998e5723f2406c6758cbd01a6035466e883d212e4a241ed911516d23afc7528bb31796549c4188bf129324b3c80b9227269a4c3484490b6aa4f523cab1857316162a9c2c08a77103e20949219487228e2bbc5808f511042161441c94a9018e556497e9113153a448457e8f87225e160c4e5931f24023b445338a7f1532528c57c90c322623984189882f2296397c96d8bbd203620f41ed8b691d4a2ecc5e58be9197a03549448cdd19d6425c88a8ebf07b231e488d91331cae47e48a992fb01a6207496b8e551c163d2c7dc880f0e5e1a14a2090372a4e476428e85a528b24cdc816945f24824c3484d90bf218a3e448a690b7296e2f946338eed23e21a9472c9167174a179c8c4501b9042406c0e08826a03733aca4795630ae62c2c553858114ee207c4129243290e451c5778b011ea220842c288392952031caac92fd22262a748908afd1f0e44bc069881d062620bc96b8e550206382c7a58fb90b06272c98f92011ec6203c7688a6714fe2a64a518af9218644c4730901b22825294aaf902710622fc480b8ec11666452c72f90dd0f7253347908f0f0c8a468c2ec8de91c721fd40e4852f0e8e461c8ea8e8926fe023286ed48f2ac6161441c88210b02207ca5480c72ab24bf41898bbd154e29dc2b988252486521c8a38aef1602446c5858f512266444c54e912115fa3e1c8978e5723f232f408180d519ba160c7b1880f107a425c94491151d7e4b3c0e48b691d4a4ebc63c80b521ba023ca87807300f601947f2809f2a13411c1ce9508a283406ca4795630b0a20e42c0881f2ab20c4c5de8aa714ee15cc4129243290e451c5778b0122362c2c7a89133104252a406392fd22262a748908afd1f0e44bc72b858313964c7c9008ed114ce29fc54c94a315f2430c8988e6123f233ac0698cbd19ba3d8c407876d285250d4789883d28e63cf4a5f87b9269a4c34a20909b10622fc485f91491d824b3c8628e5f166607247c8914126421acc94594f8a037523cab185851072160440f9559062620bc80d911d2a794d0e41e909729ba52f488a55599042074caac51ff818e035477f922b036a47fc08f9342aab3523cab18581103e2084a5480d3103a22047dc8aa714ee15cc4129243290e451c5778b0122362c2c7a891330b06272c98f92010b0a20e47b1880f19d655644178bbf053600d4a088f692a724dd40769113294a2a74418912100923b04a7d8afd104e2ccc7c38ed1204e3e4c7ce8a671cae398453f91f91532528c57c90c32296397c99592fb06da461c9d092bf1eda51fc6a253a1904a20f4a4c8c672a020ed40399004a657504c9d3883d0d024afaaaccceb291e558c2c0881f104252a4069881d01aa22047dc8aa714ee15cc4129243290e451c5778b0122362c2c7a891330b06272c98f92010b0a20e47b1880f25ae4c9454e912115fa3e1c8978e572ab20a6c01a9411265654e49ba8e55294a557c760882716663b448138f9d14ce405c7308a7f176a2a6489694a315f2430c8a58e5f274e4bec8c3852f1c7252643dc94cd1e423f5c9d0549999ba20e441e909707b20f6c88a8c7916d232f4a4c53a7a8263fdc78993a6aab32084aac81c1104d5566410948f2ac6160440f94a901a6207496b861509863ee42c28839101e5564813955f27ce1ee4a668f210c8a1b1c81f92fb07b248bc8c3503f8b02207c2c2903f2aa2420a9f3cbbd154e523cab1858114ee207c2b988252486521c8a38aef1602446c5858f5122662084a5480d501a6207496b9325153a448457e8f87225e395c2c189cb263e48047688a6714fe2a64a518af9218644c473091f92ab2557c7dc9027202e5294407900d19d6161466e8839107a425c88a93e725f60f6c1ec918716d232f463c852f295a38e472993671d825234a5e53e7a91e558c2c0881f0ae620942c2883906b63d8c81f93a32a79442e30a804922155566a4795630ae62094410955926ea185426185851ec6203c9f387b921ea1f4c7e1927b232a41ac3a381c923a949ee88e927a9f87) (ReplayFast.packedGroup 6 0x3b3c2bd8a771daa272c9708a7f153e52545808f511f2644ac8fc8ceb19ba425c88a8833101e32f41878f4b25fa4a2488992cf06563afc54c8ee315fa3e1c7ce94ad0d12528c57c90c322963a9497f8bf1206e1cbc3068f3f0b4a147429293df210a4764807910d1b8a0494807882f037e209c80d946f1b321b441688d8122de164c8cf8e8922e536066c08125037e209c14c905f23ba439424793229b8b466c12191e0a0bf0cac4178827025e04946c091dd1b321b4482f8dc505da0b9c7e6825727db4ef46c24d33a3ba04949f952ff97662f2ca4d81bf104e071480d922709864c845e38f3f0a3a14945d68ba51746178c2eb8fcd22e612bc7448e7f233e466c8b792fe9aeb51bc0e881c5037e3c141898833061e209c14c8f630f4615fc3d285850b220ddc7f28825106235d441e8d3302a24bf419593ed05a23d34419883b101e130c70586d09e9b1a2441d53ed82a205a441e8fe5106220ec4078f4b1aee05d40f2809301224dfc0128029020a475440e93ed0a3a14948078f4d209e4a343a9868d206639da699c83d10663f9441888251076203c187946f233e01b40308d3301de039c076810129f6410c82393ed201e1a2482753ed907a46949f683351ad64aca6bac1bf104e074441d87b91ae934ce4078fd1010e3e04a445493904a4b3c9518e3720860544a498fd100da45726bac1d110761e8c419880f0d12413a6dac72b101e209c6da8fde9e0b209c41d82991ec64f641c687a311c215fc3cc882506b620f47828fdf0f724a4478788330e5636d63a38db5093a4752a1ec8310d1e50f28fed1fd2325427e84f906b23fb22bc8ca54338d1e50caa96d2912a5a413a7cac67f1f29546e230951a9f0b2f8c89d8eed1f0a2f7c94d91fc9fdf44743d2864f242620ba780d0431ade35fc780546f86924dd4a3788311fca20caab2c0b7015e20fa69ece7f23354bb66e48dcd08a24dba9d4d3a925da2094921881ea1df1a34877546fa8de05b41a4883b26ea1a2440893a51de620840df81c5104e1efc783d01b09862044a7e8ef929123cfc34488330a4a14743a887531042466c9f98f071cfe20744179335095e4a147f59032a5674acc4104d65838a2082a74cddb2346378ca744f07903e0c4c7955033905e40cc8d1546f869220ec9ba8821037e209ca3787fd0d124a42a37d46f069220ec80d8821037e209c0e2812b02da0d3c449883d1066203c3958eff1e0e0f6434484c3274a1efc6b294890ea63cbc9cf8d99105d3596261880f29f93c1e1a4883b069e3c1c410812b1066203c0e2816d112635946b791c70a3e52226b2c821038a0d2441d8833101e5224449816d1e0e2084095834f1aca04c4419851f2386207ca3787530ea234f40df8827069220ec3958eff26ea3f94407812f20361a249d2900f0f7e5594795882eaacb130c418883d1b321b4416891a506ae38dc6c095651fdd366641386451fd6193c6cc936e9a7b0d2441d8f07104204ac419880f28de06fc41381c502da406c449868909864e943df948929fa1d4c9cf90b31e5e20744178fe9090e3faaa37c833069220ec9ba880f0d1246ba783c34910762044783883d28de06bc4138d3d03de0d3c6b28d6b09860dbc1be837b06f23d2c1a4883b2036224c9ba94fd23aa476c40f92fd242620844198d7f1aea3604417812f024a048c7f291a51a66390c80386891c16193c32293a526de3664a2f4e43906220bc79f881f02da05c41a4883b06a2224c1668fef208e4ef47238e43271a1d4ca1c9175277e40bc924883f006202dc71f54399062207c01b9439249220fc8c082dd1c7d50e640f8d17287240ba721c82f10623fbc9de8f6d0d1a19fc8c08e35270e0b7c9248ddd254e50e468b4f07a8de06bc413834910764dd43fe86892521376e6ed8ddf0fe951be1a78d651ad6130c1b7837902d60d2441d889326ea51bc780882110761ff40df88270d124a4269dc7470fe951be6bf8e3725fa35b4419881f1d3a203ca374d65869e359469a8d3b10423c1c095812f098607147218e49069220eca93881129f9549e7a581c5069220ec80d882702da05c44499375103e486c9ad8037105e20cc407900d1fca4754418851d0a4a549c9d2938d0f7e1cac3a98e39239200a440e8fe9090e3faa8e4c82f22f245d42ea85df277a3f347f491c8aa4f1a2441d4e43912605b48e381c5069220ec261881129f93f9641d880f284d4c864089488a9372edca4d5473901e3bdaa40d4811049362e8928d8b22e5396e40f857b1cb53e960df8820a8830644a9a91ab220a467a8ffcf630b0a397e41c8ebb86263aea885c83d1bfa380c702880126253986417861523454bc67eb874925e154668a195189d47149c41281dd1d454ff640f883920864e3ca9c93fd1fed488641c828724414b6e28f92db103d533629891a8a5b7410c9b38f80a7bb4474143829127ba3f52a3bd01b1076074c4104e098b86382488453e39cb24f8a9fcc839104a0d6c0d5883b1f4643e48c9838f07220a441438309061e3b0471951f3a3e60a6414a93f89d8320940399455904a38dc82194549da33c4c8e5538f86be4e3aa78c81f032653c2aacc3131ed13f6e417828904be081c7ed545582ba515297dd4a1217d3a2e5f190bf227643147458f9118fe453497d9126a0ab41547eb8f3f23b23d2c90e501ba03620caa54cf211fd6)) (q (ReplayFast.packedGroup 6 0x51bc7538825161215ec2be8e5b23ea29dc4e591431daa4b8471d8a7f153e52545808f511f2644ac6eb872b154e4ea4989912129a6381457e911729563e1c7ce94ad176e526c89691531f0a47f4a6393209baf209c41d935f1b221a3473b8e350a6e457a7c2c313177a20f43958aa727524c4ca5194d31c922be485f92fd21864314967914b1f222f9c752914d176642dc5e58f849d4f3c141ec883d104e074494983e5106636d46a68d491c9a20ec7b1946f1cd63d2c753857d0aca396c2b08fdf0626457c4178e770d1a364494887470e8a374c6eb91d522124dfca064ea783a23c1494983d9107620f441387b927a63c141f28b6915e23b4c5998b0b23ea450c0e8929307b220cc6da946f1a9a39ac7a583611076406c41e88270f7250cc5f8883113fa4c9c9018ecf1a96350c94d8e4d19d633749358f631df21cac55393a91cde451c5808f511f2644ac753929126423cfc28f85a50e8e1d4c797910f103e29dc828882f177a0c3c70691f929265284a9082eb0d2a1ab46ec8e7f203a3eb49de910925b53a9e0e88689107536d641e883b0f461e640df88270f7240349488db51e1d3536782883307b220f41f2929303a220ec7b1946f1a9a43948cf81bf22de209c8af87b9286620c47538f3f0a3e3cbc7418e331ae241d440e4e839ec63c1414c81531a5e20942be82ef012535c6292851d0a3e3cfc41e88270f7238cc6b88e4b1e9639dc74190fb0e9a40ca753c83b107a1ee4a19883121ca0a64a378ea723aa4dfc25f849d012636446978e331c9641d41588e77103a384c74190fb0e7e1d0c3a290329a9b074478283d907ca20cc41e883b1ec651bc7278d4d25fe467c0df88270f7250cc41882a92642074441d8f0510660f6441e88270f7250cc418916f25263d8ca378f3f0a3e207c6b88d3d103a00a402282eb1f023eb469b92fc9ae347f48e381791ae234dc7574d3d9ec620cc28f8f3f1e5e147429288271076406c8af882f103e16943dc84871e960c3c70593d31fd63be43959033245634f494252ff83a220ec80d8e4f1e0a0f64419883d25260a647b1946f1d12019c40e92ff232a3d2c8328f3f0a3e1694797881f105e50f41549415037e209c3dc86891c160bac9e9917321da3be42438fad233640747f592fd1a6a4ef48848e96a82b1a3ca0a54a1a4063b3c76a914716022a748908afd226a3e4c8958a6714fe2a64a518af9226e3e74a5693af1d4a452c861914f16162c24862857d263e42fc4e594a09c1b444ca6192fca0cb074441d8f0507ca4c826bad4ad258f1cbca828aa7258d4bfe7828f1303a220ec1ec83e5106620f494981bf104e3f7c3dc84c323aa1d1c9e94f0583a220ec0e28f05103e23549904f0583a220ec34481d11076406ca3781c5037e3c1441992ff104e1ee46ba90651e26203c189882f061e0c247a58f63252236442a88e0d0e4e52248868e371c923f5c71c87f50986382c79486ad0d3e1a6ca99851d0a4a3f3473b8dd71b0952264138f13101e3f7c3a39488a21b074441d946f038a06fc782883325fe209c3dc94331062203c94885511b2238341878ef91aea41947b183bd06b20f141e0910d21ca467c8b790d724563c1a886c827055208b48f091e3024a123c8e85433a86620ea97fd46f1aea41940e8883b038a06fc7828833101e0c4c417830f06123d2c41382991ec620f48aa8359104a15cc2be92ff106250f481b872f0c1a20749ef908523b2019c0148f11201e467c7c08091015e34dc6978d19221a3aa40b181652412483404085631d0e03ec1628d3f234d4bfe6ba946f1ec620f48aa88250af629dc0e8883b203627f40df8827264e15f44e592e114fe15cc5848ceb19ba425c88a906506b207147828833062632f47a592ff038a20ec34484c32642149428e8f3f28de360441d880f105e406c6e291b92a65360615482b11b0146e60e28b69037e209c4178bf11e7e0a648dc93bd1b3243946c0919f1c9634dc73b8e97006e18546ee4d9996662bc44fe8827264e480c7678a771daa2a7ca4a8b011ea23e4c8958aa722422bf47c38f9d295a526c5de882f0916120c85a8bb11796123476991f5228647e441d86151b322a3c54c94a315f2430c8a58ea520be3be47ba907eaa6712c47f48e89103a467c0148d371f013666727811d1a6a3a5c6cc9108a3732fc441781bf1666209c0e28b69053246e46c08e4f0c2a54cc098812f1a7234d480e919f1d2e3a240338037096220742438feb20663ffc2e0936eaa672bc44fe932724063b3c53b8ed5153e52545808f511f2644ac553912115fa3e1c7ce94ad2936393c5de8ed323ea450c8fc882f151e2a64a518af92186452c7528bb31796417c41d8ef90276414c807907f2a6612c283fc2c52546120c247848b216a478c5d6822f044e08fc5e39475244e02dc0578ebf20fe4ed4925505f905e466c9f98e7f21da2074257929f0c8a40ca6e2c83b101e06fc413901b28de1cbc30693df210a403c6e2905f233639fc1218247049612bc8dc848f1b020b148f1505f837e209c80d946f0276091412082492372360416291e3091e45cca99cfe91d1254ca6c0d0e51c6605648cf4dc5823a34d474b8d991ff54bfe7b181d110760714a3781bf1e0a0c4c41788271aea419441e835922aa20942b9857d154e2ef45b48b0916662bc476991f52286406c4fe93272406) (ReplayFast.packedGroup 6 0x208c2b988250b02207c1d0939b1c9200a440e944b006e47fc417943f24623c2441c916f1c1e14f42728fd720da3cfc3a88d4b29d2209c91591bd1cee466c71485c1285e0e9c87b917727f24f5a836ceb323a9383e41c8ebb104616042b98825103e0e848ff943f1ec600dc014881d273639248b78f091d66383c7eb91d51ec63aec4118573104a160440f8029103a512c01b91ff105e1d446a594e9104e121c73b85c120da45d4251865d209a43e48aa906a9c1f3aec4118581103e00a440e944b006e3d8c2b9882523fe20bc75985c31c1e382473384a30cba368482690f922aa531c8ea516f905e45bc82a87050b864c1c6ee87711a9649a29cdc83925fa4e6c71b5231903e20e477c832906620cb49189043106220ccaa691fb00523efc40e916f89ba139482a51fb9ed23e048fd554d88aa1194a2584a1262a3e04aa6543f9d76208c2c0881f074247fc4178573104a51dc41c8f63287e529c4198f4b061e0c248b783290662360c41892db28963f628b7c3a11ec63aec4118583107250fc14c90f90b02207c2b9882528ee45bc73f84b31d12512c048817f026a3a5a8b7c3a11d76208c2c0881f287e529c41c8eb323a33c248ea8f3f2336070c6bf91d1023a4bf27bcd1d50e9a41aaa1fcebb1046160440f91ff105e50fc30a8832a87f3aec4118581103e47fc4178f0928ee20cca1f84b108aa4132a1fc6830cf252a40e18dcd08aa3692795c6870c1e3f6481686c90d2a3dc275dcebb0d1220ec0e888209d773aec94984c31d663cac8ea5341819a4d02a37c64f20953cae4108f2b037e209a795cf6310723cfc46a8821103e034479594ed1e5a4474a3b84c328de20cc9b78e771d12153c23c8fe9095e467ca1f8f79103a39fc8b7883b1e5e54cc01490b329a2345c86b91dd105e4bf40488f47061e3fac0928d2f220a34c46cb919b1d520cac0b181651ce64834a7f8eaca9db193c797882e9e57208446a881f1e7e3aec94988391e0a130c3628e0b1e5620bc82588329d7720e4a378ebb0b1a15f440f94ed100a532c41e54ed9d7615f441294ed212a20ea75dc8391e0a51dc261946f1d663d8c75d85730af6207c72f882f26ee382c419881b23aa3cfc973883b10421a2484a90cb273e220c0df9337205a20f47d3864f2662209c9b790f91cee39fc74488c306b254cc8cf938b103a345c7f58f270052534472380911a623aa4040920d02c94dde7b1883928de3aec2bd881f1cbe20bc7829377282654f441954139076074441054cd8662208275dcebb103620ca75dcebb1076074441054ed83a2208275dc825212b20e47828eb3098651bc7b194fd103e425441e90cb1d7620ba84ac839212a0d6c70594ed21f1432e8658827037e2082865cf050d1251dc26193370d361ee441986152a7a2084826864f037e432a759ceb310460714410521790720a1c90b53778f4a4dda6cfc8271b4a4dbc33f8e349b4b209c6d28d9f29993ad6363869b104e3f547b88eb49d67160440f858510723acc189882f1066504c41d956305323e9ca9e55639ec6161441c8581103e3acc0fe94131076558c41081bb104e0c4c417883321fe3524a9e91730c8a193c73b4d4983fa3d8c2d685ab0b0a15cc2c0881f1d66504c41d956321fe20e40ff81ef1c1620840dd8827062620bc412868922e6121c2468feb0da2352441e933f06b60b449fb8efc9a9320ec790876d1a85504e0e588209d67160440f858510723acc14d882f2826072c4104eb383f207f40ff8581103e160c2b988250b0a20e47b18ff71b6a00d4417941303962082826d04d0c9e4c529a3c2b5055a4cdc82693471c65533673b94cca82715cc4128585107616b47b1941305323e9c759541383fe20ecaa59413107a350e41d868924a620826dacdb51f653acea9e8832a42b130c7d38f091faa4f7422a8399104e3ad66d28d9f090e53329fec83128963efa7e9c02901a6044a79cd3751e7220e47e991870a664ff2a07c435281e2082a65c833104a4a4ca65881329b1375e0e28828a9972084a658829028e208482c8839062620bc949882503260d6c87c865d106620a40ee919d03964dfc41d9155200d37fe71a867926dd352e0e18820a9b3425441c52fba4063b3c76a8a9d2242299c53f8a9929462bfc7c3913716122bec862931f25f5483e90784c303323d8c8ed54d7904e2cd493394d6a7ef4dd41d293f6a807183ca0153bb88a24eea9c5c827091a1efc86b908d271541869008ecf1daa2a748908afd1f0e3e74a568a6714fe2a64a518af92186452c7528bb31cfa2c047a88f9322563b4c7cf9143176e44b4a4d915320c252dc9e494d8a1533f9441850d99b8e4362a03d40721514e0e73b9382a8471ff42dc54738a3e51ca782cf05110620829fdd13b217252cc89392b127f53c167828820a67f3d8c2c28573267d457e25692b7a56e39da6dac17f011d3c160e88f0525260f641f288331b6a150c2a881bf107a20ec413915f0f724a44787868d093a39dca1191d49b6b06fc6da4d4da296452459a94d529a536d60e88f0525260f641f288331b6a3534726883d1076209c6a58dff1c061c9c80687332502375c7ef868d1d6a48547594d4b83a220ec80d8f0510660f6441e88270f7250cc5f8883113fa4c9c9018ecf16664a4c1f28db51a9a352c6a18d49255e39346758cdd24d62bc47698b691ec6))))) (q (q (q (ReplayFast.packedGroup 6 0x3b4c8999143104e4c9c71d94d3222e3b8c57e8f871f3a52b45db912d2936454c41c9011068a33747b1836f06b620f493591d525623cfc9c79483259e20745ef845f1dd644fc76e8c811a3a52cc5f884351f414f5641c830906be420aa61c8391c1a444ca6193d521053e9e85d8e59174a2e8c9c985d70bc63f347ec91ff8a7e3dc4aa9c7c31ee5515640191d4a023404441053dd853620bc14c883d106618549ee50119d76208c2b9882510723d8c808883d07a60d6ca2a90f8a02320e4808929307be0f4c419955323fe0a6c7d3882f2a7a52ea8ffd5531ec647fc8ca53dda562130c4198c7905363e9c9ee882f280654f4a82906199da49aaaa9c83920220f7c9589477098620cc63c83d31d662da475d8aef1046160453b881f0ae62094921948713fa160c4e5931f24023b3c5338a7f153e52545808ed316163d44899914319ba0c4c7068e0b105e2ef454c8ee315fa3e1c897912b23f2070c4138b33264e3e7471d94ad29a6526c85f8aa71dc2431457c914f1f22452c8a68ea5176652dc9358ced2a7a1a2486a86450c9e3f2a8ffcebb104615cc412883920220f7c9589477098631e41e992931d662da4577858114ee207c921948713fa160c4e5931f24023b3c5338a7f153e52545808ed316163d44899914319ba3d8c8ff882f177e00d4aa986890d0e33b44188bf124d6070c4138b33264e3e4c71d91d52256534c79f91f91e5e496c5539113259e4beca4e55539d76208c808883906e647fc41795531d123c4c1ef92b128ee130c41983d325263acc25891d520c240b434d92b4a0c33aec41185830b02207c417803510720f7c63c83d30ae62094921931f14ee272c5858aef28ee27f466e8eb316d23d8c79f8f2f24b62a9c88981c30752209c5998ced1cee49ac7259060a3ff20e4808837307be0f4c94983a92975413671d94d3154e535aa5dc8330c2a51dc2618ebb10463374676926b038652ec413904d28de40b422a936ea97718549589477098631e47598b691d762bbc411858114ee207c2b988252486521c4fe858313964c7c9008ecf14ce29fc54f949516023b4c5858f512266450c7b186830cf252a46e684550386209c59993271f2647546d2912b1e7e53cca418aa71dc64c34a518afd1f322be47c390c521863e747c8914b2975404675d88230ae6209441c8f6328aa43e41ad9010a8ab51544198ebb104620e414c84c31f4e160440f91ff105e49eca9e930aa023130c80888391d76208c2c0881f1ec6473c419880321f23c4c7a591ff105e15cc4128583242e5154a3b8eb323aa3cfc90a881d0052034c9c48e97065205fc0488e891c1e3e8c0e188270f723f7c3a390e1106201149f9822d024a4bac80591bd0ed64ef429e8e50a1c3209c3dc868f21c212ac3b58e7f2aad383e4018f6d05560ab499b946f10621a6c9268e0ea023130c75d88230b02207c7b191cf1066200c87c8f131e9615cc4128583242e47fca2a94771d66475479f9215103a00a40698e9702fe408c8088090a42b149428e8803105e208c22f921506624d1c79e8fa30e9a1ccc39b8f3725ae070c87b8fd7104e14bc8c38f730eda39dc87d9032a42b20c4a1e930b282d3cf619893471f463f7c707534790064d1a79bc8030e8e1d343f08f3706623cf49a3cf6d057a4d1a79ecfa31e7a383e0e188269e6f50f479b930b9eda4c2aa2acebb1046160440f85731ec6515441e84c31c1d5156412883907a60d6c1c8838f242e536487c9015061e0c2414894551c65383e40283a11c1d420641c92fd2101383e4198e0f242a3aec41194770b02207ca1f80d3103a03540638f091d662da45778a770ae62094921948713fa160c4e5931f24023b3c5338a7f153e52545808ed316163d44899914319ba3d8c8ff939b21f220bc5de9113071e0e5c6be8f13153247548e5882716662f5c771851d0a4a4c9c7c98afd154e38ec8958f872946534c8fc8f9d15f242fca5690c3218a526c8a58f9122a62f9c752914d176642dc5e58be51dda1a6c3509285281e10c45f890b5074e396467693fb24d5383e4198ebb1046160440f88391c163c247598f631c1e18541e9882f05363de48ca543f9d76208c2c0881f10720e847b18573104a47fc417943f246220cc707830f22de3acc705921521f241b46bf8f3f23a935fe75d88230ae6209441c835b1e263c242c0881f0b0651dc7b18e97208605fc6bf809123963a2435492d1233541b675d88230ae6209441c83a11ec6160440f91ff105e50fc4198e0f1c16485487c835b1e260c3c8b78f091d6641b474b9043072e472c4138df7090e3fac75a506d9e7e475290acebb104620e414c92149c1f3aec4118581103e47fc41788391ec6383a8b7c3a11ec63aec4118581103e47fc417883922de0c3c707d3d9239e185490a516f9d76208c2c0881f28ee512c7b18573104a160c1d091ff105e50fc9188bbd1d662da45778a772486521c4fe89cb263e48047678a6714fe2a7ca4a8b011da62c2c7a89133228633748b79113071e0e5c6bf8d7d153247544138b3317ae3b8c79f851d0a4a4c9c241848b1f262bf48cd8aa71c7642d48958f87074e39fca5194d323ee2ed47ce8ced15f242fc5e794ad24d6430c862915317ce2ec48a58f9117963a948a68be31cb242dc77693fb1f422fc28b7cebb1046160440f83a123fe20bc30a8f631d76) (q (ReplayFast.packedGroup 6 0x4a249858ebf2a0a3bba7b6cebb10463d8c41c90111176160440f902328b620bc2d38f3f28ee4e3c2618347068a4dd42b988251fee4e8c9e78f6d0d061a1c41894cd07463c2c41388212906207422f9027230e3ce46ff9005011645748e1822d026e46049c38f0d1faa1a7477e4f0b83862082811d023239a070c41051cd9d662da475d88230ae62c2c577858114ee207c4129243290e51dc4fe858313964c7c9008ecf14ce29fc54f949516023d4441c9011068e0d849e48e3b29a6445c7718afd1f0e44bc8958ed32266450c01a8bbd23f200a440e882f271e0d6c41e92b106de169c79f8c79068a4dd466e882716663e74a56949b239a3ee427284dd1042487455391131caa528c85f8e3915f243149db90c31f222ec48a5914d17963a9485b94b71cb22fa45f290b926c23bb477591271a3a31fc63d8f0b075a33b28e6c81f0052207401a882f1046512c1ad883d0986461c813852f239a20cc7eb8747260d408e7598b691d76208c2b98b0b15de160453b881f104a490ca43947713fa160c4e5931f24023b3c5338a7f153e52545808f51107240441a38361279238eca6991171dc62bf47c3912f22564e3c1ad883d06de0dc42d38f3f09860d1445d93751da644cc8a18cdd1ec6470c7d98fb901ce05fc82180911d12461c8118827166614bc2988f9d295a2edc89688212226520c85f881d1dc22be4861914b1d4a47344198fd70e8e1d2498392f11e6220bc5df93a710622fc4676935ca39b20f478991cd20d61a6c2c99364a047070c410538fa71e070c410538fa0220eb475d882328ee33b49c788312046207422f84351f413c2e41e8eb71e1644549e18e62a047130c65e8833107240441a38f631d76208c2c18573104a160440f829920464a6c014938f17de20c47598b6916162bbc53b9243290e51dc4fe89cb263e48047678a6714fe2a7ca4a8b011ea22ccc7c9912b1da644cc8a18827264e38eca6991171dc62bf47c38f9d295a2edc896949b22a622ec9ea834519ba208455394c301a6528c85f8af9218a430c7c8914b229a3a9485b8e5d17662f345f48be522a244ec89f8ee9062620bc5de908323aa3cfc28e852525b63e047a080ed01de522c5ef94b31a3a3204a0d8edd24d5506e5f4915125362f9489d913f17be52cc68e8c81104e411c1c792892836489c75f91151de233bc8438e65278631f47d38e68a9172f645eb948b047a08e4ab29040a837425ca0d91151af23afc5eb9226a107206c4194ee99d76208c2c08eb31ec6206ca839482a04701cc811538f9d662da475d88230ae62c2c577858114ee207c4129243290e51dc4fe858313964c7c9008ecf14ce29fc54f949516023d445998f932256209c9938e3b29a6445c7718afd1f0e3e74a56949b1072404445d93d5068a3d8c4198821154e528c57c90c322963a945d994c3217e43147c8914d216e39745e68be917ca3bb4261881b271e3ba48218e3726ce475441c90831c163d2c14c92130986208419882b5104a3cfc28e85251f0200c401480252896207485d919b022a046c69c8fd10112405403b90b124920b0c17850bb9cfe43b425992850d6e40ca774c839202222ec75d88230b060a647b18581103e20847598b69166615cc5858aef14ee2094921947713fa272c98f92011d9e299c53f8827264e38eca699117154e528c57c90c322963a941a294c3217e43147c8914d216e521c54f8ee315fa3e1c7ce94ad176639745e68be5292a2c047a88f932256526c5f48eed271e484c5de882f2106382c419881b09860cc465e8ed32266450c5db912d22a60d1c9ba8cdd1ace4b3c5ef8eeb256a3e0c1c79289227e541484b91151d7e489c76e8bf119021a1c68e94171dd2207485d80d3228a4f04823941b1af6475479f93f2aa0b3acc5b48ebb104615cc5858aef0b0229dc40f88252486521ca3b89fd0b06272c98f92011d9e299c53f8a9f292a2c047a88b331f2644ac41393271c76534c88b8ee315fa3e1c7ce94ad29362a9ca518af92186452c7528bb3217e43147c8914d1cba2f345f490b717ca3bb49678bdf1dd644fc40d84c31da644cc8a18bb7225a33748ea8f3f0a3a14949858ebf222a3bc467790871cca54145f894b31a3a32049e18c7d1cd242ec72c9145174a2e8c9c985d70bc63f3469991ff26cb12c43418dfe9a672084413930d0a62034c6995505a8ee130c7598ebb1046209c8ea8f3f1042160440f8687282e207406993f3024a5414243848d1fd6551434d8f211ee24d92985cbe917ca3bb49678bdf1dd644fc4109153104e489c76e8bf119021a1c68e94171dd2207485d80d327e639640928ba51746175c2f18fcd2a094ad67598b6916663aec411857316162bbc2c08a77103e2094921947713fa160c4e5931f24023b3c5338a7f104e4c9c71d94d3222e2a9ca518af92186452c75290b7290e2a7c7718afd1f0e3e74a568bb31cba2f345f292cf17be3bac419881b098652545808f511f2644aca4d8be91dda2084769913322862edc896915319ba20f493592b123aa44fc79f851d0a4a3b746408d1d29663ba45f890bb0d0e3964a0b8ba5174620742eb85e301a64fcc7e681252a0b3f6429f91dca71f20cc40d947709863acc5b48ebb104615cc5858aef0b0229dc40f88252486521c4fe858313964c7c9008ecf14ce29fc54f949516023d445998f932256) (ReplayFast.packedGroup 6 0x52c29eeceb316d23aec411857316162bbc2c08a77103e2094921948728ee27f42c189cb263e48047678a6714fe2a7ca4a8b011ea2499c54c8ee315fa3e1c897912b1da644cc8a184c31a9620ec34493350a9a12ac55394a315f2430c89894ad176e44b4a4d91531a9a3a945d98d951b164dd46758cdd107a4ac479f881110723d8c63c88330a3a4f74797882f177a18545e5931717d241a493553dd907a31e49219487263e48047678a6714fe2a7ca4a8b011ea22a647718afd1f0e44bc8958ed32266450c55394a315f2430c89894ad176e44b46a68ea52562204406a80c71bda503c5f893dca13f222c6ca8e7f26ea20f49588f3f1022209477c87cb233603540638ded281e2fc484f8c7927bb337441c926b27ba4ebc9679080a13f3be441e8839053220cc28e87470ea61d4484f906b20a20c4c87c86ad0d421a7c41782eb05ca21049f6901ca66b352c6758cdd107a4ac479f8eb316d23aec411857316162bbc2c08a77103e2094921948728ee27f42c189cb263e48047678a6714fe2a7ca4a8b011ea2499c54c8ee315fa3e1c897912b10761a2440884c31da644cc8a188391ec64afc8d7904f166a3be43db8f9d154e52b4a518bb729362be48969153218635347528bb311164cd44178bbf062600d4797908b179654e406a80c71bda20745f492cf08be50545f18bf11dda44ec89f935d24d63f6c76e8c811a3a52cc5ef8bc7216e2eb4a6b92e92652534a99ac6891022130c40f8823266a39fc8cd8fb901a6207422f8fe92a36461c6d1938f10654cd6261881f09564cd422f84651fd63c8440e95451c16520a9c7c61520473fac79095449a9720846a581c3104d352e7598b691d76208c2b98b0b15de160453b881f104a490ca43947713fa160c4e5931f24023b3c5338a7f153e20e46a59023271e130c419881b154e448457e8f871042383454c94a315f2430c89894ad1a9a3a945d99011107a4ac4a4a8b011ea244bc895949b28b62ef47699133228647e4417946f1c1631e466e93271c76534c85f90c51f2206c4599903d229a1a24a5b9060a0233acc5b48ebb104615cc5858aef0b0229dc40f88252486521ca3b89fd0b06272c98f92011d9e299c53f8a9f292a2c047a888391a96408c9c784c31066206c8ea8aa722422bf47c3912f225620847068a9929462be48619131295a526ca2d8bbd1da644cc8a191f91e7e20bca378cbd1c160c2463c9011068e0d149ba8cdd1ec6078c0f381e529ba209c5999327229638ec75294d3176642fc5e590c517d23e448a690b717ca3bb481e86890cf21a1c6768831299a4e8c9a194a9246654146e6853126ce493a9a1cbf110625374a4d8bb3296e425c9a1911525b642f4018802526014e8e261881b28de31e422a944b29524d0c96d503d904e4cdc81692b51f9639dc29f8df51ee5352e2618eb31a96475440d88329a973acc41c94771d76208c2c1901111764e3c811945b105e352c2b9882503c640f47b1835b27463c5484b8bbd16d22bbc2c08a77103e490ca4389fd13964c7c9008ecf14ce29fc54f949516023b4c5858f512266450c1a39221279238eca6991171dc62bf47c3912f225647e45998f9d295a526c8a984c318f20d149ba8cdd1e7e169c9e786890d0619e43438ced29ba20c488a94cd1066208430a9483154e3c3440e94a315f2430c8a48ea517662f2c5f490271c6a4e4c6f18bad23462f1c3a493e51b61409e411845f104e373481385311f72473278ac4c3100a3c5441986151e1a1f9475a4d4ba8b620bc9c784c31072404445d8f63107a20146a593a3279e1a24a5d8820a39b443c9274d4ba0463acc2618ebb104620148ea8f3f1ec615cc412858102fa3ecc6a591cca8b7408c2618839202222ec75d88230b02207c2b988251d663d8ca2d8313006a0d6c0be883d1f662014a83502389863acc81191d5103620ca811d477271e130c41c9011068a22ec75d88230b02207c2b988251ec63cfc2d3902328b620bc7b68fb90a9214f488793fd1fee4e8c4108ecb243a4f3ca418e5506521a0c40e90f70386493c2ec88330dfa3f729fecf3f0756130c419946f1c163ee41a288bb27fa209c1d192b5249e373432286c70d3a19e4a548efca49f209c410924f1cee39fc8ee919b024a514a95ad02d26dd51be341946ea7fb070c4104f6d907240441a28ebb1046160440f8573104a3d8c7b68309106620849fe81c325694ff6194833127fa4b6a95ac82710723db44108ebb1046160440f8833271e382c7b190111176408ca2d882f0b4e51dc2618eb3256a20c4a0186870c8a3fbc8718e771f9639fca078f2b23a240ea95ac82710723aec4118581103e3db4419938f1c1640441bd85831ec622ec811945b105e169c1a3834526ea15cc41292b5230e14c48028e9f22ba33b47278feb2a794ad64108f3f09863a2422a845f08ca512c048881d22ba034c7278f8127e652a47804e9f9d662da475d88230ae62c2c5778839154e160453b881f104a490ca3b89fd0b06272c98f92011d9e299c53f88211c1a2a64a518af921862ccc8a58ea5104e4c9c71d94d3217e43147c8914d216e3d8c80888bb2046516c5de9487153e448457e8f87226252b45d98bcb292a2c047a8912f2256526c7699133228647e441985250a3a32f4705882f1e7e130c1a2937519ba14c474f900501ce410c03992b52a02))) (q (q (ReplayFast.packedGroup 6 0x1d947f24d35a6b62a3c69a92352227444c410529f90761a24941527393ca49cc4f1555ba96a3afa81ac82f0e16121c2468f35206a556c94f50339e6a40ca95bc82f090e123479a9033253f4a7c95b552990622fc495195289a97352c410527b815e01dc04753eb842601a48be52bb882a4aeaa6acdcd104e1ee46d25267a4023b3c5338a7f1532445c93394d329aa209a898cf9d22622ccc861926727d552d65da8bad179e52d2a4fd48724023b3c5338a7f153e52545808f511dc62bf47c3912f2256528c57c90c322623534a4f4e3f806202dc0a4804104c638fa99ac81f004a03bc7b4517f80d245fa75dc29907b250d26a5cd4b19d620ec7598b691d762bbc411858114ee207c2b988252486521ca3b89fd0b06272c98f92011d9e299c53f8a9f292a2c047698b0b1ea244cc8a18cdd1ec6130c4088689266a209c59993271f2638ec89594d3222e3b8c57e8f871f3a52b45db949b225a49ec4198cbd257e20f484b911528aa46bc8278fe50e561efc553883117e2528c9438af9218635347528bb327ee443c744845f28963dc440e94c10122034ca8e935322fa3afc4178bbd04264e4c8ae8bad2546366a887ceb316d251dc4fe8ebb15de208c2b98b0b0b06272c2c08a77104a4c7c40f92431a9620ec3448f630986204499a927b1066209c95f883d28aa2a9c9008ecf14ce29fc9938e3b29a6445ca518af9218635347528b33290e2a7c7718afd1f0e3e74a568bb327ee3f94418928717e2413c3df91af1df233ac66e9097222a20e41ad8cbd292a2c047a88f9322563b4c8999143176e44b4a4d84b126f2121c2ca918726422a447dc8f3f0a3a14943a98747217e3cbc8cd910f196a43144178bbd03aa3afc7c88feb03ae45349cf9545240e42dc1ec8f8305a24c2c9138ff92a5a2f645eb921f04560cfaa2ac83906b63d8c9ba854d0eda50d48ca83d91c164ad295fc8271a9620ec344881128ee130c75d88231d664afc3dc8e8d28aa15343b68d9f0e8e1d4c34d8ddb0da149ee93d8832a093222c8cd53f7979a2f2ca128baca66b3acc5b48ebb104615cc5858aef0b0229dc40f88252486521ca3b89fd0b06272c98f92011d9e299c53f8a9f292a2c047a8926715323b8c57e8f87225e44ac6a5883b0d1220442618ceb1da644cc8a18cdd10723d8c990933506b6078c44593f7209215343b5876d095612c46c58833197a365428e8aa729462be486191311a9a52b47528bb729362ecc8969153265a035406380d31bda503ca8e8bf124f650d48ca908107b20c4c70580ff259e31e495a882f177a1b249cf948117ce2cd45e58da71bee3fac0d9915117c642d498689e322762eb48a2924722222f1c85c93611dce3afc89390fca4f7352c41d868909863aec4118839053649ec417532d9d662da475d88230ae62c2c577858114ee207c4129243290e51dc4fe858313964c7c9008ecf14ce29fc54f949516023d449338a991dc62bf47c3912f22563b4c89991431a9620ec99084c30d123d8c99a881110720d6c44590490a9a12ac55394a315f2430c89894ad176e44b4a4d91531a9a3a945d988330a3a365473f8cbd1b1612c43b6876b27ee3cfc6758cdd1e5e466c4178bbd1df2185493d8bcb20a650d48ca8be90b2e0f647a5830f18f2517c996951d0912120484b89e3216a44548268ebf216e396477250499e7e20ec34488110986207c41191af209e3be4807904908be207406993f31062509c41953f791163cfc41d86891022130c40f882310724dd49fb93a5235e3be4824845f103a20cc06993f32151412677c882503c620e41ad8f3f095612c473f859723363ee482491872902477c9798da301fe3d9c4198e4b1a9e1d4c1ec945ea66b3acc5b48ebb104615cc5858aef0b0229dc40f88252486521ca3b89fd0b06272c98f92011d9e299c53f8a9f292a2c047a8926715323b8c57e8f87225e44ac76991332286352c41d932109861a2499a854d09562a9ca518af9218644c4a568bb7225a35347528d8b0eda1dac2a59375107a3cfc6758cdd1ec6222c84f93dd24d620cc75d88230b06160440f88390532352c41d88110d123a3459a8fc920a63acc5b4857316162bbc53b88252486521ca3b89fd13964c7c9008ecf14ce29fc54f949516023d4454c8ee315fa3e1c897912b1da644cc8a18aa729462be48619131295a2edc896949b22a635347528bb3098612c42558d7301aa031c0698ded281e04e48408bf1259e2f9c8a891fd1e960c4c70591d9105e2ef43f08fd7179655149718be31fd639c424494d313c6535c8a290b727f547f640e8f631d76208c2c18581103e20e414c8d4b10761a2440890530f6a3f24a3b84c3095639fc2b9882527b247f417582e505de4074aa48db5105e00dc30a9309277a399c1f690229ae7352c41d86891d76208c40890530f6a3f245539477098612ac73f84b10b02207c2c189cb0ae62c2c4128aef13fa20e47598b691ec63cbc8cd882f177a18549848e491ae6420497e94f1065e4e026b9ca77103e490ca43931f24023b3c5338a7f153e52545808f5115323b8c57e8f87225e44aca518af9218644c4a56949b1a9a3a945d98bcb17d220ec40886891d1a2cd4769913322862edc896915325620cac6b9883117de45945eb8fbf22a22f8c8e2913b1e9644fc7e28edd2a8a32047f58d1d09123684a5989e31d86) (ReplayFast.packedGroup 6 0x3e6a770d2031d9e38ec7668a7f1532534c85f8ee1293632f441990c515f6430c8a58ea517664fdca5e8be925fa454475e913d229a42dca5b8be521723afc8a2951d0ed62bc2a89c83b234223c48274fe78b12207c88788290e5e20844188fe726fe02e4344927d105e00d4a898e8908be20740699262aa27443c41485891042207c9608f632a263be439587270e5e20c47f391290376209c05c86890396413c3df8d431bae4dfc93e882f006a15e4412952d21da12c42c9928f1d024f2c3628fb928d61d3c7dd91c3233646fc1888f131e0144a688781ed10513f9e2c4910f1052208440f92c10af22094a898f63233a357c0e58689209d402680490009e6b20e479a8fe69c3f466c4458826a07320a440291eca13b14cc84e4d9b9b36208aa36c29b28d9381e88e8e069e073c0c261928f1d1212c2701cebb1079381e14d82992a7a20ba70bccdb24d537be3628def0d8d51a6a3486ceaa5b54b480d8828a8af2094413852728ae385a700ce011c0e4ea26fecdfd1c064ea29fbcbb327ed34b60d3881f028e3cbaaa1c83b0ff23a32a36c615105d544635e95109b9311546e44f5d85323d729f4d3e9107554c6a988822a01b403441d52c39b8e4b0a729c83b201e413a9d9c83b0d1246ba8b8d01b0d1245c26d2cf330845527e933949ea53b526c94e5119a2322092a20d441103d5446a88883a9b7f36fc41e53e1a40e4f82985c043261537266e48da4a4c323649305341a682208a9f5d3eb103954c688795309d63481c758536d8386209aaafc76d2abd39ae73588389d2b443c74a4f11a06a3c426c5d01b1b154c869908828a24b406c89252c39b9649caa94c57f1a953bd62c78d4aa1e720e414d90f29c2f138496a8e17265d4fc676a93f11cdd51ee05c90fea06b483c0cb8828a6974d2c4174ddb9f7205bc8c2552d8392208290fd513104607144105513aa26487c1ed8cdb07ae33aca9683dd1bb6425c88a88070d122084a329427106232f444e81ff03ee07cc0fd81bb038a2dac4139035200251ec77a870d105e14bc6d6881f2366512ca70503596662bbc76988070d1246bc55394650e564ea44fe8827264e480c7678e6f228e2c047cf914314ce20848279427106231e42c4858b0af2207c53b89cb104a2c2c53f931f1ea22a7ca798e3b1f264484a5194d322562bf457c8f8721863e746a694ad1d4a526c5db8bb3225a4fdc5f490351d12117c23284552896025c40e901700e6011406993eb2a52441c9615035900e509c5f88b331f3a52b4a4d8bb327ee2fa48a891530af22c2c2c48a77103e1a2482788270f7e2bbc8d78aa710421caca32883118f240d49b68fb901aa4ecca8e8eeb1d7e394c7459366a6db2ccc7ce94ad0af220942c58589103e1cac77c8c79100e4db4a368fbb01da550ca30cf4b28c1550e5998f9d295a29dc40f91bf1e263794aa18035246a0a3c69694bd05a6319aaa1cf1317e22ccc7ce94ad29362ecc9fb8be922a22c2c4128aef104e2a9c4108831177a550c40e8029008a40e49f993eb1c3e4a74a5e9529225253047fa92c317b22f5c6ab85331d5608dc5d18163296a482c75f8e451c0a49127ddc589103e201c7dd935b1d2e46fc0148de520954db62bc88250b12207c395880726d940d6403942717e23e74a56949b17664fdc5f4915122a615e458588250b1229dc40f858b0d12413c3df8aef235e2a9c410872b1df251944188c79206a4ecc8c38eeb248a4de42998e530df63afc95091bf1d163c4c9b38e9d01ce54d281ac81f0e563be44038fb9206a4db67248d631ace039c775944f1f763a5c9b691bf0052412eaa1881ca06b3ee45f88f9d295a526c5d993f717d245448a98a7715de2a9c4108689106231e4a369535008a43b4950881d0d5e137481a9245246a3a2c75f55358d123e74a56946d29362ecc9fb8be914ee207c5778aa7104220c463c8807233654d4417870b209651f46f29543103a00a481c90ab27d6387ca945543905e550c70e8e60aa6b207ca9a8035246a023c9a794bd1a56355470f546d98f231a4a3694bd0c2a48d44175513a43e0f6c66d83d719d654b41ee8ddb212e4454403868928ca46bc39593a9154e2084827942717e220c463c8cbd13fa447432f86590ca2191c4e5882f177e49cc9018ecf14ce39bc8a3911b03fe07dc0f981fb037607145b5882716662bbca8987bf251e2c04298845522c23f2c9508f9f23623a044128b0b0d564b4c2c48fb9263e3d44634881f14ee34d49ad92a71c763e4c7d4803514fe4bec07694d300ee471498083112a32547a6edc8070d12494c410547d8e1651f2745d113259e3a2a6d6d1851b5a46c290fd21f104e06ec410521f907a201c34483a9252154b60e488209ff34dfc88e847d011947ce8f9808ca5b34b64a5a5397a25e54629b0c1db21ad37c602294271061374678791af1ba237c2775c7270e5638e2736d35921f220bc32e9006aa473b34a918e6ca8e751cc41450b9a1723bac9b093969c6338c47b9530b9cfe01149c188309f0706fc4114d47901e20ca7acc45f1045400e8018f58a0fb443c821907ca73f20449cf4f9ba29a3e6c9938b34a4bf1a1c92f51059046207c014944d01b2024405c919f220a351a903c5911a955516405883a9b3743fc8c253538f46352a887c5851a955156411937f26ea1e7c92894731042207c0689440a57f)) (q (ReplayFast.packedGroup 6 0x1e8ca1d90f9038a3c4c411876d28a936ae14c80b9104e0f9441981cb1076051c0d28dab233a071440788230eda50a475d8f13107a54bca6a8f209b570a6441383e51066072c41d81a503ba357c6d58f23038a208a791c83d0ed650a42978f229b57072c41d81dd10660714411876d0ed636aa867d0cf038a208a867c1cb1076209c9ba83e5034a1d943b684bd219e2094293857721de0a649d590f8a1df406c41d90ef08da4dba867c0b9219e0f940e5883b0ed61db441993ff104e051c0d2919d287607146af883d1b5614bc7918299232d4ffe4079206a19f3acc1f281a5028e433c05c919ca19f4dd41f281cb10761d949c884bd105e1db441981dd1b3e20f46e6864d0ff2433c705868927fd433e3b29375294d36ae41d883d0ff2357c41391bd1ee642646d590cf1cee3f5c6f28fe09b7720ec3448eb3102246c42c9904ea75b4dfc9d65455904e20ec41e94bf0f72515281bc6890ff6494a6d0c0251a32023a747c0291c163a3c4194df9a23a196487c4e8fa8da3a3a7d0cfa120360c4c41785bd1066382c7a5845f086a1a1c41d8df9101a1cbc25684850902368481b91d90bfe36ec6e092bb1c5a100a7d0c43508be3e848f588209bf3406c189882f0b7a20cc7058f4b086a1a1c41d880d0e5e50542569037210a47642ff84c1097237e46dd8dc11b263fac76c4fa1a0363e82758c199241e20a270fcaa7294550261f28833243e20e288fc689223e4f2a903c821240e502425d91db038a208aa04d4091076208470f8eb11065387e90384bb23b6502441d87651072069c70f8d43281220ec3b288392a96381c4194e1fa036350ca04883b0eca20e43b684bb240e16e441091db1c3e3d9422c8edf04020f9441993cb273e39ec28e85250c12362c8b88da7290648e423f4d438976481c2dc8d43103e147c4194d43a0363d2ca04883b0eca20e43b6876b0976481c2dc882123b6387c7b2845906260c3c41788332a7a147c1f28d43106250f47ec872f0d1e1834842881d23b237ec01480d31c56486c0dd88271b3e164caa1907d27c220f46b38efa9a87502441d87651072481c25d91db1c3e20cc189882f2a7a0f941878f4b08b2350c6eb8827211e207420c8e0708fe511c8cb508f904e372c25d92070b72147ca04883b0eca20e40d5876d0ed64dd441091db1eca00a4069921b20fa0cac9f98e07232e3c4c847883d2ace3f7a847c83922ae423aa23cf131c3e502441d920708da379c41294472a5d375e0dd88209a871db441081bb1b3d387ea04883b1042387c75888329c3f387c25d9409107611646e986491b3f406c413936f0f9a367a70fc4bb240e20840dd91daa25339fc7dc9048a813481c25d88210396476a7b2cf3f03f23d9292fd01b24bd41be0d1829928f5458e80d882726de39dc2a38f72a47b44749ba8f130f2243e2a2acdcd1b9147067898f4b223a0dd48e0525f8c1e497a6adcffd29a2356c8095369902a4da2781c1c303a254c441350038532400a95fd2bf1075501e40781c310753da640f921b1ed20c249b34fd590023f52a3bc9fd2037406ca3b883aa89f00d492dd25b246938b671691d89ac742747e85477839a51dc4145235a46a358ca274d9b8dfa43da791c7f91e4543c6a05829907ca43c47a5945d239e0eb49d952f990464be46cd501b9042406c0e48828a55b20f43fd92aca63b4c7441c52798e8a416a9f7c5751e75523e94b8f1d2435511e789835b23814a3e9e58f271cf54f168ea8eb30b71510ea218829278a20caa21c76510460714410552d838a20a29e2c76511ea4f143b288232a5a20840689442aa5b2084a96879f280654a4412879b1dea3acc347876510461d8c47a937501a206fc413928f1d12511c40e8fe923aa3cfc292851d291e21dca20882f0c1a40caa23c82301a240d401494471e7e4752a23d447233d4a3ea96868f0eca208c81a88f526ea12c4a0a881d23aa019c79f948f10ee4412a21c8f50eca4f144118821037e071441394f7288620929e2c823240e4f144105443a8864a3c9f7882f0ec654b4347944324f244743b2882311ea3f64a038e891e0607f4a2a53ef8ec654b4347944324f223d432592951cee501a93cc035005220bc40e864b24f1510ea21803527de48f2a21d403280e23d42dc91db0172523aa03d52d0d1e1d94411903511ea4dd47ec8fe91d122074410919f280e0714a399447a20a21dc883548f8eca523c347882311ea511c7819443240e208441193c5838a4f12781cf032805510e9ba88f50eca1d8c79f94470a4a147c28e882310420344a219035291e458c837881d1d1210d47d054439cee208c81a882f0c1a1c2c3258ffb2066207478880671c0e467ca2191071049511e414876510460714410555b954e4482a4bceeb292d381665e88331c0a4edc922955aa067121c24690331ced376e34784352041478e0488877012d411e823839d23c53ac64078eb10d12376a99ed33d1045376e90384bb101e406c6ed944708b246c40e291daa88f12ec9038823038a476a6edcf3f240e12ec6ed944723b5376e22c92071bb612eca0484b11cfe44a482791af0b263be470f512983964f126b6d1c31ada3a5a8a2c829221e45aa85cc029298144f641385271ee54bf653f8a8114ee41cca6954bd8a624cca7cdc18f26b14cce9998822a807206ca014e719ce2534c85f90c51f22) (ReplayFast.packedGroup 6 0x209429390d71c6a20cc4068df1284e4ecc8be88311df21cac10a919b1d1e3bfc816849923b94e6641d9399253d3d6606980d11eb220726d5cdab0376209a6d5cdab038a208a6d5c833039636ac8518d9190761a24406883d1b2206ec98850a3a8ee071457781cb1076428c3b28cdd0ed61db49ba932724063b3c4198dab18f233ac0a381a507b6382c25e84c3275a06ec4e58b6b03ba07840ef8b331cbe2094584882f177a4fc429390d7259638ec76692fd153e556ca4a8b0315fa3d447c38f931f3a44aca568d59223a3ef43558645239e0f1c1df8cbd18d2424c1878e0d212e32cc9c2950b1532445453b94d326363afa6acd47710761d949ba84bd1cbe2ef42618b6b1da62c2459991f522864c9c9018ecf104a4fc44e5876d0a4e435c9658e3b1d9a4bf454f94952ab62c0c7a88f93225647e457e8f871f3a52b44178615275a4dfc66e876b101a1a2463c8ceb0d9e35647a5830f1c1a542c54c92c7232e0a44a6e916d2a861cbc39387cb154e2fc4849869b1bc6379484b8e61265e445453b8ee0aa8720ec40686892a864f4c8ec900f25894b1ea3b89cb264e20ec3b6852721ae4b2c71d876b061e542ca69951d197a3d2c59992031d9e4fc476692fd153e556c57e8f871f3a52b4a4a8b031ea23e4c8958bbd105e1d9466e880d19d60dd41e383c3212e319c88a8ebf258e4f4c9c28a772637387c98d952ea58f2ef47698b3323ea450c8fc876d0f964b1c8498d5b1bc6398440e4d599076209429390d70eca4dd425e8e5f177a20bc59984c316d6272c25c84c1275a33743b5876d19d63564aa58f4f05223c4c1ab83c7077e0eeca6e9097222a53cc39387cb265e46f47b9909329064d2424d8d9d0d32152c6de9024a9e751dc6598f1316124c9c9018ecf104a4fc441d876d259638ec76692fd153e5254aad8b031ea23e4c8958afd1f0e3e74a56949b1da647d48a191f90a4e1dac406868927a64a049c293a914ee520ca7994d3103a387ca1e8af92186452c75293f717662fa49a4854b238e035409c812d26ce4c9455391e1259e42fc1168be3218a38cc7768f911c8e453471a94b7216e4e4c9f18e62a38f51dc584932724063b3c41293f1259638ec76692fd153e5254aad8b031ea23e4c8958afd1f0e3e74a56949b27ee2fa45d98a772752149c8e391c3252e00940188fbf237654349808bf11bce398c8a88e3522724c348a68f9929b54d2678f93489c17406c1ed883b0eda1d949ba880d0d124ad430a8e0b21e620ba851c1c528ee406c0d28147039620ec6d588330d12544c4069291107a0f6c85193b3154e4c9c9018ecf28ca1cac9d48e6f228e299c84b942710621efc77c8ceb15de2c048d8918726663acc7f38fb914ee2dac8f48cdd14fe2ccc88a8a9f2ab62bf489a8f93225653b425e93ad098212e44e58d5f1e5e2094584882f1f0e18547ce94ad1f3e43dcaaf86fd22be544432284871efe4a848ee843107ee0fe48cd850d245a45da8afd01b105e468c2ec915f27e70fdc1fc91749f3f51dc7598b6b154e480c7678e6f228e2c0488d81a5028e47a45998f9f22863cbc5de91f92936454c5338a7714fe2fc44188dab18f220cc40e8029290601149f98ff127d60c3c7068d67259e32f4a8e8a9917ce3afca51915115f2430c8a58ea527ee4a74745937d2a5553b67dc868929da401c696882ea9db406ca768f2d26dd428e80d86891f6a164c9d684b0a1b3406c41d8dcb21b136ae0dd88271b56072c41d90a322e235946dd50a3a146209405c8dab039620ec0a3943b206e20f297cd2f71dd5428e14c80b90376209c6d583e51066072c41d8147034a428c0e2882315de4dc4a9892f90a4e2dac8ce91b1266620340e5883b0d1251dc0e59427106238fc5f88827201a051c0d28f2f177a2ccc769932724063b3c9f88a7713964b8453f8a9f292a556c5818f9f22862bf489a8f93225647e4417857919ba149c41d90d7053202e495383e519d6544c8d78e5325064a4477c872b161220f484b8aa71f0e07840ef91151f3a4c04a56949b197a491440e8029290653449f9921b061e42bc7f88d6f0246469492494751ab54916a3b93a91666209c26e90f7248a4edc5d88bcb1d7e489c5e38bad1d4a557c8a592cb218653cca7a4dab837636ac0e288229b5736aca9290cf1066072c41d829907ca0694aa58e0b28523c4c9ba876527222094413852728ba02e48538d8d1bc237aaa92d477104e4c9c9018ecf1b5620949f88b09034a0f94867829928ba02e44e58b3326ea20cc0e58ceb1076051c75987a316d6467466e939121f2529c0e2882f177a3c4c65e830f1c1a208c5779525153a1db43b585410aea3b4c580950b21ae29dc8fa8f512596499c8a18f932ab644ac57e91f91c3e3e1c57c8f9d218652b48a5949b1d4a4fdca2a81e103be0f1ca8e9097222a3afc7058d8d272619145d68bc71bd646ec97a8ffb24363da40698ded259e20749138fa117e13fee0128ffb006220c45f894909bd737ac23a93cd22f1363680d883b101a1a249ba83e5294e382c86b876b0eda069414c90f91e264e44412945d0172209c73b8d9f212638d47bf91dd1c62130425c86bf0f96363487891d91b72386c8dd8d8908de21049e68dc3269554be599914b1d4a4fdc5db8ed323ea450c8fc8e05154e52e26d5c29901724dd41f281cb1076051c0d28dab1d66)))) (q (q (q (ReplayFast.packedGroup 6 0x3b8c57e91352266528c57c9137272d4cd699a8839102a4ae403c88252a523fe4417870b1dae3464692881f1a2a20846c3883b1d2a208c90780d11f023df48f24ed7a66a20e47fc8659105d349699a8839102a4ae403c88252a52147caa152b9a66a20e440a92b9103e3bd428f9542a5734cd441c88151042009495c8f63221e54a4411882501a203bc7c084c327894ae695c8e89266a00947fc882f0986349441184551ff220bc99a802525723a242618d251dae208a692c839102a481c410920f03a2478c93e883a9daf4ae474493351072205490380251ff220bc76b91e30346476a95cc4c3266a20e440a8ff9105e1c2c41092b9104a06440778d251d3620ec0e591da9d37208c41c87651d3646c47898d629a4b20940779335107220540c8918f004a20840688f811d2e349477b52b9a66a4ae441c88151042072c8ed52b99ff220bc99a8839102a1c2c95c91db038a208293ec68924f94cd640d928f1046443c2619335103e147c2dc5335a51e208c88784c3104236ac8ed4ff990663fe441c933510363c1299ac4c31ff220e499a94e7221e20ec6d0883328e606ac40f4da1834e20e27fcd4e71ff220c46d092bf10653686a7388210396443c8b553359ff220c499a8da1240e206c4195335a23a0a54a0188329b433684a73910f1066147c9bd4f5998d2319c16992b110793686a73910f1042207c6d08f59104a4cd41898839103249446944f599b42207c01394e7221e3fe441888211eb220e4aac8dab1a320244744908b10664dfc88788db23ad422e9bf882124a2351c845883b282a20727accda126fe009ca73910f1ff220c4410881924a23d64952876510663c0c95f52a59032539c88788211076072c8ed4f59903e3a247ac92a50121368640f802729ce3fe44108da12ab220e440c883324c637b47c05263a21e550aa73cff910622084411928f03a220e4a73881f1066130c6e854e79dea208caa28821098607148ed4ff99ff220caaa2c821251e0744aa288389ff3206c7fc883929ce3acc261926326d220ca692c4c31d664da441c52639042539c0fc8ff91072009c6949263038a208a931c81f034620840e5883b1d6607e441c92630eca3ec48e188331e96071495c54e7898620cc7fc88391a36539c6948f3f2789374641d94431fc9539ea9491da9a53207c41088251a52539a94fc82103a220ec77a929ea573208ca94883910761d948b08e951b5a402495c8eeb1ba134a640f9207004e20846948d251a463484693882521620644815935b1f7203447ac8e81104642748878f6f1fa251248e0808ea9cf064499a52639d12117c7ac92629ff3481c0138821251e0a6c4118ff9103e36ac0d583132ab24cd46d0882526fe539a7fcc833251e208c887851f26f55566aac881e9a37205468d508590761cbc8425543898616e2797d32724063b3c7668a7f21862be470f94d31bfa52ac5539522a15b4edc8568f909eab3d544124e1fa22e387a822c1910052411292fc4c324bd361e2618821039654a48ed50679f22419c6c351ab8322018403991aa9b0f534c6c351f3a40e51448f94fd3907619fc7e94f059a8e20827b5c07b22ba404c14882bd1ed5351e9478823221e072c26191da9e3f3d6478f4eb1898620448c7528fa51e3ac46a38f3f10423c146a58ef50f4a207c0688f2f105e550c41d953d1065550e0e888209e0b3c146a38821098620cc28f881f1b56476a7e9c7bf209d3c1640d88329a8f20840e884c3107620449e2528fa51e20ec6a3881f1e0a20cc28f880f104207142618ef6a53f51cc419528f83a220826a3c82103a220ec6a38dab1e0a4c628c7cf3f03f23bda73cc4a31cf1554e413848d2aa539c641e8fed22ae1a7488e86caa1d320840e290e91ce215448ed4e719ce2463c4144e719066071c406883aa4ab12f46e69254a8ef51dc738501ba0364a3a97ed47725f9376e80d8ddaaa4751dca9152eda0364bb2a0ad01b28294d9680d9364a707406c9c14f95a0363e52a4fd477293d4ad680d92b49a9b51dc6a65267a8ee499a6ffd01b1bfd534ea3b94d29d9b51dc7664ecfa8ee3b3aa0bd01b282d408680d9020a50b406c942536fa0364dba964d01b2591493680d924ca4ef406c93b4f99a8ee3e62871d01b21c53fa680d8fe89f97406c7e54fcfa0363f3a7cbd01b1f2d3dfe80d8f7ea8db406c25854d1a03612b26c8d01b095d428e80d84aa9b5736ac74481cb10761a240e2882308b21154232845f103a41bc8518d9107b607ec419883d29a23c8488e946d0d9d36460e581c5104636ac83781bb104e20cc6c88dab038a208c94f9375039620ec3b281a51cbe20bc851876b0a8e153422f881d2896119422a81bb104e3d6474481471fa60c3caa18ff91fd619147648e9326163be4a755543834a051c0e5883b0376209c0e288231b56116422f881d20de4a7c2a688331fa60c3c7a593750eca397c417861521461dac2a3846508aa1a2474490070d9e4dfc24c8f4529a20dd47b987cb2a853f4e9ba87651fa6520ca6c8f4f104a3c4c2788fe2a147072c41d880d10654a7e94f81cb107640dc41e83db038a208c6d5906f08be207434481bb104e051c0d281dd275a428c8278e8f2809428e0e5883b101a20ca747c83b0d123a3c816529f838a208c6d5906f08be2074a25846508aa072c41d86890376209c7ac8e89028e) (ReplayFast.packedGroup 6 0x201c80053b38b124062a1bd52d105250dc94793b3103e208c88791e50a3e20ca9d9d52d105250dc94793b32772209c41d8eb1286e06aca968829251e208c88788211f62487c14c93b32772209c87f845f24a220748248df110653ac6411910f1d624492700cf87226e2c2457c931f24ce528aa1bd3b9104e20840df88212a5a20a4411910f286e207c7d893b9104e4ecc7009049107620cca13928710613806a9688291046443c758883aa86f20cca9688291046443ca1b8838aa5b4ee441381bb10414ece77c93b29fa706ec41453b990424ee47e992072a593f4e419883b1fa638046fe8eeb27653f4e7e9954314ee4c9c4e5911b1c76534c5539171218a42fc8898f99104a53045478a910a1a4ee440f9035104203448fc8d3510663ebc947883928c24f14292882f10761a2430a92b69fa74ee42618fae9f334ee4aa1881f206a208406891f914ee4c9c4e5911b1c76534c5539171218a42fc69a882f1f323ebc94788331fa6487ca9490432006476c79a937f1e224c3288dd3b91f5e4c7c412952920864c628b8caa7264e480c767954314ee3b548a38a6714fe2a7caad8b0327723ebc9478cdb107245c488d8833284e2fc44188cbd104233ac41d8e1f15fe2bec89a9137226644bc72b904316d244ac89686892766130c8a2932125221d4c3a394f715e2149428e9097196a20945859131229e45247c891151d7e52b4752949b27ee48d49678fa5278e489a91ad1f927722084aa1881f01a240d44198faf251e20e4a309234a0874ee40e28820a46b48d4a6092b7a56e3fa2a60d1f927722084aa1881f01a240d44199427106220740148df100ce3a5ca609042a3f3550c40f8821028e51c2896d12d23f250945da5409a64220ea8b8c83b107a1a249485543a772550c77a8faeaa874ee4aa18faf9042071441455439066147caa153b9a77220847d7882922e236ac40f921f1076502441180b9034e4674787933308ca3dcc82791af25224a0c41e88252856384479d4f73a43e1ae44108faf105245c46d5881f1e1e4ccc90f883b28124ee40d380b9233a3c5c41184a11ee61ee46af87cf107a209483d942b28ae3cea787cfaf1052487c41d9409277245c40d380b9233a208c293852f0a622094a1d8d5f250620f4787868d1e424be441953b990423ebc4468828a2e33ebc4148821111a487c4118faf107220848b89291107a4ee4a3288291fa6508441285272362117c7b8881d20123d2c930881f0346520aa10c829017250829dcc8291ec615e49dc51718d1220ea7d7c4c31f5e45c4411910f231e20e441293ef0a4e54c427091b725723c727d7c833231e20e40ca8823221e45c47d7881d273a20ec7e9900d25de506428f9423107a47cc799802b231a4dcc41784e125aa3a4471086151d4645e48d886451ee147ce411910f22e2147ca0c918f1072065490f91f31d1236ea8b8c823221e463c41c8821103e36ac8ed518fa31e1a2441d518fa09e208c887883b231e45c42c991b0a31f20ec411910f243e463c7e992771d2a5194827846508aa41bc40f939d1e321ecc875911f23b541be887906f23b53a56a3291af1046443c7e9882110763a547a48e1524ae3d2c71c939d1b5a207c7b8944b1f621e04a9d521fa43e3fe441c9129228a208a894c83322523fe441c921f1052130c41d868927662084a13927d106220bc93892c9273e1d4c8ea51299042209c0df8ff91072487c8a28822a24b208c8878821224a44a48c24ff9a43e20a49478823221e45a26ddc83b1b7645c290fd21f10761a24a32904f276620847fc8839038a22340dd8823104e3f9c9d893551c2a400492b8e391e964e746d6881f08be068caae53559ec615e49aa93aca7633f4c411883b0c8e4ec43558f71267a45847b18797104a36a49d64fe79fa6208c41c883b0d123f9c32386511f953f9e4118fe710761a24410846508be1154a67881d1e924aac9e88f6329dd3f9e4118839276620ec344904f28da164c8d88fe710653fe641081c51ff23a244108dab103e487c41d8689209e4ecc411845908ca117c22a881d034e223481b81bb107a209c7e98f712732394c9d68d5f1f6a46cc708ce112231394e41193991fa620846d5881f243e20ec34494651ca6413c9d9945f270e4f2c80d94cf1e8a3fb441293ef0a4e384486d53879fa6069c41188211b56207c41d868928ca4ecc88e92771fd637846ef882f005602449c3882527de149c7dc8e11291e46d29c3d387034e487c9d98ef910761a2472988211fda407c7385399834e20846d5881f243e4ecc77c883b0d12394c82785890aea20949cc8fed275a1a74a2f8e71266e1b2c9c3882f223a00ac048901f9066509c6f8901f1aba354c8ae4ff9904236ac40f921f10761a248278ff9107a346441193331f6a3b5a68cc1c510413b5e44681bb104e164c293946d104a063c9d64ff9904240dc41d521f9076208490f83db206e20f290fc83b1072487c41952b9a01a20ca965d2cb263e20929cbc5f727053d86aa29206a8e351c441d8f3f264151c6a3888391052208479f81d11046443c7b054719052130c4148f3f251e208c88791d69eab41cc7aa5031a34223d48295335a66a20ca877d0ef206211fa9e3d3c7216d48069008ecf14ce499c53f8a9f22623b8ca385531a51e208c4108d472a623f4c7b84f5f8cb23d7a88bced3222e)) (q (ReplayFast.packedGroup 6 0x537a9c1d383107543fe41090ff1052130c7a194fd1072208c87f882903a220ec3b0867f2a8a483ca389515209220c40df8883104e12343df90d91f2a4d7c7f48e891cfe3be440e919f253e466c8e9881f21723bfa87fc1c510453d0e7a18822aa2b208c9ba8f4383a20714a1b954510513ac641d8807286d53f6411928f038a20a2824c8212092072c82494fd26d74dac41d5049a09220a47588833107620442618dcb1b9e3d0c6e3951521fd3ac641484c31d62208c88788331036476a9b5c80d10654126824882926d620ec4108fe51f06209c3df90ff10653f969b5883b209220a441990ff1fca4afc3db8e0310714dae419904910523ac4411936b23ae2054414910f23d9475e82488291d62208c9b5910f10723c1446d91d6a6d741242618828a09320840e5883b29fa41249b58832a093412470b81dd2885385e1f183e507ba33ac70b5049a09249440ee883d27d220044195251a4a24fa69f48edb105220847588d471046451441c4edba7d2072c4104f5b80563d6c76d53e9a7d220ec3978832a7d320ec82493e9105207746af8e3d10794fa69f491692a8a208a9f4d35f27d254dc41351699076372c6e78f4322d220448ad51699076443c4089168a09341246e58dcf1e86346c9438ff3288620a47ae94351ec23bcc41d937510221d948aa93e910793d868248d1b250e3fcca218829104655147b08832a86b20ec39788329ebb20ec9078195104620e440c93838eca50daa21d443017206347e388209fe73fcc413883b1b96373c7a193831052208440884c31f0650dc3b288391eba50d441e93e90bea43529c1cff3104e06ec4104ff39076372c6e78f430f7e3fcc41c819527064dfc2618fc710414e0e41d8dcb1b9e371c9c185f927be203441952879a364a1c8248dcb1b9e371c818882910423ac4411910f224a130c7b58827207249349cb9417107249446a354179d123ac44118dcb1b9e3d0c2619417103a3d7c40c882f1baa00ac88e925f2a1d3dae0e18820a24b40c482492871066449441c88291d62208c2618829102a443c8f6512590523ac4411910f1b96393c6e381950532449440e8f6b1ffa4dfca038827249a3a248f18029103e20cc28f91d6a80f070c41051259042351c7588823224a209ca038832a063072c4104d1b9a36226c41484c310523ac4411910f252647b268dd2931b96373c7a1883b286e346c41490310eca20e441990850f6e37d441e8ebb09865582818d29310663d864118821107642143df81bf104d346e41d9293286e346c41c87651ec2208a68dc83b07b620f468d88329ec307144105287a50e3d844104ff390763fcc8184f6190463d840e28828a50f372c6e78f4308b24a1c25e94269f8f3f1c4145287a50e208268dc7b728654a1e4139287037620a2943d287240d4946414881b106541268249251107220840e588291e0a206c4195287903620ca824d0491b96373c7a1928726fe346ca0b881c9a37346c40f882101a6372c6e78f43250e4dfc86b929524a237c441e925b2092393c05c8877032200a4414947110323a5c8e18d6d221e481c94c883328a202447449013215e509c1b290cd1df9514605c882928a220f49bf929910ee393c8ae941f02fe0b8c32c8d7723de4b6c6b4917e9a374a1c9bf90d71b96373c7a19295017220a468d8832a52b416494a525ba5260f5494a50d7905e00ac928882121ae072c41450d7977e20bc9438df124a2412486b905924bf4dfc793925f24b6346c419525ba40e443c41e92991e4e51c44108dc71b96373c40f819101a6496c9ad8d6106524db4985924d23363a24a728f00a1af4a1c9bf92511e4e41248878b691be220f486b8aef10422a9c5f792251b96373c7a192c324063b3c6e3901725260f549038ef7106631e44e5851f0c1e4c7c40f8a770d92517c71d92431daa37dc766921f29a6451c54f81c3160242345859116a4bf20cc88e887728054a1e4199251250e3c9c8248dcb1b9e3d0c7278815240e497c2619419282e411440f525f902a481c7af940324be130c417911d086a506440e881f03223b6a943d2511042072c4144df1a4a220846f881cb1051509e6e38dcb26dd44966e58dcf1e861234a894df1906649448248f27221e200c26191ecaa2710d422f94d0a1af07444105049a4a220840e88822a4a320849289049038a208a824d251104206ec41390491076435c6e58dcf1e861efca898832a1af151c86b5049a4a22084a2194fd0376209c824883b1b96373c7a18dc726de4dfc4469293233a07743fd883ca093063492854fd904206ec41d88270f7e421441954439076510c41387bf21fe20caa21c1bb104149464149251104655149478839286e20ec261944329fa207a928c8291076443c4089168a1ff20ec4079084a06340c441d5523903e29d4a91521f94fe2a0453a924329a53ec61f088389fab18547ea53399bc2377c7c653958a4e4e548634f27839620827dbc4651f6e3c9c99c8f70a39f447432c91ce9d6307444105045a08a2072874caf121d22bba7c5c8250aee209c9b88f8aa003071441053b990761fe4a9651e594fe2a7a9d9d11d27660a648f293b9200220ca9dcc8212772072c41d53b99052130c41482991072346c41951e5853220e438a8295105d4e56874855ea6e3209c293937121ae4e52a1dc829111a50ea800c8390eca) (ReplayFast.packedGroup 6 0x481a8ced335233946660a392069f73072c903517d87c6481a7cbc1cb240d4c2e90381cb10414b361ab8838a36b0a1c41c5265a40e0f6c41c4df5a40e069c41c526d861e20e283dc35b107141de83b9206a8cf0c3441c5079a0f2481a711d207031e20e27d8cfb1240d3b3e1488838a2870a6c41c4d9f8eda367aa4bd49710753e2e7c58822a2673c1489991429f133c147c49142a3eb3c148fa9142a407480c767512f9e0a44baa8bcf052a2d532678294c8a95f3c14a5751eba66a47aaa6fc83b101a50da7eacfd51002537a848d091240d47a699a920721f244749ac882f104a15d43448833101a185473688210d9e4dfc7e381db1f6e209c8f493951c461364a2b946720f6387477551e9a66a481c41285750d1220cc388880d0c2a47a4413939528de4dfc7e3927f28ae13e4936917aa8df1854a3792b4a3d34cd48f4502da66a47a44198615101a11943449337205a37d2853d20708be2074015845508ca3a24419880d1e96207c41285750d12149c8539265236a11cc23a92cd1ee24c2c1078f970f7e45f47dc91992316148c6d281bb039610947e790852422479a932c45f103a00ac7448833101a1a24936926524de49748388d911cfe10cc418927129c24d449f790290ed650b2a36d207104a15d49ca84d909c21a24a3684870a4e428c406952d292e1db42778dff236a378473c5371a40e076c9b88f8ca0034cd490388250aea4ecc80080b91f8e076c7c6927f104e159c7d59361103a3ff47628f1b1ee238d43b69332a3bb126c8ee52cd88ca11d403a92cd1f95429e23890a6a18f481c3449361218e4c0a7a1c6891e863b4287fc83310724dd47899359105e43e491e8299266a1fe441387b90c2a1a2436790ff23d61f9c411931120a544ae99a8fc727664dd49af90f9078e1db478994bf0376481a768c69b1f9541663c49092a6bf4d7c82c88209eaf3d5c41c4f9ba6b23e6c7685255a4aa389a758ccdb26be33726d5d207106636ac75881cb10413e4e6d5935f20b220826d5d207103e20e46d588209cfb3c1473e8b011ea23e4c8959487153a448457e8f871f3a52b4a4d8ed323ea450c8968ec71d9e299c53f8a9929462be4861914b1d4a4fdc5d994b5296e4e4c8a6927320cd3a3641d8689104e4c447464dd3a05a1b143648dd30d2a3f2a82cd207107241648b15021a042233c9424f9ba40e20e41ed835b1f35476e41d880927053c1699a8b6aa40f20a499ad335103620ca99ad3351042481c782937523b63d8c8878ef51a9654a43cd8823103e20940e881bf01a220cc41d88270ec64dbc41e935328123cfc2d2851d0a4a37444188e3f0d12441c40e8fe91cee123c7269033243200d4a2780ed2a120a54a2091ab28c649ec03692bd1d0a411aa84c81f104621dc1739441235601b4a8490e4a06720bc30a9032a20f207c8838877220940ce41790331fd14d4e78291db26a6336c410910f10460744675936f212e445441e8eb316d23bd453b9529104a207c921948721d2481c98f89cb1616352c9ba81bf104e2a9c90094ad1666451c5808f511f2644aca4d926729462be4861914b1d4a4fdc5f48ed323ea450c8969153264e38eca69883b0ec232f441980d10f3e3d8c63c94032a7a20c45f8882f1eee45446b094011d82547471b8ebf268201b48605409a3b62084887882303a23acca045105a20a208a9b7c82123b6443c41181d110763c140df88270f72352c3b188330f263acc261936f264234ec9e951dba3b620caa27d44f103d35866b08e8b2a3d476e26191db26f6147c40f88211b56458c41c4f599eb23b4c8fa9143225a3b8c57e8f871f3a35d2883c82300ce00a4883919ea89f0644a274f05904250dc0e888231e0a20e47939144a0e720ec3fb93829fab3fac7ea54bf904e20f4a5f87b91b914dbe34488270f724326790869b21924dba882c067220937266e68dc8a25f44bc89551359daa451c5808f51226a2c2c57e90732242299c8f24df5904e424c6fa8fcaa4e3117c93850c79046076c0ee8fb7104e431c412535f90424d7c94781c510514d7e410882320b24e0c78291eaa1ff07144144e05905e2ef470250a1a63e42844125163838a072c9c18822a9fb2084a7e916321fe3c140e58828a1ff43fc9af88291072443c8b5535fa9fa072c4104e2788b212f49b75163904253f48b181cb1051458e40d8832a9fb20eca7e8829102253f441484c321fe53f4414910f23b553f641094fd0376209aa7ec83b21fe53f441c8809270553f641d90ff29fa443c40884c323b620eca7e8811286e43fc6e3867f098620843df8dcb0376458aa7ed4fd10761efc4148e2726fe4dac9af81fb286e4dd487f9383031e20ec33f8dc71b9e20cc7368f1306b620f4790927921a9389e41d88211c4e20f43fd91ac9c4f20a40c783db03ba3f1a8d6d4fd104220a46d5818f10664d7c41d867f0f7e12346e38dcf1e4246b471390ff286e1dac40f8e4f261e4bdc828922f223a3bac96a87450e8e1d0c2d19315262e36bc8ac84bd230620747999040a9fb20ec41090ff1b8e53f4a1b8ebb105236ac05c83e5031e207ca1d8fc7276620f40ec94291d42554a75dd4fd286e20ec3df867f21fe371c6e7910f032a3aec41e931928163c8426192ad07ca48f436854fd90762084a7e8829017250ec3fd883ca9fb204441d4f438ff6537e6e38dcf0cf2))) (q (q (ReplayFast.packedGroup 6 0x20ec72f9227105e367c6e3925d0c2a1a2440692b49b3f4e0c41993bb20ee397c417883b244e4dd46f590d91f9e367c6e686150d1220347f592b50da24f646f18f4b234537fe6ff8f88a72b4e5490f51359bfe44d2a2bd457243d47a68f4921e9e0b37fc7825071a43e41c49b85001a002487a853d0a7243d3d0e7a1921ea05b40b490f546da8da487a6e4cdc9243d476e8ed921ea25744ac90f4dd39ba6487a92ad255243d3b4e7699132a97f52fc90f4e7d9bfe39f28faced323e938066ff8e009f6f3edc90f55239bfe548aa89d513243d4ce699c921e9c4f389c90f4f8ba0e23e2a9d9d3b3243d445e6ff91169e5f37fc7975455a8aa487a6cfcd9f243d51de6ff9476a66741c4999547ba8f6487a6a6cdff1a994b5696a921eaa8f551c90f54b99bfe52e2a4ecdff2939434683890d0a127424c90f527fa4fe487aa15d42b243d50a6a14921e9f5741c47d54eb99d72487a871d0e3243d434e83890d29f833f0490f4fcb9f96487a7c7d0711f1d3e367c6921e9eff3dfc90f4f719ee2487a6eec527243d366e270921e9bb715dc90f4fbf8a96487a913c76d243d42de3b5921ea36741c48d95099a0e2426289bc465243d4a0622a921ea5cb116490f4deb88be487aa53c54d243d527e6ff8af8a3ef37fc57e50179bfe2c02a25c575243d4c06468921ea5af151490f542d8a8e487a8f3d0711da637fc90f936b2a963a349c188332776499483b907310764dfc6e390292316479ca16882716662c240128031006a149c7d591f5105e2ef49b08a7725ae50f498088211b564dd43b6944b2596185425e87cb0e5e1c9c4e590931b922a9c5f893a92726191480b91f7293e31e480c94a728523d2c7898e611bd64b948dd544b9da641c46ff921f1d1a552c9bf8dc7285a00dc9b58031004a479c9c1883b106600d4417943d260240a4413932724064fc496b8fab14ee149c9b08bbd23162c2459991f5289641cc3b692cb0d12203430a84bd2502272c9d48e3b14ce4bf4a698a9f1c3e556c57c8afd218644dca64914b1d4a4fdc553914716023d44a8b912d293642dc9138bf10b7a3efc6ed8d9b1bb942de6ff90b7178e45348568bac9b8f3a349c188332776499483b8dc6a6d73a349c188332776499483b882523164dac9bf8dc79f8e20829b5d3831066537c90f938310664eec746882520f6499483b883b26ea50a480c8e6caa9700a440e5073a70641cc83b93bb106541ce419938320e6552c9b58dc72582209c6c88820a583487c746938327764994a6f8e5f105e53f4412883b0cfe51bc293937f26c24b048ce4dc7a43e41c4aa5938310763a349dd926529be397c417861526ea4dac839867f1b8e373c67585530a9a151c863882124e236447e393ad219237bc84b91cf2a3e4452aa5d38320e63a349dd9265104254b690f94fd104a4e0c41d8e8d24e2364441385272a5a4d848ce50739d1a4e0c41993bb24ca41dc83953bba43e4eec41d5073a43e4e0c6759073212e44544198e8d1076476c344936b29be4dd472f882f0c2a547c8c9954b223a4064362937f10423f1c1df9484aa3f487c9c1883b29be1dac8ed8e8d24da32f4a8f548599665212839d21f10663a349c1883b20e64ee43fc876d1cbe20bc344861520b2481484887e520c651a4aa55091a43e20846c88dc8a0b3487c9c1883b0ff24ee472f882f25821854344876d26ea41cc746905920c620846c888272122121c7908feb0da24eb41e38ec4a123487c9c190731d1a424489e919d104a0ba48ab5063a7063d2c746883b0f961f8c8ec5059a43e4e0c9ba907328614f6e90f88250a4e20ec41e93db0f7250dc3b6876b2126416491f90631bce4aa2746c83310423644746921f107a4e0c41993b920e641dc410883b1b2241e487f8f1a9d1b487c9c1883b107a1fe47464f1ba43e4e0c41e883b27721db4a5f5469a23a450ca344ec5a03250a29c1cfb9104152f690f907108aa52f28bed21f252645f49c14e5fa6ea4d7c72f4e79a43e20ec3b593b8a7074e0c83c4de1a43e462c4128de10aea3e4a6f0d21f1f6e4ce43664ed39da637fe8388aeea43f41c441152fda5fa487c4124f899da647d47c4913516694e5626f845f272944d69939203154e44d29cac5752729432641387b926fe49743fd90c9266d4d969bf8e6ca0e341c4410541d904e121c29b941ca777201c9c152eda66a20ec25e868925da4eec9b24f178e1620ca99acfb91041389671291bca8af40a4a2b51579c46455a7accdf524ba40640464f059e0a3d62903d207266a3c5a7dbcfb7240d508699a94209f8f4cd47e35339a672481aa96c0b9240d428e0de92069fa74cd47e953b9a772481a88bcf05222d40de81b9206a4d7072c903511fa23e481aa3bcf0528ed4d869b09206a8f751ec90350f3a1e6481aa4fcf05293d3a967828ea4a9733c14a5c4eb19d6249aaa4ecf052939502ea059206a4a7494c9035479a8f2481a93fd27f240d50c6a189206a85750ac90352c1a582481a99dd33b240d455e8ab9206a22b3ac488a514d9e0a4532881d103240d440688092069ceb39d49034e999d32481a7c6cf8d240d50b60ef9206a053076c90353ef8346481a9a8c1f5240d53860fd9206a4e322349034d918376481a838c1c5240d497605c9206a4df076490351e783c2481a908c1eb240d3f3e44c92069b4b0634903518b83ba) (ReplayFast.packedGroup 6 0x20ec6f5883d0ff61a2492a4e4b90422a9c7258deb107a40dc7dc883a9c97392c7dc883a9c974d7c7258deb107a489c85b90ff297d42de85b92271bd620f43dc935f26ea3a3440f8a75264e480c76a89cb27b64c7c71d8ecd25fa2a7caad91f7226a392c5999517228e405c769912d29fa476c75b929322fa3ec463c883319d64ac430a868927a6445475893050e4e391ca0e93a91616499ca698e011e5e353478294af1d4a38cc8ae8bb727ee39ac8da808f2972088c7024e4b9b2220829edc8211bd620f46c88fb910761fec9ed51db9bd6476c949935f1f6220847258d9127b5392e4108d9129fa392c8ed917d1bd64d7c7d8883b0d1220f4419861525264c143dc8dc89beb4d7c6fa51dba3b651e44104f17a6be37d28edcdeb107a476c6fa8f171d31476e8ed8fb91041476e6f5883d0ff61a2472591db286e3b3c9ba90f91e2648fc41292ad1b9a4dfc4108fc724de5152956cdeb107a1ee4956523f9e2637ac41e87fb286e42dc3dc8e8d103e48fca258f2120d64a0486988329bd737ac40e93ef285a207c9c188332a9620ec8ed94df0d12489c4068e7524ca397c41793630c2a462c4128ddd1eae3b3c034944d26fe3734a37945f21c6529c8428e7f10423c7c9f588309eaf4fbca16881f23162c2441293831066537c9ba91db24ca20ec73a8e5f105e3d5c5de9227216e31e46f5881d29ba428471993c1103e41cc53b8821154e46647e99483166649b4a8593251cf942869939203285a29dc76a881f10664fbc9c1883b29be476c9328e751cbe20bc9b189cb244e428471d8ecd25fa2a7caad91f723162c247c394dd104a2ef485b8deb2a9641cc63c881d1c9e208455391991fa6034c8a39483166635b480b926d295e3d44a859325225e499c8fa518b90664e0ca6f91db107639d49ba918b104150b6a1688329b9b37346e78fcaa85b20847dc942d1f264d7c9328df526ea4fbc41d8821231643447e3937f1cda3c4ca3650d1a7de3e4c9ba935f24ca37d441d8821231620944068689216e50b4a2590d1292e13bc93f8f1323d1462e932918b20f64d947e3542d90424d7c9328df5285a20948c5907b1f8e4dfc7dc8e6ca85b3e4ca16935f24ca37d49f78fb9107642dc89b8fc726fe39b478992cd20f640b49728e891f264dd49af92651bea3d5c9f78deb103a20bc8a1802b267643cc8538090a26f44dc8c593611ee13e4e4108fb91f253dc67b88825289640a47db93391e4a3c7471884a109321b2c4738de09f27537c41953efa7de49747c9937526be37d49d988209f274fbc7c993331bba20948c58da510414fbe40f883322fa4fbc9c194df1cbe20bc30a91db26ea20ec40690b71bd6552c7c9881d24ba4064a18915528523d2c93688251e2644046ee919d240e4d847c58ffd212611d48dd92f51d2e034c4105093904a377491390b71cee424c71a8e310f9611bc8ec91bb21ce46a27c9cf931eb245f492e94211f2e4674903942b26be46cc9ba93b3104146ce4128ddd226e46cc9858d9b10761a249b091191e4a46849a291bc9f2f37d498591da9eb33d646fa91db1f2e20827accf592706476a7acd2e51d1237ac40e90191eb251ec015881f105e502c3888832a81745f4972925d28164064a3d8deb103a3a247ac8f33005620bc96b8f3f25be20948c58fc710414b5e40f8f3f25ae366c980882110663f1c388918b2052515c8c8882522f63c7486f8e24a7674ecc8ab8825289645f487c8fc723d63c4c41d9071200147d659991f5225a39f4a518ec31d7a527c71b90c31caa452c75293f7296a4edc9c98e391b6e48da6d2d17d1b4a49747e34deb9bd6207c7d5882523164d7c9328e2324d64dfc7e38820a4d720cc6f5881f1f5620949af907b1c4649949358e6d9076537ca149375276639b2935d26b104137ae6f59383106620ec9dd926520ee36ac72f9227105e37e486c8d9f1b8e497480386890c8a3f2a6fcd38310664eec9328dab1bf254b46ee883b20ee397c4179227216e4dd49b58deb26fe371c8c58fcf24224d8430a88cf101a4f6488e86cf27e2378c84c8d9d2a8e53447a593f2a23b377491390b726ea44743228feb220648f40478e77212611bc71887cb2376386c8ec53f1a7b231e499392031bf24fc49c18833277649946d5952d139620ec9138ddd26fe371c9b092cb1c763b3497e8a9f20ee397c417943d24222034467861523162c249ba8f57272a29dc5de90b726d641cc3678de30ac636746f38a5f2a2638d4a698bf11c8e11bc4108aa71ef6023c8a38d51202e537471992a3222d378e41d880d105e18546ee93bb1bd6378c8dd8f131bca464c71a8e7720423d2c8d483f307ea45d26f1d3951bba20bc6f191a31e961bf47d984f5292d378e6f58de31c4238d473b9275292d4f66419938310764eec83b92651b5637e4a968e5f105e4dfc6e39211101a233c6ee93611f9e462c9ca9227216e4dd49b58deb1eb240649ec86bf011e50a47a5926d1e26398496e8f8d23763efc71092f5292e3a5c6d78db300264774812552da70620ec41993bb20ee397c4178deb26c61064410952d097a4e0c41d922720ba376c41993bb20ee397c41790ef08fe19349764df9a70620ec41993bb20ee49946d58e5f105e4dd4412918b20f6371c6fc937f26a250848034daba706537c419536ba6d64e546d58deb2706479c41993bb20ee)) (q (ReplayFast.packedGroup 4 0x3e6e790935f1bba209471193b926ea20cc78b8f9b105d3c8699a8deb107a3c8473b90a31b9139de6f58e8d103e4c9c9018a751daa4cd46e592cb107a1a6c73b92ed139638ec76692fd153e3774585955b23ee37fc89a8f87225e44b4790935f104a388c78b882f106620049588bbf107633ac9e994331cf21a24758872710622fc44108aa71efe3f2c9d4914726fe130435994d3202e31e470f9117293e2f6495190c31b1e3d6ca648d4d261a526c7528bb327ee52dca5a9477174a2e8c54894ab0bca38746df4ddd9b964ee49ba935f1bd620f44198801266a3c5c4178e8d103e3774a25910b20ae1a6c73b8f8f0b463ae496a906b1c5237d49ac8fb127a5415e6f58e8d103e512c6e5883d1066200499a905724463ae47c74dcba7724dd49af8deb107a20cc40093351e2e20bc746881f1b9653f434a86791c4e20946ee93952896415c6fa9143103a472c75c802b1e263f0404694e126b14ee66f58833107a4ee47dc8820a66b20844198deb266a489c346883d0ff2494a99ac83b1f72208278bcf17266a4dfc92e94bd1e8620ec7dc88209e8737ac41e87fb0d12489c7a19336a97b4cd492e937f1bd63a3440f883d297a3f5441953359bd620f499a8e4b277220ca725cdeb1c963a3440f8821266a20ec41e922724aa45f48955255a66a) (ReplayFast.packedGroup 3 0x4108d91104e37ac41e8f210f7220ec7dc88209e4320cc6f58f21239637ac746881f264e480c53a8ed5266a372c9658f9b097a272c71d8ecd25fa2a7c6ee8b0b2ab647dc6ff91351f0e44bc896935f104a388c9dc93751e2e20bc8a1931d107a20cc40092b1177e3c4c9ac919522fa3ec4a338c79107633ac9e994331cf23d54758883117e2208455394d3293a4c9496795231c6e53246a68e491d4a3bac9fb92d89f373c849af8ddd104a388c6e593b926ea37ac41e883310024cd478b882f1f36416c78993591f6220ec344911f1bbe3f2a7cdd3b926be37ac41e883310023e6c8be8fb110764f4c34487451ba5))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x200000000500010002000000000010000000000002000000002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x200000000500010002000000000010000000000002000000002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x200000000500010002000000000010000000000002000000002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 61, 112, 157, 172, 188, 190, 225] 0x200000000500010002000000000010000000000002000000002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 30 ≠ false
    have hv : Q7.OrbitH7.ext p d 30 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 95 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 30) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 30 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 112 ≠ false
    have hv : Q7.OrbitH7.ext p d 112 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
