import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1fe3dc778df)) (.fork (leaf 0x19222442809) (leaf 0x13be704de))) (.fork (.fork (leaf 0x10a13f) (leaf 0xe05b924c)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xb45612c0)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x10960b414)) (leaf 0x400708de1b834050060)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1322540c815)) (.fork (leaf 0x1722644b889) (leaf 0x14f86e))) (.fork (.fork (leaf 0xc214426849) (leaf 0xf55e33c4)) (leaf 0x1ee35c698c7))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0xccd92242)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x12263d272)) (leaf 0x1f23d4728d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0xc3)) (.fork (leaf 0x13a2644a885) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x12a8a4)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0xbf57723a)) (leaf 0x1da2f45688d)) (.fork (.fork (leaf 0x2d83b03806d0d41902602c) (leaf 0x113e2043e)) (leaf 0x1e23b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1ba2744d81d) (leaf 0x18c711620))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xfe5f525e)) (leaf 0x1c23746a89d))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xd7da8248)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x1021f43c841) (leaf 0x12de54278)) (leaf 0x4007c8f41d03605c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 127 [123, 119, 111] (by decide))⟩,⟨(up h 68 [66, 100, 4] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(prev h 1 2 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(prev h 25 4 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 19 6 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(inc h 8 2 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(inc h 32 5 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(inc h 4 3 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩,⟨⟨(low h 54 [53, 56, 50, 38, 22, 118] (by decide)),(prev h 28 4 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 62 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 22 3 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 64 [62, 60, 32] (by decide)),(inc h 35 7 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x2023f47c8f1)) (.fork (leaf 0x340580a012223044010) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xca13424845) (leaf 0xe5dc4386)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x11c808)) (leaf 0x15a2ac5188b)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x10de14266)) (leaf 0x1f23c4748e5)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x1ca38c32863)) (.fork (leaf 0x13a26c4988b) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x12e82c)) (leaf 0x1c23644c859))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0xd2d9e33a)) (leaf 0x3703005c8b61682a04c038)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x128e4a276)) (leaf 0x1f23dc5b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3205404805)) (.fork (leaf 0x13e2644b893) (leaf 0x14b866))) (.fork (.fork (leaf 0x1961ac2580b) (leaf 0xf15db256)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0xc5d84306)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x102175) (leaf 0x11ae2e26e)) (leaf 0x1e23bc768d1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x2023e4788e9)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x105603262)) (leaf 0x1fe3846f89f))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xdbdb035e)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0x18a2944a885) (leaf 0x13466127c)) (leaf 0x110a1f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 15 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 85 [86, 81, 69] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 26 6 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(prev h 9 7 (by decide))⟩,(low h 92 [91, 90, 96, 84, 76, 28] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 34 4 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 37 [53, 5, 101] (by decide)),(inc h 18 5 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(prev h 6 2 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(bitC h 57 0 0 (by decide)),(inc h 30 4 (by decide))⟩,(up h 120 [119, 118, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 24 3 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(up h 66 [74, 82, 98] (by decide)),(inc h 37 6 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107103) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x13a2344280d) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x18220420831) (leaf 0xe2dbe24e)) (leaf 0x3883906a0cc19031461044))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xb7567236)) (leaf 0x1ca2d452885)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x1338b6)) (leaf 0x1ea394718c5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xa213424845)) (.fork (leaf 0x1722844c889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0xf7de825a)) (leaf 0x1f23846c8d5))) (.fork (.fork (.fork (leaf 0x820c414811) (leaf 0xd0599244)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1fa2043e87b) (leaf 0x125e44486)) (leaf 0x1161f5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x7f07e)) (.fork (leaf 0x13a25442815) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xeedd63aa)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0xc257d23c)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x116e2626c)) (leaf 0x1fe3c4778cf)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1822fc5e8bb)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x2b9))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x101dfc260)) (leaf 0x3b83f06e8da1a83304e05c))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xd9dac248)) (leaf 0x1121bd)) (.fork (.fork (leaf 0x14622c42883) (leaf 0x130e5a4b2)) (leaf 0x1fe3f47d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(bitC h 0 0 3 (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 64, 96] (by decide)),(inc h 14 4 (by decide))⟩,(low h 98 [97, 100, 102, 106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 2 1 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 20 4 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 8] (by decide)),(inc h 9 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 62 [61, 64, 126] (by decide)),(prev h 33 5 (by decide))⟩,(bitC h 57 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 17 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(inc h 5 2 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(inc h 29 3 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(cycle h [93, 94, 95, 96] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 23 3 (by decide))⟩,(low h 110 [109, 106, 102, 126, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 11 7 (by decide))⟩,(bitC h 29 1 2 (by decide))⟩,⟨⟨(up h 65 [66, 69, 81] (by decide)),(prev h 36 6 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x4e01c)) (.fork (leaf 0x1a626c49883) (leaf 0x14685c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1298a2)) (leaf 0x1da374668cb))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0xbc5712e0)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x110e1a268)) (leaf 0x1f63ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1722d44c895)) (.fork (leaf 0x17626c4988b) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xb215424819) (leaf 0xfbdf03de)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0xd55a3246)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0xfe1ec2f83f) (leaf 0x13c848)) (leaf 0x1f23dc7a8e9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0xba1340e80d)) (.fork (leaf 0x16e25c49817) (leaf 0x14d86a))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xf35df258)) (leaf 0x1ea354698c5))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0xc958b240)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0x1f22043c875) (leaf 0x11ee36270)) (leaf 0x400788ee1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xb1d5c2b6)) (leaf 0x3403005089e13826048020)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x107607262)) (leaf 0x1c237c6e8d9))) (.fork (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x12689c)) (leaf 0x1822f45c8b1)) (.fork (.fork (leaf 0x18e23c44887) (leaf 0x137e6827e)) (leaf 0x4007e8fa1e83b06e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(prev h 3 4 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 27 5 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩,⟨(up h 77 [73, 69, 93] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(prev h 21 5 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(inc h 10 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 63 [61, 47, 31] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 124 [123, 122, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(inc h 19 2 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(inc h 7 2 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 60 [58, 64, 124] (by decide)),(inc h 31 5 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(prev h 0 4 (by decide))⟩,(low h 80 [79, 78, 76, 72, 96, 16] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 24 7 (by decide))⟩,(up h 112 [111, 110, 108] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 15, 63] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 96 [94, 92, 88] (by decide))⟩,⟨⟨(up h 67 [68, 71, 99] (by decide)),(inc h 38 6 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1fe3bc6f8bf)) (.fork (leaf 0x15a23445885) (leaf 0x142854))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x12781e)) (leaf 0x1aa33462885))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0xb65652c8)) (leaf 0x16a29451885)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x10a60d418)) (leaf 0x400708de1b8360680a0)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1b22844c895) (leaf 0x150870))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x12d8aa)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xced96242)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x104a07) (leaf 0x13a8c4)) (leaf 0x1fa3d45a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x73)) (.fork (leaf 0x1aa2644a885) (leaf 0x148860))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0xed5d3254)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0xc157b2f4)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x114e22442)) (leaf 0x1fe3c4778eb)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1822f45c8b5)) (.fork (leaf 0x17a2744a81d) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x1005f925e)) (leaf 0x1fa3846e85d))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xd8daa248)) (leaf 0x1822f45689d)) (.fork (.fork (leaf 0x12621c42883) (leaf 0x12fe5827a)) (leaf 0x4007c8f61e83a05c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 127 [119, 111, 95] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(prev h 1 6 (by decide))⟩,(up h 82 [81, 90, 66] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(prev h 25 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 8 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(pinD h 33 1 (by decide))⟩,(up h 122 [126, 90, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(inc h 17 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(prev h 4 7 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(prev h 28 6 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(cycle h [90, 92, 94, 96] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 22 7 (by decide))⟩,(up h 110 [112, 126, 46] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨⟨(up h 65 [66, 67, 73] (by decide)),(inc h 36 4 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x2023e478881)) (.fork (leaf 0x1a62cc4a893) (leaf 0x1458da))) (.fork (.fork (leaf 0xaa13422805) (leaf 0xe75c738c)) (leaf 0x3943a86d0ce19832c6108a))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xbb56f2dc)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x134838)) (leaf 0x1da3ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762744d81b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xfadee3da)) (leaf 0x1ba36c698cb))) (.fork (.fork (.fork (leaf 0x10b133) (leaf 0xd45a1246)) (leaf 0x1f62f45d8b3)) (.fork (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x129e4c276)) (leaf 0x10d1f7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0780b) (leaf 0xb21240c809)) (.fork (leaf 0x1ae2644b887) (leaf 0x14c868))) (.fork (.fork (leaf 0xda14426845) (leaf 0xf25dd256)) (leaf 0x1b235469895))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0xc7d8830e)) (leaf 0x16e2cc51893)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x138840)) (leaf 0x1e23bc688b1)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x119882)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x10c15d) (leaf 0x106605262)) (leaf 0x3bc3f86f8da1ac3384f05e))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xdcdb2362)) (leaf 0x118a2f)) (.fork (.fork (leaf 0x3105208c11021441004) (leaf 0x13f84e)) (leaf 0x1fa3d46e87d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(prev h 15 6 (by decide))⟩,(low h 101 [102, 103, 97, 109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(prev h 3 2 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 21 3 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 5 (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 34 6 (by decide))⟩,(bitC h 58 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 71] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 18 7 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 120 [119, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(bitC h 45 0 5 (by decide)),(inc h 24 5 (by decide))⟩,(low h 111 [109, 107, 103, 127, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 12 6 (by decide))⟩,(conC h 11 (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 126 [122, 110, 62] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x15a2744680d) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x128820)) (leaf 0x1ce32463847))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0xb8d6a2d2)) (leaf 0x34c398570a814e28843026)) (.fork (.fork (leaf 0x1d21e434829) (leaf 0x10ce12266)) (leaf 0x1ee3a4738e3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1b22844c819) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xf8dea25a)) (leaf 0x1c236464899))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xd1d9c336)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0x1021f43a86d) (leaf 0x126e4648a)) (leaf 0x1fe3e47b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x790da1ac35061092)) (.fork (leaf 0x3283505a09c13025449014) (leaf 0x14a864))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xf05d9256)) (leaf 0x1e234464851))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0xc3d802fe)) (leaf 0x1161b1)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x118e2a26c)) (leaf 0x1131ef)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1c2374688cd)) (.fork (leaf 0x1be2844f88f) (leaf 0x63e))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x103e00260)) (leaf 0x1c237c6d85f))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xdadae24a)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0x12a22442883) (leaf 0x13e8cc)) (leaf 0x1fe3ec5d87b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(prev h 2 4 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩,⟨⟨(up h 52 [60, 20, 116] (by decide)),(inc h 26 4 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 20 6 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 62 [64, 58, 54] (by decide)),(prev h 33 7 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(low h 74 [73, 76, 78, 90, 106, 10] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 18 3 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(prev h 5 5 (by decide))⟩,(bitC h 23 1 4 (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(inc h 29 7 (by decide))⟩,(bitC h 54 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(finish h)⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 23 7 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(inc h 12 2 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(up h 66 [65, 68, 74] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x5b036)) (.fork (leaf 0x13a2644a893) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x18e12423807) (leaf 0xea5cd252)) (leaf 0x1da3746688d))) (.fork (.fork (.fork (leaf 0x14e0bc14827) (leaf 0x11d80a)) (leaf 0x17a2c4568a5)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x1358ba)) (leaf 0x1e23b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1422744d895) (leaf 0x15787e))) (.fork (.fork (leaf 0x2b03603c0600b21582a048) (leaf 0xfcdf23e2)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xd65a5246)) (leaf 0x1fa3045e8bb)) (.fork (.fork (leaf 0x1021fc3e861) (leaf 0x12ce52278)) (leaf 0x1f23d4748d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x15e23c1780f)) (.fork (leaf 0x1422644b895) (leaf 0x14e86c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xf45e13c0)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xcb58f240)) (leaf 0x1722d44a835)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x11fe3846e)) (leaf 0x400788ee1d83a068070)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x11a804)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0x1c619431823) (leaf 0x108609264)) (leaf 0x1c237c6c8a1))) (.fork (.fork (.fork (leaf 0x27c2f82003f0740d81701e) (leaf 0xdf5b724c)) (leaf 0x1822f450841)) (.fork (.fork (leaf 0x13224444885) (leaf 0x13a66d280)) (leaf 0x1fe3ec778df))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(inc h 16 5 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 83] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 48, 36, 60, 108] (by decide)),(prev h 21 7 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 10 7 (by decide))⟩,(up h 94 [93, 96, 126] (by decide))⟩,⟨⟨(up h 64 [63, 62, 48] (by decide)),(inc h 35 5 (by decide))⟩,(up h 124 [122, 116, 108] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 19 4 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 7 6 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(prev h 31 7 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(inc h 25 2 (by decide))⟩,(up h 112 [111, 108, 80] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 29, 27, 23, 15, 95] (by decide)),(inc h 13 4 (by decide))⟩,(up h 96 [94, 80, 32] (by decide))⟩,⟨⟨(up h 68 [66, 72, 76] (by decide)),(inc h 39 4 (by decide))⟩,(up h 127 [125, 119, 111] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x19623c45883) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0x820fc18821) (leaf 0xe0dba24c)) (leaf 0x1ca32462885))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0xb55632c4)) (leaf 0x2c8550a614828c41022)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x109e0c416)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x13225c0c817)) (.fork (leaf 0x1b22644b819) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xf5de43c6)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0xcdd94242)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x12363f272)) (leaf 0x1f23d46a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x6604c)) (.fork (leaf 0x1aa2744c895) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0xecdd2254)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0xc057923a)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x114621440)) (leaf 0x3d83f0768ea1c83305606c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fa3b45e8ad)) (.fork (leaf 0x17a2844e81d) (leaf 0x158900))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xff5f725e)) (leaf 0x1c23746689d))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xd85a9248)) (leaf 0x1fa2f45d89d)) (.fork (.fork (leaf 0x2022043e841) (leaf 0x13d84a)) (leaf 0x3e47b0f41d03605c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(prev h 1 4 (by decide))⟩,(low h 81 [82, 83, 85, 89, 65, 17] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 25 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 76 [75, 108, 12] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 19 7 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(inc h 8 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 32 7 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(inc h 17 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(inc h 4 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(prev h 28 5 (by decide))⟩,(low h 118 [117, 114, 126, 102, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [86, 94, 118, 126] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 63 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 22 5 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x2023f4788e1)) (.fork (leaf 0x1a626c4a893) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x18a13424845) (leaf 0xe6dc6250)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0xbad6e238)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x10e615266)) (leaf 0x1f23c474869)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1d638c35863)) (.fork (leaf 0x13a26c4981b) (leaf 0x154878))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xfa5ed25c)) (leaf 0x1f236464859))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x123896)) (leaf 0x17e2f45d8ab)) (.fork (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x12964b276)) (leaf 0x1fe3dc5b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x9a11406805)) (.fork (leaf 0x16e2644b893) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xba1342580d) (leaf 0xf1ddc256)) (leaf 0x1ae34c49853))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xc6d8630a)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x11be3026e)) (leaf 0x1e23bc748d1)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2023fc7c8f7)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x105e04262)) (leaf 0x1fe37c6d85f))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xdc5b1360)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0x3105209411821441004) (leaf 0x134e6227c)) (leaf 0x1fa3ec6e87d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 15 5 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(inc h 3 1 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 26 7 (by decide))⟩,(up h 116 [120, 124, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 21 2 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(inc h 34 5 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(inc h 18 6 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 6 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(inc h 30 6 (by decide))⟩,(up h 120 [119, 116, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 24 4 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 37 7 (by decide))⟩,(up h 126 [125, 110, 62] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x15a2344280d) (leaf 0x1438d6))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0xe3dc024e)) (leaf 0x19e32463847))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xb8569236)) (leaf 0x16e29c43827)) (.fork (.fork (leaf 0xd219424829) (leaf 0x10c611266)) (leaf 0x1ca38c628a5)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xf21a42c849)) (.fork (leaf 0x14226444819) (leaf 0x152874))) (.fork (.fork (leaf 0xea15429815) (leaf 0xf85e925a)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xd159b244)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xfa1ec3a85d) (leaf 0x126645488)) (leaf 0x1fe3e47b8e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1aa2d44a885) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x12b8a6)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0xd20c414825) (leaf 0xc357f2fc)) (leaf 0x1e230458831)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x117e2826c)) (leaf 0x1fe3c47786f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1c2364688c9)) (.fork (leaf 0x14227c4d88f) (leaf 0x2bd))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x102dfe260)) (leaf 0x1151dd))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x12581a)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0x12621441803) (leaf 0x13165b4b4)) (leaf 0x1fe3ec758bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(inc h 14 6 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 2 3 (by decide))⟩,(up h 83 [91, 67, 19] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(inc h 26 3 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 20 5 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 62 [61, 58, 46] (by decide)),(prev h 33 6 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 52] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [96, 120, 24] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 29 5 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 23 5 (by decide))⟩,(bitC h 45 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 65 [66, 73, 1] (by decide)),(prev h 36 7 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x5602c)) (.fork (leaf 0x1a62cc49883) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xce12423807) (leaf 0xe95cb252)) (leaf 0x1da374668c5))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xbd5732e4)) (leaf 0x17a2c4568ab)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x111e1c268)) (leaf 0x1e23b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0x1722dc4c897)) (.fork (leaf 0x17626c4581b) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0xfc5f13e0)) (leaf 0x1fa3846e8db))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xd5da4246)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x12c651278)) (leaf 0x1f23dc748b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x12223c0880f)) (.fork (leaf 0x16e25c43817) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xf3de03be)) (leaf 0x1ea35469895))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xca58d240)) (leaf 0x17a2e45a835)) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0x11f63746c)) (leaf 0x3c4770ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0xb2d5e2ba)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0x10aa13) (leaf 0x132834)) (leaf 0x1c237c6e8a1))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xdedb624c)) (leaf 0x1822f45c841)) (.fork (.fork (leaf 0x13222443885) (leaf 0x140850)) (leaf 0x1fe3ec7b8ef))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(inc h 16 3 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 3 6 (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 27 7 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(prev h 21 6 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 35 4 (by decide))⟩,(up h 124 [123, 116, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 19 3 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 7 4 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(prev h 31 6 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(prev h 0 6 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(pinD h 25 0 (by decide))⟩,(up h 112 [111, 110, 80] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 13 3 (by decide))⟩,(up h 96 [94, 92, 32] (by decide))⟩,⟨⟨(up h 68 [67, 66, 76] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 127 [125, 123, 119] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2042082102202402803003) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15a27446885) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1822042083f) (leaf 0xe1dbc24e)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x11b806)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x10ae0e41a)) (leaf 0x1ce38c51863)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1c628c31823)) (.fork (leaf 0x1722644a819) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xf75e725a)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x620b414811) (leaf 0x122814)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x10c17b) (leaf 0x125643274)) (leaf 0x1111f5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x7c078)) (.fork (leaf 0x16a2744a885) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xee5d5254)) (leaf 0x1e2384688cf))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x11e88c)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x108a0f) (leaf 0x115623444)) (leaf 0x1fe3c4778e7)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1f23dc5c8b7)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x2b5))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1308b0)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xd95ab248)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0x10e21441803) (leaf 0x1306594b0)) (leaf 0x1fe3f47d8eb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(low h 1 [3, 5, 9, 17, 33, 65] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(inc h 14 2 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(prev h 25 7 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 76 [74, 92, 12] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 20 3 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 8] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(bitC h 60 0 5 (by decide)),(inc h 33 4 (by decide))⟩,(bitC h 57 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 17 6 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(prev h 28 7 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 65 [66, 67, 1] (by decide)),(prev h 36 5 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x2023c4708c1)) (.fork (leaf 0x1a625c49883) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xe7dc838e)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xbbd702de)) (leaf 0x1762ac5188b)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x10fe18268)) (leaf 0x1de3ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x19231444885)) (.fork (leaf 0x17627c4d893) (leaf 0x1558fa))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xfb5ef3dc)) (leaf 0x1ba36c6989b))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0xd4da2246)) (leaf 0x1f62f45d8ab)) (.fork (.fork (leaf 0xfe1ec3b83f) (leaf 0x12a64d276)) (leaf 0x1141f7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0xd212414809)) (.fork (leaf 0x16e2644b817) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x12c828)) (leaf 0x1ea3746a8d3))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x120810)) (leaf 0x1762cc51893)) (.fork (.fork (leaf 0x106a0b) (leaf 0x11de34270)) (leaf 0x1e23a4688b1)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0xb0d5a2b2)) (leaf 0x1c22844c891)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x106e06262)) (leaf 0x1151df))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0xdd5b3364)) (leaf 0x1822fc5e841)) (.fork (.fork (leaf 0x2904a08c11021441004) (leaf 0x136e6627e)) (leaf 0x1fa3b46e8bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 15 7 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(prev h 3 3 (by decide))⟩,(up h 85 [81, 93, 69] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 27 3 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 21 4 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩,⟨⟨(up h 63 [61, 59, 31] (by decide)),(inc h 34 7 (by decide))⟩,(bitC h 58 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(inc h 31 3 (by decide))⟩,(up h 120 [116, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(prev h 0 2 (by decide))⟩,(up h 80 [76, 72, 112] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 24 6 (by decide))⟩,(bitC h 46 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(prev h 12 7 (by decide))⟩,(up h 96 [95, 94, 32] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 38 4 (by decide))⟩,(up h 126 [118, 110, 94] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x15e27c4780f) (leaf 0x144858))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0xe55c3250)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0xb9d6c2d6)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0x107169) (leaf 0x10d613266)) (leaf 0x1de39c718a7)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1b634c2d853)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x153876))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xf95eb25a)) (leaf 0x1f23846c899))) (.fork (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0xd259d338)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x1fa2043e875) (leaf 0x13b8c6)) (leaf 0x1f23dc738b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x115195) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xf0dda256)) (leaf 0x1e238468851))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xc4581300)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0x1378be)) (leaf 0x1e23bc768e9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1c237c6e8db)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1318b2)) (leaf 0x1c237c6b85f))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xdb5af35c)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0x18a25442883) (leaf 0x133e6027c)) (leaf 0x10ea1b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(inc h 15 2 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(prev h 2 6 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(bitC h 51 0 3 (by decide)),(inc h 26 5 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 20 7 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 62 [64, 58, 126] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 18 4 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 120 [119, 118, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(prev h 12 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(up h 66 [65, 74, 98] (by decide)),(inc h 37 5 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x60040)) (.fork (leaf 0x16a2644a893) (leaf 0x1478de))) (.fork (.fork (leaf 0xb212423845) (leaf 0xeb5cf252)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xbe57523a)) (leaf 0x1da2f4588ad)) (.fork (.fork (leaf 0x1da1f43684d) (leaf 0x11361f43c)) (leaf 0x1fa3c4768ad)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1c23745089d)) (.fork (leaf 0x13a26c4a88d) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x12f8ae)) (leaf 0x1c23746a8cd))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x124898)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x1021fc3c841) (leaf 0x12d653278)) (leaf 0x2023e4748b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1a624c29813)) (.fork (leaf 0x1422644b889) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xf4de23c2)) (leaf 0x1ee37c6b8d3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x121812)) (leaf 0x1ea2f45a895)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x12163b272)) (leaf 0x1fa3e47a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xb3d60234)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x108e0a412)) (leaf 0x400708dc1b034050060))) (.fork (.fork (.fork (leaf 0x10613f) (leaf 0xdfdb824c)) (leaf 0x400608be1702c050040)) (.fork (.fork (leaf 0x19226444885) (leaf 0x13b66f280)) (leaf 0x1fe3ec6f8bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 44] (by decide)),(inc h 16 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 4 1 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨⟨(up h 54 [62, 38, 118] (by decide)),(prev h 28 3 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(cycle h [78, 80, 110, 112] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 64 [63, 60, 32] (by decide)),(inc h 35 6 (by decide))⟩,(up h 124 [128, 116, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 19 5 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(inc h 32 3 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 1 1 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(prev h 25 3 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 2 (by decide)),(inc h 13 5 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 68 [66, 76, 100] (by decide)),(inc h 39 6 (by decide))⟩,(up h 127 [125, 111, 95] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x13623c45883) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0x10ca17) (leaf 0xe05b9370)) (leaf 0x1aa32462885))) (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0xb4d622c2)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xea19431825) (leaf 0x109e0c264)) (leaf 0x400708de1b836050060)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x13a2540e815)) (.fork (leaf 0x13225c44819) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xa213424811) (leaf 0xf5de4258)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xcd593242)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x122e3e272)) (leaf 0x1f23d4728b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x64048)) (.fork (leaf 0x16a2744c895) (leaf 0x153ea053e))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xec5d1254)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0xbfd7823a)) (leaf 0x1da2f45682d)) (.fork (.fork (leaf 0x10716d) (leaf 0x11462126a)) (leaf 0x1e23b45686d)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x1e23b4588ad)) (.fork (leaf 0x1422744a81d) (leaf 0x158880))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xfedf625e)) (leaf 0x1fa3846e8cd))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0xd7da834e)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0x1021f430841) (leaf 0x12de544a6)) (leaf 0x4007c8f61d03605c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(prev h 1 3 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 25 5 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 76 [75, 68, 12] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(inc h 19 7 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(inc h 8 3 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(inc h 32 6 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 17 2 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(inc h 4 4 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨⟨(bitC h 53 0 3 (by decide)),(inc h 28 5 (by decide))⟩,(up h 118 [120, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 22 4 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(prev h 11 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(up h 64 [62, 48, 32] (by decide)),(prev h 35 7 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x2023f47c8e1)) (.fork (leaf 0x1a625c4a893) (leaf 0x14968b288))) (.fork (.fork (leaf 0x9a12422805) (leaf 0xe65c5250)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x11c888)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x10de14426)) (leaf 0x1f23c4748c9)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1ce38c33863)) (.fork (leaf 0x1762744d893) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12e8ac)) (leaf 0x1f236464899))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0x123816)) (leaf 0x1161b9)) (.fork (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x128e4a492)) (leaf 0x1fe3dc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x11221404805)) (.fork (leaf 0x13225c49887) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xf15db3b4)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0xc6585308)) (leaf 0x16a2cc51893)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x11b62f26e)) (leaf 0x1e23bc768b1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x2023fc788ef)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x105603404)) (leaf 0x1fe3846f85f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xdc5b124a)) (leaf 0x1fe2fc5b8af)) (.fork (.fork (leaf 0x3105209411822042804) (leaf 0x1346614c0)) (leaf 0x1fa3ec7a87d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 15 4 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(prev h 26 6 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(pinD h 10 0 (by decide))⟩,(bitC h 27 1 4 (by decide))⟩,⟨⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(prev h 34 4 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(prev h 18 5 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(prev h 6 3 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(inc h 30 5 (by decide))⟩,(up h 120 [119, 118, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(prev h 24 3 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(prev h 37 6 (by decide))⟩,(up h 126 [125, 122, 62] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x19a2b446885) (leaf 0x143856))) (.fork (.fork (leaf 0x18220420821) (leaf 0xe35bf24e)) (leaf 0x1131c5))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xb7d68236)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x10be10266)) (leaf 0x1ea394718a5)))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x19231c24847)) (.fork (leaf 0x1b22844c889) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xb215429815) (leaf 0xf7de83ce)) (leaf 0x1f23646a8c9))) (.fork (.fork (.fork (leaf 0x16210418829) (leaf 0xd0d9a244)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xfa1ec3a86d) (leaf 0x126645274)) (leaf 0x1181f5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1aa2d44e895) (leaf 0x157ea854e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x12b826)) (leaf 0x1e2384688cd))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xc2d7e23c)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x11762726c)) (leaf 0x1fe3c4778af)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fa3ec5e8bb)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x2bb))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x1025fd260)) (leaf 0x10e1dd))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xd9dac356)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x14624c42883) (leaf 0x13165b27a)) (leaf 0x1fa3ec5d87b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(inc h 14 5 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 2 2 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(inc h 26 2 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 20 4 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 88] (by decide)),(inc h 9 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 62 [61, 58, 54] (by decide)),(inc h 33 6 (by decide))⟩,(bitC h 57 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 29 4 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [93, 94, 125, 126] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 23 4 (by decide))⟩,(bitC h 45 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(prev h 11 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 65 [66, 73, 81] (by decide)),(inc h 36 7 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x54028)) (.fork (leaf 0x1a62cc4d893) (leaf 0x1468dc))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0xe8dca252)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0xbcd722e2)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x11161b268)) (leaf 0x1e23b4758cd)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x17a2d44e895)) (.fork (leaf 0x17626c4981b) (leaf 0x1568fc))) (.fork (.fork (leaf 0xc216424819) (leaf 0xfc5f125c)) (leaf 0x1c23746d8cd))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0xd55a3344)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13c8c8)) (leaf 0x1f23dc7a8d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0xda1341680d)) (.fork (leaf 0x16e27c4b817) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xf3de0258)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xc9d8c240)) (leaf 0x17a2e45a895)) (.fork (.fork (leaf 0xf21d434859) (leaf 0x11f637270)) (leaf 0x400788ee1d834058070)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xb255d2b8)) (leaf 0x1151a1)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x10760740c)) (leaf 0x1c237c6e8d1))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xde5b524c)) (leaf 0x1822f45c8a1)) (.fork (.fork (leaf 0x14e25c47887) (leaf 0x13866927e)) (leaf 0x2023fc7d8f7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(filled h 19 (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 16 2 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(prev h 3 5 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 27 6 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(inc h 21 6 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(prev h 10 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 124 [123, 122, 108] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 19 3 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 7 3 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨⟨(up h 60 [58, 52, 44] (by decide)),(inc h 31 6 (by decide))⟩,(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(prev h 0 5 (by decide))⟩,(bitC h 15 1 4 (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(prev h 24 7 (by decide))⟩,(up h 112 [111, 110, 104] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 13 2 (by decide))⟩,(up h 96 [94, 92, 80] (by decide))⟩,⟨⟨(up h 67 [71, 75, 83] (by decide)),(inc h 38 7 (by decide))⟩,(up h 127 [128, 125, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1fe3bc6f87f)) (.fork (leaf 0x15a24446885) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x12789e)) (leaf 0x1ca33462885))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xb6d662ca)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x10ae0e264)) (leaf 0x1ca38c51863)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x1422741081d)) (.fork (leaf 0x1422644a819) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1a615429813) (leaf 0xf6de625a)) (leaf 0x1f23646b8c9))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xcf597242)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x10617b) (leaf 0x124e42274)) (leaf 0x3e83f07a8f21c83505a074))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0xf3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xeddd4254)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0x11e80c)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0x11562326a)) (leaf 0x1e23bc7586f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1f23d45c8b5)) (.fork (leaf 0x1ba2744a81d) (leaf 0x2b3))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x130830)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xd8daa352)) (leaf 0x1fa3045e8ad)) (.fork (.fork (leaf 0x14621c42883) (leaf 0x13065927a)) (leaf 0x4007c8f61e83a06c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 127 [119, 111, 63] (by decide))⟩,⟨(up h 70 [72, 66, 86] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(prev h 1 7 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 25 7 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 20 2 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 8 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(bitC h 60 0 2 (by decide)),(inc h 33 3 (by decide))⟩,(low h 122 [121, 126, 114, 106, 90, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 17 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(inc h 28 7 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [90, 92, 122, 124] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(prev h 11 5 (by decide))⟩,(up h 94 [96, 86, 126] (by decide))⟩,⟨⟨(up h 65 [66, 67, 81] (by decide)),(inc h 36 5 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x2023e4708c1)) (.fork (leaf 0x1a626c4b893) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x18a13422805) (leaf 0xe7dc8250)) (leaf 0x1131cb))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0xbbd70238)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x10f617268)) (leaf 0x1f63bc758e3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x13225444885)) (.fork (leaf 0x1b62744d81b) (leaf 0x15587a))) (.fork (.fork (leaf 0xb215c24819) (leaf 0xfb5ef25c)) (leaf 0x1f63746d8d3))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xd45a1340)) (leaf 0x17a2ec5589b)) (.fork (.fork (leaf 0x1fe2043f86f) (leaf 0x129e4c496)) (leaf 0x112a23))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1322240c809)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xf25dd3b8)) (leaf 0x1ba354698c5))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0xc8589310)) (leaf 0x16e2cc51833)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x1388c0)) (leaf 0x1e23b4748d1)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xb0559232)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x106605408)) (leaf 0x1101df))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xdd5b324a)) (leaf 0x1822fc5e8b1)) (.fork (.fork (leaf 0x3104a08c11021441004) (leaf 0x13f8ce)) (leaf 0x1fa3d45e87d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 15 7 (by decide))⟩,(bitC h 36 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(inc h 3 3 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 27 2 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(inc h 21 4 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(prev h 10 3 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩,⟨⟨(up h 63 [64, 55, 127] (by decide)),(prev h 34 6 (by decide))⟩,(conC h 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 18 7 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [91, 81, 25] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 120 [118, 116, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 0 1 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(prev h 24 5 (by decide))⟩,(bitC h 46 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 12 7 (by decide))⟩,(up h 96 [95, 94, 88] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 126 [122, 94, 62] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1101201401802002802) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x12223c4580f) (leaf 0x146685286))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1288a0)) (leaf 0x19231c43847))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xb956b2d4)) (leaf 0x1131a7)) (.fork (.fork (leaf 0x2d03a03c0700d219832048) (leaf 0x10ce12422)) (leaf 0x1ee3bc738e3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x1ae34c2b853)) (.fork (leaf 0x17226444819) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xf8dea3d2)) (leaf 0x1c236464859))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0xd259d244)) (leaf 0x1f23045c8b5)) (.fork (.fork (leaf 0x1021f43a85d) (leaf 0x13b846)) (leaf 0x1fe3e47b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x114195) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1961342580b) (leaf 0xf05d93b0)) (leaf 0x1e238468891))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0xc458123c)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x13783e)) (leaf 0x114a27)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1e23b4688cd)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x131832)) (leaf 0x1fe3846f8d7))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xdb5af24a)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x18a22442883) (leaf 0x13365f27c)) (leaf 0x3f43f87d8f21d43685d07a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 34] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 71 [72, 69, 7] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(prev h 2 5 (by decide))⟩,(bitC h 18 1 3 (by decide))⟩,⟨⟨(low h 52 [51, 50, 56, 60, 36, 116] (by decide)),(prev h 26 4 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 76 [68, 92, 12] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 20 6 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(inc h 9 6 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨⟨(up h 62 [64, 58, 46] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(prev h 18 3 (by decide))⟩,(up h 104 [112, 120, 72] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(inc h 5 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 30 0 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 66 [65, 68, 98] (by decide)),(inc h 37 4 (by decide))⟩,(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x5d03a)) (.fork (leaf 0x13225449885) (leaf 0x14785e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xeadce252)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x11d88a)) (leaf 0x17a2c45688d)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x11361f26a)) (leaf 0x1fa3c4768cd)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x1822f45089d)) (.fork (leaf 0x1422744d88d) (leaf 0x1578fe))) (.fork (.fork (leaf 0x104159) (leaf 0x12f82e)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xd65a5348)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x1021fc3e841) (leaf 0x12ce524a2)) (leaf 0x1f23d4748b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x19e23c2780f)) (.fork (leaf 0x1b22644b895) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xf4de2258)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xcbd90240)) (leaf 0x1ea2e45a835)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x139842)) (leaf 0x1fa3e47a8e5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x11a884)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x108e0a264)) (leaf 0x1c237c688a1))) (.fork (.fork (.fork (leaf 0x10413f) (leaf 0xdf5b736c)) (leaf 0x1822e458841)) (.fork (.fork (leaf 0x19224444885) (leaf 0x13ae6e280)) (leaf 0x1fe3ec7787f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 16 6 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 28 3 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(cycle h [78, 80, 94, 96] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(pinD h 22 0 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 64 [63, 62, 32] (by decide)),(prev h 35 5 (by decide))⟩,(up h 124 [122, 116, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 19 5 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 7 7 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 25 3 (by decide))⟩,(up h 112 [111, 104, 80] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 1 (by decide)),(prev h 13 4 (by decide))⟩,(up h 96 [92, 88, 32] (by decide))⟩,⟨⟨(up h 68 [66, 72, 100] (by decide)),(inc h 39 5 (by decide))⟩,(up h 127 [125, 119, 63] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1fe3dc6f87f)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xe0dba372)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0xb5d642c6)) (leaf 0x15a29451885)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x10a60d264)) (leaf 0x400708de1b836068060)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x14226410819)) (.fork (leaf 0x1722844c895) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x12d82a)) (leaf 0x1f23846c8d7))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xce595242)) (leaf 0x1ee2dc53897)) (.fork (.fork (leaf 0x102a03) (leaf 0x13a844)) (leaf 0x1f23d45a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x78070)) (.fork (leaf 0x16a2644a885) (leaf 0x1546a1540))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0xecdd23a2)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0xc0d7a2f2)) (leaf 0x1622bc5588f)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x114e2226a)) (leaf 0x1131ed)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1ba2844e81d) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xffdf825e)) (leaf 0x1fa3846e89d))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xd85a9350)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0x1021e430841) (leaf 0x13d8ca)) (leaf 0x4007c8f61e83605c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 127 [123, 111, 63] (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 13 7 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(prev h 1 5 (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 25 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 76 [74, 80, 92] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 8 5 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(pinD h 33 0 (by decide))⟩,(up h 122 [124, 90, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(filled h 55 (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(prev h 17 3 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(prev h 4 6 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 28 6 (by decide))⟩,(bitC h 53 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 22 6 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(prev h 11 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 64 [60, 48, 32] (by decide)),(pinD h 36 1 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x2023e4788e1)) (.fork (leaf 0x1a625449883) (leaf 0x14585a))) (.fork (.fork (leaf 0x18a12422805) (leaf 0xe75c7250)) (leaf 0x19a32c4584b))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0xbb56f238)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x10e615428)) (leaf 0x1de3b4758e3)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x1021f43c875)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xfadee25c)) (leaf 0x1be3746d8d3))) (.fork (.fork (.fork (leaf 0x10a133) (leaf 0xd3da0246)) (leaf 0x17e2f45d89b)) (.fork (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x12964b494)) (leaf 0x3ec3f87b8f21cc3585b076))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0880f) (leaf 0x11e21c07807)) (.fork (leaf 0x13225c49817) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xda1342580d) (leaf 0xf1ddc3b6)) (leaf 0x1b634c49853))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xc758730c)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x11c63126e)) (leaf 0x1e23bc748b1)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x119802)) (leaf 0x1c23045089d)) (.fork (.fork (leaf 0x2b83703005d0b41502601c) (leaf 0x105e04406)) (leaf 0x1fe37c6b85f))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xdcdb224a)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0x3105209411021441004) (leaf 0x134e624c2)) (leaf 0x1fa3ec5e87d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 15 6 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(inc h 3 2 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(prev h 26 7 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 21 3 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 4 (by decide)),(inc h 10 2 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(prev h 34 5 (by decide))⟩,(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 71] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(prev h 18 6 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(inc h 30 7 (by decide))⟩,(up h 120 [119, 116, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨⟨(low h 46 [45, 48, 42, 38, 14, 110] (by decide)),(prev h 24 4 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(prev h 37 7 (by decide))⟩,(up h 126 [125, 94, 62] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x19a2b44e88d) (leaf 0x145683286))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xe45c124e)) (leaf 0x1ae32463847))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xb85692d0)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x10c611420)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x19a32c2684b)) (.fork (leaf 0x1722844c819) (leaf 0x1528f4))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf85e93d0)) (leaf 0x1f23846c8c9))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xd1d9c244)) (leaf 0x1f23045c8b7)) (.fork (.fork (leaf 0x1fa1f43d875) (leaf 0x126e46274)) (leaf 0x1fe3e47b8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x3283505a09c13025442014) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xefdd8256)) (leaf 0x1e2384688c9))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0xc3d8023c)) (leaf 0x360300588ae1582a048030)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x11862926c)) (leaf 0x3dc3f8778ea1cc3385706e)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1f23a46c8c9)) (.fork (leaf 0x14227c4b88f) (leaf 0x2bf))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x1035ff260)) (leaf 0x1fe3846f8db))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x12589a)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0x14621441803) (leaf 0x13e84c)) (leaf 0x1fe3ec6d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 14 7 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(prev h 2 3 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(prev h 26 3 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 76 [80, 92, 12] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 20 5 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨⟨(up h 62 [61, 58, 126] (by decide)),(inc h 33 7 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(low h 74 [76, 78, 66, 90, 106, 10] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 18 2 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(inc h 5 5 (by decide))⟩,(low h 88 [87, 86, 84, 96, 72, 24] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(inc h 29 6 (by decide))⟩,(low h 119 [117, 115, 127, 103, 87, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 23 6 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(up h 65 [66, 81, 1] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x5a034)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x15069928c))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0xe9dcc252)) (leaf 0x1ba3346284d))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xbdd742e6)) (leaf 0x1da2f4568ab)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x13583a)) (leaf 0x1e23b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0x1f23645c899)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1b216424819) (leaf 0xfcdf225c)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xd5da4346)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0x1021fc3e879) (leaf 0x12c6514a0)) (leaf 0x1f23dc6c8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xf45e1258)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xcad8e240)) (leaf 0x1722d452835)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x11fe38270)) (leaf 0x400788ee1d83a058070)))) (.fork (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0xb355f2bc)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x1328b4)) (leaf 0x1c237c6c8d1))) (.fork (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0xdedb636a)) (leaf 0x1822f458841)) (.fork (.fork (leaf 0x19222443885) (leaf 0x1408d0)) (leaf 0x1fe3ec7b8df))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(inc h 16 4 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(prev h 3 7 (by decide))⟩,(up h 86 [85, 94, 118] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(cycle h [76, 92, 108, 124] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(inc h 21 7 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 64 [63, 62, 60] (by decide)),(prev h 35 4 (by decide))⟩,(up h 124 [123, 108, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 19 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 7 5 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 31 7 (by decide))⟩,(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(prev h 0 7 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 112 [111, 108, 104] (by decide))⟩⟩,⟨⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(prev h 13 3 (by decide))⟩,(up h 96 [94, 88, 32] (by decide))⟩,⟨⟨(up h 68 [67, 66, 100] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 127 [125, 123, 111] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2041081101201401802003) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x19a27446885) (leaf 0x14267d284))) (.fork (.fork (leaf 0x10210418821) (leaf 0xe25bd24e)) (leaf 0x1ca35462885))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x11b886)) (leaf 0x15a29442825)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x133836)) (leaf 0x1d2394718a5)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1021fc2083f)) (.fork (leaf 0x1b22644a819) (leaf 0x151872))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0xf75e73cc)) (leaf 0x1c23646a8c9))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x122894)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1021f43d875) (leaf 0x125e44274)) (leaf 0x1141f5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x7e07c)) (.fork (leaf 0x1aa2744a885) (leaf 0x1576a754c))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0xee5d53a8)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xc1d7c23c)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x13683c)) (leaf 0x1e23bc7386f)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x1ba2744681d) (leaf 0x2b7))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1015fb260)) (leaf 0x1fa3744e85d))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0xd95ab354)) (leaf 0x3783f0600bd1742d04e03c)) (.fork (.fork (leaf 0x12622c42883) (leaf 0x130e5a27a)) (leaf 0x1fe3f47d8db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(low h 1 [2, 3, 5, 9, 17, 33] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [106, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(cycle h [31, 32, 63, 64] (by decide))⟩,⟨(up h 76 [74, 108, 12] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(prev h 20 3 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 62 [61, 64, 58] (by decide)),(inc h 33 5 (by decide))⟩,(bitC h 57 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(filled h 61 (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(prev h 47 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(prev h 17 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 5 1 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 23 2 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(prev h 11 6 (by decide))⟩,(low h 94 [93, 96, 90, 78, 126, 30] (by decide))⟩,⟨⟨(up h 65 [66, 69, 73] (by decide)),(inc h 36 6 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x42004)) (.fork (leaf 0x1a62cc4b893) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x129822)) (leaf 0x19a32c6284d))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xbc571238)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x110619268)) (leaf 0x1de3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x19a31446885)) (.fork (leaf 0x17627c4d81b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xfbdf025c)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0xd4da2342)) (leaf 0x1f62f45d89b)) (.fork (.fork (leaf 0xfe1ec3783f) (leaf 0x12a64d498)) (leaf 0x1161f7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x11e22c0780b)) (.fork (leaf 0x1ae2644b817) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x12c8a8)) (leaf 0x1ba35469895))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x120890)) (leaf 0x17a2d459895)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x11e635270)) (leaf 0x400788ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0xb155b2b4)) (leaf 0x1c230450899)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x106e0640a)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0x12681c)) (leaf 0x1822fc50841)) (.fork (.fork (leaf 0x12e23c44887) (leaf 0x13766727e)) (leaf 0x1fa3b46e87d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 3 4 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 27 4 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 21 5 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(prev h 10 4 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨⟨(up h 63 [61, 55, 31] (by decide)),(prev h 34 7 (by decide))⟩,(bitC h 58 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 31 4 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(prev h 0 3 (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(prev h 24 6 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨⟨(up h 67 [68, 71, 75] (by decide)),(inc h 38 5 (by decide))⟩,(up h 126 [118, 110, 62] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x2023fc788e1)) (.fork (leaf 0x1622844888f) (leaf 0x1448d8))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xe5dc4250)) (leaf 0x3a06c0c918c31044048))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0xba56d2d8)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x10d613424)) (leaf 0x1f23c4748e7)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x1c237c3085f)) (.fork (leaf 0x13e2744d893) (leaf 0x1538f6))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xf95eb3d4)) (leaf 0x1f23846c859))) (.fork (.fork (.fork (leaf 0x101133) (leaf 0xd2d9e244)) (leaf 0x1f23045c899)) (.fork (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x128649276)) (leaf 0x1f23dc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x10a20c02803)) (.fork (leaf 0x117195) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xf0dda3b2)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0xc4d82302)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x2e83d03c0750e41902a034) (leaf 0x11a62d26e)) (leaf 0x2023c4778ed)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x2023fc708df)) (leaf 0x1c23045089f)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x104e02262)) (leaf 0x1fe3846f8cf))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xdbdb024a)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x18a29444885) (leaf 0x133e604be)) (leaf 0x10f1fb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 15 3 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(prev h 2 7 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(prev h 26 5 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(cycle h [47, 48, 111, 112] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 20 7 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 0 (by decide)),(inc h 9 7 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(inc h 34 3 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(prev h 18 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(low h 58 [57, 60, 50, 42, 26, 122] (by decide)),(inc h 30 3 (by decide))⟩,(up h 120 [119, 118, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩,(up h 80 [79, 96, 112] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 24 2 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(up h 66 [68, 82, 98] (by decide)),(prev h 37 5 (by decide))⟩,(bitC h 60 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x43)) (.fork (leaf 0x13a25449885) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1921a42c849) (leaf 0x12a824)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xbed7623a)) (leaf 0x1da2f4568a5)) (.fork (.fork (leaf 0x1da1f43682d) (leaf 0x113e2026a)) (leaf 0x1fa3c47686d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fa3745e89d)) (.fork (leaf 0x17a2744d81d) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xfddf425e)) (leaf 0x1fa3846e8d5))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xd75a7248)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0x1021fc30841) (leaf 0x12d6534a4)) (leaf 0x1f23a46c8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x420740c815)) (.fork (leaf 0x1422644b819) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xf55e3258)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x121892)) (leaf 0x1ea2f45a835)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x121e3c272)) (leaf 0x1fa3e47a875)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xb4561234)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x10960b264)) (leaf 0x400708de1b034050060))) (.fork (.fork (.fork (leaf 0x10813f) (leaf 0xdfdb836e)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0x13222442809) (leaf 0x13be70280)) (leaf 0x1fe3ec6f87f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 100] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 4 2 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩,⟨⟨(up h 54 [62, 22, 118] (by decide)),(inc h 28 4 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [78, 94, 110, 126] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 22 2 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 11 2 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 64 [63, 48, 32] (by decide)),(prev h 35 6 (by decide))⟩,(up h 124 [116, 108, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 76 [75, 80, 12] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 19 6 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(inc h 32 4 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 1 2 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 25 4 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 3 (by decide)),(prev h 13 5 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(up h 68 [66, 76, 4] (by decide)),(inc h 39 7 (by decide))⟩,(up h 127 [125, 111, 63] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20bc20a88349c7338f471c8a3c9c7b28bc7058a309c7338e471b8e33145628647218e3d139a26d44db89a3132e02ac4c64e3d9c6a38e47158e2f19d638cc7148a2b1c8628b450a8e411402279c71e895312ca38fc4ba89851331390e50d8a19110e26f2720ca1b143227bc44589f09c7f38ac7178ceb1c52286c50c89e713d227544eb89c9136638f44a9896512ea26144ca898d131e034c25c88309c7b275c4ea8a1b1432252c4a680d5097620c271cce351c72285a71aca091c06282a71cce391c6638dc5028a0713de27c471a8997136e338c4f38e3b93aa22244eb4ce399c6273271ac9f113de2634441898e9c6f38cc71b899c9c6738cc71489869c6738cc67589769c6738bc71989669c7338ac71c4e2f9c5638bc4aa4e2b9c5638b44a04e2b9c5637f4713892b125a2484491891311fe23e443188fa9c7338e47178e331c6e38a467589ed19c627344f589d713aa25544b38977130e26744db8997133226344c7898512ea25944a9894b129a035c25e883099c738dc7158e2d1c5e38cc6758e291ace338c718899b125626d44a089cf12aa26c44b3899712ee261a71bce371c52262271bce3719d625e271bce331c6e25a2719ce2f1c662562717ce2f1c5a250a717ce2b1c5e24c2715cdfd1c5624526fec90d1bfa243a718ce31137938e671c8e2919d638dc7198e2d1c5e27444e989bd1ace26d4671899b131225e44b48959128624bc718c92110d6248a671c9bd131a22044c74d67937a268c44289a49c7338e47198e371c5233ac7168e2b137226ec4d189a51ace250c4ac896912f226244cd899d131a261c4bb896712aa25046718915125602b44904ce3921a338c4874d679c5e38ac4978931124624546b3890e9c7338e47148ceb1c6e38cc7168e2f1c56389c4cf89a1131a26244bc896912ae25644a58943125e24c44908917002623e447f4e339c5a38cc4a24e2d927237fc49d4e399c5238e44c54e2992fa38244bf4e3999d638e44bd4ceb92da38044b74e399c6e38e44b54e379c6e38cc4ad895d1296251449c8ceb127538e671c8e3712bd38e671c8e29129138e671c8e2d126d38e671c8e31123d38e671c8e35121538e666b8cd511ed38de7148e33128d38a67168e29126938b67188e2d123938c671a8e31121138d666a8cd311e938ce7148e2f126538a67168e29123538b67188e2d120d38c66698cd111e538be7148e2b123138a67168e29120938b66688ccf11e138ae7148e27120538a66678ccd11dd389e6668ccb11d9388e7118c929c4b3244711c849191d386670c8b849c4338645c14e1f9c322e0270ece1916fd386e5be8e19907e2dea70bc009114a002a70ac0091146002a709c0091142002a708c005113a001a707c0051136001a706c0051132001a705c009111a002a704c00510fa001a703c00110f6000a702c00110f2000a701c00110ee000a700c00110ea000a6ffc00110de000a6fec00110ce000a6fdc84b108221726fcc849107e216a6fbc841109621626fac83f1092215a6f9c731001537c6397800a9bdf1cb40054ded8e56002a6f5c729001537a6393800a9bcf1c740054de58e36002a6f1c7190015378638a800a9bbf1c4c0054ddd8e22002a6edc70f00153766005870d0011375e005870b0011375635880069ba71abc0034dd18d5a001a6e7c6ab000d373635480069b971a9c0034dc98d06001a6e3c681000d371633f80069b8719f40034dc18cf6001a6dfc679000d36f633a80069b7719cc0034db98ce2001a6dbc66f000d36d633680069b6719ac0034db18cd2001a6d7c0070cce00126d6c0070cca00126d5c0070cc600126d4c0070cc200126d3c0070cbe00126d2c6470005368e2a480029b43151c0014d9f8a06002a6cec5010015366e27f800a9b3313f40054d9789f6002a6cac4f90015364e27b800a9b2313d40054d8f89b2000a6c6c4d70005362e26a80029b1310d40034d878866001a6c2c431000d360e21780069b0310b40034d7f8856001a6bec429000d35ee21380069af310940034d778846001a6bac41f000535ce001841d000135c6001841b000135be20280029adb100c0014d6b87e6000a6b4c3f10005359e1f780029acb0cac0044d63865200226b0c3270011357e19280089abb0c8c0044d5b864200226acc31f0011355e18680089aab0c2c0044d53861200226a8c3070011353e18180089a9b0c040044d4b85fe00226a4c00905fa002a6a3c00905f6002a6a2c00905f2002a6a1c2c90009350616380049a7f0b140024d3d8586001269dc2c1000934e615f80049a6f0af40024d3585420012699c29f000934c614e80049a5f0a6c0024d2d85320012695c295000934a614980049a4f001414880069a4b001414780069a47001414680069a43001414580069a3f001414480069a3b06140004d1b8306000268cc1810001345e0bf80009a2b043c0044d13821a0022688c10b0011343e08480089a1b03bc0004d0b81da0002684c0eb0001341e07480009a0b01e40024d0380ee0012680c075000933fe039800499fb01c40024cfb80de001267cc00100da000a67bc00100d6000a67ac00100d2000a679c00100ce000a678c047000133be022800099db010c0004ceb80820002674c03f0001339e01e800099cb00ec0004ce3804a0002670c0230001337e010800099bb007c0004cdb803a) (q (ReplayFast.packedGroup 6 0xa1c7ca500d866e37e2805c8370372398c1ad81971be940068008850a01305ec4398178a00f0acc802c0370171400e1f1882ea0031e647fb4fff90a23e7c7fb4ffd8fe2213a785c7251e1621327fdce2d1c893fe63bb88469fd320c402a8fe89fef20544284ff5906e045c7e54ff3970e18345c44ff197362e74117823910a53fbe0c388529fcb3f947ef4fed88ca11ac6fb4feb80ae3fa60478f809fcf205c4284fe5908a22bc3214fe38ee6211a7f0c8470aa63eaa7efc63f10893f7640888509e533e04047882e9a5320c47068d291e52038a7edc83100fe3f6606480e29faf22ec2fe4fd58cae1bf27e9c84504f2219413d4fd18baa20ea7e7c8390b2222d42c44fcd8a5e147c41a818b02f13f2e0de88369f933ae41ba8ef89f8f213434e8ed30f8d3f163a086530ee53f0e09e812f1bf13f0639e87431f7f0e8c4274fbd83e607d441e85d910713eee02f80dc9f73213440c87970f953ede3808dbf0df93ed609a813b10a53ece41880df10fe03827d8c82f07da22b41f24f9f9f3e1e9441c4faf8ef2230c3b84fad9062015c06f4fab908e3dcc3b887730e3e3ea639a8dfa9f4f194c32e8fa584ea21127c5cebd06763e2c3b74fa384ee21127d0c7c910993e7e769836710993e7607288309f37196414288429f3321343528f829f2f1f044264f958caa21127c9c0bb10c202fa727c8350232393a7c8c54f0aaa20d4419811902e53e3e422822904e93e3617282d705be1bf47c5c65310893ae61a88eb910993e2611182749f0f1a3c3428df69f0b20d40b9817b1a2235746fc4f83909a1c8c3e04f8181ba20c27bfc08500f637d27bec3c1108e1cf44274f7b850a207c3b84f798482210a7bbc3c104293dd619d83a29ee71d343a48dfa9ee31bf437f86c10db637da7b7c1e110713db637e88df0e093dae3a7874b1bf53da63928f649ecf04744194f6582b220ca7b1c6a51ec30adc4214f5f83be20e2791cf2310653d7642688191cb1395e426881b1cad3d6e00c882e9ea73d4c60b4f519ea231927accf5318313d5e7a98c1a9eab3d446334f539826383c60a4f5198c238546314efd8a4a3bf27a7c1ed107207b40f9883b0ab6163a78acf1518553d3678a8c2c9e973c546174f4998760bac61e4f479e0239727a2c77d0efe3d0e0dc88369e830dfc1d14f3f9066062c72e4f3d9c260c1279dc1e510713ce636786cd109e0b844224f37906e0d3c0dc4f358492210a799c36d03453cc60ad88329e5f12a441d4f2d873e213a795c24710853ca625984b71bed3c9e12288429e4b0ac41558df49e471c940ad4f219d761f046f187211bf53c7e15682a71be93c761d2884e9e371df43c38f198742213a736c83b1072159c7364f178d6a1afc6fb4f15984e38446144f1386ae3c463c488369d8714bc7614f0f907a041410a4d59906a35646af81789e1b20d46ad8d6302f13c2e18c88329e131f1c4264f07905e022409380149e0b1b746fb4f038d761b2c6fb4f01831e20ca6d1c851102a204c6d18da510a93bfe40988509dfb147c6fd4efb9c92111c22180dd00aa20ba77cc7c511ca1f0277bc81b0d3a1f1a777ce130e6e3bba77ac851101e374c40a4ef39aaa37e2778c6930d1637da777c60b0e2d3bb641983171dd700dc0ab4ee98ee2211a773cd771bed3b9641c85910b16157c6e2cdc51bed3b8e2e688349dc31b5c6fb4edf9072157428985909dbb020c4184edb88e2163a76cc5210a5237ea76bc3eb105d3b5636b86b70e053b4e3d0879b10720da44284ed18b3620cc41b81171d9f020c0dc4ecd87021f644284ecb82860c440ae4ec98d3e1a7434b80b91d8f00dc4214ec580be2112761c53302c637ec70a8df89d83211c3a6871f0eed3afe0dd88369d7b0cfc3a188349d7721343e388e10f893ae63c3835d106d3ade6648cd89d6b331c66c4e4d9c9a2fca759ce4d17e13ac67268bee9d5f39345f64ce399c62b22756cce3158d3aae6718ac49d53338c5614ea799c62b02752cce3157d38e671c8a509c7b38f451d4ea39c7a28e2750ce3d146d3a7e71e8a349d3b38f45194e359c6a285274dce3514253a6671a8a109d2f38d45074e959c6a283271bce3714053a4e71b8a009c6738cc4f24e919c66278a717ce2f135d3a3e71789ac9c97392c4c94e8d9c962642714ce2913053a2e714898099d733ac4b94e8999d625c2715ce2b12c5391672289509d0f39144a74e2d9c5a24fa742ce2d127937f66fe89129d0737f44884e279c4e2402740ce2711fd39fe66588ea9cfb212c3ed4e7b90961e9a73cc84b0f1539de42086289ceb21043084e7390920e12738c84906bd39be424819c9cdb21240cd4e6b907e003a734c83f0019399e6db86b31bed399637e86ff1b6e23746fb4e63837e20da730c1e31071397e42386570ee139760af88329cb7192c3a887789cb321342cc8e578f321f0a72ac2171079394e42386530e821dba728c1171c9f062c0b94e4d97d2381c5f54ce39576381455e4e379c6627a471b8ce29c8f027c05088391bea11dc7068df69c6738bc7198e469c6f38cc71b89b69c5f392c71789949c6738bc71989989c9726344c78e49810e20c4228808b105d391e4d989c91396359c4d64e2f9c5e38a44c24e2f9c5e33ac4ba4e2f9c5638bc4b24e2b9c8a38ac4a94e459296253471fce3f1062104420c882f00ba20d271fc05900c2) (ReplayFast.packedGroup 6 0x3d62821d0431ea5425e6039096a133301484c50439806410a84fd09f21114286850909aa147428c84e50b1a16242ba859d0b3208d42d658990b499c7338c8454ead9d5a42aa755ceab21593aa675490ba9d4f3a9c85e5049a0922a947524e9d943a3a7274ac9f31d2938ae7158e4a9d133a247464e2b9c5638a2744ce891d1538ae7158cea9d133a244b08e87124a3a12741ce831cfe23f28a9c69b108545463bf914f9d72213a75bccc11d6e32f465d8cb91d6a33144548cc29ee33b547b84f219e42213286ad0d510693ca620b8f28a09b110c8264ec58e7a3b128a6c5b310793f267858fc89f8b3f144234f779eee20f272dce5b108d3b2e76588329def3bdc426514b8b8a213a8a4ce4908b1451e71f8062a28b3c2c18d4e5f878a397a8a1ce4908ad45060dd88369f5f3ebc4234fd79fae20f289fce11059544f6703827ca277385c1964e059c0a152a89cc545106944de3bc8846a26b17f441e4e039c06136a899c5b1107544c60ba8834a25f090c421512d86ee2132895c80f10a144a64068850a24f005c417512582ba20ca891c157106544862c58838a23f1f0c426511d8f96213288dc583106d44662c48838a22f164c41c51158b2220e2889c58d107137fe6ff8406a223382c282510f9c1210da723c0971c8d443670782a2a2170ecc4285109876a2142883c641108944163108842a207384c38b510187ca20ba73dced31cf543fe0bc8834a1fb05ec41a50fb82e620d287cc21b107943de10c883ca1eb0dec4264ef99df22132879c215107943c610b883ca1df0e9c42750ed89a620c2875c3ed105d43a61f4882ea1cf038441850e581c620c2871c279108943867068296a1bf09ec42250dd81be20c286dc015105d43663ba88469c0338042104de78c3a210a6f8cdf11bcd3b0e0b38ec2a1af06642b38838a1ab049c0b950d390620b7c7d950d1909a1e0c867c7211f41433631e8844a197022401780b8a1930eec1e08851109a1e543e14ecd9d9a20ea863c095013a37d2862ce0d0ced3e7e0f6883b0fa221426cac7510ea621526f3cde71b293b4e7698f9ea187385418750c19c7e104c13a4e399c7229a26fecdfd125142fe6fe8926a093412456750bda0922b4285dd04915a542e65948b2ca16f2ca459750b596522caa859cb4f16a142c65a78b52a08f411c5af50afa08e2d82821d043181941168228c34a083410462e503fa07e31b281ed03d18e940868108c98a03b4074650503ba07632ba856d04915a942ae8248ad6a1532ca459850a796522cca852cb291669428e5a78b54a1432d3c5ab509f969e2d6284ed04716c5426e8238b64a133410c6075097a086304284ad045186d424e8228c38a123410462f508fa07e31ba846d03d18ed422e8248ad8a113411c5b35087a07632c271ece3d149942168108c9aa107407465150819c7a293a83fce3914d541f629585231bf541ee08981211bf13b4e1b28ed3109941e6426869d0b321f1a83bc345069237e2762c8350e7e1cec7628172a0eb0f441e58854a0e700dc01c861ca0e320d402f833b02e541b641980af20d941be41980c120db07240af506b9d720d3c3e04dc1906e06e479b8eb90f8136fe4288dbf1b82204a82dc3791099417628885091bf53c2e7858846a0cf419c82e883120b61a7434f80f9200a20ca834c18b1065419e41b85bf107541963cc8fa0a0c71dbc4234f29906238fc2098f28a09b20dc7248441209a06e2828ce3f081a41444175061811a37d282fc177106941762e2883a9b2b36546fd505b87220e5c42682b51c6e20ca82cc3ad10a23a4c7ff50579ac637e282ac0830171414e329884500ae41463298fa704462112827c4a3094e37da826c127105d412e1f3882e9d2707bc2f388389c6f213418b83769d03154c4234fd3908a0b3c7e98e278496094c4294e2d87fe20cc08b8e2c9c87139c27582149c6b3c2c4198e2d8316055a722c8311fb6038c720c0cd1be938c671889c49c7338e471ece3d1c8238bc7258e2919d638ac7228e2d1bfa249c4908e35144e286474780af134539067208e331c6a289c72189c49c8338d45148e9b144e39044fe4e319c62359c74789c69c6338c46fe89271c5a39147158ceb1c52392c6b389a89bfb37f47138e7f11d2239c74088f910be23ea71ace351c6e3a444eb89d51d2627bc44489f0a093211c8248835159a154c565504995963c0456650479076411c4288b5d0bc22d6a823cb5d1f7a2d6a821cc091c1a302a822d045108a410c42786c31865410e821883118620b946195045a08620c461982e31861410e6198f391861410662c8e1318b540fe63588471e1631a281ecc711c2e31ca81dc83b2076213c6568ecd195540ee6558cad20371f4c41d5021992a4084426901b109e3c4c64b5021992a325c80d877f109d407664e8c9f203a3e7e7cf8850a03b4074810884c9b8f1f0c6e3861ea07306e441b5037887637da80bc05f202d409675c9024a06b211c3918778a067050409b8852a0632e1c3008b88a05f2e6c5ce861b0c2a2152816c02d02ad40ae04c809b10a540a63cc8f08a04f163c41c50258fd20e7a811ce111bed408664e8365193d407e65d8cbea03b32747698c9ea037325475c8c96a00b020c8025019826204b44295017867605da80ac23510a5404e419811706b240467e1815ca01f04cc0a18df89f2b))) (q (q (ReplayFast.packedGroup 6 0x3dba7cacf950502418c3918842a3b31c8c7ae4d979b2e44828ebcec321fd3fbe78581171f6a3c8c892802b1fdd3d7e7e18f5ea3ab20bc82588af21d5474e3cc9026a3a317fc6f351cf832a398a8e6c837106201fc8728d032281472e0ca8fcaa3931e6441c5037889240da8e3c5b5107547167b99136a38741d47b951c1a006441c88083f51ade21528dfc7331bf546e661d91b9187946f608b90fa9bc73e5c6f18f08a33737ec7b9919aa35f21343518f82a3371e547fb51b98dce46e27a5c117038133ae18a83131bf140f66418755190137f68478dfd1d2e3a84524903d1d3a29dc8b18ea719d63a8c5258a6114fa38f474d8a6714fe3a1c54c909522aa3d2c54a909315de2bac8cd8b0716062bfc85790a72152467c845909d213642cc8ac91ae9c0b1e0c3908eeea35f411c70f8e1d17262e3c5c68ba9174a2e845de8bb9176a42ec5e88bcd235d36666cc83d11b3a0f2c83a8d951c0946ee46d8ee8a06737c47e751a590861a8c42185ff0e460ff48d25019a03240cc6fc51b98dca37da8dbc4631bed46ce5d58ba722ba46ca8dac71f0f2a3e8282ec05500be2114417873320b946ce5de91b197722f3c5e591afa15a46b68558bfd17f646ae8b08e8d189a3a928d3d1a7106546a605b9122a34f3f0c89251a58ca2379a7a3cf0110663d1c4369124a3471bfc6e18e64a3430ad434f884ca16f2e2c5cf4e1b97162e8a744ce891c3542268448e1a9e9b3d3485b519f95f642da85acf4d2169467657d90b49ea33d445705049a0922b828cdcf5115cd38ae5398a8ca07f40fc549516394e62a4a74fce9f14b140865228a589d3b291452f4e959d2a3a72744ce891e2b3c547a6cf4d1e973d2c7a8cf511eab3d5481fd03f211f423c74fce9f207b40f471890209bfb37f48b150bfa17e38aa714d0bf1c5138be85f8e2ea11b42fc8465199a17e458a744d0bf1d113c5685f8f149e9b42fc7a64f4ba17e3d2a7a8d0bf1ea13d5685f8f54a07f42fc81f508fa17e423a74fd0bf1d3d40f685f903ca04342fc8104ffba17e3fea842d0bf210938c685f8e30a2cb42fc8b24e8fa17e3a3a8cbc5e90f25465637786eca3271bbc36a51918dde11728c7c6ef09e546363ad8758a3171d6c31551898eb6184a8c3c75b0a3546163ad8746a3071eac3c651818fc21f7a8bfc203071945f610182e8a2f70bd4068517985ea02a28bbc34d063945d61a6816aa2e70d340a45171869a00428b7c34d00c945b61a68342a2d70db40a35169871206828b3c7dd0f5138ce1c3819e9c5f38bc719508d9c5e42328b1ce2f13bd459671791649d1f3a3c8b14e299d1e38a27fdcffb13b5421684289da9c5738ac4ed51659ff627828b1d08513c138a671589e09c6338ac7185087a10e32da711cc871c4542468488c7e9d4b3a9463f5097a12e38a285ed0bd1c51458684b8c44a2bf42f46224e4d97aa393285dcbd5217545765e990baa2b72ebc5e05159975a2f028abcbaf1785386670c8b98a13f38645cb508ba1162e5a852d0a5213d42be85290ae9ea73d4c857515595e62c2a73fcaf116153a165788b0c99c72a746714e87953e338a822ca9f208941fe83f8a849c7338e45414e9ba0fe2a0a719ce331d353a467488e9aa11b38cc8464ceb9d2242327fdcffb138138ae71589c0a10b38ac8424e8b997232fa741c8f91d05420e47c90829c9723ec8415041a08231f284cd0991c9538a684c8c469d1b42646205043a08630fa725d043188538ae71589a89c5f38ac7174ffb9c563fea843cca9210d40ee653903a9c4732347114e2599163892848cc5321213a966289090a12f300484b50bd97fe425a726cbe71c9942ee5f28e4c9d672f8c75950ad97c23aca758cbdf1d6142ae5ee8eb09d5f2f6c7574e1996f23862845cb771c3138865ba8e20a08f2dcc7104e1f96e2387a70ecb6f1c39386e5b68e1aa13f2d3484f50af9696427a850cb49214142765a390a0a1472d14851509b9686428a858cb41216142ce59f90b09d133a248595089967642ca744ce891679429659390a49ea72c9485250a79646429a7accb21214d42a658f90a89eaf2c7485450b7963642da85ccb19216d3c5678a90b8a16b2c5485c4e899d1242d278acb171d133a2457c4f4d95fa3a267448ade9e973a245714ce3956e338a822cab919c53ab655a8eaca12b2acc7564eab95623aaa849caaf1d553aa65568ea89d4f2aac7544f519ea23a9a824caa71d4d3a2674490489ea32aa4744ce8915153d565478e899d1229c281fca751d133a2452b508f94b63a267448a429d3f3a245234ea3944a3a8a750ca231d4140f681e8e9e9d3b287c74f4e899d123a7281ece8914413a6e4ff8e9aa11b27f474d4e9993f63a6274bc9f91d3140868108e969d2b27d474b4e899d123a52810c9f71d133a244ec4e319d122772717ce2f1c613a3e7478e309d133a244df508593863a2674489a69ff73a244d54dfd9bfa3fea85fd0bf1ff53ad66618eb4a03b331475a4e8391ce3a0a841c8e91d05388e71190829c4b389480e4e239c464212712ce2520414246848908ca083410481e5091a122423a820d041207d42468488f54a08341047a8509198ae4242820cc552081425e84b9092a133426484a5043a086411284bd0971e95426684c8f4ca087410c78a5097a12e309284cd0991845410e8218c20a12f425c7ab5099a132) (ReplayFast.packedGroup 6 0x2bfc5e58ae517723a9c5d28a91173a2e6c30c907ca5a7493c94f80931be94ade62492b6a5a336642f19074a59f2e744498b9aa59b2e1c1158b88a59701f47318cff017d4b2604481271e854b1e0f690f0a58b2b6c86b8adca4072e848b08bb51d4a2f349014f2fa3323cbc4eb52c393ae12a44ea520fa1662a4490790b8a5832b9457f52bf95b6066456e520fa41e2bfa95ec6df1fcd4aee5448ec3150d4ad661d8c3d24970bcc1778df4a573498c94d8c4917562ef485d92b924962f1c95a8bc4a573312494d92b7a4c646ca95ac2591bf14ace4d1809f13494ac62b49118a55f2a4470e8ea721662b9457f90b8a55b2f1c44b8bc4a5573b843804f2fa3323cbc4ea52999fba1d843835221a4424a62954d08307aa3a0a953c8371e263d0c417812320ea3ec2951c7f70e0d4a6694c883a9e2720dc08f8f42a48721142099242a533213c2e188349e4f2e1c3038b88a25f44bc4488f26a443488441992991e26020c41b92a310754a967358e82a54716fc42752a19dc23e1c383529f978e2f1412d824f10a54a7641b81171e853c4e427883d01f23c4c2df883a9e27213c9438837022e3d0c789927710754a6694c8832a5372fdc32e8bf4a53320f4423884f03163b1408b88370b7e20ea94bcee11fb94a565ce82331735432e8658842a52742cc5fd8e1d21562e345e6929197422ed2723c4711c8d4a3e84183d71d054a362678f80a5173e0444480e6a5133e7443890e4a50f1b2436186c71f762112912d2251bf54a160e280c0a5070b3c16d8df4a42300d49085221a44220f407c8831109e171441d5221909e20cc41e922121f2062c41a85c310754a065e38259178949fe2ed8799222949f64d18471134949ee2e28830a44320f4910883b111e213c41985c3107a20d40c590f301f217144185279831620d439e8846a4ef213c4698ffca443213c91088370b7e20ea910d22124a220ea7a2cae916054886419884d244220c4041884f1e8a045c41a85c3107548864198851109e488493b87d11075490e422864f248549de418883d109e1b247fe88c5106a062c08b8ec5108d49d641a805521a946b670d8bbb17a242b485b8bb7179a46b26becd791afa44ca916d23d089e48b2910d221109e170c41d52739c1e37da938d12b0ed21c1a937cba5177149b67cb88cd223940b608f902ca4d700dc79280b8a4d301340298852a4cf012c0288852a4cb170c427526398761b8c61e52619e4a401273ec84f0b8620ea8c0d1811cf9497e0508df4a4bb015c42252178f6e485a92dc795223949667498850a4af11dc8118df4a48b145c9225247a3323a5c7508a49248d33968468ea31496466474b8ea11492298c53d8a9521262ba45818f572136387c5c78ba5174e3fc45c68ce51c3a3a0c8598ffb21723a5457f8e9d15ca29dc5488ea6a4ab009c05d925399c23972763c1170e463b1c71a52518b8a213a927cbc704aa2f1291ec43f089e37da7d2c84524563e944488fa2a45f0f4c7d85237a46e37da910d2211066211c917923ca49b29548078a52a4972e9c5dc8bd1215a2ff48b08ea5189a3a345fd90ab17962f345e38bc5176a09545d08df5173a08ec5cd4d7f9baa35fa924c03719d6448a923ca5d1d3a295474a8585134a42fa922c5131bf5490e2ff90cca453194c76486fca47b20d441e818b109a213c41880f921e643e44478851247a20e42ca8837022e020c7a2883b0fa248a2920cd1b1a2a07dc7368f3303f948fe1599004a47b20c407c884f107616fc91dc831106e045c0418fe91f02398c417805f038a211490d80bf0182210c7b187230ca248e62ff9072a46f3b843cb8efea46b193c34b86fca46747d43438df6a46321343458fb89f4b21148718fa5043e48aa6dfc8511b7e3ee2911d223109d48be42785c5107548b63438f78a457026c04c8e27218d489e6419077190143865e38bc504aa098c79290e11be9489683a9110a443213c91088370b7e20ea910c835107a20cc0c5922121f2489491388471076213c08b85c50b7e20c40418e63038a3e6605f921b1f32210a914c84f1062020c7628f811ffa017c3618844a44f20cc9109225107a20d40c590f921e6223c4288117109a20e43cc8f091f423c2c46b8843006e448a912c835022e21344278f45010620c42e2883aa447171441d5221907a03e441d88310b8a213a90fc6971fa948762b69132a43702fc43480c0a433027415580bea42f1fdc3815215881e43b2909c4ab094a37da908c02910a53c1e417802f0446016c7835205893e4812907cea715c9483674990f8a24344846c19114a41743e444790f2a413388c8435207970e08945c4520589422152813cd7d1aee409a901d0ab189a2fec7464f019e0220d277dcefb088620c2900c11b02223f0c8ffcceb1ec93cf61108f3ca3fb14cc2978dfaa3f7087c87051f9906e020c6e051f78f0a1af430490c4a3eb3b848f051f38c9a1bf27bccee10e053cae7958d2d1ef141f6544907d150d47c621d84491dc147be01c8f64a3db02d47a151eb924200e449151e5978e2f148f2862310a93dae6418f6b190147a652a813f14a5405611690149dc31b6c77051e7814a028c6fa51e5978e189c5e251e3973a08dc5cd51e18e06236437f4f899f1221126e2c5070a1a3dca8ddd1bb1ff135fe6bf8dc4a3bf1cf419e8f2ca3bb469441751db9f86)) (q (ReplayFast.packedGroup 6 0x16d441d50e7a5be211c4198ec5109e3af41e183bb10a20f0442691f90e82211416f9267105e2f6439c87350d3a307c644903d1966329480e8e8b210e388c931929b189231e450c820d24b22dac87390c9254237ec41c8b111c16141c95f81e903d620ec59b92a3218200e41fe8843176641fc8b0876b0cba3e9c83590e304423c646b08ceb1f8647ba8b0c84d0d3a125437e507fa3d2290471e8a6514de29fc83f907d1532411490391eb00be01440258aa11fe217042dd909513e22bdc5769155211a2c1c7a98ea31eb2422c525909d22b229848238a7b17262a545d49093177a2ba485d8b031eae426c70f8b8f174a2ee45e890ad17fa45847528c4d1d1a2fec8558bcb178e2f1494f8259027647fa951c84d0d3a213c75e8ecd1e323ae48358ef70ed64a8a860c851109a1d044229267105e141c461869d25321b6c37086d70dbe40dc2a08fc8a1cf496496f884710663b144278ebd07860eec42883c1109a47e43a0884505be499c2cc883903d6439a933c69d011e015c7c084e3243e499c7b650e79d8a213c3a0884505be126c417883b109a166441c8741108a1ce439a88c30d3a21444278ebd1b463b343eb8f191d72439c381870709ba13b4243876b0c9a195c32e911d10861e546fd85071b323f2482582252181439e4178741108a1ce439a88c3109a1a7436d86e10dbe1fdc81b911d1e161c7c391876b1bf6210c37e850709c613b47e48d991c7e412c8738f81044a06cc8608fa3224a0a0c13f8cf11f69368e41787390e6a230c426869d10a24a6436d86e10dae1b7c81b919b0a0e15047e44d898eba1ed47fb4d85a23a20047d74fc9905e43ac9738d98a337466c42852e789da196c70051f9908e20cc762884f0782213496f83c30d3a0eec4288ebd106a4bc408b884521f61ccc46d87370dfa1c1c27784dd09da43e492c8497219237ec8fc883925421e6472b80db07363c2c94e8edf224947e692c88510db63b144278ebd24ea20bc36b9037106a045c87d92f1108a213434e91f925ce00e47168e351e7e3f247cb81c30afe3fd28fcc84d0d3a213c76687f71dee447c75c8f0b1e32449406d81c303814b9e71f811725ce417476391f8a5cf20bc42891d52006182477092e71b0a0f3c1e48d890f2a368c89952ff93ae12cc4ea520d8bda483297ec84d01063b2297dd0d70ab6398a864c8470782213438f90c89d8b1cf476252f980be05f2762c835022e3b1297bcf6301714bd67d088d71e113af675e8846a5e7044c8e752f1906a045c83850599d9a4162977c1990ae23afa976c1ad1cc14bae16f8844a4b33ef492c52e99d8e4ba494e4e9f9c7e4a2a974ceb92239499e82988429d270b4416e90c6a5bf4b7c74985b510753a4e41992df0a7e29042a18aa1118a32cc427853d0a6e020c80e8b6b21f243cc44783c1108e32244288e8b109a32943a08ebd207a1cd439c8e93210e3b244228bd91c460b7c93392a1107220ec2e092891f02014402b85bb25d14a864278ebd109a21443cc8e571d761d7475c900122ff3b3478c5267a5be14f429b88c5109e150c550853f148220cc5b590f921e6211c39a87390e8221145ec8ebd191240744478e8b19660f04652908710a240f4711857505be213404183c31d923a4c41d85c125123e04685805100ae20bc9748839119a499c8a090391e32473468790d71cda04847668d43034a06a48b49001226649848bb917f03f61d743b084b3096e210c73981f72542351c68e8603228a41cc7b252679072342c42282df109a020c7648ebd10a23ae41ad911d1e161d7438f8723225637ec42186e31c16486c01b9005055633f47b28df519c2491468e8d4124ce07dc13f81ff21be45cc11e81451aaa44f2974c82f1a162cdc57b8c79109e0f0442683c31d92223c4288e9323d62a248f481e924524ba475c8e9f223a1e6458852e99076213c8a08f1921ae0714766921b018244cc4218039096612dc32b92a10c06379a914cf0b0e46210c90d8037255f074c7b24e9fa57e38f45328a1913e242347518a4b14c22a0454c909515da2c1c7ac909d20fe338c73f8f53208e386441783c325360f0442691c9137a3ae41ad911d0f2a37ec94791651d2e3a845248a5d14fa2a548498ae916063d5c84d8e1f172a486495bc65725c2397a90cc9f1257e26f450c88431766486c90c920722b6027c9698e45171e269495b89d71d3e2e3453c92aea393307c7b18c1ca5bf020c41a92df239243cc419811724523cdc2d9883aa45320d408b808321e617d4426883b0b66211c7638ec923f1472696f883501060f041e1884d108e47242fc8833022e48a48388844a3934b7c1e18847077621441e0884d106a020c87c88331d92045c7639071108a48a4262923b0afe15d477c523b909a4a7475c839b223a48ec8e452e7905e1ccc39b91d507a637ea972c2df1f754b8e36f8854a5c3200438352df909e20d44238ec5022e20ca8a5c6490dbe1c1a910d2211062452c41d52dd89ca365296dd179014d3b966e987f70ffa3b9296cc70111aa1c0a86ac83500b643528e5c11523954b5e572909d16062bfc8238f5721722e4c84d90b322b6387c70e8b8f171a480e5d58bbd2176498c6248ba7256e2ee45e38bc517a209648568df917fa478c90152d597562ef45e790ad21762ff48b091b31d4a2e346268e1d1d1a42cc5fd90b92156) (ReplayFast.packedGroup 6 0x20c717c84d0b3a2bdc5508835108e1ce46ec907d23d220bc2838a411c7a299453f8a99212a2bb45838f5923d64a3c7478e2f1d46292c5308a7b152a424c5748b031eae42848238741108a481c5c992e71c72338c73f90a51c32382c34e8c1f25362f644288ebd18f220ec59b8da32136177c2ee85c11c3e27c45c78e9717563a848ab8a4914ba29dc5488ea715ca2bfc85c90b31c3a2e349018bb3243e452c24392a69a5339242238dc0a103023c7a15165908a37d4941825121c54bb68fc92df108e3af463c8c891432407441992790326062c4278cb3106a0eec1e083c31d720e6c3a087350e722144745884d194a21145ec903d210e1a749338e23105e4bb438f876b1bf61c1c37e85070dc21b7c36b86db09c640dc24b8ef7100a12547e48e3f01063e02976c82f078221341e1869d077621441ad83591d72062c5508835032647ac423821116d6081c7ae8ef9223a29bc41c8b110b3a3b4c95b8795257e47a457b8843176641f46fd92071c164a3c2838a4125da3a3c7178ea31496298453d8a9521262ba45818f5701064592982ce3d14ca29fc54c909515da2c1c71c8ce31cfe3d64852908b1d1e38bc7518a4b14c229ec54a909315d22c0c7ab90a1208e2e4c8ad8e971d42292452e8a7715223a9c5728aff2172428c70f8b8f25722e3470e8b37216545962ce8af7257e2a8441a907d148238f45328a7f153242545768b071c72338c73f8f59214a422c34e8c1f1cc620ec59b8197213a411c5c9915b2136387c5c792b9171a387485990b915fe2b947538a9114ee29745248ea11d2e17044f84e8f9d1e359c8b252e18ec24b82976c14b25d9473e08a91cea3f34b7c4238ebd010647e442783bb07820f0c428884d260a20cc0c9818b106a1d0442282df21023c6469493070e461dac42186fd200a0ac496988392542176c41d52d3a4364b4c4225307877621441e0911f1cae4adc41c8fa5108534a68fc884f25be211c75e8833031620d43a0884505be420478c8ecd0e72064c98283c1109a0eec42880831a5220e42ca91411e263d0c687812302a602e406093071b12176c41d53078106450467f8d2f105e0f0442683bb10a220e43cc8ecd108a0b7c41a83c3108e4c1c42186571cbe1c1c7d586d7101215ac8b48e0d1a3e3b8472383d3223237c46be8fb11d3e443a8b4c2b9057645a4736530781064984983883a9a534b7c4238ebd23f2213c419818b106a1d0442282df21023c6439c9305078221341e180831a521c8c3b588430dfa486c80282b125a7431c6a184c5251134a6766884505be20cc0c5883503260f0c1e0884d0776214404188471f4a210c32b8e5f243e4adc3838fab223a1b6c404857b25de3d0c0a9883b0172030428f8d2f226613146948e449f4b20cc041921b200a0ac48639307107542068fc884f25be211c419818b106a1d0442282df17b21ce439a8189032247ac537930519120eec428903d203a3a2c65983c1194a421c71183c3253621348e492631892020c4de8ebd18f208445b58eb906b642047cb90c91e423e0c75d876b10862ecc3cc86fd24364014155883916223e949698af70b7620ea840d1f9109e0d6c75c92df108e20cc0c588350e82211416f8bd90e721cd40c4819123d629bc9828c890776214481e901d1d1632cc1e08ca5210e388c1e1929b109a47249318c49010626f475e8c7904222dac8408839161e1e642ca911d15ee1c7c391876b1bf6210c5d986fd2436401415592d3098a3e02969c83520fa2a8450c8057105e4a3c2839165148238bc71e8ea31496299c53f8a99212a20d483e8aa1148238f474d8ce322aa012c02b92070106286441d8b37258a3d4c57684c521162c1c4f890e51c8a3d6468489d7213a4b4c7f88ce5208e45645dc8b9322ba2f2c5d490ab177a2fec5e790ad17fa46aa840d1f9109e0d6c1c792df108e20cc0c588350e82211416f8bd90e721cd455081890322064c8f58a6f260a32241dd8851207a40747458cb3078232948438e2307864a6c42691c924c6312404189bd1d7a31e41088b6b143247a4840871f0e461dac83e8dfb10862ecc383921b240e3e943718099013e431c9158057009644fc4d2882f1fe20364066928f0a0e27c44eb8b37148237f42ba8af6a10347a495f835b06b23ae442282df17b220d48f583c325360f0442691c90776214404189bd18f244744668795256e2c446fd88431766486c7d2809f00ae26944178507210215d457b5307908a20d46a185c125113e8e7d1889121c542069038aa1106a41f450c8e291c5e3a8c8408a6514fe2a6484a8aed160e3a6c6718e7f1eb242948458a411496298453d8a9521262ba45818f572142411c5c9915b1c16015c417928f1c623a647508a4914ba29dc5488ea715ca2bfc85c90a31c3e2e3c9018b8d1c3a2cdc85952b787860eec95b88509f4b3e9490d5305a3f2213c1e0884d01063b2441950e9a1d235ec80151c7908a017c7d251f9a5be49e441952dfa5be47e44238ebd22c23e9c42791c7069e47fc87951c7a5be47e442690e7108e3e9c4278ebd22c243cc8ff906b238e4c0e42688331d8e20d2980c4ef0df947fe4278f2d09de3e3275ecebd0e7e213a8b0d1611f4e213c1a7869d0d421a648968843062e20ca7d3cec51065458634e884ca54720e492c91170aca20ea873c59f21e547e68fc90e721f2)))) (q (q (q (ReplayFast.packedGroup 6 0x45c0c5884d0b3e167487c81c30106398a7a5d12510da3972974d2df0fda213a97ecc1f0d42307295dd2bb1075383e06684b31bea383c78b51f9908e3af441a92df23f220cc0c58ec521e6213c1728f2d069e213476385f5069e213497e906aa3f320d48fc818b10654c0677488010dfd47e68fc884f078221341dd885125be0b9404188471d7a20d493a88331d8e4bc476488450c7218d431987330e6e1b1435e86b3260220e43cc8e570b2a4ba2980c835022e213c1e0884d1d923b1c9808f191e963c348378195249241cc4215301878221347648ec7105e0eec4288eb920d644747dc87951bee37ec1e99301247617d487c53018af215dc8804fa58f2e447a8fcc083106a4a1c96f50798f3241e296fd2df23f2211c75e8fa510724c0439e87410e6a1ce4427884505be3bdc6cc8fc1069e3ae41ac835b109a3584785875d0e3e1c8c4198dfb0322062470590e30b321a7475d8ed30f3e1e64428837d1bf220ec28f8565207249647e481f1226612fc0418843251643946738e4500ae12dc2599015105e40dc6fb90c3218a053c80c822504fe3caa81cc5b521e1438e42393010e7a213c8fc8ebd0e82211477b834f109a3e9441c82df1f823584391884310663ae48028083056e486c8718ebb0f3221441bf9261107633f42e09288a1c7211c980873d109e47e475e8741108a3bdc1a7884d1f4a20e439a873905be3f046b0872310861c7c6fd88331b32165c72a92591b1220ec1bf851f0aca498489984bf1fb535866b088329cc30d3c426859923131a748354d61869e213475c80831ac23b248354d61909a2334764911ca6034b7c41a818b10653e964238ebd23f23e94980873d0e8236644225301a5be20d40c58832a4cf225487a52d3832a37e26ccc84f1d9a0b7c7df4fa581063e946cc88471d7a47e496f92d30e7a1d0442788451dee0b7c1a78eb906b63f0442691af10861a747cb8ebb0ed620cc0c5926704124c04277828124f235848c485c72015462615282f7113e1c226b0ced3029606b486381e6a4cf4b7c42392d30e7a213c8fc8ebd0e82211477b834f109a3ae46cc8fa5235e210c34e8f971066062c3ae8ebb1da63c2c16f8fc106b6395492c81ed200220ec93c92990b7620cc73181c3006e3cc294cc14b035a431c7b752d3a5be20d40c588329f4b36644238ebd23f2020c7d2873d0e82213c4228ef705be0d3c75c835b1f8221344198ec91f2e3e0c3b58843247e4b4c37e4fa5a5be20d40c588329b3347e46cc85f521e1366604188471b321cf442791f91d7a1d044228ef71d7249641a7884d03da362496f883303163e94428835b05be3f0493c929924cd3c7e78f8e62a533213445b8497218e4a6278fc14b1edd4a666d188430cae36143844da3806e0acc0615267909a214439e8741108a213c16f8ebd24ce126c6d14fa58e7a213c75e8741108a3bdc1a7884d1b1220cc1ad8eb905be3f047d2808310863b2493c911d25323b4c46690c7017e030478f814f032e3dba94cc8512532195c6c24d99a5be20d40c58832a183213c76690eea297452c4224f7b855237d295bcb87044e2e228a5c0571f11339e7c08ce721c93bde42782df1e593f2692c83af20014bb605c80c11a5e33fc6fa5279906a350c87285c1107547e696f88471d7a47e441992790326062c427883507760f041e187410e6a1ce4428884d108a1a7416f926725da1c7c3b58dfb0e0e1bf424a882f0a0e138c4288741108a213c16f8fc91c7e020c7c04fc98db620bc36b90370dbe1b8487590031f920f4c4028ee11b72125c77b52eda3f24b7c4238ebd106649e442783c1109a062c41a8741108a0eec42883c305be499c41792ed1e321a7439c87350326081c7ae914b21923e5c88f8dfb1da64adc9708e0b0a0e210c7748f7b0cb6193486080391156125438186e1100a36646b091011c7e10340418f809ac321144218f3d107236e411290df1cea35848c48fc319d61e3c7308f31035e39e2860c8471d7a20d43a0884510a2213442782df24ce20bc8608e3f081a020c7c050c1908e3af441a8741108a213c16f8f191d9a43027cdd1890f1e39e2860c835108e3af44268741108a2144933882f0e6a1ce46fd85070d3a447c41d90c1100a177c2ee8703091638ba8a5d1f90936452a79ec121062a3cf28a5d1f925be20cc93c884f078221342ce8847077621441e18ebd031620d43a0884505be499c41792ed1e323b3439c87350326452c7d58dfb1ee63e6c32b8e150f2a3f9c42186d70db640dc87180832071438e422812320f6358487190df1c7e0894801514ba3f24b7c4199279109e0f04426859d25da452c04190389c5f20bc42392e721d60f2c1e890751b2a1934774514ba5be20cc0c5883523f2211c75e9279109e0f044268741108a0eec42883c305be29bc34e8f5d25da3c647668c89207a3294659901d1d16421c711819304222dac103814b229638bc4218497243d38be0908839257e2c444238ebd109a20d43a0884510a2499c717809100fe06ac7308f3b1a6a37d469f8fa29c5f20bc41a8a191f021034717514b90664b7c0c5883523f2211c75e9279109e0f044268741108a0eec42883c305be499c53792ed1e323b34644903d194a32cc80e8e8b210e388c0c9821116d628648a58843092e487a8a5ce3f0242211c42688510d3a3d7441c92bf1622) (ReplayFast.packedGroup 6 0x3d6484e9047143247ac26889f1211a3a8c5258a6114f62a548498ae916063d5c84d8e1f172a150474d8ce31cfe3d4c70c88b710763bf439e884f06b60d64172874117b22114461927921ca3e0402b882f251e3a3c74b8ea11492297453b8a911d4e2b9457f90b9216638745c88bab22ae48746d1884307fa4a648b08e63033247fa6d1d0c71b4548764178c1f1c16214475e8c79243a36cc8b08b8907fa2e347174fa7a5d2211c39e884f0e82211475e923b1dee0d6c96f82e51b32496442687390e6a020c7d388391ac21c7c39188331bf6210c41d90051dfa1594155913309a239127d3d2df25d2211c39e884f05ca020c9468741108a3af491d8ef706b63f046cc902524b2213439c873503da21448cd883b0a7e150c6ec8efd24f2431c2688fa70b76486c05f80c121ca3e0487988431ec6015c3919231105e44746b0883308023b4c92e8f1ea477322492c8ca5109a4b7c97488470e7a213c1728cb30e72230c80e83c30776083410388511d162dac81e90871c4648ec8aa872310862ecc8e492fd0d3a4b5c9508839162207a40f5883b166e3af439e884f0e8221144198a6f23d238e495f920723d61ce439a8dfb1c1641f4931929b18920b945ec8c79143213442a1853f0b7627c45508a4115ee42346718e3d1d4639fc5328a4b1ea629fc530908b153229ec84a8a9515da424c5838ae91eb22c0c84e8f57208e426c5c98e1f22b62e3c5d58bbd2176020c4198a191f02339c028907f1fe200ac5d2929f23614b5e97e92e90e46210c41991eb176629bc39c87351bf6382c83e885124b24b7c39e884f05ca3af450c859d0b32362457b883916223b3495f91e91e3220ec59b83591c721d04422920725362f6475e8c7909a2150c29f85af13e22a8452089d7211a338c71e91991d4639fc5328e9714963d4c53f8ea114c2422c54c8a4914f6425452e8a9515da29dc8498b0715222ba47ac8ea725ad472697488470e82211442691550e46210c903883323d62ecc537876b0eba3c2c39c873525be230c92c873d109e0eec1e1923b1bf6382c83e8c8910a240f46528cb3203a3a2c8438e23041a2dac10382e517b23af463c9005010647247638ec9205a00dc158922924362a844178f69224620e45878507251e491409092a120021e645208a550b2a3b348958af71e321bd40d68adb260a13042658f710ad20f4c238910ea60b28644f890e519fa4c128aad2e9108e1ce439a92df1186213492c873d109e0eec1e1923b1bf621448aa869d1eba20e441d8efd260641ac7cb873d109e3af41728f191d9a14fc6da88510e721d0426885410afe39e43c891930da237446e58dcd22663f746cf92ef0ec21d443a98dff1c92023c37f882f21d613b426e83f510a94c0e96f92e9108e230c39c884d24b21cf442783bb078648ec42891550d3a3d7441c81eb03d22c4475e82e52606322481e8ca51966407474590871c4608345b582071b9d38be4218bb32405373e95f80831b9d3cf61ac8f3c9b9f14fc2a084d110661ce441d8efd166e4bf439a8dfb1c162144931929b18921cf442782e50e822f644228ebd18f2230c50c90e51f02015c417921d22c200e41fe8843176641fa90ec82f107648746e785a90b5e37dc81b83d3221e1204875521d90a248747708fdd0ec21d4c37f84dd090e12447175155a5d2211c39c873525be230c42692590e7a213c1dd923b1bf60b9475e808310663b248aa906b1f2e4a8478c8db510723b3497784d10a6e47fc8725155a5d2211c39e884f109a020c4198ec925be0b9494687390e6a230c92c83bb247637ec83e8c8910a240f46528cb3203a3a2c8438e230e82211475e84d10a6e150c29f857521ca3e04550805700a2455441c88cd223a36d48a8883b1e3215948bf5155a1ca342c427884d10663b2410683bb24b231e40f49155223a36d48a88f1925de45fe76691fea2ab2dac59b8af714de290471e8a19106647ac4f8908d1d46292c5338a7f15324254417928f1d1e3a5c7508a4914c629ec54a909315de2c1c95f8ae91606429c84e904723d2297453b8a911d4e2b9457f90a92136387c5ca8e9b19c645548578e192392213c1e1929b077621445ec8845119a2c442d085a32322464c8bf8dcf0fea1b4472f8e0d243145fe5208a1913e247ac417928f1d1e3a5c7508a4923d2297459b8af707863b248e4929b077621448bf8e0d1b6e36cc8b092192202397c32b83fb07ee367c1e888010dfe36546c59132a2ff439490e8a41143227c48f5882f251e3a3c74b8ea1149247a452e8b3715ee472442891ff229206646cf91411f620d6c90c530390a2213442786db0f2e4c0c77f915122fd48ee4288dd90e9a1e547d586f322554c0e42686871f7147fe428921d22663b846e88eff0f2e37da8b0cdb71b66400a90ec83b09664872946ce3f2519497641d8199226637442598df71b6e1af46d9925d20053e9e2da883aa5d320d4974818b106547e642782e5069e3cb2974d2e923f2211c75e90f31f4e45848ff884f069e2134873930320d54ba68fc88471d7a20d496f92e90fde0b941e0884d1066062c08b92f124ea211441786350e661cdc8d286bd0d663d2c76388350316045c87f8d1124ea20bc9788845078221348d290fb1c7e1a741dd8851247641ac8648d29223e3c646fd87971e1a37dc67583d31c5a3b5a91dcf5d1072)) (q (ReplayFast.packedGroup 6 0x3d8c4218037017548e64198e5d1e9644944218f0b0d2e48e2986c75123854c2e3b38ef4a58f0eec9635309859a3c926fec3bb0782395c428513f8e46418a915c33b108946ae0608d2f1b9d339672392de9d7b3af442352d5a0624b5293ccd3924f138f671e8a809b6738f453f508da11a36ca74fc50f105e04ac28588369c8f1b24172884ea48f03f441884e9020e20f2916c43f2459371e3458dc6a57f4afc4285201a40220ca6c4c7bd1b11383e0648e0ea5d74bac41852e18ebe4b82965d2cb106d485e3f99216a49349244194ecf9d9e20da72fce5f10994bce9798836a5474a8c41851cfa39e20da816d02d1065472e8e58836a4ff49fc41c51f78d2247da8a8d151248d37466e8884c9e9316dc7a44f3d866a3cf27a5cf4b10654a269448830a37746ec4234e058a223812947d28f105d45a6229878521894c1e82c883aa54f385c6fd50d9a1b2238c83152939f2e38be4138846a37f1cdc8df50b7976a2edc85b8bb29d43466474b8ea11c5e20e458892b31eae42fc84d8e951c3e3a749778b8f15222e947538bb915ca2f4457f90ad21724a4c97e4d3f86fa44ea782c6d91e0934d608c882ea0634b3481888449e57139c36286fca03320cc01b813d06263cc2775c833022e3baa6a6cf851a9a43ea788cf0b06e649b28ffd1ff1e2140567b78ed322393f4e7e992e8a0f341e4426528ba05a20ca773cadb21ae2b72697c0b91a5e03027afcf5f107144168828ee7222d42de5d892cf216d40e65fd92fc9b2f20e43cc8d9723a5438e0648e409a533acc97e8bfb1b1742ac75892ad1791486623c847d21d5397e3cb868d1e11474e8e98838a2ff1f3c6fb4feb9fd620c286dc82f023e015c0188223011e436a71dd1ff1c75373e67e8df4a4ab495441952ef94ee29e453691e92041367e7b88850a20b44546e491169ad3379c6b491049ba34474465911ea337214440c919a9e9320f42e088352123062c8794f8fa18e3c9405d4fd38e7a211a941c09b013a025404c884525063f4c02b8f8f218d439e41880f921cd425e8ae8bcf215a2ff45e590ab17f6425c5e48eaf17f242648488c4d189e31247a49042a6074b0c41d530586c643d2820cc4b208232128d8c9a3012e269283fcea11c5d38e652e8a769e8b2a242938a86a58b42748508b391eae4b147a252fd97fa425c74692fca5af4b5c5ce52a1888a37da96bc6191735481e34386911bed39d64218845044a39d2840c837023e4202966d2cd240e20ba97ecc4d1d49472652a924514a5455621d91a29e3f2b6c56e8561107549765448a870a4e20ea936d26d1099444e41c9117119e444a6b0c33b1e59479e5ce86171735408e233846f2046479a751c657108d3a1e32e8846a01b0cc48064ef39a223bca7eccfd91061491e78583751f2d480e2e0883a9b3302240614f2f906e049c84051eba3d63cba7d3cfa71b32480a8d6cd991f4e46b28d9cd991f4e46ca96acfa71b324b5295ccd991f4e4ae2793cf2723d6491a84ccfa721313c5679391eb1e293d568f58f271ea9423e79391eb211d3a6e74d8e86a08b3a6c82250bfa3d642fa714d1eb1c513fee8f58ffaa10b47ac8424e31a3d638c2747d1eb1d1d40fe8f58f27207d3a767938e9ca11b42347515199a3d6466285ecfa721793d3679391eb1e99425e7d39096a123366484850219e4e4082752cd991d4941066cc9040a2bf3e9c8af4e8d9f4e3a32821cfa7208542d679391eb21693a268f58f271d113d468f58f271ea138be7938a489b673c9c5254e3d9c7a299a840d081106d47fe8a8835710994876724844d1e85338e01c8832a57f3b846fb87d71dfd3b6e76d8838a53743ec87f8ce91a36214a873c08321c936fe41a805b1c9d4a66426868d0b321e7c75d510d8ca6211a951c05705be3e02975ce3f08264bac7c050c38fa243027edcd0d24213f26428879922553bce6af8ef2a0b320c445c90ec9cc3490c4174f4f9fda37dc3cf8f4ea3132f1c3128bc4a5f74bec2ad88369d23044408d8df89ef73b343f38fbe9c6f213471b82af1ef538ee72485812539435e86b883a9d3738f45378e9aa11b47ac84689f113de38ec74852ad97ae4ab45ec4fa7983a3e9c42191a1183d3e9e60e869b183d36664238c7b1d7a31e271ece3d1e4f3c9c41788331482049451f4f279e4e20d4520850f147d3c9e51f8f67148147ae8f588329d2346647485207a40e3c9c421523b909a4b7c97488470e7a213c1728741108a3af439c873524b248ec8128ef71b323f041ac835b1f4e462441c85991cc246bc785875d0e3e210c80090591f9237ec41d83b106fa0dfc7058efd0aca37e489984d11fb637d411890c3248a4a8c23682ab2219462697488470e7a213c3a088451d7a48ec96f82e51f82366492c884d03da46243ae900120b21d044228ebd0e7a20ec4278ef705ca3f042a185b50b7643cc0418723108620cc1ad82e524f24a6473181c3006e3c8a8c4cfa725d2211c3a088451d7a1cf491d8ef7109e21348c4923b108e3e9c974873d109e1d044228ebd25be0b9481292591b3207b46df884d1912214481e8ca51966407474590871c46439c45b8833223a062c76990e70e7a213c3a088451d7a3bdc7308d9905ca3f04041929b0b3e2dac59b8b110b3a2bdc95f8aa10e721cd48cd8dd920fa29bc29f8a411c7a20cc8f48a6514fe2a6484a8aed160e) (ReplayFast.packedGroup 6 0x4adc83f5097a6be425a7d3d35f1f4d46b6818935f235946ce9af91b2a5ab3c7c9af92d49e4f4adc7934f159e3e4adc78a4f55a56e3d52847d2b7211d40fe95b903e9d2b4adc74a509fa062427a85ed35f2179386e8188e1a9e9b3c7c95b8f4ca2bf4d7c8af50b5a56e3c7c85a4e899e3e4adc744508ba062422a7a8d2b71e3e3d42824cf1f209141168228f1f1cfd3a1678f90451d094e8e78f8ae4a74340c45c6539fa6be2fe26d9cdb3153142368468a62a73b36cc54d539b9e3e2ba29cccf1f15d94e5e8188b8ea72b40c45c95393a6be2fea9c8d35f17f94e3e8468a609dc7322490453878ca639249c38ee31e72491c7c0538d97722e84773cbd11dcd499e933905aa6cf4d9c4eb538b877621429c4d2fd24113b8e32992ab1cce1a248fa50698232448a8bfcf0b1ca54e0e9c185b310754e0e9c1917f107a22c421e86c31cce213c1dd83c110a2207c2be8e5ea2ff20f4458844b087a45fc83480f921f145fe1e183c7077e213c42688510e76208c3be8ffd1cbe45fa834c653089610f49c2884f20d23b8a9c3cee125561224383538587760f04428884d103e3b8434e8706a70720f407c90f0a7032eac8ab92fca01f403c798537f87760f04428881f20f14aae40f92aa9f5b0b7c7d6506180fa41828a7c50d0a0e37ea97ed35f17562e9c5df8bcf215a393497e91b317f64c7c8a74f63a48e3d8a9bec8370106398a9bad375106e16cc41d4f69a6a63da29bdcfd7226a491c97253799e4a02f27d4c7391f514dd69ba88350b6a20ea7c1c6971f054dde8ff884d0b2e41ac7d0879910a20eec89a924709de1a5c34f8e18a6eb4dd4427854325e220ca9bac5b910754dce62492631a513fce10992e8a59b2e84773cbb51a534d7c6944eb1907a062c87c4d29979a34a274dd08d208a36cc78f903126be2a6484a8aed160e3a14857908b14de298c53d8a9521262ba458190a7213a411c5c9915b1d3a29dc5488ea715ca2bfc854909b1c3e2e3c5d58bbd1066467c8598e1d171a2e9c5dc8bd11c9a3a6c5d092ad176a3ac28cfcf1f233d390671890bf1d06275c4ea93031a0239044184e9ba11a36cc822935f20623c7c73f8a99212a2bb458390af211645645378a6314f62a548498ae91606429c84e904717262ea45de90bb10663a7453b8a911d4e2b9457f90a92136387c5c78ba517722f4485692fd17f642ac5e68bb517422e3470e90b3233f42e48cf8b0f209247a48108e2aa25f44bc42150459b66411441d8e9b1e8a2a8a6d9d08d14de36ca78fcf1f1dce20da818d03110864b347f98844a08b2a6482250cf909a20843bd90cea6e320bc1fe86052005399636d8e64a11b423495bca1b248e2862960d35f106e3c7c57a8a911d562ba45818f572136387c5c791b3171a38748598e2b21723aa49604ff39fe64adc417536fa52a3fc49b6c0c51be94dae2de8836a527213434b92929df7040416b8efaa6d330ec7828c3ca6cf12dc41d52cf97562ef45df8bb1259e2e92820cb031ead410e7469043189a41026b0cd61109d4d8e427936310694d962dc883aa073104c4224eb197962f247598eb120714d8e786833121dd4d869048846a6bf2fdc7438bf4a6bb20c416a8fbb9f7620c29adc83510664d3c0c581171a963d2a915c40f245620d29acc8230e0d3a8642685971d413a7e41c90c71ebd3e567ca88469ecf3d9c74f8834a6af345441d85b521fd4d5607d923e9f0b03e47644d4b9aa643ec6a58f84a6a71c8c421803710654d46740854f21e547ee1ad91faa69f20cc0c58eea9dbb38fc2068edd1f014cbe41b80891e25453e5d090ab17762f2a7b0c69b1ec147fe8ff914ea55f02c4957534d85a2439275cc9d713aa4cb606691aaa41f20ec59b8f45241d4d262ba934910624cb441e80f91d713d3e0f68f4f10713ae6419932d107a3ae40c588350b7620ea75cc34f109a06d40db8eb9108e209c9a68f83265e210a9a6c84d1d9220ca9a5cd850e0d4d262de883aa68f361437f5345a662210a9a1d247104e4d0632986fc9c07200c4008e031b29419640c9064a67f206c8fa533d8d2e210a99dc84d1c5e1a747cb53399cba3cfc7408e5310694bde923849319c64bda99bc85105da442a7b1c4991ec54bd697a884ca66b3af439d8fbea6671d04974532f906645449974dcf9a7a34c46e7533190663f0c7a5532f806e448a996c5b310754cae740818b22693f6e90d8fdb01713a864268799103a3c22991d323201d386680288429c7b2c448468a611c7a29ec54d909515da2c1c7ac909d1d3639fc7a990471c322e4c8cc8e9720fe297453b8a9721262ba45818f572136387c5c78bab22ae42fc74a902122c63a9c5728aff217242cc70e8b8d174e2efc85d8ea0a6533cc40e480c09ec73d8c05f4e61805a00dc73088429c8f211c3a68f73237e1c848314fa3806e02f2904c8511d1640f49044d5d908a35746b28fa2a123424441e512990a23bfc47191289e733ce47238830a64f03e48795325904a1b1c7ea53239c2e4912990d0db10894c7e5d992cf176146f6740854f106a20cc02f91bca63b3af439e8ef6a637213c19d82d31e594c6692385ef24b243c298bc83d020e42426bfc8511072474c3cc8d7f1dfd4c566f68efe9e03020c90d8cff24c13a067408f00a3f70ac404682d923f54c4e37c912aa62343e40e98e5ca5d71034975530f8d2e))) (q (q (ReplayFast.packedGroup 6 0x2a8c7c08e3f21ca0e746598c8922094fc69f8884ca2ab013c41991ab20de4f5499480c71a82061c0b688531e1644ec1a391baa20b20cc4268e4909924b944228653105e338c41b929d06b2045c7318e3b1892407465288390b2e3a849368f0910a2407c79190871a26489c711910509de4552882c84d106620dc08b8e4909924b94422882f19c638ec41c926d1e464a741ac872126464aec7638b691cc6340c1ad8ea110a24ad42cb8f0917ae435c4f88af7137a46ac75c883b166e38446a088d1178a44149f98db71b76433269dce810be245448914d31a7ea20cc724929d071e0e641ce839b109a20ac7c28d310b6a20ea698cf611c9220cc41b848f109a1a5c4218fa3022e00dc5b48bb31d9203c407b9247137a36c46598e6321ae4a741ad8359099227c46248ca515ee41145378aa31a624acc8f481d125e607148369019013a026c0e481cf218e38a49c78b1110762cdc74081871bf23b9c7918e111d2e29ec4688f53217e481c83f939d21163a546bc8a5d212a408453b939922c62a5c5838eab1d4e3d649cd92c527462c0c8238aff1eae4e5485c909b22b642cc70f8e1d272e4e845d58ba7177a34ec8e39263166e20ec5518c8918924074652884d0ca646ec83187550e9a391c39b92cd1c5641248ce9089276a48243fd91330a5e44c469f804904ba40aa69dcc89203a214480f8d3b26d2421c83b91bb277134c64198837022e210c724929d06b2398c71d884d1072165c9ab913511a220ea9abc84d1072165c67f8833022e3a042f58f4726ae3bac87f8ce11a323bcc7858d531f4239b47698799034a069c799917322f207f40a281f90b0e442c69880a6a7ff338c41753fda0ee442a9fdc84500be357489853f9909a3b4c0e58f232239373e8f4938f14f64e7484a9399160e3d649598e291d2e41fc52e8a77152e424c9629047272a4e6c5818f5701e203dc06a804913aa42fc74a902125822f1c5e2863104be3fbc8314d3ba2164cdc69d8dcf10a644ec67490dca6434c8442151659066211479e91fb022e017c19d901922ca37e28e8c833106e3b2494e811725ca0e6c4228f811fd21d043298171105e338c8918f0b20c5338e01b8ce326a6474442153f18876167c27793f0a7eb4f0442393ef27ea4fe441e83c124414fe62d9883aa7eb4fd442785bf10754fde74a9380a7eb213442393ef0afa15cc9e088331c924fd441e80f907763b244288f971e121e6441c883b0b7620d40c5922921f14fd62d9883a9c7b38f481053f38e6636cc84a9399160e29bc8cc8e9720fe423453d8a9521264e6c58190a7213a411c9ca9045215e427c8e4879d14ba46fc53b928f27023fec74a53f1a3463c229f7d3ef104a213a9f7c829109a0f04416883ca7db4e9c57f4f918a9e20d402a8f90a7a34f4484453eb9f06210a9f4c9a3134a028492b51298f3244a27cecf9d1f020b4467e53e780aa41a64198835023200b48348d4b1cb941a6419802d20d1405e80b8834a7cb0edc831872310994f8e4198f652246046c7e153e1815e39729efce9520fe3a6a7c1cf8310994f769c08e22a7b7486c04a926aa7b303e441e53d79e720b5c38352d99dc24b62941c02d250603029eac0270136030267ed21b19fa49aa9b6d24f26da4a7a732ce650dfd495e4d189a524fa46c492b5369a56a38249b453cf9d2a4f3a9e9d3cf27694f46824919ca79f42248108fbd23394f3683f93cb9d2e3a644f893c9a58642fa855d0ab27254a8e74a9020a78f35746fc5383a48e13bc8795273896e49cc87153c5909e1ad49e253c1a782111c4179383108a110c72493c7109e03e495153c78b7e20ea9e2c7cf1ff94f0e92792c0a78320f42d9883a9dc73b8c42353bf906a046483853b997b221146a49281244e4ee2811c9a3204626928d3c3330672469a9deca8902c62a1a9c1d383108d4dbe71c93a0a76f38ac70e9049274246745d39089276d33c66a08bc4a67f1a7499f4d2997562ef45d38bb917a242ec97e8d29178a2ed4678936f174140ce8198ff6a7774e845d393b4a74b4e9474d53b9a5fa388a71cce1d1d2e483c83f8e38a76f2efc9dace1b177642dc9d8cbd127614ece52e93a114ee483c70e53b19c9a34a29d7c9d51dce4d9c93953ada6ce37da9d5ceaf273d4b5684d92d52753387c9cb52cd951247f4543502f90862ec481792cc9dcf275c87189d4a59b2ee4966538194de20cc5488ea727462bfc854919f213642cc70f8e1d272e4e849c051ada35a386c98f8bbb1dcd4e9e75393a2a74b421474a4e7fa13642cc95bce1f1c3a4e5c95b4e3da17e3a526ead0bf1ba73a5474d4f4f9c3a4e8295bd3a125f93c7e9b389d4a583458c75393a315fe42e48518e1f272e4bf49d08e1d1df72cdc8594fbd9c5641229c3c05521f54c2e9858df6a7074e0c9c38fbd1df620d42dd883a9f7b213c2df883aa70f20f42d9883aa7074e0c416883d107616ec41a8825109e209c42683c11066062c07c90f2a7074e0c41a85bb10754e0e2be856f0ca64e0c223882f1162110c225843d00aa4e1c4288fbd25823c7c41e81ed107620e42dd88330232062c72790fd066e4adc426933b25323d3c34e87211cce1c1c7618dd31ba94ade41e8833031603e47bb4dd59baa44ca78fc5b310754b0642785bf107540c681892c0a6bf4d7c78f92b7206238f2907cf1f241d42de81890b6a0ff) (ReplayFast.packedGroup 6 0x213c70185c31075380e42393f5106e34c441e88331c9220d408b8e63031638ec264884f109a208c7628e031de249dc41d4ef1907a20d407c8db71e7220cc41e818b1c76045c4268e491d623fa47dd882f108a10ec35c91a51bee3d2c94c81c31071380e698884f109a208c9104d698d323f5297bcaf710722c448f491cf1eae4084913909b1c46387c96093971756455a698d3f5106634c472492f7114e4a7441a85b510754bde42785b910754fc652a932314a53b4674b907ea617493c97e522d898648b29aac09d05563e8a9e5ce2927953f5e36193429a6334c442785b91075425e74493b4a2eb34648ba917302d2351c0a25291a522425a6ead1991d2e41fc4de80a11a6626945cd8dd49a6334c442353d1a7a24ed2817c843166e4e3c53d939d10763d1454a8ead27322c1c7ac909d208e4e547148e9720fe297453b8a911d564e6c5818f572136387c9cb92cf208a3d4c8458bb122b6483c70e93a1174e4ed45dc908917a2467472690491c56408474a90bf13ae275425a84af205d48b62658ed5245934c641d85b5109a34c47eb83b910a24fd441b93550992392441982d7261603ec41d8ed106b64fc48ff883525ee3fa44178fd1909a210c391882b223a165c41c883b1fa2435c2cf883321ca4b944228651237617fc67187f51c8e379c6b480c1265a17cc89983fb013e14b470152f79c923b22768ced10b6a20d29aad3f5106e39244198e63022e20d42da883aa02b02fc0608f61029a40527ebc833109a4c2c2cb88390b3e34c407d93f110864fd441b8e491d02153c9788835108a045c9f386511cc641bc4178ec919c54c2e42693f110864fd441b882b10664c2c8d78e3b107616d441a530b909a4fc442187231a620ee442882d707864fd441b882b1066392407d8fd126163f5c89a8f811c7e4d5441d85b5106a045c71d929d25ca3fa46e092f51f320d6c422882f25ee431c32891bb0bfe391c70887f51de235f46c890e8a6ab34c41e1884d10560ee442893f5106e392441993f1108603ec9aa8fd126163f5c86b87231072474c3cc93771aee3e8488f91151d9e3bc46de87eb1ec235ac77a914901721d4c3a6845b08be05348c391970a32375c73c530ba7ea20dc41993f110862134391854f106a38ec9495355906e398c08b88350b6a20ea9f8c83b0b6a4fc49fa8837109a20ac69883c3077220cc9aa90d710a23f44985859f106a38ec72f8f91091644d27c8d3f5106e39244198835022e3d0c1ad839926aa3e4441790371c22368a985c84d0b3e214441c930b23a61e646de847908f63fb488f8ef50ece44d29f8c83327ea20dc7248e63022e20d42da883a9b4703ec6d1530b90a221342cf8e5f10723a843cc85d7091236c47d09027261644d2698cd31106a16d441d4d3190664fd441b84c913e23124426882b15ee41145378e49022e4a7471d8e6307360e741ac835b196634c49f8924704262da48829155256647a49798197271e20ec59b8a7b0b6a23449ce8aa3226a42542cf8597273226f45888b071c523d4c7ac8e972116427483f904714ba4e5453b8a9721264e6c58193fb1086195c391921f0dfe44746db8dcb2346370c97f90bf1d2a4f7436886d322ce3ba46f288011cf54f765518ca5203a32248318ee90e6e18c431d880125762f1c5eb8851203e489c95a93dd210d4fee9fa883710663924979929d06b20e641cd8117203237e49fd93f5106e20cc724929d06b24bcc08b90191bf2398c71d803727f22cdc923839d19660e3c1ad83991892213457b8653268647846db86b31b76498c9198dcf17ae017c31d91311fc6059c3fc8d7c9b9f392441993f5166e2bdc5518a6f23d24acc4de8e291d2e41fc52e8a7710764bfc85f8e952042458c75393a315fe42e48598e1d274235e441b81171cc64a741cc835906b60e3c1ce8cb325e638ec01b93f91b7640646fc8c89208a3d4c845938f14f64e7484a9399160e3d6484e9047272a2a5c849939b16063d5c84d8e1f272e2eac8ab901d194a373c89881671aca35f45e287ff2711373e6448037208a2cdc7a9908b23d24e3c53d939d212a4e645838f59213a411c9ca92b3137a38a474b907f14ba29dc54b909327362c0c7ab909b1c3e4e5c5d591571076065c07880f721ae045c80e8ca5109a01246e792090756201c40587ff223a3f8c899871f1e463fbc8df852f039234fc05e825d1e4936ee4198117203237e46448037032e4074652884d10a2407c913924b210e388c6dd8bd700be18ec89890631abe3c8c0e1910a9b77065c42892b51066045c01b90451ea6422c53791e9271e29ec9ce8aa3212a4e645838f59213a411c9ca92b3137a38a474b907f14ba29dc54b909327362c0c7ab909b1c3e4e5c5d591571b9e44c46af81671aca442c5448bc5038a4e0405e8e9505564fce77390bea2ab39249fa884d105620dc4198117253a34c488293f10426491c41c8597226a234441d512f9a6644ba882c5f11a764d4c6e053f19a624fd441b88331c924a741c7835b06b20e641cd81171cc638ec264884d10563e048728ce725ca3fa40278845105e194c6718d3b27e246ac06080c71a7a441497993f920de4f5499481c5030e214c785915122aa44748dd85f31bf247841a5880122154416724883327ea20dc4268d3109924b944228653253a0e6c7f4882f19c620ac08b8d3b23a2)) (q (ReplayFast.packedGroup 6 0x29bc41991e9271e29ec54a8ead27322c1c857908b137a4acc9e5907f14ba29dc5488eab27362c0c853909d208e4e5475393a315fe42a484d8e1f272e2eac8ab882f107a03e49ea884d108a2f6402893f70072054c01b93531bce43e44218bb124da405430281e9162202749b692d4a32736dc79c8847109a20cc41b8e49035a4ca4835926d0b42168c8c89193228645246d786d10ca6394c6718e8120dd3c4e7898b0f107234c441e8e0307860f0442683bb10a24fd441b8e4910663e144238819269647fc840882f245a27c48a090d71c762a846de80f9137a49d480e9263189232246528b6b15ee4114537883b166e3d147a98db3211642549cc8b071eb2427482393951af23a8c3298843108a2f648028f01006e0ac492782ab1d72495c85f93cb1d2a41fc74e908d14ee29ec54a909327362c0c9c092090b8632ca6bcc8391076176c3cc8dbd108e20643838ee11af2409c3dd8faf0ff24a0a789cd31107a380c1e183c1109a0eec42893f5106e39244198f85108e20649a591ff210220bc91689f11c762a846de80f9137a49d480e9263189232246528b6b15ee29bc8f492b310762cdc7a28e0f1dc21c1c7518653108621145ec9005006e0ac494493f72412170c6594e0f96d641149c78a7b273a42549cc8b07215e422c7a28a9521264e6c58190a7213a411c9ca93cb20fe297453b8a911d4e4e8c57f90a92136387c9cb8bab22ae27c441e8847078221341dd8851103240741e19263189232246528d7b25fe420c78a8f4d211242cc70e93a1174e2efc9da92090b8632ca9a5d3f5106e34c441e8e03108e0f0442683bb10a2206407c92df24ea39244198f8507864d2c05c8d2f1c1e20bc08f8f131cc60e6c1cc835b21ae4ce441c926d1e221c8c89188431d02414c7f187070dfa1fe440484c31c8a20ec941c8c122654ce607c80c1108e20cc994906f03923a040c881892672418c74392829c1f34c441e80f910664fd441b8e491c060f041e183bb10a221347c2927526960304697884710324b7c80e8c89194a2bdc975922d13e2383c7b3811f022e048477c914107360e741ad90e51f02339c65992091d7246ac68491991a8220ec59b8e97178a41fc73088390f3249b42ed871f0e423bf489c8e810a9a15443b692710ece3da437e8d8f0dbe400499187d50b524892730cb6b15423d146d9909527322c1c537908d14f62a54849939b1606429c84e9047272a4114857908b107a03e44de9263108e213440c8c49106647a49598a5d1c8229dc74a938117b22f5c32980510e0e361438f87230e42210c5d98efd1d3644e47f88e8103d243e29a5c847109a206401b93531086195c9a553f794de20cc8f4938f14f64e7484a9399160e26f49598e291d2e41fc52e8a77152e424c9cd8b03214e42748239395208a42948458d2f2356390492793f69df320dc4198121022e044c08f8f67109a21444238819245a20f407c8e4925d64b7c0d68ef9107249b438f87230e424d4c42180c11e0233fc9a680c7107639b42ed8efd1e6644e40fe8e8121f23da468e81f69df32a844268851108e20649168837107a03e472492eb25be40746448ca5106647a40cb92b31076170c65992091df22114730865301821c1c86681c51b0a182c87c871f1dfa3a0489c4ef9908e213440c883d01f220ec2e188331c920b7c9448f8121c22f6432982730e0e3c646c28d430e4649ac42150e196d62cdc57b904514de4e3c53d939d212a4e6458390af211620ec7a28a9521264e6c58190a7213a411c9ca89bd279641fc52e8a7715223a9c9d18aff2152426c70f93971756455c4f89263109a20646248833106e3924870926d1df22c442d0920f0b4638748c893a1174e35345df8e0d276a45248448d7b25fe420c85a50e1937a1c8c9a988431a5e47ec8708e4127ed383e698883d1c060f0c1e0884d077621449fa8e4910663e144238819245a03e493a901d191232947a1839b073a32cc90490e5106e20f44198e491cc621344238819245a03e497592df16d620ec70788451cc2194c86e8707219a361430583e11e161c7c77e91391d02448a707c83b1cc6340c41b90d71e860d6c1ac92eb108e213440c92e51542383c41c926d0bb63c2c38f872126a63bf4891932d1d0244cc89c87d5229d383e59b8af7208a20ec7a28db3212a4e6458390af2116398c4de8847109a2064537883323d24bcc959938f279629ec83f8a9514ba424c53b939b15222c0c75390a72746427457f904721524e5484d8e1f272e2eac8ab932924da2c449078e1d274235345ec8653269535369318c4925fa4ae4927926b17614ca67859353265149d6698883d1c06211c1e0884d0776214440c93f5106e39244198f85106a045c94e8e3b0316398c1cc907124ea2114417910d21bb20cc41e818b022e213407c92391d8e43e40e1926d10714f1683f93b31f4d380e70192651075336e21d8449206e1a247bc5125908e4fbc9104e039a6220f4701884727de0ef4428884f27ea20dc4198e49106a045c94e8e3b0316398c1b7835506a63b1486b9221106620d40c591251a26448c66d93c5109e392441d92771e72132c94386c301e603fc422805f21ba43f487d8d4d1a0633bc7078ef31a32469c7658d5710a620e473685db034a069c7e7917122f61e8c0678f17206e389c69e8d7b227a39a413491269c07) (ReplayFast.packedGroup 6 0x3e144238819245a27c47a181210226122c732933f1d463eec4228bd910862ecc58891fb22b63d5c9d7909b2332387c74b939727893de69fa8d31107a20cc66d91ff210220bc7018e49078636f41dd88511e2610ec42383c1109a20647c2848b1ef13eee4268851103239642ed87651f91336e698883d01f2336a946c847109a206432b8723268d336e66d84cb1e7220ec698883d1c060f04423884d0776214440c8f13078641e441c927527ea39244198f85251a3eec6db8f4321023d9c417843b109a2064245848d1cca3e5c6f1876d0ed61c8466e4db79a622dac9fa883d1c060f04423884d0776214440c8f13078620cc93a8e49106e336c79c84cb19ce43944f88db7203a3e146448ca5073a0d641ad8cb3204648227ddc833106e045c7dd8e62a0472bdc822884d103241e45888b371ea6422c5378833107247a49c78a7b273a20ec7a28a951d5a4e645838f59213a411c9ca93af23323a5c83f8a5d14ee2a44755939b16063d5c84d8e1f272e2eac8ab9023106e39249799263189212348d78f9710862ecc7638bbd1542483c70e93a1174e4ed45dc908917a24674726937320922ed47158ba12042478c74a8df9210a385c790928f023e397c73153afa5fe4eba7ddcfbb1fd245248eed1dd1089397e0cb9023109a20644198e49091a46bc8a88e5f1f2e210c5d98ec726a62a8479191231a2e07240c880c305563c947738e11018e466481b8df71fe23a5c6bd907f1c964e9266dcf131a6220f47018847078221341dd885110324fd441b8e4910663e141e18cdb248e4d0c6b48703108a210c8f890da99b720ec78992751a6220f47018847078221341dd885110324fd441b8e4910663e141e192df19b64a747a190811ece20bc975843b08924e147bc84871f2e378c390876d19bb3bf489c4cdb9a6220f4701884707820eec4268851103220cc78983c31c923e141cd83990916336a9f9cb37271e29ec9ce883b1e8a2a547569399160e3d6484e9047272a4f2c83f8a5d14ee2a44755939b16063d5c84d8e1f272e2eac5de90451ea6422c8ad92631892483c70e93a1174e4ed45dc908917a24674726937320922ed47158ba120424a549f98e94a29320cc41e818b1d62464e0e18f4a99b735a438186fd10861b5c8298cdb105d3c4e93a8d31107a380c42383c1109a0eec4288819203a0f0c9318c49191232949fa883710662bdc5378e4901f23c4c79c8db70996439467389f1232647fc3f48e3b1e8642048a091cd19662a840899209229220e43cc8d0b961e20e44de885124c62dac822883b166e39b47a28f53034a3ccc6d9908b22e207f484a9399160e3d6484e9047272a342c9c78a7b152a424c9cd8b031eae426c70f93971756455c8c893cb20fe297453b920f1c3a4e845d38bbf276a42248ce90491c56408474a8e311d0639ac0138cdd0181464642885db1346269493e8477257d342e42888391076176c52a8a53029604e487c8d0b03ed452641e8833210220bc72491411e8627c407c89bd109a2dac57b904514de47a4959938f10762cdc9e58a7b1e8a41fc9ce8a9514ba42548498a7727324e6c5488b0716063a9c85790a72746422c84e8aff208e42a49ca909b1c3e4e5c5d591571b9a2c449078e1d27422e9c5df93b5211246748248e2b20423a5485f8e3113ae4bfc9b39083019a45246fb83dd07b249ac8c888430b461c8c2d08dc69b9b071c0e890f902a603026b8cbb117b22cdc57b9045271e29ec9ce909527322c1c857908b10763d1454a909327362c0c853909d208e4e549e5907f14ba29dc5488ea727462bfc854909b1c3e4e5c5d5915723fe211c817920f1ae2154470e906327421ce48d98e79178e1e3c6e6918b1ced464e78984cb13e234c441e80f91c924fd441b8f3921ca36dc4de92751c06211c1e0884d0776214440c901d0786498c4198f85189232246528b6b15ee4114537883b166e3d146d9919310722c3c3cc926d0bb63d4c75d871f0e461c8476393532116210c5d98efd154202e469782b1212a495c75c932d27324f2c85f8f27160e41fc74a8a771eb24234907909d14f638748238a9527424e54849915b27362c0c7ab909b1c3e4e5c5d58ba7177a4f4c7a190812282048486b93f122661f943ea8cb31bf648249479096a7a70e741ac8cb327e24f4c9045193966e20ec7248f13099634c441e80f927ea20dc79c8f811b6e26f493a8e03108e0f0442683bb10a2206480e88331f0a0f0c6448ca515ee29bc8f492f32566464c94e8f43210245048e68aa102424054659920921c2383c73391491f721e5c8c887231d76168c42185a103a2486a870c84517b2438280ac5c31075464e93a883b1e8a2cdc78984cb13e23924698883d01f24fd441b8f391f0243947018847078221341dd8851103240741e1926310663e146248c89194a2dac57b839d06b632cc90491931cc6047c08b8aa1202a3a8c3298843108a2f6401b93f6a02b2dac59b904510763d146d98a6f106647a49c78a7b152a3ab49cc8b07215e422c4de92b3279641fc52e8a7715223aac9cd8b03214e427482393951d4e4e8c57f90a92136387c9cb8bab22ae20bc41e80f9108e213440c901519c634bc0608eb91c823a54810919f1c5642cc8248e1d27422e9c5df93b52112467478a8b11251e49b40ee87211fc23da280acb6b166e411441d8f451b66))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e9c5de8bb921762f449b98bb5174240b47b38f431cc63cc4891839b1e02345c0c890e719ce031c7f8502da6a61c8478588510bb61e6441a88c122723a042a685510ece3da48169123200244ac41781210b521f5437086df26464892703c835278a03e4419883b0b76170481193ef203a0eec65285c319663b8c4f88af7118216d469083c3189237347e98851108e381c89c8f6726424ca47314e079d923a0470390f9245249b2811ce3f25d6408c7c04e07962247a49598b6b24c631244de8aa1106a3a042a6855121f229bc70390051a3e486c9f992af047e2eca7e9c84710a203e4764925b24c6329441a901d1fa6339496f93330e6a1ce47d48cb309a2211477189f121ce3fac9478aa1106a496c83e8db3212a4e647428bd9108a03e441d8b370b7616d457b8b6b160e42bc8458e3110722c3c93691c91eb21c8c9a9909d14de210c5d98d2f208e347c67e8ee7272a493c977d15b1e9938c6550883524b641f46d9909527322c1c59b8e8f1d2e41fc8468bd9108a26f495991e91c62297474a8a7d25de408454a8a9121263a9c9cd93a316062bfc85390a9213a426c8238e1f272a4e5c88a8b1124da1c8c9a988431a3e4fda88acb37154220d483e8db3212a4e647428b07215e422c5d5915715223a9c9d18aff217229bc9db4dcd906a20dc2dd883a9c07380c9ca5321a78a0eec4288847106a4fbc8318ff91ca63a8c6e29320a05316548145141a78a0eec42883c3078220d49f78ea3251a361493cc4c70e0d496e426871f24b534869e28d210bee49e442683c1224949e641a9279109e170c41d527990664fbc41a8aa1278a34845378e8101f217dc87c888f0782211c1e18c490fd632cc6528c89203a482493c91ff0afe3b3c08990810106450457b885124c615442a6925916d614e429d89bd27ea20ec2e089f11b9a20e45878799222a1e046ee9191200600e40608d0d19fe39b479981fd03ee33d468e8d0b14a64d34935902ea22b34849e285f716d62cdc55088350a6a2a246d9909527324fbc4198a6f1d0203e487c888f0782211c1e18c490fd632cc6528c89203a482493c857f15ee2c1c2a6855110a2498c04191ff1d9e450441d85c113e237345878f59213a411c9ca88390f323a14857908b21ae048408990811f0a496429c853b0a7a26f49fa911527e21eec9c78a7b152a424c9cd8b031eae426c70f93971756455c8e69005006e347c90d8f0105563ae467f82d1269a032c7228f271a1635048998a771b6a2f1490792711c3a1fe49d08faf25fa194c5ec51cd905e498c4238aa1106a210c8178cdd1f62396c4d189a51ee611cc83a4dcd96d620cc6e681c52436381a93cc8370b7620ea88ac3bb10a220e43cc8847222a37f2703ca6f106626f4550883510722c4495991e9205d348641a8d21109e170c41d4d21a3fe4f1407c8aa1106a4fbc80e83c107760f0c4268ca510a2312469080830afe1fac7a18ebf19663d9c7718833210220bc9758e0710721e6493c85f50f7629bc729884505be473489c88c1107539d68ff8f731b3a44047cdcdb91f3639d28e6d1ff0afe42040418f431d7e343c57b80f925be36d426889f1239a439c6738d0aa4f34f141e0884d0776214441c879901063e1442380f9106a4fbc88f872310863c0416892791e323af489c88c11075445688a93231ed1381e6908083106a4f1407c91ff0afe20cc840882f25d64fbc80e83c1194a0eec3f58cb31dc63d0c7b38ebf10a20f0c9318c49108e21344de8aa1256647a441d85b50b8223045b58dcd13e244e45888ebd19ca4b7c999873524763c646738f811b6a211493a8d3900a206240a993db14de0304421902b1d4633743918e070ea635c2690c835106e16ec41d52ada2463d2c18a93229c9b021486350bba17639349568bcea61721145ec930a9a3f347c690808524d548be917882e9d5f49f46fb89a308ee26928ecc84d0d4647626c5ce1b216e2eec5e68bc91b163abc9c9939f2085408e1cd9081105d337639186571f5d46de23491b69b6f34cc79a53c5907a20d42da883a9f771acc35e8df69ccb211c32b93e4a45b489c7058f6aa1973d8434b90ca9b7b496487c4f798782499272cd15b25813e96426868d1f494ede41d8b37259a42cc9db527581f243e2701d09d208d4fb69f690b89e27045c76753cfa17e4f3a69ec80123c14fbe9f788469a7334e46a190e6a77742e482490b3233a387484493ba9fd320dc09483591e853cbe41b8f2f07363fa29e8ce951c3a40849d08e2b174e4f429c3c835024e4e1a7a6cdb3212a4e649c791991d2e41fc52e8a7d152a424c9cd8b09137a3fec74a902114f22a4475393a3160a429c84e9047272a38ac8248b012152426c70f939725fa4e8470e90b321723d349598b0e9d6742b475992ad179534de69b8d3d21c939a66768e6899b71b0c9a04d31907a491c4689134a7eb4fd441b88331a6220f47248cdb23fe3d0c0908f131c06211c1e0884d0776214440c8f8524ea20e472c8f790e424fc293ac83323d23de6698883d19b6380c1e0884d0776214442388191ef23224652901d0fd232cc9048d3116d62cdc9fa8af7106e20f44198cdb1c762a8493a883b1e8a36cc84a9399160e29bc9c78a7b152a424c9cd8b03214e42748239395208a42bc8458e03078636f41dd88511e2647fc840882f08763b841e0884d1c92) (ReplayFast.packedGroup 6 0x35266a48832a75b275497f93ac9cb720d42e088371066210c79e93c523fe42043f583bb10a20f0c69093ef27ea396c7cd8f652006126c8644e5b905e0f0c1dd8851108e4fbc3298fd31f5e4c34875910107ea36e431b862f1b2a4e169c284b11bfd3d96419883923d22c445d98843106e29bc9fa8bd91f36400c01c90231bf6385c7e193311eca0c4c83d502393e22a845448db3212a4e6457b8b071d0a3d64852908b106e4e3c53d8a9521264b14823939522b6382c9479022a61b211c7e9930d1f5d337641783c30d3a0eec428884727de3a8c9b8872319ba396c7d88fd323853fde41a8ff70b7620ea7fbc8351fee170441d4ff7a7de40749e283bb194a34841e188511fee41e4423869d1066452c6598ee3228237345d9884315ee20dc41c925b24c63124550883513e24dd44228fc51ca6194c6978e471e161c84417907d011e047c84080311cc60d6c1cd8f23224620ec59b8197026a07241078211032223044d18f2919ce43945b591391b26366472582ab1e4a3a3c77380c71d2e42147f893dea6eb4fbc9e283bb1a4221447fb9079108e1a7441991411b9a210c41b883924b60b7c86d93751a5e023c08f90811fd600c402b82231f5a006c1cc80f3041e03fc6768f88a29720d42e1883a9a5f4f141dd8851108e20d49f78fc51ca6104c6e287211c0e44e271cd1991c714dd669093c5108e0eec428869d1fee4fbc83c88392282496c9ba883b106620dc41a88471b9a210c79e882f118234bc89c8f67229e385c7e180371e4534be41a883705be20bc76e80f9278935266a48d2ea6eb20bc9e293ef0776214442388351ff2371441b882f26ea20ec16f883511823b7489c537581f24f128a0c8371a421a747fb88352282210c5d993750b8220ea9bac837106620d49e288470e82211479e82df1d7a34849f783bb10a241e441c91e914de4dd4047811f1fd600c48a5805704463eb400d80f3041e03fc676c27f19da3ed472e5375a78a20d44238741108a4dd45b593ef203a0eec652873d19663b8c428925b1f52382c39c907d17b234841e19079251e38829bac21126e93886550938f14f64e7484a939915ee2c1c7428b111eb2429441b8a9521264b1484f939b16063d5c4f88e8f1d2e41fc52e8a7715223a9c9d18aff2172428c710939522b6408a8a0c835278a211c3a0884505be4fbc69083c30d3a0eec4288ff724b63ea42a0853f27ea3a8c3919141251a3f4c9238feb268d3fde41a8ff7106e16ec41d4ffb9ff6359c8424ff790663fdc4238ddf106a1ce404193c50afe47fc840882f106a20ec460913901f24baa7fbd3c50afe47fc1dd8d210d3a21444238ff7107216648ec8e5725a23d9c76752d19a424f141e1869d0afe47fc8408839077621443cc93ef0b32432496887eb108e4fd4825865b0c9a194c7cd8083278a4fbc8648839210220bc1dd88511a4220d49fa8ebf21ae39d489c900322023b641fa8d9d1bf637cc28e90330bca215273ad3c5106a03e4975504b90721e642cc869d108e20d47f18fab1fa6412c89c8e751be2366c6ce8fcf2226202490c91e0a5a320bc3f591ff278a0f0c1dd8851108e348441a93ef27ea3af43a0853f0a821dac3ae8fa9108a3e6c7e982df2006440478c83f925a23b3495e4ff7a78a15fc8ff9081105e34841dd8851108e20d49f78ff71ece14fc6e285071e863b046e68ff91f8a37ec42188451c2e3cf47e180b71e453fde7fb8083278a15fc8ff9081105e20d441d88c1227203e4975504b9ee61d4c3a8882f0816104c20490751f36412c6ca4ff7a78a15fc8ff9081105e34841e1869d07762144423883527de4fd42a08ff710863a8c1fe8cdd1f623eac7e992e69fef4f1475e91ff0fd620d44238741108a0b7c78c8ecd0afe42046908aa127ea3cf40418af70a6e2a246d9909527322c1c423874117b221142a0873523d24e3c82293ef203a0eec65287eb19663b8c1e1869d10a24bcc41d8b370b6a17048578b6b13e2422c7fb8ea30ed62ecc7ae8b111eb229bc84e8a7b208e2a549ca909322b64e6c5818f572136387c9cb8fa7274238749078a7714ba41fc74b91991d1e275c94785a723353fde417869d10a2211c7d58fd3268e3e6c801910107ea0fe41e88d951dd21ec47f38ff70dbe177483a5347905e211c1fe8cdd1f624b9e97387510ea641d2829c84720a6211c2a78e811e9600c40e1912321f23c2c9239137108e1d9c3b493469a5f044c99851938356464a703cefd1075408e550938f14f62a54849939b16063d5c74788351d2e41fc52e8a7715223a9c9d18aff2172428c70f93971f4e4e849078e1c9b7b2144423864d0dbe44dc37f87b1248e36f48954fd38dc2137437f504b87ea412a7cdd1ff1f3549967859122a24b21442ed90009a434f1441a8d21109a0f0442785cb224934869e288351a420f04932883a9a4320d46908083106e16ec41d4dcd908e4fbc751913e9a4320d4690884f0b8620ea690d3ef278a348441983bb078631246e68fd3108e214407c8ec924b632944de8aa1106a407441d8b370b76170c7a285b50b822bdc6598db316d627c48228ee3212a4e6458390af2116408c7038839161e1e649368f591e123c2c3919353213a29bc4218bb31a5e411c68f8ee7272a4664793915b1d2e29dc83f920f211a387453d93a1152a424c9cd8b031eae426c70f93971756)) (q (ReplayFast.packedGroup 6 0x4ffa90bc84f107a03e441b8083109a414c9e293ef24421a749438497223a485c7fe4f85a78a20dc41981170106398c41e80f9109a414c9f78f851e5e4b94423882f108a194c86e52cf977a4b3c5d94f799ef2447281ac847109a195c39192c520693fde3a0863b0e6e18c45518bd725763fda962c6ff1002447297cc84500be357497c4ea99d524e8a7e9d13f10854c564288799262a3f22789cf13106d3c568448df725523c52946c6fb1fb9414e8ff93c5106e20cc08b8ecea15b42b49c84d49a08e4e526cbc7cf0f9a365a885cf0d1ab2442a72dc8d1265546964198117234a3f5c8a44f79900244da9d8cbb527614aa6954882ea27f211c32b913ea5fb4a0497e53258d32138c9924ff7978e4e02897c083006e44ba9e2d3c51fee213441a8f7910753fde9e28ff7106a3de441d4ed99db220d2690c59927de1a747cb4d979fda365c6fd4ff79fee20ec42785c3106944be42182ab225e030a76cced91a414fb654893ed276d348620491389fef20d47fb85bb10753fde41d93ef278a0eec41a88471fee20cc69083c310a2396c83c8839106e14f434e8d49011e047c8408e6307320e6c82988431f06125c9464d49906a17044f893ef1a424f141e183bb10a21a744238d49108a194c7e98bd71fee153c5b58e5b20f22c4457b8837154214d45448db3212a4e645838f5914de20cc41c91e9271e29ec54a9093258a411c9ca939b16063d5c74290a521164074652914b19663b8c92d85510a9a14e429d853d24c631249fa882f19ba36145d987210ece456c8418e9720fe297453b8a911d4e4e8c57f90b9214635b470f8e1d272e4e8497e918923ca37ec1fa83cb21d5352641d82df1a424fbc9e283c30776214472d9079107220d47fb8833106e14f434e85c11a92023c08f90811fd6398c1cc924720a64a344214d49906a17044f893c5108e3fdc2a78b6b1a424fbc1e183bb10a2396c83c8b1115ee20dc5508535151236cc84a9399160e3d645378833107247a49c78a7b152a424c9629047272a4e6c5818f571d0a4294845901d194a452c6598ee30d3a496c2a8854d0a7214ec29e8e8124c631249fa8cdd10862ecc79e915b1a923e9c39087670eda3f4c8418e9720fe297453b8a911d4e4e8c57f90b92146387c9cb8bab177a42ec6b68e1d27422e9c5dc8bd126e62ed45d091e3252a37e470b8dfb251e4a5c7fd8e9520424eda94bc85113ae4bfc77385a70b5e383494b4d6d9542483c41a5083905e21448cc8e8f13ae420c74185a70b5e35b41e692e31fb93e9e7408835108e20dc4198d2127de214483c88391a92153c5b58aa10a6a2a246d9909527322bdc5838e8516223d64852908b14de47a49c78a7b152a424c9629047272a456c9cd8b031eae15442a685390a764fd47cb8fb91f4e36167cb882f108e194c7778d85261a478424890ea9f4f2f6441788350b8227c48f48af716d6348455093ef27ea2cdc24d909b21d6387c9cb8fa7274238749078a7714ba41fc74b91991d1e275c4ea93ad1d0612bc6b69161079a125c8f988549cb720d49e288471fee20cc41b85510a9a14e429d853d0a9e3a0469083c30d3a0eec4288ca527de40749fa91ff0fd642046598ee31cb621143298fd32766166472b90c90e421d9c6de91c11b7239e48c185d1205a4e142e7502da05a20ca9d9d3f5106a4f14690853d0a7614e4423854d0aa220cc8ff908119ba2ecc1e183bb15424fbc41d88470a9e2dac29a8a891b6642549cc8af7160e3a145888f59214a422c41b8a6f106620e48f4938f14f62a5484992c5208e4e548ad939b16063d5c428869d108a194c7e98bd723fe15442a685390a7614f47409263189217044f893b31e161d9c6de91c1166e426c70f939726de41d409091a91e854dbe41783f507b6479484191b31d1e4dba83ac71f0e4220bc87590751bf6385c7e18f68a76717044f88a891b6642549cc8af7160e3a145888f59214a422c41b8a6f106620e48f4938f14f62a5484992c5208e4e548ad939b16063d5c42388450ca63f4c5eb8faf0ea247046ee8f73251e3a3c74b907f14ba29dc5488ea727462bfc85c90a31c3e4e5c9d951c1a38220ba9d9c8470ca63ebc7e9882f24c631247b9930d251e43ac74783f51d2e479483f93b32365396e41a93c51a423fdc29e853b0a720eec34e88511cb6166472b8f9b10754e1627184d10df93e6e9f783bb0d3a20dc41988470b3243248164e5b907620d42e08839106e4f144238ff710664fd4690853d0a7614e42a6855123fe420466e88431e7a4fbc80e83bb194a1fac6598ee3105e29bc2a78b6b0a6a3a041e1869d10a2396c78587210e3e1d9c3b68dbd1fa63e6c9c290751bf6385c7e18f68a70b20bc1e1884721d644041fa8db90c6e18bc9c288549f3720e48f48b111766210c9fa8bd91f36400c8f79023254e3f0a72dcff71d0220d49e28847106e20cc9fa8d210a7a14ec29c854d0aa247fc8408cdd10863cf441c8d490a9e2dac5508535151236cc84a939915ee2c1c7428b111eb242948458bb314de47a49c78a7b152a424c9629047272a456c9cd8b031eae4fbc80e83bb194a1fac6598ee3105e0f0c34e88511cb61e046ee900322020fd471c86531fa63ebc6ca8d6f079e191499f86b309223e946fb4e39966e426c70f9397106a17044f891e915ee2a845ec849b1f4e3e949d093ad1c71) (ReplayFast.packedGroup 6 0x312407880f7248e0e746598ca506b63fa482290af2116398c8e7901d268648d47b0869110862ecc9d790191f4642fc7328ee31bf241b474a92bb2702061c9af8bc7178a09847f84d299cc620cc740910520da34a281ecf7d16d24f1441b8e9b010620cc59b8af7208a29bc8f4938f14f64e7495989bd10764f2c83f8a5d14ee2a5c7569399160e42bc84592870b6a2a8c849939b1606429c84e9047272a16dc4f88f131e2a0d6c42280fb27de211c08b8e631e6e213491c8cef0d7a4ebc85f8e952042458c75393a315fe42a484d8e1f272e2eac8ab8c890ca62f5c931903d1892491c1ce8cb3194a3fa46988597162242e48598e1d27422e9c5df90bb1cca4aec7159049233a42248d68e1b1c462eec8438bd11d663adc9c88cb5207638946c58bc70c62418c7f187bf10164782732c7210e6e418a8ddc7fb0ffe46ec3df91e099df03ec329924710664d0c91a87011ec2210c4058fa3006e41b40e48e811e4646ea91cd3c5106e020c419883b250e23442da80fb248e045c78a8f37109a3c4c1ad839b07323fa47318197239e211c82993ef10a248e402f92f1237a44c4995859719de4f1c42187230cae1a5c732921f1dd2447437f8de920ee37946e18dcb2496369473d918d8f5a1ebc8c691950eae35cc37453c7a0324f1a677d239278a20dc74d8083106620ec94385b71e2a017c86985b51e260e6408b913119de4fbc92388d125e24cac0c38847237a473c7f48851244e3cdc652839d1966407480f90871912388c1ad8e63032e4ad455189f101f6312407880f7109a0e3c95989bd279641fc59b8f7d16d22bdc32993fd0c761af49f29063275e210c5d9871f0e4242fc7f892cd1ba54ff607d865310a2491c9a192350e023d843df884324963e8c77481c5039e4ff291cd3c5106e3a6c04191cf1e2a3fa442892271066045c79b8ca51e260e7465993ef203a407c8438c891c460d6c7318197256a3df45b48b3715ee29bc8f4938f14f64e7495989bd10764f2c83f8a5d14ee2a5c7569399160e4a1c2da8aa321264e6c58190a7213a411c9ca85b713e2234407d8c4901e203dc923884d071e0e6482290af2116211c4228bd70ca648e474081872656165c97b804901aa05b47db89d5150e42fc74a8ff727ca210c5d98ff126bd4bde94388371d36020c9e28833022e3c5479b884d27de491c41d88d11e260e641c785b5108a03ec423865324724cac2cb8e8117ae473c7f48851244e32941ce8cb3203a407c8438c891c460d6c7318197256a3df45b48b3715ee29bc8f4938f14f64e7495989bd279641fc52e8a77152e3ab49cc8b071546424c9cd8b03214e427482393950b6e27c4624839b208a42bc8458fb3226233bc7db86bd275e42fc74a92f71fee2f148318d6526a63f0c7914fb7a50e20dc74d8083278a20cc08b8f151e6e21349f79247107623447898399071e16d442280fb108e194c91c932b0b2e061c7408bd7239e3fa44289227194a0e74659901d203e421c6448e2306b6398c0cb92b5154616dc4f88c4901e203dc59b91e914de4acc4de8f7d16d22bdc9a192351f6e1efc348884317664eb48318ff10e6e4aec9af523990a203c407b8837010620cc08b8f37109a3fa4731938721f643fc41780492472072c0e18fc31de63ed4885933705e2402a78ac83b250e16e44274d299ec21a5c7d1884299e32a240b38a86a71b2eac9db529590862ecc94a938c9fdb3fb424e4e9b906e3a6c4198083278a20dc08b92871e6e20ec2dc884ea217072c0e1910aa36746cc6788d289d374a1c426859f20a620dc9e293ef108e4cec7c18f0b10863a6c7408eea9d374fbc943884d0b3e13bc7be913511a220ea8cfca6f271e29ec9ce909527322c1c52e8a77152e424c9cd8b03214e2a4475393a315fe42a48509047272a20cc85f8e95233e428c70f939717562ef482290a52116456c8598e9b1c3a4a549d08df5174e4ed47088f149efb4a1c7be884f0b7220ea7bed2870426414c41b83c107762134428808310663df47648ea110713df641b93ef278a414c94383c1108e3df40418ff3109a08441098833022e3b24763937d1f2e41bc2fd80371fa53df6426869d0b3e20cc7638f969fe74a1c41b93c527de150c7f95287907a20dc9e2928701f220cc758888f10a2211c7be8083022e398c93a905327de48841e083c3109a3b24763926d107245244218ea3206a3de493c5287907a03e441b808324ea414c9e28833022e062c7588e631efa4a1c1e383c11dda211c427932510854a1e271883d10663ac44478851022e4fbc426922320f21a741e18839206a45244215275907a4f1493a8851111e03e475888329efb03e49f792e91efa48ea93ac83d20a64f1441b93ef1066062c04180f924ea0f04423884f250e3b1493b883aa4eb20dc41e8833278a045c0418e6321ae062c93a925901f2485c82993ef109a3e1491d8d691072474c3cc8f0925ea3d842428e189ad3213c41b883d10664f14041818b24ea03e482993ef1f3e4a1c7fe5217907a4f1441b93ef1066045c0c59217078e0f04423884f1dda020c07c884324424a1c24b8d68a42f211c7c2883d01f220dc9f793c51066062c93a923b01062134763921726ba211473e88b7244139f6419883d278a213441b8ec701f24fbc0c59275022e020c731905324da20e48a481c31cfa210c79f93e70ca2))) (q (q (ReplayFast.packedGroup 6 0x3c49238837107a16d441a8f1306b647fc04181171cc63cdc7f488d10b724bcc698932b1e8e41b487f8eeb1a264d5c6b18ceaa5e720dc0418e6319fe414c2cb883925e63a4c80c8fbe9a5320f42dc85b50b6e4b9441b91bd106a045c0418f371fd23c4c69488391ef60cc419d8fc3108a194c9ff8d3b1e463e2a694d1ff107a165c9368d3126a634ea7bdd053237a20f42dc85b50b6e4b949238f8d1ef620dc7df88351e260d6c8ff8083022e398c79b8fe911a24bcc69480fb248e20d441e8d310b2e020c08b81972032210c743913ea03300dc80c8df90706431c9bc4e87832e045c7438dcb26a63c8c6c493f903863a7a6e5c6ff0dfa372c88e8ed31dd24c046e18de91bca36944288e7b1d3e0ec41d7918c9d0f020c743865711b6210c9aa9164a5cb20dc8de88351e260d6c04181171cc6414c764884725ca211432993ff1a764bb416890e51f02350c7df8f8b02de499296fd2df23f248ea7a0c2d11e813a7e1be837f1d3d4ffe01693fea37b213c41d85b923793d469548f509c37386c85b5291978a4a42943d295250d46f641e80f91066414c41d884f2122170c41a5365907a414c0f690f6a7874a8c9e15153908a3574199905ea34346848a952879bea4ad49855053906e4f144239053108a4a1c9b2833b237a020c78a88391efa4fbc41981171e6e21342cb937b0ba620ea9b2d28726ca213a9abd357106942f685e8ea4a2bf457c752539da73a3ab26d9cdb321294e669ce9094a11b423453e4e9da11a29ea9c7d38f14f53a5674a8e9c9d5b3ab49cc5095a12a4e62755ceab2735424e849939a9d333a6483f50e39062438c8724d978b32365a956d2ad106545d66889174a7cf4f9c41a530f8d3a4c3a732ce65108d3486690884ca1971a74865534da69a20c2963d2c710793e6675e83409e13491c2784e9b9d02155a91ccf3905cd39a675e87449a0334047345267a4ce2132788d1ff1e2143269f790c8a5cb4b9441851f788aa47da812cf39204939c68ff8e709cf347fc73c50539e2a20e4423883701064a1c82993c527de48e474d8e811066045c7898f091e6e21342cb884d10663e0c764884322a23baa784c84f250e16e441d4e9b906620dc74d884d01064f1408b8f37109e4a1c2dc883a9d374f1474d88331e263c241ce8cb3106e0d6c1cd80831fd2045c7318847250e3c5441c859724724fbc82983711f3233fc6528b0f1efa2da457b9045203a3b243298f831d4249b48a888431766214480f872126a63c8c91f92611dd648b495a908714de4aec9f88eb91a26345c6708c49031a32247118db3271e29ec54a8ead27322c1c7ac90a521163cac4f892e523a23cbc67390e517ae2a8c59b8e6d1a1235040d28ff1178a45c48ac92a51e993c269f792871e2a20e42cb884f0b72211c39d88371d36020c41993c5022e398c91c90531e260dc47cc8cff1d92194c7c186c31d423c244218ffd10a21e7c91f92612036336c9ac8e1105de3f8c26f8da50dd237b48c086eaa4733c5441c8847106e3a6c0418f7d250e414c9e293ef01e248e48e78e810a9e20cc08b8f131e6e3fa47318399071e21342cb8f8310863bac8a88f6126ae3e8a8e7d239278a473c42688a71e2620ca8e7cf1510723df494393ef0b2e34c441d5239a50e213c2dc883a9e2b20dc0419287278a20ec78a9239239e16dc97251cf908a48e49e288331e263c5441b8083022e3cdc4268847250e4fbc8e78ec92209473e9e2883720a64a1c74d8083108e20cc7898f1524720e6c41d85b71f02013c797882f239e045c7318f37109a4ca41ad93ef1d92194c7cb8fd1223a3ba42f9923f1a79473e1cd8833107616dc6738837022e398c79b884d26520d6c1c78fe9239e4fbc4288ec90ca6441488e8ce31dd23b4c83780c125da41dc0c381c5266e40aa91cce9b01f6491c41b8083278a20cc08b8f151e6e2134789839b07323fa441d91cf108e4a1c82993ef0b6a48e4694903d00be44c486993c710861c8c32b8697258a3ba2869d3c5106e4a1c74d8083106620ec2da8f131e2a0e6408b903d00be44c42db90d31efa2da459b8af7208a29bc8f4938f14f64e7495989bd279641fc52e8a77152e3ab49cc8b07215e422c551909327362c0c853909d208e4e5479b884d27de211c07d8d291a62165c5888f572136387c9cb8bab22ae48e493189f111a231241ce8cb3194a0d6c7f48e6321ae40743298e6525763b0c5488ea727462bfc85c90b31c3a4e845d38bbf19de3b8c9da9089233a412471590211d2a42fc9b392ff275e481c35e934299df03ec923883b19de46ec35986bd226612cc919503d9efa2da49e288371d36020c4198b3715ee411453791e9271e29ec9ce92b3137a20ec9e5907f14ba29dc54b8ead27322c1c857908b250e16d4551909327362c0c853909d208e4e5408b8f151e6e21349f788471e2603ec6948d310b2e2c447ab909b1c3e4e5c5d591572472498c2db89f118920e746598ca506b63fa480e88450ca640f49c086bd275e42fc74a902122c63a9c9d18aff2172399477193b71fee3b029c0d3ef278a20dc9438e9b0106211c41981171e263c5479b884d01f634a481e88450ca62f5c7be883b1a62165c91c926316d22cdc57b8a6f23d24e3c53d939d256626f49e5907f14ba29dc54b8ead27322c1c2da8aa321264e6c58190a7213a411c9ca85b713e2) (ReplayFast.packedGroup 6 0x20dc8298af7225e3b4452e8a77241e3d3c5d3808325114cce4238d29237a3f1c9be8837069e414c41a90910b32396c8ff91af10861a748a88eea9f8f34a48ff937d106e46f41a7907910a2211c2cc91af10861a7483587212532378c7e3915106b60d6489a865320a613bc98b84e3107a20d499993191dfa4d449638fc5201e20bc86d808f023e00c473192fb1e62344c9919077222e11e42328fbb27ae3ca487291391fbe43346818def044e39b47908f5b034a364c66f91711a014f5e417885123fe0e549eb910924963c1468290c5044e3d6a807c8471a524df42cc91ff106e46f41a791af09de41e4428883d258e0d6434e906b0e42378c8299317226a20d49a88efd26324ccc4219151082645fc89c8e171ece403a944c8431cc64a247c092fb1a0609cc89992b51f7e438c1d892951f2a312289acd2926fa166441b91bd108a44d407c937d1a5216644238837237a211489a90350b6a3e0c840882f20a60b7c8ef909124763d9c04191a4a4773e0c7674f959f2a0a9417b4f83906e46f44228d2926fa166489a9035108e47fc1a78f831086436c2da923b1ece045c0d980f9227d48ee9be8d290b32211c41b91bd108a44d481a869d20d61c841a791ff1bc63bf41ac93f1259a3e0c83c8851245a45441ad80f915ee29bc9c78a95273a2c1c41b884510862ecc8298eb5203e2144652903505be2f646448847208a4d442da8b6b258e43cc8488e55161e06240c88aa124b207c491d8b371eb2424c7a9909d1606170c2e0908b1a923d5c65989f122b6426c84393a91c4644bc7688a5d14ee483c7a791b318923e546738ecd06fe0ec47ec4ce797662bdc537938f152a424c5818f5721364ea45d38bb9273a2c1c7ac909d1a922eac5de90451ea6422c8ad883705be210c42890531f7e020c7c08ce704ce3fc4948512f908646648978ee69fb30bdc1528df500fe3f6497d9132a3672e9c5d98bab177a42ec4218bd9108a20dc8d9807f256a4a1a8d9ce632512340c95a91b2a01f020c23f803725f6403c88b5135907a13bc2e985b5226a3a04978537d907620dc9be8117106a46f49c393831b8220f4829884723ba194c3a0936510a23b0407c9350a6cb20dc41c9081105e045c41a8413108e1d047b3936506fa3a0483d8e652272385470351dd9b8220f482991dd01f243ca8eec8371b8246f49c3908126fa3d9c08b9053106a211c422931d107a47744178205010646928eed0531b8220f407c8e549a73045c2e08834a6fb4e1c7675035906a062c9784ec19d8220d44239081105e194c7328e0720694e1e41b9387022e370408f882f1ece46f41a781b3107a211c07c913f907a20dc8298e55247646929c3cdc1107a03e441b91bd1a5220e46e0883d2706211c9c3834f20a639549a8923b227e210c2e0883701064df469c8037032e071479280c2a70f0e4c1ac883503163c349789387266247729c1c83b270620dc99a8117106a047c4178dc1107234a434e91bd20a6211c6728f8d0b863c72672c847106a20f441b91bd20a6491c963935110a233942e18f1c99cb211c41a82df19ca211476088c120694e0e41b91bd1b8220f482993351ece045c08f882f0366211c694834f27061a747c688351f8203e48d2c83525d64d447a45383906a20f441b91bd20a6491c9c18e5525d63a0491d8f49918244e299ac839266a3f2c7a48d290d3a46f4840882f1b82414c4238f8d1e3a0ea48d285c31069469641e883720a6424419d8101234a211299ac847237a34a434e88391b823d2499a883d20a64be407c9350a5f346f4694869d107237047a4933520a63e3441b85c31f7e23047e0834f06b247fc41e913f10864be47eb925b268a4b9481a8845065e03e441c8837237a0d647e18edd26a63c8a76ec8371ff2371476e9138a68b3704829883d01f2395281acfc50e9245fa7ebd1bd1b8220e441e885101f24b1a8bfc413229e44e2972c837105e436c972917f10894be641e90532122062c080933106624be47eb8fbea66b3e3441b8359069e47fc41e9053106a42440c5810125e24d944228851266a3f5c7df8331206a4d127a4cdc1107a20dc41c8d29237a414c923931727064b1c41a8e81108e21447a49081105e170c4608f1d05be33944228fc50826371489c4f499e9220dc8de90531b824c5c41a8839248e4b1c4238d2927063a0472a883d26321a748ff834f22a241ac6f18f8324761c844218efd25ca20bc7d585072272020c9754fab90a2211c7908fab1ee61f5494652e5a5ca20da7a4c4971a514b9604780311cc6070c7984dc1908e20dc6e0883b022e16d441a4dc19a5213bc34e91bd0b3e20dc0418ecf1b82454441d93532246396c2da88349a5320ec41b8083237a414c69480f925ca43cc8488e551d0220d42e188c11e923d9c08f882f25d644e475e92de9e9320dc8de90531a5203e49729091106a23042e1884721e606440c48e811caa3d240418ec91e6e3b3c731923b23fe0d6489f8843006e486c7808f9d19fe34340e282d11a724d3469b8e3f1072339c7df8d41227249b46ed8f232646344c6708e6d10a606948b69173028a351c6aa8d571f3209b489e52e5a0a634a407c8f490b7216d49724d29908e20f42dc85b50b6e4b9441b91bd010620d408b8e631a52468434b88431f464bcc1988d311d023d1c68992489a6334c43df8f8aa5e7)) (q (ReplayFast.packedGroup 6 0x2c0c7ab8fdb25824a8c8478a532552074c7c94fdb978e2f14927824f04b63f6c9088d2b1f1d40fe34b8bb3208a3d4c8458aa323323b4434e89bd256642fc74a908d27322c1c7ac909d1a92456c4218e09108a47a47648dbf006e4a8c69592a91f1e29e454b903f21264e9c5818aff1eae42e484d90b32752386a9c6d3ef111e49641068b6b10722c4441891ff24460f041e18399108e0e746598ca51912482445e8f431c6e2a8c41a86b70d8237dc704883b0d8a2f644228b371e3a41147a9908b18922134428926313de4b0c8cc8ed1040e496c9c68f97260a4aa47fd8e95211a3d249cc8e13160e3d6484e8d49106629bc8f48a7725462a5c8b19093274e2c0c57f8f572172426c85993a91e9e2eac9678ba722ae4b049da9281211246748248e2b277a37e47aa859d106e0d6c80992b906262ec27aac9bd25663d527a4c9ef106220e441d92c323323b4435b86c127de223c92c91ff24460f041e18847117a3d0c6fb83990d8a21141068b6b16220e746598ca51912482471b885124c63c74624925b260a4aa47fd8e95211a2a8c59b92cd152a424c5818f5721364ea49f6cb3710764b346d98b071eb242746a490451ea6422c5d59157106629bc8f48a7725464fb2982cdbf10654e365518b37208a3d4c84591991da220ec3908723259a20cc5378bb31b6647a46df938f160e29749548a951eb229dc7fd9093213a2a449518b031a924e9c7ab915b15fe426c85c93a927193d0e42688511b5a1a1c36d8fb90f2e3dc43b2912a9c6f20c42e0883a9e3b2bdc9a48af4a427275c90989d49e274ec471153c99c523b4452e8a7722c64a8c9e4883aa1032cdc84d53b197522e845de93b0a56f4e3c7148ed114ba29dc54b939d160e3d647558b031eae42846a493a715fe42e48518efb256d414e5dd8bb9263e2e829e8c6c10d1e3f52805c07d201542be41d92c31e8a42ba69ac417081e34d441a520f907a062c87b50d7a1ae3f2a71ed1991da23a7454a909314ba29dc54893a7160a3d5c8548b0f160241249598e3ca15f2cdc8cc8ed11d3a41e454a90931612297453b8a91274e2c14853909d1a923a14857908b15fe42a484d93a91756455c967883916224acc90790bf27a14a8621c92a09eeb0b4c7ba53cf9c523b4474e8a9521262c0c7ab909b2752297453b8a91274e2bfc85c90b31e9e2e9c6d98b071eb242746a49045215e422c5d59157259e4ed498193cea64f17242e392eba37a20c26adc08d218d407646491bd106216dc41d4e1b9e9e4c2a804d009106947268e4883923d220ca967cbab259d39668458e58a0e71a5c391865720e54eae43f8fa2a1330f4c8804e4d8172393405d4e3d9c7a38aa85ecbcb1c5642ac82490bd233a313484490992756386c5e45011a02220ca82dd05b224546d68da884ca0b7416c72e4eb59ece448a82dc1511a9544b68968d5120b539666a48e589dc73b8c75a5361a6c23ad2904d2091d69407e80f8eb49d173a2c75aceb527de407283cca9527393bde52e908ca37b46f477b8851103e211a77bc8331dee41e46ad92eb237a211c4169326a5d7211c8de92eb20a63a0441b9081105e3c4c75e882d104a20f478e818b1c6e20d403f8f4310763d9c9828f49065e40e26adcd5b108e46f441693269ab746f441992eb1e263bdc421883720f242044179053108e20b4412883d031620d46ad8ecf260b21340aa930520f53c76168837f1e39356e75e832f1ab6490c79c8f1ca5d7209c4235079906e3bdc8de834f109a209c4234ef7a37a213c41288469e2746f47898851103e211a789c833108e3c4c77b884320f2414c975883721de0df47a091bd104e213418b8e3721ea01fc1b1907b1e853c4e8de8825108d3bde82992eb1dee3cb479c8f13265e20d44179243263a211a975c83720f246f41a7884d104e211a83cd1bd109e20944235327a0a64c9c41e51bd906e46f483c884d069e20cc8298f13106a4bac42393510a9e4f62975d2eb01f220f441b91bd20f221341a78f13106a16d441d52eb908e41e44268837010646f41a79081105e3c4c41a92eb20a63b3c7b3931d1e9220ea98ed31d0e82211283cd079106546c64d189a52362497a7a4cf49106941e641d90791a523994840882f01f244d2732c5b5107944d689a88471a521d0483c865320a6104c2da909126a23994729871f1dfa44e47b38ece9a5341e47898834a0f341e469485b501f220f2694c8471a521a748de907926fa16648ff8837069e46bc4219151106a4d3c9238599107a396c77550799a5247fc9be8837237a0d3c83c8851108e16648d788430d3a41ac39092991bc645441ac91350ca6414c7e38f8d26661d0477e85b51e5220f484892c71caa4d4492c8fc5227217047b3922d105e436c04780311cc64bec8728f311a26340c9918e6d222e069423291711f763f7c8668def044e3c847ad8d9319be3402916c8471a524df42cc91ff106e46f41a791af17663f1c99985b516d641e4428883d166e2bdc82292c7161e3d4c84583590d3a41ac39093f114de4e3c6f192cd152a4e745838f59213a35248ad905321222a848498b031eae426c9d48bab177a42ec644922d194a3ad480f8f8d226a3ca43a093510b8632cc8438e231dfa44e47b385c11f8a395492c915106b6194c8bf8def1bda44bc8838fe507be18241f086b31fd944be4f8885126fa) (ReplayFast.packedGroup 6 0x2dac103820b24b20f0c1ce839907360e3c6448cb326fe482477f8fc9255a4c5441b85951f4243447b48edf1ee54c568ff8851109a1e6441992ad161e49647e487550e9a4c5453789ef106247ac7688e9d137a498c78e904518920d641ad93f10e4249b4832868723421a5c3488ec9261e432c4218bb324264fa403e81b31a1a02b44178f2724aa3d2c53b8d1d152e4e745838f59214a422c6788a911d562c0c7ab90a11a92456c8518a55249a161496d8dc50e72440c7778845044a359489d825704a2093483088531a660a0c79a4d65908a35946ae8ce921be09fc1418852a5b734345518b3703ee375496d820099e33d2c5438d112492497692e8cf11069428e85f92a30d221a1c42892631c563aa457f90b921464ea494a8f4f216642c459c919d1ea24afa94ad2cf217620bc34b8721174e4a549da90611c224c2c9038eef2552453c5518e88a55b21340ed81d7261e3da493653f1a3fe2144426883324b23f247b98e0b137a498c58793f124da468434b8ec9261e210c0d98d0d015a49547a59123255a3474189814522d607f40fb53f190664fc46248a6f13de20c478593530eca3b1c8918d39106a2a840d98b3924ba3b249e787070d824fa277fd1ff10a2213453789ef106247ac7688e9d137a498c78e9045189220cc92c86db0dae3bfc8008faf1e161c8439193531ed2448c5d981d71a9e2c3c9f8932314ba29dc54b939d160e3d64852908b1dca20dc1ad81b31d8e4a2c7648835154220bc981925d247a2a4471e93a721422bfc6a490b922b6428c9d4935b16724f3c85991b11d5e3d3c36090c50c124c2a9adc5c110693b96426859520521a447724fafa3fe2134419926d20ca1a5c37886f70df23b242ca88431f5e39249ad88369dff312478e88510ff23bfc36b8749109a1e648ff92591066418c41b859520523e848689207261e3da492281db2241418e5378833137a1b5c370926318923c743a8874d0ea61d24426879913de20c48318f0b0e421c8c9a98f690ece1d94763928b2392210c89181d7106a2a844178f67036634e4587925d1db23b2490d8b39279e269493e847525ba3dc2831c833109a47fc92c883124da1a5c37886f70df2481c764930f2196210c8318e490366076c238882f1e964d6c206855121da361c902851522314d6e9ad8e3f260d3bfe4f7883123d63b444de925910a221343cc8eff0dae498c8228e3720021d248ff875d24da41948d086970d22481c2ca88431766484c7578837106629bc01b8f2721963b240d9930f1d3a397453b92a924aa076c68684711a3a2a5c8478b0f273a458c5838eab1eb22c0c8528f57211642846a4915b25621ce439b883515464d6c4228bd92582014c94f52b190a21e648cd92ad25613ff6447884d27de4964800820d1ffa1d7469092209ffb213c45f8ffc9c6f214442687990db63bfa911c83b23fe223c103925927de20c491183c107860e641cd88471c6e3d0c70485c115454bf64228bd925f93d0e426885110621a7427188330dfa3b547a1921f2542210c82c8e3f20a243ec41a81170b7a20da704ce37041a2dac41c88312446223c1e0884d03d207ac103820b24b238247aa8a6f27b54a1641b811f011200b49428e62a11b36fc41753dba7de0f0442888471e3a0e746598ca5191248241e1839927b620cc59b8b1113de20c441d92c323323b444de8839256642fc74a908d27322c1c7ac909d1a9241147a9908b14ee2a5c8498b031eae426c9d48bab22ae47fc423925b1892213493191e92546458c9d38aff21724edc3908fb9223a37dc7698e0d0ca63de43834e0d9c1a384c41889ef137a20e48f490af108a2f646df92b7105e20dc3079168a7b73c744f78831107626f441c92b327de0f0442891ff108e496c1ce8cb3194a322490483c31892498c59b8b111b5636a470886d7257e1c1c7698ea3108620cc8f4803727b642bc6958835218e4f3c7c78cf1259a33ec70991da9eab20e49038e1110663b249878d2b218d38261068b6b107220c49118f1d1c6e223c423839d19660f046528c8924120f0c624884d10a2498c103820b1c123d5434b884310724acc4de8b3716222dac4f78831106629bc9878037215e4c4441a93cf19e248027aacb3716223c744f7883110764b0c8cc8ed1137a20e495990bf1d2a42349518a79152e424c5818f5721364ea442383c318920f0493191ff27de496c7aa86530e0e4fb47bcc847109a1c8439b8f789eab2cdc5888f1d13de20c441d92c323323b444de8839256642fc74a908d27322c1c7ac909d1a9241147a9908b254629e454b909316063d5c84d93a91756455c96783c318920e649318845106629bc85791631b7e4e9c9548aff1eaa4eea95bcb37162227bc418883b2586466476889bd10724acc85f8e95211a4e645838f59213a35248228f5321164a8c53c8a9721262c0c7ab909b27522eac8ab90af22c620d495b8117178e2f14940924f21f6093c7e190c724d23dbc0d893d49c1347a44194e37841a2dac41c8b37162220c49f791ff24463c748228f532116223c423839d19660f046528c8924120f0c624884d0732214493189ef10764b0c8cc8ed103d207ac10592590d821adc36288bd108a2f647a18df71c6e3824551938d23421a5c34e8843176626f495990bf1d2a42349cc8b071eb242746a4915b207e29b453b8a972126)))) (q (q (q (ReplayFast.packedGroup 6 0x48cc8df87951ba246843438ec90d2e1a749d58e4d00f602145d989bd013a3a4c1c18ee71e3646d480e8b6b10762cdc8188e98a46746f49698f13109a433c4278d2d10663af4727882f23ee443493783c327ea4fbc8af88510a1248cc37e91f5213318d431c9098a467433c4278d2d10663af4727882f237a142492e80f924de4fbc9748af525a6211c789884d23ee443499e927f256632cc652915f1dc60f0c624885124c647a49fa8aa323421a1c76486970d3a4eac726807b010a2ecc4de809d1d26027c70883831dce48cc78d856307a6446c887901d097e2dac59b89f11d31471696991bd24de433c42788471e26213469688331d7a393c4178e0523ee20d4886933d01f249fc9598cb3194a457c77183c31892062c428926323d24fd49f78aa321b244dc8e291eb23421a1c76486970d3a4eac726808300f602144218bb3137a027404f8e1115ea3b9c919856307a6443c2fb84bf16d635144f8925d166e3a6275ed2d31e262134867884f1a5a20d4419910d24de211c99e80f924fe0f0c0c593ef22be21448de8ebd066e0cc47e18f69226e47ac7648697108648040408161105e33ac7028e0b23894806789884d24de433c42783c3108e49fc4198d2d106a062c19b83311f863da4969910d27de3af489b91eb267a1a5c9008842a3d74b4c789926f27de457c42891bd23d64782969d1bd107616f48de90cf109e49bc9fa883b108a34b496990d120e23d9c16f8835067645347618f19262a40745b58b371e2621342ca8b1110664bc457a8aa324fe47a4537938f27322c1c7ac909d1a9241147a9908b256616744de93cd14ba29dc54b8f6b16063d5c84d93a91756455c41e83c3189232cc652915f1dc64efc428926300be2f644f88f81010a42ac04e90c71c824f0a855d0cf109e211416f883b229a34b441a805f1f0201ec41992d321a241c408892f121560cec7618f191e26021473883611c6639bc4f8884d237a3c6c937927f27ea3d9c98a901d21f2211c6b18b6b166e16545888af5154647a4537938f27322c1c7ac909d1a9241147a9908b256616744de93cd14ba29dc54b8f6b16063d5c84d93a91756455c41e83c3189232cc652915f1dc621449318bd91ede3f0c0a6925d22a64a0405d8bb12175358e9378f13109a49fc9f78ed303aa07647b493ab223945368de80f922993b0e4198f13109a34b486890cf109e3b3441d907125e246f476192730b2a16f4419927f1a5a20d402f90ab219e213c80b8d631f8641c47488ecd02224bc416f915f1f663e046a1807b010a39cc7bf90c707160dac7998e6f1edd49ce7b3926f27ea46f4463911a9d8720ec4198d2d106a017c86890ab219e213c80b82df1e2621348de87830f0a3b0c2de88c71f663e049399132a1a334b441a88330316434441d52d3a2be214496985d510754b4e6968835106620f40c5925901f243e2789d26f219e213c1e0883d1f3e20ea87ecd2d106a20cc867884f21fa417c1988e90a75720cc8d086970d3a4c3c9d58842a4df34b441a883324de20f40c580f921e549be7cf883a9a5b4bac41d50d19f3e20f28dfd1bf238947ae4008dd0a2bf433c427915f077647ac86850aba19e213c08d833721f53a3601b8d45a40235128afc83d1f3e20ea806cd531cba344c8064d45a492351499850318b7a27c285dd2cf179e42ec9c78a95215a40c48af92a3189a42fc7468ee7215634b45e58b9b24dd393e41a80551c9d4f9e41a883303164f9a98ac8c7262941a6834882ea38b47144234fe78f2e3f9a7b5d0931d562a8c7a28a90a5af32244238dd925ae3dac7894db79b6e37d290ac8310d8a48526a9d1231aa639726a8d2a91ff53cee867884e9ebf20e47e18f5f1e7635449694d9fa7de3a8c1dd8d9e9ac3358442250d181f243c2814c69d26814bae2dd85c125d546d64268819236943c6878821ca64f20f40c590f6a1e343c49938835031620ca8f5c1ed24ff49fc41d8f9f01f220f298ad1ff262949fe8de883b24fe20cc2dd88351f3e43cc0c591eaa78b1c8c77f8842a4ff20ec93f93c5108d49fe7cf883ca78b4f149f790cf109e46f441c883b0ab60f041dd884d10a2165493f90290f32176c86892bf1be216b480052bf8782213441d8839077621442ed93ef257e37f4419818b248a35fc89952458faa49147b452bf907620e442885db0f321a1c95f8edb261e20ca939c08524e5414e5d390529eef062c7bb505d906a3d9c75e905d21f54cf601b933d27fd40a6814884c9cdf20dc41d85611cdd3a6674c919ea0b7416c4195153a2a620d2814c81b20513dd67ba884ea0bb41748de5273896649ca788d1a11e214f3671493cca55b4ab4427527f907246f42ad90cf24fe4e2c42751eb8b6620f277fcf0b269d42f692e92812179419e83383a89d3338a47688e991dfe27c276fd0a11cb14f0622193c11061433e867883aa62b4d2488d52ada19e20ea7e4c83d21e6488c87c4effa42642fa6cbc83b219f17142df92ea9d7720f40f690f69f3f16dc2d992ea9ffb113441b50298f0a1a44814522ba456482291bd23710a148ae206922aa41338fc20690faa4a31fac10693ef2441488e42388312446229c928883aa447488c8ff888f10a2496410693ef106221343cc9209109e3ff47cf92210b3246d475d90cf0d2a365a904d3ef23fe488c4478851109a1e644198ca5041a) (ReplayFast.packedGroup 6 0x3d7a8abd15722b64c7c5d4510d83da44327decf5721522c3c58091e91f793abe75792b31071435619d90d49ab702e46ad80baa10338a47688a5d279229dc54b90811d5641028b1d04522c63aac58190a7214a4e9c57f90a91dbd494e4198e491ffa494c05e4dfb8a5a14c46fd4ea9a2c63aa28ced19d1ff63ef2805c07d012a3e8a7ded2a31f79349e1be8fbe9a4b20dc6928d2720153d8e044811f1f46074473152cba342491c03e92cb1ec64d2467f81c0a0d338fc91590689d9b3b3480d884ea5a70f0c1e0884d20534a9c8144dfd878221349e28dfca6e320bc85e8ddf26e1367e6cf92d2a37b46f490a522ba4564b4a904d20925a5488e8de92229f9346f47e44f139e264fb269acd3525a54f469e892d2a7934b4c78993c8a79f4b4c78993cea427484c96952a39e264a8a74acf131d293b467898ed0a64b4c949694e999e263a626eacf131ba94dae9b592d2a407480c9694e439c864b4a90ed21d25a541668de9058a5874b0c969527ba37a49ea91ed23d25a5423e789908ea09b4134969504fa09e4b4a75ece4325a53dc67b892d29e073c0c9694ed59daa4b4a937c6c125a54f8e35b92d2a54f1b14969515f8d8e4b4a702c5bd25a53da627192d29aa3138496951b9887e4b4a85ec44125a5497645992d2a2bb13349695147a37a451a91cd1bd24714d8625192d2a15b22e49694ffda5a6046408b8ffd105d4ab67bb92aca1af435c41b4ef7a5a63c4c59b883b258646647688ef714ba29dc54b8f6b16063d5c84d93a927322c1c7ac909d1a92214485693609c5700e48064f77a5a63ddc1a788370b7a20ea7bbd2d3237a3e7c1e0818b1eee491c6b08e2b106e4a74997811710763924417922b20b138ae96985bd107535869698f390d8e1b146b04f45a37a416441d4d0f867636fa689cd131a1e3972696cd2d25a53aa69d38ea915463d1471550ad9e262f644229281259e2f3c856915d24ba46647688a5d14ee2a449d38aff217242cc7a7905325fa42f48dc8d51254546de1fa91b709393cb679c8702a0cf419c79653e787821a5c426527f9e963c349248d111a2643fc1c98fcaa1e30f0c08290f0a21b04148784f9f9f3e20ea696c81f1ee13dde7bb883c9e2746f44f752d3906246f641d91bd1f3e20f28ded1bd1076231c9698f13109a34b441a8833221a211c99e927f031646f49f3882f1ed238148af8f0b0e3e4a9c9f1515f9ed2457c428926f108e4b4c8de8f13109a4f9c4178e051ee620cc07c8d2d106a062c75e90f924b2471488693ef237e1e549898dd09ed34f9c7b48dd6a7cf34b49f34dd79076375c6ec92cd1d7a2dac59b91c525a63c4c42690cf109e34b4419910d24de211c99e80f924fe4acc6598ca522be3b8c1e18c4910a2498c8f48aa3237a20bc8fb928f23421a1c76486970d3a41549d6807b010a210c5d989bd15ea13144f88e98a51f49bc867884f108e457c42892d31a5a44349f7928f226e1d4c8de882f0a1247147278d751d7a20ec1e18f13109a4fd46e8879710021c1c2638fbb07a6475424a8e9b0ab2463c7848d8d095a443a947d28f1d1e46f4417850925a63c4c42691f71c9e20ec6eb8dd9259a3af45b58b37238a03e48678cb3194a457c937884f1dc6211c1e18c491a5a20cc428926324fe47a49f78aa325d21d8c57a84c513e23b4477b8a5d152a424c581912b1ba21e643cb8b11275a3d5c7fd909b27524fb2895d26f1e26213441980f91a5a20d40c58ebd21f249648e293f527de457c37c912b0f6e1ecc88d4e4f9076375c6ec92cd24de3c4c426927f106603e469690cf109e3af45b58b37238a4acc6598ca522be3b8c42383c318924b4c886885124c647a49f78aa3237a393c41791f71ed243649748af5098a27c497086871d921a5c34e93ad00f602144218bb3137a3a62970d26f219e213c42392d3221a457c4288e4f1ed243649f78ee9237a20bc28483c31e2621349fa8dd10f2e4b8484c8fba9ed34a3c74791bd105e4b4c789884d23ee20ec6eb8dd9259a49bc93f883301f234b441a818b219e213c75e90f924b22dac8e28cb3194a457c771884707863124428926323d24fbc55193c51ed22bd40eb8a6f098a2c449c789f1152a3b448498a5d16063d5c84093a927da3fec4eb8f1f25fe16bc91b4e4f9a5a4f9a75ecf9f1075471641d926f219e213c4238d2d106a3c4c42691c5278a2bd4551927f1066062c969910d267a3c2c9f1925d1b662c1c82291e914de4e3c54a90931606429c8528ebd1c9e1c7c8de882f1c0a385c6fd928f1d1e4fbc1e192730dfa1b144f88ed114ba29dc54893a715fe42a4850909f22be21448fb91f507a63ad49fa8f69027a04fc2b1911102ce43f471f91010c5a2f1c80b8bd723aa1c8c5d98cb3194a3b8c624926325fe3e7c2d58b6b221e2cdc6a4848325dd49ce789884d108e34b441a883303164b4c886933d1e16448c9e287b90f7e49cc41d51c5a5a6211c789884d1a5a20cc41a910d267a49fc0c591c5108648cc6a251c5a38a4b4c8de926f219e213c4238f13109a34b44198ebd1c9e20bc70291f7106a44341e1818b27ea4fbc8af88510d2e48d46e891f50c721e548df905d245d48ce92e8d2d01f249bc9f791c525d22bd496991bd219e213c4238f13109a20cc75e8e4f105e38148fb910d267a49fc9598cb3194a457c77183c31892214493191e91546)) (q (ReplayFast.packedGroup 6 0x3bec7a790812752045c9e78c490316211c923820b241e20ec97e92c320223a3485f8e1325ad392668392cf1d3232944238f3b1066392492e883715ee43c462488272406491c80d883515463af40c58ffd253a4f141dd90cf0732398c87f885119663b8c6d8920f1daa3ee4422923d211936c66838eeb10a2498c68a88331ffa062c07a8e49108e468434b8db10d0e210c5d99213006e3d2c6788fa324a6072467f883b166e39b48948dd5034e481c8bc8d77014d406e975883aa40749747248833200e480c41a50079f3e4c7c94e50f1908e4b3c4138d0721e220e4967884710663924082900710861c8c74c869724d943c668392cf108e20cc7248105200e210c391925d1e7643c41e18e9920364a14886882f10a248c491e52ad9a0e213441992ad106a4bac41d52cf9076341c419884d255a4bac41a509b9dd636cc5838f59213a35249c78a9521262c0c7ab909b27524b3c8228f532116455c7478ed114ba29dc54893a715fe42e48598f4f20a62e9c9d893b523ce4224909919ca7c3381441d4eeb9f3e2daa683cf9f10793a367468832a5af29bc41991e9271e4e6458390451eb24294845915720a64b5c7894ebd9066062c7cf90f724b2211c413883303163e7c75e90f31a0e3c3c081883b25d63bac08b906927c2433c7858845254e194c81490592682487c99e8e491c7646848dc88431cba4a747319253017a0d6c0e18d13201a4a6c67f88391cda492487f8fbf19ee06940d481a702ce49048ba917d22f23fa42c292391a46029a785c83b24b23bac85690cf108e20cc0c58ebd1f3e3c3c975811720d24f8457b92c31e1643cc683882724560cec86a90091b5620bc68d915b225248f47a291bd1e722f647df927f201544a6428901b0dae1f5c8948838a017211c419818b1f3e3c3c75e922b10a2498c6598e99194a3b8c86a833b154629bc8cc8ed11d3a4e645838117189243cc08188272016210c5d886971b524c6c7c38d2524da35849548fbf10722c441ac8ffb1e1a47a474a92a31f8629dc79f8a97004e4a7c8b14eeb9076381441b4f0b9066062c41d88471e161c8c4218eeb1c0a20da955c81b1ee2481c34893e325553e1e7c38d2ca26320dc41a81151f9634548984e999f3e20cc41e92ad106a4bac41d4f63a15a44ca805cf9f16d54b5e4218bb125ad4f3e1e18f9f03163c3a9f4caf727d23e7c5b58a6f1066484c4de8bb310864f3c5888b0f20163d8c74c53e9a5664fa441c4dab8d0e36ac6d38dad10a248dc3cb911d2185464e41981172326070c42190731e7d3b864288df71dc23f9a7f4caa3106e392494e835b022e398c7f48af71f3e0eec99381ed1072062c41d92c303e22cdc9058e2f18923ddc6528b6b27d63c2c8a88f1125263e8499d86912372210c5d98ed30f32433c9b4803719e20c4c7d1901f020632cc8068d1324a632246fc8cff210e4a6c9138e231ab2375488482ed1be94fae8918847006e4faa915c83510660eec7cf833b264e07b441d883924563ce48af90251ac23efc9a48e05106d4d2641a88331eee209c08b934923724f1493651b9906a20cc0c5869724fe210a915c83307763e7c41a932703da20e40c5883b1a1e20bc7bb833b104e487c4218e05106e045c7288f4b201248ac8ad8d111e8a392401b91b9217a48747318e3522460d6c9368ceb1e22481c93d8d271f463844135826f19fe36da814cf692051483e9539340a23b47fc1a7911ca037406c9074da99b5236bc9f192d8a41f483c41d4d259e720b4c98d4f038d3a3da476a520fa41e4bac41a512990a2176c8944ed590363b52693c32f1a4d4c6e4138fd4a41f483c9f78f9f107a4c6c79d83c307820eec42688511ed21a7476a531b9f3e20f498d920f106e3c0c4228daf1b52384479d83c30776349442893e31dc23a8c42191fb1e4a431c7838e491f4620ca783ce111e0621149078f3b106e3e7c41e83c327c636a46d783bb10a23b84751884323f6431c98d8d251e4a3c1c419818b006e48ac05d92471e894c6e41b811710653a8e9f793e71d461c1a907d20f26363e7c41e93ed1d76062c41953ed9f3e20f49f6818b10654fb642893e3108e3c0c42293ed109a483c7178f3b1f3e20f419d8e43243e3b54421869d20ce0b6498b8832a6373c0c42290cf2635483e423883727da21347178f3b06b60d649f1920f1eea20cc98bce11218e20dc7cf883d27da21347818845022e4c5c0c58d25243e37d442182ab1e0e3e8c9158e491e893dd67cf883d1e1e062c419520f909a38bc7cf883d27c63c0c4228da91b5e3da434e8833022e483c0c581ed10a220ec7708ed5219e1c247ba865725d6210c998cf0d26614fb67cf883d255a20ca969d2d3108d3c0e7818e051075406e702883aa053209c81452d39ed24b4a781cf3b1f3e20f478183c3203620d4787818b10653c0e79d8847106e3e7c41e8dab1b5e3c0c6d48e110ca64fb442892151dc2207c9238f690e0e46846ad91c50782213499e8832a38b3e7c80d884727da214490a8835262e20ca9f6d01b1e763e7c41e883503da0eec9938832a42b36ac6d78f031b52194c955501ba5d620ea76fc3c1109941061a7884ca63f20f40c58fc89a5b195c6964d51a48e3544879515ba3fe409490e90589ebf2bdc2bf8af4a7c3381441d50a99eae42a45878aff25664f249d35011907220cc8088fc327c2) (ReplayFast.packedGroup 6 0x410442186a317623a146838f970b3220cc53788391622211c8f48b37104e195c975883515463af492d81171d163b449698d9f21fe21446248fd5264a4f4442292631e7232cc78c8dbf1dc63b3441792a907fa426c6f38a890c0a16947e6853323353e5e9758f971dbe45144198edf2082210c3518f691d0a20d482693e11c5e4b2441783fd093a3724683925b022e4f3c87f920923da3d146b093711d62482c93793e32192496442891fd209d3e5e76f8f97108d41068208e05106d41068208edf25d620d44198ebd1e7a4fbc9698844a08341049f08836a0833da4820882f217a341c7b392eb1bc23d1471f8e511065378676f88471bc23a2c76888271ece4bac89488510d3a3da47428d071e72457c9378f191d9a4cc48db8df71ee23b843b2911ea6631664419883924b6045c99851b7a08220bc4238de11d163b4476f882725a63d9c702915f1d0a341c79c8f1924de4bac894869d1ed242f486491b71bfa20e48e58e2d093a3bfc8a2915d212138b6716883319d6496c08b8f0ca2bb45748568e0522be3a146838f391e323b349378edf105e211c7b392eb10a2209c34e8f69217a360c6c08461220239e43c791851bf6169440188051b661bfc7fc865b1cd2475c6f58dfe9bf7211c7b4882f217a3d8c6fd8d950cb60fe47008e811dad44066ef8ddd2201365642888471b2a3f7436f86f310aa368477451d78bba201442a864d0dfd3d9e97588349bc3378497588349bc33af476f5041a0824bac41a50419dbe3af468393ef25a621149758dbf106535867b48d61209a416276fc83325d620d492d8ede9d0b3a148208e05106d3a16961919914de3a7441992eb106a2a8c92d8ebd27323a127cbc69d104e3e5a76bced721d637847b391d69dbf4bac6838edf1aa220d49e08e05106e3c3c6b090591c7e39444194f0fa082381441b4db39d024bac6d98edf1aa23c3c93388430d3243dc4288f6d1c0a20da7b6cedf106a41046b08f6d0cae211a87bce811b663b7c87b8f0f24ce210c860925921e64f9c41c8fff1ec6159c2ad80b51d7d430676f8d071ffe43049928846a4cf36cc76f8d0724ce3ffc86790c0a4cf3c3c9758db324ce3c0c42352679b663a0476f90f71a0e3ffc93383ad219e43ba7ffd04126d53c0e7408edf21ee4964428881f1e061da47ff92672082381441b4f03903e20d49e08edf1aa2341c7818d6120b21bf47028e3f2342433c41b90fb20be44c489690ef0252415a781d0411c0a20da9e0d3c1209a410441b4f0f9b663b7c7408f0e9b674bac41a8ebd15124bac5518db3106a3a0468393ef1d163b4442388511e063da4742904d10664f8494e88371ca2045c71f90d71e8a433c79c926f1e323b349559361226602d4906504f9bee413c8678d8322663b343fb8f2d1e313a164238e8523fe3c749bf8b0716223d6485288471da247fc9bf8b1110720e7465992231f923c747b493ef25a621147458c4919122a8c41a8d07106629bc9f08dbf23d220dc59b882f06b2045c7019209217a455c7a2926f1c924042683c8331a0e458c7b4883b1dee20d419d925b1ac2413442290591a6a41a277bd2eb1075458e41d93ef25a6211419d92eb1069447e3468797223d424634e8e2f1f2d341e41d92eb10760e6441a8ebd2082381441b4ebd9d7a341a7cfcf9f21214f3e9e78d069ca339446835193a326341a969d2d31a0d3bae77591629bfb37f46834e499c923bac77b520b9a0e3e7c9054d9f9b3e341a911d2231a0d3f267cf8fc8a4a349446834eff9dfe341a8a4cf9f22913b8e7248ee2a5833bac9604eb19f3e3ac29bfd37f1a0d48369068d069b7f36fc68350c9a192341a92cd2591a0d48867cf92209c5b38b46834fcd9f9a341a79fcf3f1a0d3c3e7cf8f0ea623040c683531f81ea341a987c1051a0d4b2e0f48d06a42707ac68353e783da341a87ccf9f21f143de7cf90f69d170eec68350f39f3e43ca92dc18b1a0d3b461e18d06a28b1a74717911e9d333a648a2511f9d32447a7cbce991f2d3b7e76f8d06a36f42f48db508ba5d620d299ec6532679365e6cb884ea14b3bac852908a9ea73bac7a9908a9c5338a47685199a3323b42701ceeb1c0539fe7758e7ea557214495587691dc14b2696488369c933a6465252cf9076341c9678f3b1c920eec75e92eb106939267cf8d071c924b3c74c8ca51e7620cc428925b1d1620d475e818b219e4f9c659884324c64f847718037106e045c83492131e8a491c965930f21f24c7c98892591a1a3f2c920900d21fd484e6838eeb106a20cc9e793e115ee29bc3488687242646647688e9d03163af49f38843106e045c6789079160e41145518a9521262c0c85390a5006e3cfc9a78bb3189246844de92a727c621145ec92071d5e343c8fd9009217e4aa4688883b166e3a548478ceb27d2427453b8ea9250247a47de8b0f1cb13a2e975883aa4b7496c975883aa4b73e7c6838eeb10a2211c96788191d32496c7458ca51e7620cc4de8a6f106a2a8c75e818b279e433c6248cb327c2498c7719087106e2bdc9e2811724da20e458891e925664e3c8408e2927523b4452e90a1200e4c7c75880891fea20ec417914923264b0c4218605217e3c4a850cd071dd629bc419883923d24e3c9cc8b07208a2c447ac90a521164acc7148ed114ba29dc54b909316063d5c8508d4922ae4f249d38aff2172))) (q (q (ReplayFast.packedGroup 4 0x3d8c7b98d911b3a3f3471590eaa41720ec90592eb1069482e90592ad1d7a365a905c847255a209c9b5920b10a23a2c910520ba41620d4975883aa4174dac905931f2622491c98792631da23124537883323d24e3c4de92b31c52297453b8a97259e3d7c822857f23fe045c71d929d1fea4f24059883b166e3aac8918f3f25d62c0c6a581cd027604d455190a91c7e2c449cc93a71e8a3d4c5838aff22be4a9c85390b9109e32cc4228bd91c063a2c771929f1cfd482e98792631da2211c9568c4914de20cc8f4938f26d626f49598e2914ba29dc54b92cf0afe47fc997882f1ebe482c87c883b24a24b2c90992c3196642fc77192a31e76045c94e8ff523264bac8a481c703862a8c4218bb116223cfc9cc85ff004e00cc583884517b24a7c7754f3b90764bac41a4ed19066496c41a92eb10754c3e9878ed11e754c3e98788331f3e422c41d536ba6d6365a73fd1571cfd384e70988331dbe20d492d81171b2e4dac967883b20d247fc2bf8ddf1bba38ec94e8fcb265e01f4801803920823cfc6a9905b1a2640346fc90ff1e1a05948678f1926c63ce4745905910a2491c90690f9038649047368cf31a1a069405d916f22ee451c9848e989dbf4bac41d50419066496c891536b90764dac82088431dbe3da439188469ed33da49f08af71dbe) (ReplayFast.packedGroup 2 0x3d6493185db1c06455c8928ecd0fc61f5465991c91dc6297453b8a971ed62c0c7ab900d21f643fc78c8d1519d23ce47368f45034a491c8b7917121f2490467c8cf31a1a39ac8a389a31d0609c4132908f17b22f14960500d9066496c423833b201a4cf44225125906620ec75e8e8b10a2176c92d8847224a)) (q (ReplayFast.packedGroup 1 0x3a749b592cf1ebe41149058b0f166e3d4c41c857f23fe4cbc4de8e13106a2a8c92d8117279e3af471d929d273241a47e590d718923a2c03e8b0710a2) (ReplayFast.packedGroup 0 0x83b1c0a20dc9568847104e20ec9758a6f1066365c41d92c32332))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x200000000200001000000000000010000000000001500000002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x200000000200001000000000000010000000000001500000002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x200000000200001000000000000010000000000001500000002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 56, 58, 60, 112, 168, 189, 225] 0x200000000200001000000000000010000000000001500000002000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ false
    have hv : Q7.OrbitH7.ext p d 94 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 112 ≠ false
    have hv : Q7.OrbitH7.ext p d 112 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
