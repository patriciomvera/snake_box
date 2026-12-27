import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x12a22442883) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe214427849) (leaf 0xe25bd24e)) (leaf 0x1822fc588a1))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xb7567236)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x10c611266)) (leaf 0x1c23746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0xa213424845)) (.fork (leaf 0x13a2644a815) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x2b83703005d0b41502601c) (leaf 0xf7de83ce)) (leaf 0x1de33c6588f))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0xd0599244)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0x106a0b) (leaf 0x13a844)) (leaf 0x1de3ac718ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a04406805) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1922a444809) (leaf 0x1478de))) (.fork (.fork (leaf 0xb215c24819) (leaf 0xeedd63aa)) (leaf 0x19231c43847))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xc257d23c)) (leaf 0x1ce2a453887)) (.fork (.fork (leaf 0xe21bc28831) (leaf 0x116e2626c)) (leaf 0x1da3a4728e3)))) (.fork (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1822fc5c8b7)) (.fork (leaf 0x3605009912c25044018) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x102dfe260)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0xca12422805) (leaf 0xd95ab354)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xfe1ec3783f) (leaf 0x12de544a6)) (leaf 0x1f23dc7a8e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 66 [65, 68, 74] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 14 3 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 2 1 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 26 3 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 14, 110] (by decide)),(prev h 20 4 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(inc h 9 2 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(pinD h 33 0 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 38] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 5 2 (by decide))⟩,(up h 83 [84, 67, 115] (by decide))⟩,⟨⟨(up h 56 [55, 40, 24] (by decide)),(inc h 29 3 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 1 (by decide)),(cycle h [91, 92, 95, 96] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(inc h 23 5 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 50, 2] (by decide)),(prev h 11 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 63 [61, 55, 31] (by decide)),(prev h 35 7 (by decide))⟩,(up h 124 [123, 122, 116] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x60040)) (.fork (leaf 0x14e25c47887) (leaf 0x144858))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x129822)) (leaf 0x19a32462885))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xbc5712e0)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0xfe1c437867) (leaf 0x111e1c268)) (leaf 0x1c237c6e8d9)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x1021fc3886f)) (.fork (leaf 0x1ae2644b817) (leaf 0x1528f4))) (.fork (.fork (leaf 0xc217c2e851) (leaf 0xfc5f13e0)) (leaf 0x1ba3646a8d3))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xd55a3246)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x12964b276)) (leaf 0x1e23b468871))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1322540c815)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xf3de0258)) (leaf 0x1ba344668cb))) (.fork (.fork (.fork (leaf 0x6e0cc11813) (leaf 0xc958b240)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x11de34466)) (leaf 0x1f23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xb1d5c2b6)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x132834)) (leaf 0x1f23846c899))) (.fork (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x12681c)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x1021f438861) (leaf 0x133e6027c)) (leaf 0x4007c8f61e83a05c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(prev h 3 4 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(inc h 27 7 (by decide))⟩,(up h 112 [111, 110, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(cycle h [55, 56, 63, 64] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(prev h 21 6 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 10 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(inc h 34 5 (by decide))⟩,(up h 120 [118, 104, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 19 3 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 9] (by decide)),(inc h 7 2 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(prev h 31 3 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(prev h 0 4 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 64 [62, 56, 48] (by decide)),(inc h 37 5 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a02402803) (leaf 0x42004)) (.fork (leaf 0x3104a08c11021441004) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0xe5dc4250)) (leaf 0x20230458841))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x11c808)) (leaf 0x1822844c821)) (.fork (.fork (leaf 0xfa1c436865) (leaf 0x10e615266)) (leaf 0x1c237c6b85f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ae34c2b853)) (.fork (leaf 0x16e2644b893) (leaf 0x1508f0))) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0xfa5ed25c)) (leaf 0x1e2384688cd))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xd2d9e33a)) (leaf 0x1622b44682d)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x126e46274)) (leaf 0x1da394668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0xd212414809)) (.fork (leaf 0x15a24446885) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xc216424819) (leaf 0xf15db256)) (leaf 0x360680c918c31044048))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xc5d84306)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x11a62d26e)) (leaf 0x1d239c718a7)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c237c6e8db)) (.fork (leaf 0x1762744d88b) (leaf 0x2b3))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x105e04262)) (leaf 0x1c23646a8c9))) (.fork (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xdbdb024a)) (leaf 0x1822e454899)) (.fork (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x130e5a27a)) (leaf 0x2023e474879))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 10] (by decide)),(filled h 1 (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(inc h 15 3 (by decide))⟩,(up h 96 [88, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 80 [76, 96, 16] (by decide))⟩,⟨⟨(up h 54 [56, 50, 62] (by decide)),(inc h 26 7 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(inc h 21 2 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(prev h 9 7 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 33 7 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(up h 70 [72, 66, 86] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(inc h 18 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(prev h 6 2 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 30 3 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 24 4 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 36 6 (by decide))⟩,(up h 124 [128, 116, 60] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x7c078)) (.fork (leaf 0x13222442809) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x12a824)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0xbf57723a)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0x108a0f) (leaf 0x11462126a)) (leaf 0x400708de1b834050060)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ba3344e88d)) (.fork (leaf 0x13225444819) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1c21842c851) (leaf 0xff5f725e)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x1821041e831) (leaf 0xd75a7248)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0xfa1ec3683d) (leaf 0x12be50278)) (leaf 0x1fe3e47b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x7a0d416825)) (.fork (leaf 0x1a626c4b893) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xf5de4258)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xccd92242)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x11fe3846e)) (leaf 0x1f23a4648a9)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0xb45612c0)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xd219424829) (leaf 0x109e0c416)) (leaf 0x1ba36c6989b))) (.fork (.fork (.fork (leaf 0x19a13425845) (leaf 0xdfdb836e)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0x12622c42883) (leaf 0x136e6627e)) (leaf 0x2023fc778df))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(inc h 4 3 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 28 5 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 76 [74, 68, 12] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 112] (by decide)),(inc h 22 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 96] (by decide)),(inc h 11 2 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(up h 62 [61, 54, 30] (by decide)),(inc h 35 3 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 19 7 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 8 2 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(prev h 31 7 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(prev h 1 2 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(prev h 25 5 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 34, 102] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(up h 65 [66, 69, 73] (by decide)),(inc h 38 4 (by decide))⟩,(up h 127 [128, 119, 111] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x2023e4788c1)) (.fork (leaf 0x18a2944a885) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0xe21842884d) (leaf 0xe45c124e)) (leaf 0x2023045c8a1))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xb8d6a2d2)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x10d613266)) (leaf 0x1c237c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xc21742884d)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0xf8dea3d2)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xd1d9c336)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x124e42482)) (leaf 0x1e23b4758ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c40880f) (leaf 0x11221404805)) (.fork (leaf 0x1962ac4788b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xf05d9256)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0xc3d802fe)) (leaf 0x16e29c43827)) (.fork (.fork (leaf 0x1e21c436831) (leaf 0x118e2a26c)) (leaf 0x1da394718a5)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x2023fc608bf)) (.fork (leaf 0x1b627c4e89b) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x1318b2)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0xca13422805) (leaf 0x12589a)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x12fe5827a)) (leaf 0x1f23dc6c8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 66 [74, 82, 98] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(inc h 14 7 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(prev h 2 4 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 26 5 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(prev h 20 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 9 5 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(prev h 33 3 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 24, 40] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 18 3 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(prev h 5 5 (by decide))⟩,(up h 83 [91, 67, 19] (by decide))⟩,⟨⟨(up h 56 [54, 24, 120] (by decide)),(inc h 29 7 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 2] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 36 4 (by decide))⟩,(up h 124 [123, 108, 92] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x6604c)) (.fork (leaf 0x1922a444887) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe9dcc252)) (leaf 0x1ca32462885))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x11d80a)) (leaf 0x15a29451885)) (.fork (.fork (leaf 0x1de1fc3886f) (leaf 0x11361f26a)) (leaf 0x1c237c688a1)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x13a25446885)) (.fork (leaf 0x1422644b895) (leaf 0x1538f6))) (.fork (.fork (leaf 0xc21742c851) (leaf 0x12f8ae)) (leaf 0x1ea3746a8d3))) (.fork (.fork (.fork (leaf 0x27c2f82003f0740d81701e) (leaf 0xd65a5246)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x12a64d276)) (leaf 0x1141f5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x14226410819)) (.fork (leaf 0x1a625c4a893) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xf4de2258)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0xcb58f240)) (leaf 0x15a2ac5188b)) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0x11ee3646a)) (leaf 0x1f23a4728c9)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x11a804)) (leaf 0x1ba2744d88d)) (.fork (.fork (leaf 0xf21c434865) (leaf 0x108e0a412)) (leaf 0x1f236464859))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0xdedb636a)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0x1021e438841) (leaf 0x134e6227c)) (leaf 0x1fe3ec5d87b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩,⟨⟨(up h 55 [56, 63, 119] (by decide)),(inc h 28 3 (by decide))⟩,(up h 112 [111, 104, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 40] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 29, 27, 23, 15, 95] (by decide)),(inc h 10 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(inc h 34 7 (by decide))⟩,(bitC h 57 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 19 5 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(inc h 7 6 (by decide))⟩,(up h 85 [86, 81, 69] (by decide))⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(prev h 31 5 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 78 [77, 70, 110] (by decide))⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(prev h 25 3 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 13 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 64 [60, 56, 32] (by decide)),(inc h 37 7 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x5602c)) (.fork (leaf 0x18e23c44887) (leaf 0x1438d6))) (.fork (.fork (leaf 0x107151) (leaf 0xe75c7250)) (leaf 0x400608be1782e058040))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0xbb56f2dc)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0x1da1f43886d) (leaf 0x10fe18268)) (leaf 0x1fe37c6b85f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x1ca38c32863)) (.fork (leaf 0x1ae2644b887) (leaf 0x151872))) (.fork (.fork (leaf 0x1be1fc2f84f) (leaf 0xfb5ef3dc)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xd45a1246)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x128649276)) (leaf 0x114a27))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x15e23c1780f)) (.fork (leaf 0x19a27446885) (leaf 0x157ea854e))) (.fork (.fork (leaf 0xf216424819) (leaf 0xf25dd3b8)) (leaf 0x1b63346584b))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xc7d8830e)) (leaf 0x3a05c0b015229844028)) (.fork (.fork (leaf 0x2003886e0d81a028030) (leaf 0x11c63126e)) (leaf 0x1ee39c718a7)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x119882)) (.fork (leaf 0x1b62744d81b) (leaf 0x2bb))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x106e06262)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x10c145) (leaf 0xdcdb224a)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0x1021fc3c861) (leaf 0x13e84c)) (leaf 0x4007c8f41d03605c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(inc h 15 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(prev h 3 2 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 54 [56, 62, 118] (by decide)),(inc h 27 3 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 111] (by decide)),(prev h 21 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 10 3 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(inc h 34 3 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(prev h 18 7 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 6 6 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(inc h 30 7 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(pinD h 0 1 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 24 6 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 5 (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(up h 64 [63, 60, 48] (by decide)),(pinD h 37 0 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1922a448889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xecdd23a2)) (leaf 0x1ae32463887))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0xc157b2f4)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0xe21bc36831) (leaf 0x11562326a)) (leaf 0x1ce39471863)))) (.fork (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0x1f23645c899)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x1558fa))) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x1308b0)) (leaf 0x1be35c698c7))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0xd85a9350)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x12ce524a2)) (leaf 0x1f23dc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x7e0ec1b833)) (.fork (leaf 0x13a2644a893) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1ba1f43085d) (leaf 0xf6de625a)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xced96242)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x121e3c272)) (leaf 0x1da3ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xb65652c8)) (leaf 0x17e27c4d88f)) (.fork (.fork (leaf 0xe21a424829) (leaf 0x10ae0e41a)) (leaf 0x1b634c6589b))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xe0dba372)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0x12621441803) (leaf 0x140850)) (leaf 0x4007f8f61dc3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 17 3 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(prev h 4 7 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 56 [55, 54, 24] (by decide)),(inc h 28 7 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(cycle h [76, 92, 108, 124] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(prev h 11 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(prev h 35 5 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 110] (by decide)),(inc h 20 2 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(inc h 8 6 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(inc h 32 4 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(prev h 1 6 (by decide))⟩,(up h 79 [77, 71, 95] (by decide))⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(prev h 25 7 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(up h 65 [66, 73, 1] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x2023fc708c1)) (.fork (leaf 0x14a25442883) (leaf 0x13be704de))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe35bf24e)) (leaf 0x1822e4588a1))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0xb8569236)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x10ce12266)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0xf21a42c849)) (.fork (leaf 0x1aa2744a885) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x10815d) (leaf 0xf85e93d0)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xd159b244)) (leaf 0x1622b45582d)) (.fork (.fork (leaf 0x1f21e43b859) (leaf 0x124641274)) (leaf 0x1f63ac718ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x3205404805)) (.fork (leaf 0x19623c45883) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x12b8a6)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xc357f2fc)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0xe21b434851) (leaf 0x117e2826c)) (leaf 0x1ea3b4728e3)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x2023e4608b9)) (.fork (leaf 0x13e2744d893) (leaf 0x15787e))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x103e00260)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0xd9dac356)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1fe1fc3d85f) (leaf 0x13d8ca)) (leaf 0x2023e47b8e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 66 [65, 74, 82] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 14 5 (by decide))⟩,(up h 96 [92, 88, 80] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(inc h 2 3 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(inc h 26 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(prev h 20 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 9 4 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨⟨(up h 60 [59, 44, 124] (by decide)),(inc h 33 2 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(prev h 5 4 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 56 [54, 52, 40] (by decide)),(inc h 29 5 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(cycle h [92, 96, 124, 128] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 23 7 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 11 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 63 [61, 47, 127] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 124 [123, 128, 116] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0xc3)) (.fork (leaf 0x15226444887) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xe8dca252)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xbd5732e4)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xfe1c43784f) (leaf 0x1358ba)) (leaf 0x1c237c6c8d1)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x15229444885)) (.fork (leaf 0x1ae2dc4b887) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1c21842f859) (leaf 0xfcdf23e2)) (leaf 0x1b235469895))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xd5da4246)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x1f61f43d83b) (leaf 0x129e4c276)) (leaf 0x1f23d4728d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x13225c0c817)) (.fork (leaf 0x14224447889) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xf45e1258)) (leaf 0x1da374668cb))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0xca58d240)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x11e635468)) (leaf 0x1d239c648a9)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xb2d5e2ba)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x108609264)) (leaf 0x1c23644c859))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0xde5b524c)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x2022043e871) (leaf 0x13466127c)) (leaf 0x1fe3ec758bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 16 2 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 3 6 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 55 [56, 63, 39] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 112 [111, 108, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(up h 75 [67, 91, 107] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 112] (by decide)),(prev h 21 7 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 10 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 61 [62, 29, 125] (by decide)),(inc h 34 6 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 19 4 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(inc h 7 4 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(prev h 31 4 (by decide))⟩,(up h 116 [115, 100, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(prev h 0 6 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 25 2 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 13 2 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 64 [62, 56, 128] (by decide)),(inc h 37 6 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a11412805) (leaf 0x4e01c)) (.fork (leaf 0x11e22443883) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x2a03403005109c13024010) (leaf 0xe65c5250)) (leaf 0x400608be1782c050040))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0xbad6e238)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0xfa1c43684d) (leaf 0x134838)) (leaf 0x1fe3846f85f)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0x1021e430859)) (.fork (leaf 0x1ae27c4c897) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0xfadee3da)) (leaf 0x1c234464891))) (.fork (.fork (.fork (leaf 0xfa1041e835) (leaf 0x123896)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x13b846)) (leaf 0x1fe3bc7386f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x12223c0880f)) (.fork (leaf 0x19a2744888d) (leaf 0x1576a754c))) (.fork (.fork (leaf 0xf21842c819) (leaf 0xf1ddc256)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xc6d8630a)) (leaf 0x1622a444829)) (.fork (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x11b62f26e)) (leaf 0x1de39c718a7)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x2023fc7c8f7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x2b7))) (.fork (.fork (leaf 0xde1a433863) (leaf 0x106605262)) (leaf 0x1f23646a8c9))) (.fork (.fork (.fork (leaf 0x103145) (leaf 0xdc5b124a)) (leaf 0x1f23045c899)) (.fork (.fork (leaf 0x1021fc3e861) (leaf 0x13165b27a)) (leaf 0x1f23a45c879))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [18, 34, 66] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 67 [68, 65, 71] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 8, 104] (by decide)),(inc h 15 4 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(inc h 3 1 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 54 [56, 62, 38] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(cycle h [44, 48, 60, 64] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(prev h 21 3 (by decide))⟩,(up h 104 [100, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 62] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 47 6 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 6 4 (by decide))⟩,(up h 84 [88, 68, 20] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(inc h 30 5 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 24 5 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 1 (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨⟨(up h 64 [63, 62, 48] (by decide)),(inc h 36 7 (by decide))⟩,(up h 124 [116, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x7f07e)) (.fork (leaf 0x15222442809) (leaf 0x14685c))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xec5d1254)) (leaf 0x19e32463847))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xc057923a)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0xe21bc36869) (leaf 0x114e2226a)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1422744c895)) (.fork (leaf 0x14226444819) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x1005f925e)) (leaf 0x1b235c698c7))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xd7da834e)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xfa1d42e83d) (leaf 0x12c6514a0)) (leaf 0x1f23dc738d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xe21a418829)) (.fork (leaf 0x1a626c49883) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x12d82a)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xcdd94242)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x120e3a272)) (leaf 0x1de3b4758e3)))) (.fork (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0xb55632c4)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xf21c434829) (leaf 0x10a60d418)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0x19a1742884d) (leaf 0xe05b9370)) (leaf 0x1fe3045f8af)) (.fork (.fork (leaf 0x11621441803) (leaf 0x137e6827e)) (leaf 0x1fe3ec6f8bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 17 2 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 4 5 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 56 [55, 54, 52] (by decide)),(inc h 28 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(inc h 22 7 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 11 3 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 62 [58, 46, 30] (by decide)),(prev h 35 4 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 8 4 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 32 2 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(prev h 1 4 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(prev h 25 6 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 46, 102] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨⟨(up h 65 [66, 69, 1] (by decide)),(inc h 38 6 (by decide))⟩,(up h 127 [125, 111, 95] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x2023c4708c1)) (.fork (leaf 0x3105209411821441004) (leaf 0x142854))) (.fork (.fork (leaf 0xe218428849) (leaf 0x1288a0)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0xb9d6c2d6)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x10de14266)) (leaf 0x1c237c6d85f)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1021c430851)) (.fork (leaf 0x13e2644b893) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x12e82c)) (leaf 0x1a233464891))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xd259d338)) (leaf 0x1da2c4568a5)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x125e44274)) (leaf 0x1e23b4728ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x11e21c07807)) (.fork (leaf 0x19a2744688b) (leaf 0x148860))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xf0dda256)) (leaf 0x3a06c0c918c31044048))) (.fork (.fork (.fork (leaf 0x1621c418829) (leaf 0xc4581300)) (leaf 0x34c3985b0ae14e28843026)) (.fork (.fork (leaf 0x3c0400710d81a028030) (leaf 0x1378be)) (leaf 0x1ea394718a5)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1f23a46c8c9)) (.fork (leaf 0x1762744d893) (leaf 0x158900))) (.fork (.fork (leaf 0xd219431825) (leaf 0x105603262)) (leaf 0x1b235c64899))) (.fork (.fork (.fork (leaf 0xca15422805) (leaf 0xdb5af24a)) (leaf 0x1722dc54899)) (.fork (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x13065927a)) (leaf 0x1f23d4748b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(prev h 2 6 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 26 6 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [40, 48, 56, 64] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 104 [102, 100, 72] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(prev h 9 6 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 33 5 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 18 4 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 56, 88] (by decide)),(prev h 5 6 (by decide))⟩,(low h 83 [81, 87, 91, 67, 115, 19] (by decide))⟩,⟨⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 63 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 24 3 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 2] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 36 5 (by decide))⟩,(up h 124 [122, 116, 92] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x73)) (.fork (leaf 0x15226444885) (leaf 0x1458da))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xeadce252)) (leaf 0x1ca33462885))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0xbe57523a)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x113e2026a)) (leaf 0x400708dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1722a44c889)) (.fork (leaf 0x13225c4a819) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xc217428821) (leaf 0xfe5f525e)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x124818)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xfa1ec3a83d) (leaf 0x13c848)) (leaf 0x1fe3e47b8e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x1422741081d)) (.fork (leaf 0x1a625449883) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0xf55e3258)) (leaf 0x1ba3346284d))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x121812)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x11f63746c)) (leaf 0x1f23c4748a9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0xb3d60234)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x10960b414)) (leaf 0x1be3746d8d3))) (.fork (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xdf5b736c)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0x12621c42883) (leaf 0x13f84e)) (leaf 0x2023fc7d8f7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(inc h 4 1 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(inc h 28 4 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(cycle h [68, 76, 84, 92] (by decide))⟩,⟨(up h 76 [75, 74, 12] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 16] (by decide)),(inc h 22 3 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(pinD h 11 0 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 62 [61, 58, 30] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(inc h 19 6 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(prev h 31 6 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(inc h 1 1 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(prev h 25 4 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 101] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 65 [66, 67, 73] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 127 [128, 125, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x5b036)) (.fork (leaf 0x14e23c43883) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1a615429813) (leaf 0xe7dc8250)) (leaf 0x400608be1782e0580a0))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0xbbd702de)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0x110e1a268)) (leaf 0x1fe37c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d638c35863)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x10aa13) (leaf 0xfbdf03de)) (leaf 0x1ae34c49853))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xd4da2246)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x128e4a276)) (leaf 0x1e23b474871))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x3205c0a813)) (.fork (leaf 0x19a2b446885) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0x1b216424819) (leaf 0x12c8a8)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x120810)) (leaf 0x3a0580a914c29044028)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x11d633270)) (leaf 0x1e23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xb0d5a2b2)) (.fork (leaf 0x17626c4581b) (leaf 0x2bf))) (.fork (.fork (leaf 0xee19c31847) (leaf 0x107607262)) (leaf 0x1c236464899))) (.fork (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xdd5b324a)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x1021f43c871) (leaf 0x13365f27c)) (leaf 0x3e47b0f41d03605c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 15 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(prev h 3 3 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(inc h 27 5 (by decide))⟩,(up h 111 [127, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 10 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(inc h 34 4 (by decide))⟩,(up h 120 [118, 116, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(inc h 31 2 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 24 7 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩,⟨⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 12 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 64 [62, 60, 56] (by decide)),(inc h 37 4 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x790da1ac35061092)) (.fork (leaf 0x15226444809) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xf21842c857) (leaf 0xeddd4254)) (leaf 0x1ce32463887))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x11e88c)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xe21bc34851) (leaf 0x1368bc)) (leaf 0x1d639c71863)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x1622b4548a5)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x101dfc260)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0xd8daa352)) (leaf 0x1ee2dc53897)) (.fork (.fork (leaf 0xfe1ec3b85f) (leaf 0x12d6534a4)) (leaf 0x1fe3dc5b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0xfe1dc1f837)) (.fork (leaf 0x13a2644a885) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0xf75e73cc)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x122814)) (leaf 0x1131ab)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x122e3e272)) (leaf 0x1f63bc758e3)))) (.fork (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x11b806)) (leaf 0x1be27c4b88f)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x1338b6)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0xa213c2380f) (leaf 0x12789e)) (leaf 0x1822fc5c8a1)) (.fork (.fork (leaf 0x3043085109211421841802) (leaf 0x13a66d280)) (leaf 0x4007f8fa1ec3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 56 [55, 52, 40] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 23 3 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 11 5 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨⟨(up h 63 [61, 59, 47] (by decide)),(prev h 35 6 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(prev h 20 3 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(pinD h 9 0 (by decide))⟩,(bitC h 20 1 3 (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 32 6 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 96 [95, 92, 80] (by decide))⟩,⟨⟨(low h 65 [67, 69, 73, 81, 97, 1] (by decide)),(inc h 39 4 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x2023fc788c1)) (.fork (leaf 0x12a23442883) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe21842884f) (leaf 0xe2dbe24e)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xb7d68236)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x10c611420)) (leaf 0x1c23746689d)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x19231c24847)) (.fork (leaf 0x13225442815) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x10315d) (leaf 0xf85e925a)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xd0d9a244)) (leaf 0x1da2c4568ab)) (.fork (.fork (leaf 0xf21dc34859) (leaf 0x13a8c4)) (leaf 0x1f63ac718cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x10a20c02803)) (.fork (leaf 0x15623c45883) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x12b826)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xc2d7e23c)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0x1e21c437831) (leaf 0x11762726c)) (leaf 0x1ea3a4728e3)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1f23dc5c8b7)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x188f0a612))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x1035ff260)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0xd9dac248)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xfe1ec2f83f) (leaf 0x13d84a)) (leaf 0x1f23dc7a8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 66 [65, 70, 74] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(inc h 14 4 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 2 2 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(prev h 26 3 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 1 (by decide)),(inc h 20 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 9 3 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨⟨(up h 60 [59, 52, 44] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(inc h 5 3 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 56 [55, 24, 120] (by decide)),(inc h 29 4 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(prev h 61 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 23 6 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 11 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 63 [61, 47, 31] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 124 [123, 122, 92] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x43)) (.fork (leaf 0x19222443885) (leaf 0x1448d8))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1298a2)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xbcd722e2)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0x1de1c437867) (leaf 0x13583a)) (leaf 0x2023846f8dd)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1021fc3e87b)) (.fork (leaf 0x16e25c49817) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xc217c2e821) (leaf 0xfcdf225c)) (leaf 0x1ea3646a8d3))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xd55a3344)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x12964b494)) (leaf 0x400788ee1d83a0680b0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x13a2540e815)) (.fork (leaf 0x15a2744680d) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xf3de03be)) (leaf 0x1da334658c5))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0xc9d8c240)) (leaf 0x3a05c0b015229852088)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x11e635270)) (leaf 0x1f23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0xb255d2b8)) (leaf 0x1ba2844e89b)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x1328b4)) (leaf 0x1f23846c859))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x12689c)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1021f438841) (leaf 0x133e604be)) (leaf 0x4007c8f61e83a06c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 3 5 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 112 [111, 110, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(inc h 21 7 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 10 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(prev h 34 5 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(prev h 19 3 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(inc h 7 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 31 4 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(prev h 0 5 (by decide))⟩,(up h 78 [77, 80, 110] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 64 [62, 56, 32] (by decide)),(prev h 37 5 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x4c018)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0xe5dc4386)) (leaf 0x400608bc1702c050040))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0x11c888)) (leaf 0x1c230450891)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x10e615428)) (leaf 0x1fe3846f8cf)))) (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0x1b634c2d853)) (.fork (leaf 0x13225c49817) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0xfadee25c)) (leaf 0x1e2384688c9))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x123816)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x126e4648a)) (leaf 0x1fe3bc7586f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x11e22c0780b)) (.fork (leaf 0x15a2744888d) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0xf15db3b4)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xc6585308)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11ae2e26e)) (leaf 0x1de39c718c7)))) (.fork (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x2023fc708df)) (.fork (leaf 0x1b62744d88b) (leaf 0x2b5))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x105e04406)) (leaf 0x1f23846c8d5))) (.fork (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0xdbdb035e)) (leaf 0x1f23045c8a9)) (.fork (.fork (leaf 0x1021fc3e871) (leaf 0x130e5a4b2)) (leaf 0x2023e46c879))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(filled h 11 (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(prev h 15 3 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 80 [72, 96, 112] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(prev h 26 7 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 21 3 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(prev h 33 7 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(prev h 18 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(prev h 6 3 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 30 4 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 24 4 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩,⟨⟨(up h 64 [63, 62, 56] (by decide)),(prev h 36 6 (by decide))⟩,(up h 124 [128, 108, 60] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x7e07c)) (.fork (leaf 0x1922a444885) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x12a8a4)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0xbfd7823a)) (leaf 0x15a29442825)) (.fork (.fork (leaf 0x10a16f) (leaf 0x114621440)) (leaf 0x400708de1b836050060)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1da3345688d)) (.fork (leaf 0x1b22644a819) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1c218428821) (leaf 0xffdf825e)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0x1821041e821) (leaf 0xd7da8248)) (leaf 0x1822c454831)) (.fork (.fork (leaf 0xfa1ec2e83d) (leaf 0x12c651278)) (leaf 0x1fe3e47b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x15229c14827)) (.fork (leaf 0x1a62cc4b893) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0xf5de43c6)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0xcd593242)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x139842)) (leaf 0x1f23a464869)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0xb4d622c2)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xf21c434849) (leaf 0x10a60d264)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0xba14426845) (leaf 0xe05b924c)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0x14622c42883) (leaf 0x13766727e)) (leaf 0x1fe3ec7b8df))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(filled h 61 (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(inc h 4 4 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨⟨(bitC h 54 0 4 (by decide)),(prev h 28 5 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 76 [74, 108, 12] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 48 [40, 16, 112] (by decide)),(inc h 22 6 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 16, 96] (by decide)),(inc h 11 3 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨⟨(up h 62 [61, 46, 30] (by decide)),(inc h 35 4 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(prev h 19 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(inc h 8 3 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 116 [124, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(prev h 1 3 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(inc h 25 6 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(up h 65 [66, 69, 81] (by decide)),(inc h 38 5 (by decide))⟩,(up h 127 [125, 123, 111] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x2023e4708c1)) (.fork (leaf 0x3105209411822042804) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x128820)) (leaf 0x2023045c841))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0xb956b2d4)) (leaf 0x1c23045089d)) (.fork (.fork (leaf 0xfa1c43686b) (leaf 0x10d613424)) (leaf 0x1fe3846f8db)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xe21b42884d)) (.fork (leaf 0x115195) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0xf95eb3d4)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xd259d244)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x125643274)) (leaf 0x1da3ac668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x9a11406805)) (.fork (leaf 0x15a2744688b) (leaf 0x1546a1540))) (.fork (.fork (leaf 0xb215424819) (leaf 0xf05d93b0)) (leaf 0x3a06c0d019231844048))) (.fork (.fork (.fork (leaf 0xe20c414811) (leaf 0xc458123c)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x13783e)) (leaf 0x1ea394718c5)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1a2334648c5)) (.fork (leaf 0x13a26c4988b) (leaf 0x158880))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x104e02262)) (leaf 0x1f23646b8c9))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0xdadae24a)) (leaf 0x1f23045c8b7)) (.fork (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x12fe584ae)) (leaf 0x2023e47a8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 96 [92, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(prev h 2 5 (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨⟨(up h 54 [53, 56, 62] (by decide)),(prev h 26 5 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(prev h 20 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 9 6 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 33 4 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(prev h 18 3 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 8, 56] (by decide)),(inc h 5 6 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 24 2 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 12 2 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(prev h 36 4 (by decide))⟩,(up h 124 [122, 128, 108] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x70060)) (.fork (leaf 0x19224444885) (leaf 0x14585a))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xea5cd252)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x11d88a)) (leaf 0x15a2a452885)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x11361f43c)) (leaf 0x1c237468861)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x15a29446885)) (.fork (leaf 0x13225c4a889) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1c21842e859) (leaf 0xfddf425e)) (leaf 0x1ba35469895))) (.fork (.fork (.fork (leaf 0x10613f) (leaf 0xd65a5348)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0x104a07) (leaf 0x12a64d498)) (leaf 0x1161f5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1a626c4a893) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xf4de23c2)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0xcbd90240)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x11f637270)) (leaf 0x1f23c4748c9)))) (.fork (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x11a884)) (leaf 0x1ba2844e895)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x10960b264)) (leaf 0x1b23244c859))) (.fork (.fork (.fork (leaf 0x19616c2684b) (leaf 0xdf5b724c)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0x1021e430841) (leaf 0x134e624c2)) (leaf 0x110a1f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(filled h 47 (by decide))⟩,⟨(up h 68 [66, 72, 100] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(prev h 28 3 (by decide))⟩,(up h 112 [110, 104, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 112] (by decide)),(inc h 22 2 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 2 (by decide)),(prev h 10 7 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(prev h 34 7 (by decide))⟩,(bitC h 57 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 19 5 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(inc h 7 7 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(inc h 31 6 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 78 [80, 74, 110] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 25 4 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 64 [60, 48, 32] (by decide)),(prev h 37 7 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x5a034)) (.fork (leaf 0x12e23c43883) (leaf 0x145683286))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xe75c738c)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xbbd70238)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x110619268)) (leaf 0x1fe37c6785f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1ce38c33863)) (.fork (leaf 0x13225c43817) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1be1fc2f81f) (leaf 0xfbdf025c)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xd45a1340)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x128649490)) (leaf 0x2023c4768e9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x19e23c2780f)) (.fork (leaf 0x13a2344280d) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x12c828)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xc8589310)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x138840)) (leaf 0x1ce38c638a7)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0xb0559232)) (.fork (leaf 0x17627c4d81b) (leaf 0x2bd))) (.fork (.fork (leaf 0xde19c31827) (leaf 0x106e0640a)) (leaf 0x1f23846c8c9))) (.fork (.fork (.fork (leaf 0x19212423845) (leaf 0xdcdb2362)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1021fc38861) (leaf 0x13e8cc)) (leaf 0x4007c8f61d03605c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 15 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 3 3 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 27 4 (by decide))⟩,(up h 111 [103, 127, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 75 [76, 67, 11] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [63, 15, 111] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(prev h 10 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(prev h 34 3 (by decide))⟩,(up h 120 [118, 116, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(prev h 6 7 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(inc h 0 1 (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(prev h 24 6 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 100] (by decide)),(prev h 12 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 64 [63, 56, 48] (by decide)),(pinD h 37 1 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1922a44c889) (leaf 0x15069928c))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xed5d3254)) (leaf 0x1ae32463847))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x11e80c)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x115623444)) (leaf 0x1ca38c51863)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x202384608a1)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x1015fb260)) (leaf 0x1ee37c6b8d3))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0xd8daa248)) (leaf 0x1ee2fc5b897)) (.fork (.fork (leaf 0xfe1ec3b86f) (leaf 0x12d653278)) (leaf 0x1f23dc5b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0xfa1d41e835)) (.fork (leaf 0x13a25449885) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xf75e725a)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0xcf597242)) (leaf 0x3543a85d0ae1562884502a)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x12263d272)) (leaf 0x1da3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xb6d662ca)) (leaf 0x1be27c4d88f)) (.fork (.fork (leaf 0x1d21c434849) (leaf 0x133836)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x12781e)) (leaf 0x1822fc5c8b1)) (.fork (.fork (leaf 0x14621441803) (leaf 0x1408d0)) (leaf 0x4007f8fa1dc3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(prev h 28 7 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(cycle h [80, 96, 112, 128] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 23 2 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 11 5 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨⟨(up h 63 [61, 59, 55] (by decide)),(inc h 35 6 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(cycle h [26, 30, 58, 62] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 20 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(inc h 8 7 (by decide))⟩,(low h 85 [87, 81, 93, 69, 117, 21] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 32 5 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(prev h 1 7 (by decide))⟩,(up h 79 [77, 71, 111] (by decide))⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 96 [95, 92, 88] (by decide))⟩,⟨⟨(up h 65 [66, 81, 1] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x2023e4788e1)) (.fork (leaf 0x14a25444885) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0xe214426849) (leaf 0xe3dc024e)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xb85692d0)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x10ce12422)) (leaf 0x1ba3344e85d)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x19a32c2684b)) (.fork (leaf 0x13a25442815) (leaf 0x14f86e))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0xf8dea25a)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xd1d9c244)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0x124e42274)) (leaf 0x1d638c658ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x5209404805)) (.fork (leaf 0x19626c4788b) (leaf 0x153ea053e))) (.fork (.fork (leaf 0xf21842c855) (leaf 0xefdd8256)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xc3d8023c)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0xe21b428831) (leaf 0x11862926c)) (leaf 0x1da394718c5)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1fe3ec5f8bb)) (.fork (leaf 0x17627c4e89b) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1c619431823) (leaf 0x131832)) (leaf 0x1f23846c8d7))) (.fork (.fork (.fork (leaf 0xaa13422805) (leaf 0x12581a)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0xfe1dc3785f) (leaf 0x12f65727a)) (leaf 0x2023e47b8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 66 [68, 74, 82] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 14 6 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 2 3 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(prev h 26 4 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 20 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 9 5 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(inc h 33 3 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(inc h 18 2 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 5 5 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 56 [54, 40, 24] (by decide)),(inc h 29 6 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 2] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 63 [59, 55, 47] (by decide)),(inc h 36 3 (by decide))⟩,(up h 124 [123, 128, 108] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x64048)) (.fork (leaf 0x19226444887) (leaf 0x14968b288))) (.fork (.fork (leaf 0xba15429815) (leaf 0xe95cb252)) (leaf 0x1aa32462885))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xbdd742e6)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xfe1c43782f) (leaf 0x112e1e26a)) (leaf 0x2023846f8d1)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x19231444885)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x153876))) (.fork (.fork (leaf 0xc217c28821) (leaf 0x12f82e)) (leaf 0x1ba354698c5))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xd5da4346)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xfe1ec2d83b) (leaf 0x129e4c496)) (leaf 0x3e83f07a8f21c83505a074))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0xc216410819)) (.fork (leaf 0x340580a012223044010) (leaf 0x14b866))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xf45e13c0)) (leaf 0x1da3346588d))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0xcad8e240)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x11ee36270)) (leaf 0x1e23a4728a9)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0xb355f2bc)) (leaf 0x1ba2744d895)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x108e0a264)) (leaf 0x1f236464899))) (.fork (.fork (.fork (leaf 0x19613c2684b) (leaf 0xdedb624c)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0x1021e438861) (leaf 0x1346614c0)) (leaf 0x1fe3ec6d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 3 7 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 55 [56, 63, 23] (by decide)),(inc h 28 2 (by decide))⟩,(up h 112 [111, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(prev h 10 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 61 [63, 45, 29] (by decide)),(prev h 34 6 (by decide))⟩,(low h 122 [121, 126, 114, 106, 90, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 19 4 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(inc h 7 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 31 5 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(prev h 0 7 (by decide))⟩,(up h 78 [77, 74, 110] (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(inc h 25 3 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 64 [60, 56, 48] (by decide)),(prev h 37 6 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x54028)) (.fork (leaf 0x12e23c44887) (leaf 0x143856))) (.fork (.fork (leaf 0x104151) (leaf 0xe6dc6250)) (leaf 0x400608be1782e050040))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0xbb56f238)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0xfa1c43682d) (leaf 0x10f617268)) (leaf 0x1fe37c6d85f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x1021fc3085f)) (.fork (leaf 0x13e2644b817) (leaf 0x173ee05be))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0xfb5ef25c)) (leaf 0x1c234464851))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xd3da0246)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x13b8c6)) (leaf 0x1fe3bc6786f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x13e23c0f80f)) (.fork (leaf 0x15a27446885) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1b21842c819) (leaf 0xf1ddc3b6)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xc758730c)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x11be3026e)) (leaf 0x1ee39c718c7)))) (.fork (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x119802)) (.fork (leaf 0x1762744d81b) (leaf 0x2b9))) (.fork (.fork (leaf 0xd219c31827) (leaf 0x106605408)) (leaf 0x1b235464899))) (.fork (.fork (.fork (leaf 0x109145) (leaf 0xdc5b1360)) (leaf 0x1f22e454899)) (.fork (.fork (leaf 0x1021fc3c871) (leaf 0x13165b4b4)) (leaf 0x1f23645c879))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(filled h 19 (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(inc h 15 5 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(inc h 3 2 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(up h 54 [56, 62, 22] (by decide)),(inc h 27 2 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(cycle h [47, 48, 63, 64] (by decide))⟩,⟨(up h 75 [76, 79, 11] (by decide)),(prev h 55 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 21 4 (by decide))⟩,(up h 104 [100, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 10 2 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 119 [127, 103, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(prev h 18 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(prev h 6 5 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 30 6 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(prev h 24 5 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 4 (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩,⟨⟨(up h 64 [63, 60, 56] (by decide)),(prev h 36 7 (by decide))⟩,(up h 124 [108, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2702e03c04005006)) (.fork (leaf 0x19222442809) (leaf 0x1468dc))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xecdd2254)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xc0d7a2f2)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xe21bc36851) (leaf 0x114e22442)) (leaf 0x400708de1b8360680a0)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1822e450899)) (.fork (leaf 0x1b226444819) (leaf 0x15587a))) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x130830)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xd85a9248)) (leaf 0x16e2cc49833)) (.fork (.fork (leaf 0xfa1b42e83d) (leaf 0x12ce52278)) (leaf 0x1f23dc738b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1a62cc4d893) (leaf 0x14d86a))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x12d8aa)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xce595242)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x12163b272)) (leaf 0x1f63b4758e3)))) (.fork (.fork (.fork (.fork (leaf 0x10a125) (leaf 0xb5d642c6)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x1d21e438869) (leaf 0x10ae0e264)) (leaf 0x1f636c698cb))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xe0dba24c)) (leaf 0x1fe3045f89f)) (.fork (.fork (leaf 0x14624c42883) (leaf 0x13866927e)) (leaf 0x1fe3dc6f8bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 68 [66, 100, 4] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 17 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(prev h 4 6 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 56 [55, 54, 40] (by decide)),(prev h 28 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩,⟨(up h 76 [68, 108, 12] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 11 4 (by decide))⟩,(up h 89 [91, 73, 25] (by decide))⟩,⟨⟨(up h 62 [54, 46, 30] (by decide)),(inc h 35 5 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(inc h 8 5 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 32 3 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 4 (by decide)),(prev h 1 5 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(inc h 25 7 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨⟨(up h 65 [66, 73, 81] (by decide)),(inc h 38 7 (by decide))⟩,(up h 127 [123, 111, 95] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x20238460881)) (.fork (leaf 0x3105208c11021441004) (leaf 0x1428d4))) (.fork (.fork (leaf 0xe214424811) (leaf 0xe55c3250)) (leaf 0x1822c450841))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0xba56d2d8)) (leaf 0x1c230450899)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x10de14426)) (leaf 0x1fe3846f8d7)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0x1aa34c2a853)) (.fork (leaf 0x13225c49887) (leaf 0x1706d95b0))) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x12e8ac)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0xd2d9e244)) (leaf 0x1622b45282d)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x126645274)) (leaf 0x1e23b4668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1322240c809)) (.fork (leaf 0x19a2b44688b) (leaf 0x1488e0))) (.fork (.fork (leaf 0xf21842c849) (leaf 0xf0dda3b2)) (leaf 0x3a0680c918c31044048))) (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0xc4d82302)) (leaf 0x1101a7)) (.fork (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x119e2c26e)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1c2374688cd)) (.fork (leaf 0x13a26c4981b) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0xda19431825) (leaf 0x105603404)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xdb5af35c)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x1306594b0)) (leaf 0x1f23d46c8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(inc h 15 2 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(prev h 2 7 (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 26 6 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(prev h 54 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 9 7 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 33 6 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(prev h 18 4 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(prev h 5 7 (by decide))⟩,(bitC h 18 1 1 (by decide))⟩,⟨⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 30 2 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(prev h 24 3 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(prev h 12 3 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 36 5 (by decide))⟩,(up h 124 [122, 108, 92] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0xf3)) (.fork (leaf 0x19226444885) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xeb5cf252)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xbed7623a)) (leaf 0x15a2a452825)) (.fork (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x113e2043e)) (leaf 0x400708de1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1b23244c889)) (.fork (leaf 0x1722644b889) (leaf 0x154878))) (.fork (.fork (leaf 0x1c21842e851) (leaf 0xfedf625e)) (leaf 0x1ea35469895))) (.fork (.fork (.fork (leaf 0x1821041f831) (leaf 0x124898)) (leaf 0x1822c454891)) (.fork (.fork (leaf 0xfa1ec3685d) (leaf 0x13c8c8)) (leaf 0x1fe3e47b8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1c628c31823)) (.fork (leaf 0x1a62cc4a893) (leaf 0x14c868))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xf55e33c4)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x121892)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x11fe38270)) (leaf 0x1e23a4648a9)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xb4561234)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x109e0c264)) (leaf 0x1f63746d8d3))) (.fork (.fork (.fork (leaf 0x1961342580b) (leaf 0xdfdb824c)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0x14621c42883) (leaf 0x13f8ce)) (leaf 0x2023fc7d8df))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 4 2 (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩,⟨⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(prev h 28 4 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 112] (by decide)),(inc h 22 4 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 96] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 88 [84, 96, 72] (by decide))⟩,⟨⟨(up h 62 [61, 54, 46] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 19 6 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 31 7 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 1 2 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 25 5 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 65 [66, 67, 81] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 127 [128, 125, 111] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x5d03a)) (.fork (leaf 0x18e23c43883) (leaf 0x146685286))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0xe7dc838e)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0xbc571238)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0x11161b268)) (leaf 0x116a2b)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x1021f43886d)) (.fork (leaf 0x16e2644b817) (leaf 0x152874))) (.fork (.fork (leaf 0xc217c2e859) (leaf 0xfc5f125c)) (leaf 0x1b634c49853))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0xd4da2342)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x128e4a492)) (leaf 0x2023c476871))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1a624c29813)) (.fork (leaf 0x15a2344280d) (leaf 0x14a864))) (.fork (.fork (leaf 0x1b21e42c819) (leaf 0xf35df258)) (leaf 0x19a32c4584b))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x120890)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x11de34270)) (leaf 0x1e23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0xb155b2b4)) (.fork (leaf 0x1422744d895) (leaf 0x63e))) (.fork (.fork (leaf 0xf21c434867) (leaf 0x10760740c)) (leaf 0x1c236464859))) (.fork (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xdd5b3364)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x1021f43c861) (leaf 0x13365f4bc)) (leaf 0x4007c8f61e83605c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(inc h 3 4 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(inc h 27 6 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(cycle h [54, 56, 62, 64] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(inc h 21 6 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(prev h 10 4 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(prev h 34 4 (by decide))⟩,(up h 120 [118, 128, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 44 [60, 12, 108] (by decide)),(inc h 19 2 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 31 3 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(finish h)⟩⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(prev h 24 7 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(prev h 12 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 64 [62, 60, 48] (by decide)),(prev h 37 4 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x19226444809) (leaf 0x14785e))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xee5d5254)) (leaf 0x1ce32463847))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xc1d7c23c)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0x1021c437831) (leaf 0x11662526c)) (leaf 0x1ce38c51863)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780e010) (leaf 0x1822e4588a9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1568fc))) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x1025fd260)) (leaf 0x1ee35c698c7))) (.fork (.fork (.fork (leaf 0xaa12422805) (leaf 0xd95ab248)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xfe1ec3785f) (leaf 0x12de54278)) (leaf 0x2023e47b8f5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xfa1ec1e83b)) (.fork (leaf 0x1aa2744c895) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0xf7de825a)) (leaf 0x1be33c6588f))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x122894)) (leaf 0x1622b4558a5)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x12363f272)) (leaf 0x1de3ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x11b886)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x10be10266)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xe1dbc24e)) (leaf 0x2023045f8b9)) (.fork (.fork (leaf 0x10f183) (leaf 0x13ae6e280)) (leaf 0x4007f8fa1ec3b85f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 17 6 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(inc h 5 1 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(inc h 29 2 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 14, 8, 32, 48, 80] (by decide)),(cycle h [84, 88, 92, 96] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 23 4 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 2] (by decide)),(inc h 11 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 63 [61, 55, 47] (by decide)),(inc h 35 7 (by decide))⟩,(up h 124 [123, 122, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(cycle h [29, 30, 61, 62] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(inc h 32 7 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(pinD h 2 1 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 26 2 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 14 2 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩,⟨⟨(bitC h 0 1 1 (by decide)),(inc h 39 5 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x25d44c44e65941a282c4d68869135d398e5068a0b13c221b44f14e619c9a39446738e4b141a282c4ec89db138e27244dd89a31cbe250c4aa896512ea26144be897f0152137c40a4e5f9392271c5068a0b127624f405584e11029396e72b8e5b1411395e4fd8e2313f9396e72d8e551cb227dc4fc89e113c6395c4c389a719c6276472ec9c710d62722671cce3137d395e4f189e112fa218c4bf4e599caa39644c64e559caa392c4bb4e559caa339c4b34e559ca239544ab4e5b9c9a396a728ce4d1ca22512726ce4d1c3e24c2726ce4d1c3a392448d891d1222244c48188ef11d221244754e5b9cb6394472a8e591c96339c4ef8ce3137e27744e489c7128a255c4b38977131a269c4c3898912fa25fc4ba896512aa250c49d893d015a139440a4ce39cb2393470f8e511caa339c7258e4f19c6394c4c5891b134a24c44e089451342255c4c3896712ed396672c8e4b12f1396672c8ce712d1396672a8e5912b139567288e55129139467288e1f126539467268e511241393670e8e4d1209387647e8e1d11fd394e4d78e531359396e72d8e4b19ce396472a8e1f1ca2270c4e289ad135e393c4d28ce3131625e44b48959129224cc48f8e539222213c4894ce3935e26b44be886112fd393e4d789ad132621944ca4e5b9cb6395472c8e4b19ce387c72689a91356264c4ca8e4f126625244ac896912f2262c4c6897d12fe25dc4b38957128a24c467189051236244448980870956204a671c8fd19c623fa727ce511c9a247c4908913120a357447f4e5b9cb6392c6738e591caa387c7288e4d1c92263c4c8897d12f225a44ac8947129224ec499891f12422444483801311d223ba72ace1f1caa24d270fc9291c3e24aa72dce4b1cb625ea725c96d1c5225ba72dcce71cb625aa673c95d1c42257a72dce591cb6256a72cce591caa252c4a6893b126a24a4673892a9cb7396c72c894e9cb7396c72589389cb7396c72789269cb7396c729890e9cb7396c72b88fa9cb7337466d88e69cb3392c72a89369c97393c72589249c9f394c727890c9ca7395c72988f89caf336c66c88e49cab392c72889229c97393c725890a9c9f394c72788f69ca7336466b88e29ca3392c72689089c97393c72588f49c9f335c66a88e09c9b392c72488f29c97335466988de9c93334c66888dc9c8b391464e4e47993639164168c989c7338e45bf4e439c722df2720ce3916f538fe71c8b789c7b38e45bb4e3b96ea38e64118b729c6f002444e800a9c6b002444d800a9c67002444c800a9c63001444980069c5f001444880069c5b001444780069c570024437800a9c53001442f80069c4f000442d80029c4b000442c80029c47000442b80029c43000442a80029c3f000442980029c3b000442680029c3720bc41288409c3320b4411883e9c2f2094417883c9c2b208c416883a9c271e1c0054e118f0a002a707c783001538363c0800a9c171dfc0054e098efa002a703c77b001538163bc800a9c071ddc0054e018eea002a6ffc75b001537f63ac800a9bf71d5c0054df98eaa002a6fbc753001537d63a8800a9be71d340054df18e96002a6f7c749001537b63a3800a9bd71d140054de98e86002a6f3c74100153796005873f0011378e005873d00113786005873b0011377e00587390011377637d80069bb71be40034dd98dee001a6ebc6f5000d375637980069ba71bc40034dd18dde001a6e7c6ed000d373636180069b971b040034dc98d7e001a6e3c6bd000d371635d80069b871ae40034dc18d6e001a6dfc6b5000d36f635980069b771abc0034db98d5a001a6dbc6ab000d36d635480069b671a9c0034db18d4a001a6d7c6a3000d36b635080069b57001c34f80049b53001c34e80049b4f001c34d80049b4b001c34c80049b471a040014da18cfe000a6cfc67d000536762cf80029b3714940054d998a46002a6cbc5210015365628f800a9b2714740054d918a36002a6c7c5190015363628b800a9b1714540054d8989fa000a6c3c4fb0005361627c80029b0713dc0014d8188ee001a6bfc475000d35f623980069af711c40034d7988de001a6bbc46d000d35d623580069ae711a40034d7188ca000a6b7c449000535b622380029ad711140014d698886000a6b3c4210005359620f80029ac710740014d618836000a6afc4190005357620b80029ab710540014d59860e00226abc3050011355618180089aa70c040044d5185fe00226a7c2dd0011353616d80089a970b640044d4985ae00226a3c2d50011351616880089a870b3c0044d41859a002269fc0090596002a69ec0090592002a69dc009058e002a69cc009058a002a69bc0090586002a69ac269000934ce13380049a6309940024d2f84c60012696c261000934ae11b80049a5308d40024d2784660012692c2310009348e11780049a4308b40024d1f8456001268ec2270009346e11280049a33088c0024d178442001268ac005043e001a689c005043a001a688c0050436001a687c1ff000134360fe80009a1704fc0004d0981a20022683c0cf0011341606680089a07032c0044d018192002267fc0c7001133f6062800899f7030c0044cf9815e000267bc055000933d6029800499e701440024cf1809e0012677c04d000933b6025800499d701240004ce9807a0002673c03b0001339601c800099c7007c0004ce1803a) (q (ReplayFast.packedGroup 6 0x7ea7fec8110826229c2064ffb9026009402b809a9fd33fa43de881c9ff307dc4144ff7822238627fac4f510293fce409843b0dce12e27f8c0651c293fbe7f783a910693fbe3f48833074a207a7f6c2bb10553fae3f088309fd33bc41bc88309fcf130c4094fe58a1620527f1c8310dd23f427f0c7d910613f7e4098099108a02727eec18710393f6e1c5883099e320746788ced030d3f6641481c703ed3f5e41a88010f6217c43ff4fd5905208140dc81f69fa7205427988a909e13f46418876b0fb13f3e6f28ddf06523f0c41a4fcd812e204a7e5c1dd104d3f2640a84f3116213d27e3c82b0e5a1cbc380870f1c2d3f160c2881c9f871e4c3ca8e1a9f83131c26888389dff14dc77f4fbf8896114c41c4fbd832a20ca7ddc6930d2e0d327dcc5ab0c253ede415872d11a61cd27dac19710653ece40b82f502553ec62d085a910713ebe40884591f5b18842054fab840e0d327d4c81d034e3e3a7d3c81f09ca16042ed4fa590660c541378f949f4704ac40b4fa19eb60d527cfcf931e5e3ccc79e88269f3b20643c785ab0b293e6e06b80e91eb53e6640c878b0ade165a7cbc817025635041708e189f2b20cc1cc83d31f153e4e3748f9184ba209a7c7c18310393e36408884b1f113e2e1dc88329f1300644084f87902a1c0c28584ec9d1f20a441386231d1d3df67be8c1a9ef73dec6354f859efa30727c1cf7d183d3e067bd8c6c9eff205437e84d509e13df660b8e2f18313dee6338e3518d13de6419883507960ee41888f5a9eeb3dd440b4f7790320c4418c8e190b2e38d478cc56f1e31345e40a882910561c0c68b82809eeb39fc43a812c9ee70a1c13682ba9e573cac6174f719e5630c27b7cf2b18653db661f829318813dae643832919113da62f285eb0bda207441a837103053d9e13982289ecb205427684f11b7635d470b4f63906609b41ea839907713d860cb881a9ebf0d5c7ad8f5d9c660b4a7adc321063a38627acc5eb0c313d5e2ef881e9eab062c40e4f538e0e20cc13e88289ea320642ca859d1c0e3c62794c83507923ca41908e189e9f0e040b34f4d825a205a7a5c4d7014e207a7a4c8210a06184a7a3c5a50b5a39fa7a2ce2f06fa0a2c11c4f4386ae21d41a84f41905608241ed82b89e7f2084285880b0c253cf6415850b10161c0c344872c9e77205c40c85570b3a1d942b38f39903216542ce8e071e6f1e4470d4f3583c2209a799c24b04823852798c5e50c313cbe124823f1c293a2640f881d0b6a3a22796c53f021a2072795cc2b1c6230b2794c3c91aa60f32793c151103d3c963ef88309e471c4470b4f218dfe1c1470b4f1f902e035c07d8e7e9e3b05142d988169e371ff441a4f198ace386a68ec7dd11aa1f62694cced1a52347415a4f17906a1fe46ea87fe9e2b205c094812b19f6353470c4f1388b219ca788c6d50d96385a787c029086a2042694cce3056a34a46968e149e1b205c17e803302513c2e05b850710293c2615d888919c53c1e1aa888b069d3c166e38d731c2d3c0e6e38e169e031c2c70b4eff8a7a386a77ec4a30b813bee18b814306993be62b485731c353bde20888109deb20ac38586fd0e653bce34b821310553bc63dd87b3103a0dfc41a4eef8d1220a2776c2f505ee205c21d85569dd709dc13a88151dd311844144ee790260094772c063012d3b8e12a825f1dc31cbc4154edf8a5a149c70d4edd873a1fa441a4edb8dc61b8436d80971db300cc4134ed7879e20d276ace351c313b4e123823d1c293b461e688349d9f184c4104ecd86d2206a765cccf19bd39be7378bf69d9339bc5fa4ec79cde2fca762ce6f17e138967128ab49d8738945594ec19c4a2ac275fce25155d3af67128aac9d7738945554e5b9cb6290272fce5f14593ae672f8a2a9d6f397c5144eb59cbe289a759ce5f1449395e72b8a069d63395c5024eaf9cae280a756ce5714013aae72b89fe9cb339644fa4ea99cb227ca72ace5513ad3a9e72a89d49ca339444cf4ea59ca22672736ce6d13053a8e73689809c97392c4b94ea19c9625c2673cce712c53a7e67389609c9b39344a94e679cce250274ece67127d387e70f892e9d37387c4964e1d9c3a240a74cce1d1201392672488f09d2f39244774e9599a2236a749c82f0f4d3a4641283fc9d1f208c0e94e8d90460742745c823039d3a2641681629d0f20ac396872f1b6e234470b4e858c322082741c01b10213a060c4881c9cff04c440b4e7d8a6a14ec70d4e7b856a347c15c4e798a72150c70d4e77904e06e410281dc9ceb38cc18d836505a539ce18f83231c3139c65ec81f117b539be5f68e2717dd38965538e251551338e15b882a9cb339544ed8e5919c539a603d807d103a38542538e2d1c2d39567288e551cd1396672a8e59134d39467368e51130939567288e55131139b64be897f1cd739ac40a8481090e204c03388109cd701b403088110906204a734c9a3137626f4727899c9ca3394472589749ca3394467389649ca3393472889549c9b399c72689429ccf24ec49e8e619cc2205422d84631022011440c4e618086011c408845f1031396e72f8e5b145d397e5108e2b1445396e72d8e591caa28745058a0d1cca397c4df89a5134e264c4ca898712fa25fc04284a91025397e72b8e5b1c9a39446738e551c9628747328a1f140e398c4f989d91cbe250c4aa8e6112ca) (ReplayFast.packedGroup 6 0x20a28b4c675105139a60398e68a2cf38bc36251658c9a209a8b1c3cb106945861e88834a2bf19e4414515d8ca6209a8adce330e9d45662068810a2af0274409515582e2206a8a9c13d103145462af8816a29f0e4c418514d871a20c28a5c3911061347668e8830a2931f744185147857e20aa8a2c559102d450e2b08816a283155c40b513f8ab6205a89ec59d103144ee2788814a27313b440a51378826204289ac40f102139ee73d882aa267026440951318136204a897c09f102544b625c8812a257130440951298aba205a893c1f91051449615a882aa24738b4114512183f620a288fc2bd10554476396882aa23712fc4095119802e2042710ce2108cd445e3288826a22b192c41351138c9e209a6fcc649104d38367068df8a223055c2da881ca21f0f84104834ca21b00d42188812a21719cc4144d639026018c01380969dbb1a4c3d14fef9fde3b7440f4d5b9ab6358c2ae500790263c3c21990071021442603880791c29441e71686b09fd30dc48554df99bf24272778cef11fd1441640b82f50251440e41582752203082415a4e1d9c3a246287fce1d122d423e8478abaa1fb423c55e50fba11e2afa87ccb15163143de58a8b1aa1eb2c5458b50f3967a2d02878cb3d168543be59e8b3ea11b42345a850eda11a2d4a875d08d169d422e8458c10a113422461c5087a10e318a842d08518e5420e8418c7aa0af415c6515059a0b232aa831d063197543a68478ac0a1cf423c56150e5962a2c72871cb15163d438658a8b20a1bf2cf45a250dd967a2d1a86dcb3d169143668468b54a1af42345ab50d5a116304a869d08b182943468448c3aa19f422461e50cda10e3192865d08518e943268418c7ca18f423c56250c5a11a2d62861d0631979397e72f8a3ea183415c65250bfa0b232b272dce5b14b142f62d585ad069942ee2ba856b1c3542e606a80e51c3142de10482c09de30dcc7788830a16b0cac1968e18a1670fcc1f78838a16300cc01a8648a15b205c04490aca15f205c409809f215b05d409850ab871e20c2854c6df10561bac12b8812a14f205c3b690a58b62155a851c0e3102142860348e14a13f205c09480e51e2942766c98e1aa1373ce44145099906a0e6c40f5097903214ac22b8e96a12b133426a8e169fab398422b84611faa2042849c83105fa0e22848c2b910553aa60f181e9106d39661cc83cc9d2f165440c4e498972402472bc47f2055387e40984b909861b3c36c8e1e9ccb20ac15e888d0575387e6bd8e169ccf028c70a4e639dfe170a729ce53136d396e72d8e5f9cbe398c7288e6d1c96339c7268e671c3e387448b89131cca205c72b8811005a244272bce631ca239b47258ce71c9a399c70f8e1d122e244c72b881308622442732ce631ca239b47258ce71c9a399c70f8e1d122e244c4888e57087a204a72bce631ca239b47258ce71c9a399c70f8e1d122e244472b8a1914163a9404489929cc7398c72a8e57143239944db4e639cae286c7588a191cc627ba729ce531c9e3a944dc4e539ca6387448b8e1f1cce39346738e4b1cda393c4cc4e1d9c3a392474a88d911ae3a5c474884311d5395e72b8e591d4e27244e38ea913c221ac4f1508fa11e205c55b814d1571423e84788191572169c55b508f956e3c7455c508da11a207c8478821169a06745a5508da11a20d45a685f91695423e5a6900d169542365a6900b1695422e6068e2d181d42264199089102a30d413f8c36a11330dc7a98c34a10f317c7198c60a10b31c48208c6ea10731dc71b8c78a0c7418c40f883319723b7465b506399723fbc65b5057a0ae20ca82ccca7195241647f4cfe91069416682c90631061408640b87712041420670c8f5b05c20d3a83fc7db1b92193276bcf5b1dad41f62a48838a0f7175407980e320f3205c2d29010a0ef2e043118b82a0eb2e545cb86410c6a20e2839c2ed1fe141c60128128a0df206c419905b8322065c82d506d9fe23e8a835c5c1103941a6414862108ba19e2833c82908b2188433c50659c62385a831cca706e632a2830ccc71991417e1b88390a0bb18e43188fb0a0b7207c2b78818a0b3329c7788ca8a0af327c7668ca0a0ab413440b50538a06204a828c4bd1025413e07e80f9106d412641883df209141367f8812ea09703fc0858e18a0930d741c450479326127c4ca4d4786a2351c1a6504580de08a2821ca430a7e2912820c2f705f620c43b98826a07f20a433b88cb0ce940f612880331f9940ee2058810a073387c7335037906209541c750358ffe20d2819cb810c5e2e0a818c621102140be11d8ce2a05b0ae415a8245202540ae248849d1c2d40a61d38e149e3b051c78e8820a04f1fec41a50098976204a806d00d2011409673585d300c601ac4098ff32047140c40a5021902e14ac2198556a03f0d441a68d531a8e386280ec82b101a406e349872ca03320a40fc884b03f5405e2f585f1103e054440e4ee9862e0c5418c8ee90b294056037805d20270a1c1458e149ee70f547b94fdfa00e3cbc7ef80790131404640b843b0ee2155a776c2f31dda209a7f8c10701f638627efc8131fbe3f3442e8ff0a01f195432d8838a01b06942f6881ea01706840d38821201317cc40e5007902601c402b809ea00b18c431c8fc0a0071b3436b8e16a00302947a58e149fff20ac3988dbd0e59339641481f719ca))) (q (q (ReplayFast.packedGroup 6 0x47be7708dc51d0d47b612d86e3106147ae7dd91e98422209a8f3c8130b9a10ec80451e588aa20e28f1cbb1179547865d88bc69c772e1c5cc4e9f9d3e2e7a71fcb87173d43ae8758e3ea18b431471d50f7a1d638ea7b8cf7121ed477e57390f6a1eb2b9c87a4f7b9ef62b32847d08f159947767bd8ad2a10b421453d4e4d94c229ea8e3d0851501415e5308a80a19728dc5244eb3946e293a755ceab1d6543a68748e9f9d3e423684690c5a18a3cae7958f719ee23dbe7b78f7b9ef63e067c09085a10a3ad675a90ca9eef0c5c7bb4eb59d6a420e8418e5320ad387670e91c6a1ff43fc72651c5a1fe4712728d0ff1ca1476e87f91c6a1d343fc8744e9fa1fe3a7a846d0ff2119431687f90c49e5743fc7954f71a1fe3dc27b7d0ff1edd3dee87f8f7a9f0343fc7c05085a1fe4212865d0ff21953ad687f8eb4a10743fc8415057a1fe415a81cd0ff2071430687f90c09ca743fc72951c9a1fe4722752d0ff1d49476638f848aa3af1e642be51d58fd60ffa8e9c1ad03b1474614e81d6a39f0cc410c51cd87560a0a8e5c3ab02c939561d581d49ca3394472a51c79ca227428e4ce5123913a9675291c6a38b3a948e25039a0722732860d0c11399393672689cca39340e44e951c7a182274a8e2ce4d13a5394e7268e52a187430c66151c3a1863302722cc8f1c893a866478ea09d37323475050cda19a3212725ce4b1909434e8698e9a9d473a8c74d51c1a1a631228dfcea3189139be5eb8e6e9cdb2f5c73651bd97aa39b28ddcbab177d46e65d48bbea36f2eac5e04e399c722e4a86dce391721439e8738b90a1c3438486d50eda1c243b27becf7d21d946d656f8af6a3672b7457b50c995ba2be2712ca8b1c49422654590889cb7396c5394eb19cb629c2753cea71d61395672a90c8a3633a9c8645039a07226ca726ce4d1365430672690c0a35f33146644e9991d23a6274ac8eb1d3142fe47490be99cf23ac85f5087a10e320a86ad0d519cd3a6e86a8c4a9d3b4354622508ba116310a673d08b188d393672689989ca3393472850399c9a40e2861ccb52185418e65990629c8b325c7224ea1992a3912723cc931c8d433662c90cc9c97315c86650d3980a434a751cc0321a539be5f58e6e9cdb2fa47374ec997ce3b2275dcbe51d913b1e5f18ec6a1fb2f847634ec597be3b1287dcbdd1d8943a68748b9a9d3f3a7c5c450e99d3e2e1271ccb711c71439e5b78e389c872db472150c796d6390a720cb691c8143be5b38e409c7f2d9471f4e3d96c638fa846d08d1c7938ee5af8e3c9d3f3a7c71d508d9d3e2d8286dcb3b21b543b659c90daa1bb2cdc86e50d9966a437286fcb3321bd435e59890dea1e32cbc87850f3965a43c2862d0c521e543ae59490f29d3f3a7c87550c59d3e2caa870cb1321c13df658890e0a1c72c3c8714f85961a438a872cb0b21c93e0e58490e4a1ef2c1c87b50f9960a43da795cf2b21f143d658090f89d3f3a7c87a4f2b96063a7e74f8ae49ee32ba474fce9f15953dbe74f8ace9c4b2a8c7125089954a3892761caa11d85434654f8ec29d832a7476050cf95363b0275fca991d7d3af654b8ebe9ef73dec75e508f95263af274fce9f211d3dee54a8e9f9d3e29e27c0ca7d1d3f3a7c52f508594c63a7e74f8a46a197292c74fce9f14693ad674f8a389d73285c75c4eb7942a3ada841d0831d693ace5088eb49d3f3a7c75950839d3e284a758c9f11d6143264f78eb09d5f27b47574ead93d63aba82bd0571d593aae4f38eac9d3f3a7c755505793d23a7e74f89ca9ca73a7c4e74e519ca2394a752cea51ca53a7e74f89b0a18326d474fce9f132d40e674f899a9c3b387481c50ffa1fe40e2765cccb1d9541666668eca9d33235c74c50bf91b23a62722ce45217d391e72390589c8b39148604e479c8e415a866d0cd2191421e8439082a19b43348655087a10e4212866d0cd1f01421e8438f7aa19b3174866508798b6421a869d0d3219d435686a90d0a117422c84450d3a1a63dba86ad0d51ee1422e8458f2aa1a7434c61450d5a1aa309a845d08b1849434e8698f82a1ab43547c2508ba1163df2869cc0b21a5435660490d4a117301c8454e3b96ba38ea86dd0db2189437686e90d6a1bf437c86c50f1a1e243b2879d0f3211943ae8758b2721dd43d657f90f49c4b38948634ec39d86439a760cec121d13afe75f90fa9d7b3af487e508fa11e2a4475d4eb3941e3aca755c9e51d5539367268e6c9d3f3a7c7514e4d9c9a392a74fce9f1d4139367268ce69d3f3a7c4a88e9d122a3a6a74cce991d2a23b28d6c253235742a441351a9849a207488482431c2a05541c18fdc9d9b3b344194f7786163dda816d02d10553f1e77a8fc69f2f3e5c73f50078876401a822ce2d2089469e0c988329e633cc44104f679c5a3d9a694cd291055469673584889ab7356c40b51a3871220c27c6cf8d1d053dce7b9882aa34338dc184519f9c56034a8cec3c91069466e2f1881ea333185c41051978b3620628cac5971031464e2cc8818a323186c410518f8c2a2082711ce2309fd46362ed881ea317177440f518983be209a8c3c389106146163fc8834a30704bc40b51818252205a8bfc5bf103945f63ed8830a2f71f8c41851798bc2207a8bbc5c5103945d62e1881ca2e713bc40a51718e6a20aa8b7c731105545b6399882a9c4f389c341516b8cf6) (ReplayFast.packedGroup 6 0x207a995cfcd225e34946798e149daf3b5c41a4d219a422e52994d0bf07ea3a62993c0e524df0bc493751c99c9a423a752cea51c9e4722992c811264706e488c53219cf2454298fc6670cc644d26bbd1351aee40ea98ec82b0a1e447298dc20d069947ae8f5834c9b03462c6c09178a633207c78c9178a62f4a848ba4feb9fd6233479251eb905647ac88e531581b64c4e0a99154a6231edc8be5129902e160c78c856d0aca44a42a08838a5cb0bbc972530f9afe3bda986c83506e2054c76b530ba27235d489d5309902a115c7e991391bae4aa2983c62d22b53eae1798faaa60b42547ab5239991248e464351c1974e2eec5e88ebb1cda30048e092091c962e2c6298e3d1d3a43cc5ff90f921fa2bac5e68ad1176e3af45d08a7f172e2e5431f9252a5eb20ac62692f4a6072fec7798bf8a603366489a52ff9a5244ca91cd2391ce54b3e13892cea5fb2e5c4418b94a5f72e040e58b82a4f7204c787843324f63f32677ccef1d314bbe8ed89c9138e136497752f99392135c4e35287a1e629fc94390f8a59329149648a42a50f4a1c57551a3a28644a43ea91a2a5ef30fc6208297052a385297ad2bd24114bce4c9807b13294bbe4d791c525de264a978cbc5110e2f0a977c9af102647148ed8995138e3d2c73452ed9ffa36648ca52eba17e0fe474c52e9970218ac5c14f358c52456a8c4d18911023cd2973cbc5178607bc0f38836a5cb0b9470c52e38ebe1d9c70d52e1948a39e452152dfa1e62ffc71e90fd17162f3c96ecb9d176539a62518e68a5b742fc1fd8e98a5b349ac2978818a1773b5485d528b80624a2a96bcbc503da2f0a96ad10922ad4b4e40e91091fba4b461be8e14a59f09ac70a52cd90521a2494f4efd9dfa2072965d2431d354b2673c8e371e594a5e41592a9090a4a5a95bc0e701c64adc74b52c7894e44ba962c42310714b0e7f088c322f54b0617c8faaa4cb0be493252bf81c641c2883c627220d4af661f871518814aee03e8e14a5732054735806322724ade22b8810a56b42548c54f939f260944956917ca51f1f2494752b3841220a26cbcd9722e94ac677f87b722e94abe3d6917aa55b1dc441352a18a964a82951d1db1d5a3adc51d92a2a5572f140f58bc2a55311ec2428e169dcb0fdc7fe5289902e204c944914510223c3c772529d906a133494e9094a54f29148258a429e07375c78152a5987e3104144828d1c29420e019908323014a8e5268eb3148a3aac2dc899521fd4a862a28e1aa07b40f4409529f8c42442a94ecf010f5e3c6a94dc82b0d121b6c88e5299905648cc3638e16a52f1b1c92f529582ae05448c6529382ae05447ab4ea980ee01d47549108a16b322485a8c86a523205470b909508f63fd277ec5b71df94a3e3f9916ca51b13642678e16a517008c41b5289902e45444529144a4ff131493f52879d7a2b426bed17f1afa45d2942c4c909a620e2941cb8103762e0a940ca77026a29d293fc4cb107149f63b891b0a4f7018c40852799bae385a910d17d1bf6209c91088cb22c93c762d68f1d103149de4138ef3244d49d62f59017103e069474052739eb639cc7eb52719cd6024c896526f836e3d72936c5790aee386a935c0ef103549a6104820b1f8d499e0da9122a4cb081c1a9523390563c049195263902a115c930c47d2271497e4158f0122d949766ed903e9ddf0be418a8eef104d496e413845708c22044414802b1ced496641a900b2339495e6e38e86a4ab402c41a525394ee42ec53a4ef9889e3be48ca5251904e081c7e5506d908e03a483650738b5a16947a39073230134ae6768d2b1c29493e88680d501c603944088ff1085a3e5a926c815212a3fd2925c815212a3f22924c3e105f2083477d5247922244344895245978a2f0c9208659091a125470b5243991239cc6435241978a2f0c91a8657107148ce919882aa13317a42fb9098a47f29140848a42a47b0d8c0de8f5ca4370d8c90d4f018e1e3c0291dd11b1fef020c0408e149e5b3cb47fb52399c563f0a91bcd4b1c3148d65e2865f178548ce8b688cf1dc1363e6c78d8d22f13c0e6bd8f02a4633fc47c7522f8f6241aa916d02b0f7241aa915c8190f1615bc8c952299b1a15bc9125227904e10bc3108df8a44b1d843b48e1aa447366470d5221904e20c43b0917d1bf6445290ad2151061481e3428838a3bb0b7c1748e18a34741048d14f6f987e484c62051b599123f0c6434fad9f5a20428d8c20d104d3eb62178faca4271c64909508385e20b9c70c4e1d9d6a38747568eb71476420c7598a6520ae3af48d88eb9147a29445358e5f1d62295c5368e25150e43448da8f6f1506433c56d8ad723ba2bcc5778aeb21da438c87291df21ce436486b90f32372431c8778e3d171e2e345c58ba517422e745dd8bb7176639b45e98bcf240d487e0e48f5ca43b0cbc74691d10665486e0de9122a43307047ae52178616354c1ab52158f5a1d848be52138e2e385a905c82b1146482a908cd331c29346668c8e14a41f123c70b520d978a19645e15209974e2e8c8de9208a417404c7f6520997762edc5e88bcd240f3aec87e8c0117fe470474e8c531c9548162f285f12131480e1cb83a1240320d48ffc5eb103d47f62fa85e7213147ee0158810a21b00b48868810a3f30ddc85551f7902e00cc8fac2f9230147ce6b28d6b1f6147c68b58e052215)) (q (ReplayFast.packedGroup 6 0xd32918d2311039502e78e90bd281322841a9513fa27e205aa03cef1070a3c92a02d04125b23f82a01cd3b05da4db29ffc31d27fd500607280d51eb642049ffc30d1e854ff6217843f1f194fee5d692fd1c754c0e5e78ec927ce4c0a9fcc28f106d4fde8b288cb2229428e21d90a2a7eb20a422e903ea7e70bb47ae53f19dfe44fa981d38926062ffc9cb4e5d861a0f9c72e53efa0824b648be53ed9e3a16949608816a7d70c7484f53e99d924e5c5ff93e7a1fa3b1c9788bc8a7cb0c8418e90b8a7c70dc41ca53e182aa45529efcf1d0b4a0d3c17c88169b27038c07991509b17362c6c99196a23f20ac88f889722494f7614693dca45f48bc40e53dd8512484c7148e149f630fc41f68fb09f7320247dc53db8a0611f4896535b90624d6c8c353d9902a140c93153d784f209dc13a8815105211648f853d5906209548c34f1390521884789538ba71620c29e9c82b041a094489253d19bee37ec81a53cf94ca299c52d923f21954f368ba8dcd22ed357e6fc8d5f22b93b6e76d86e110254f2e415821322494f264098f0f22654f1e71b8e189a3f461c691914a9e533ca46998ed6a61b20d41b8815502a64c3470a8d1f1e514f166ff8edea1a746f45e88ebb18022f3487e8bff21a62f2487d8bfd21aa433462993c398aa31347b6908aa78320d440893b91d2a339c809800f1e513d2e8ed91c51e964cda800c9c9138e4be4800881ea77f386416f836d2295472687990f1164a43d49d491c89e9727247a589c6a77b31449ddd08719154ee64088e95001a339a9dbc99300e626529daceb726c54ece8848fdca7632c940c68b22a75f0ba41af914aa61b054c41a8371261a34cc79453ad839620429d5c5890b0645429d4ca770ae229d29cbcc0121a63a749cb53a1a7422e5a9d3c8150a0a498a9c0c47f1c2d4e769ce882b27363cbc9c0539da73a20aa6fecdfd1dbd4e96409882b1e1e10cc413825127474bfc7e6513fa28a22f489f53a18c7e2e529cfc6c70da6385a941c81d063a4a0a9cec26b050e42429cdc82b1c2a3cbc1389124a5073d6c7f881531d014bee97d928310214e6602e8e14a72f314c7255071948a4a845214f9b9f3641c29bcd1731eae39ac9bc5257a25a495c80450a3902e443421790a322094e568968d7320114abe3b092aea72729dc53a93918ae204ec40f52c3a58620c28e8cd7b1aea44aa745c62b002a3a2c07a91d101ed4e3e80c91272242398481d862b10214dee344937aa71b204c80488b520a14e2e17a9186a71332447b58e9aa70f2e5c31d8b94a127093c84953859e5a290a9c1ce9b1d42421c6448c510fe231048455065892641929c0c28b19c54dfe26a881e9fb720c411e836f1fb54df68098ce2a4bb497489d537b862a20a29bcd11122a9419625090651fed4dde2f2881ea6eb1cac89253738bca17ac40e837110694dc62308818a6df0c4c174834ca6db0d3c1a683131eb54dae89c935f1fe94da699a834ca6cf3c8489d52579ae6495c77053659efe205495492910e0244e27ffc82b22764c2c7ff4eb986ce3d9a887c315221d389682083871fc14a8e41085d31d9d4bd64198397061e3e2a96cc5a505ea205a977c821032247fc8cc52e9a5d24bba6d9cdb325b24bd2904d2d91b6648228e0cdb325b24702923d24725d24a8a70ed2471b664ba496c8e1ca1ab36cc86a50e9a48e4ba4874508da48e4ba48464f2ba48e4ba47954f81a5d2491c7c04eb5a48e4ba475a4eb19d623892844ceb1211143fe97490fea38b4ba48e25039a5d240e2860d2e92181394e9748e529d4b4ba475251c7a5d2491c8e34eb3a48e3aca728ce511d71476e97491da9d4736cc7514e9fa48e4ba474f4f71a48e4ba47b850d39b66434a866d2d92199432e92390ca9c974b647255087a5b2421a8dfcdb3237d3a766d98e9ca11736cc8455085a5d2491c84250c5a5d2491c8624f7ba5d2491c7bd5363a48e28ea9b0d2471479397e72f8a56a14f174c853535f9af6374c70b535d886610dc88252cd90521164966535b84b646aa93cc0e301da205c2d28818a2df205c07191f69fff44747ff916f0da649e2787cf0f221a205a91bcd53246d4d66456927aa6af05ec8ab535584e638529a9cf0f004a45129a8c68b0d1e0d329a7c82b0d1245c28fac817005647d272ec2091cb94d362b6856510714d2e41a87b123094d26409847d085a44b28e7d1cf05094d1e19082e106a94d165e2865d17854d0e1cb8e18a68316f48a4521986ca486299fcdc71b12385c3848838a4330bac90c4ea7a1f63b148f0d2f123c1397617a834c9cb7065440d511182ba444440f4eb19cbe3ac452e8a5b1cb6290c4398a449ca34ba472889e313c2397475352f197b24bc45ed4db3984236cc4138c23267e47b4415533f984246b46114db3984242a461152d999024cd463f4e5f9cbe491e923881125b2205c51980eb1461491e9238819146614cc51852d994624b645195247946249ac51952e992264ba44139247102e110448852e992264ba4409803712214ba64898911248e10f440b4e5b94aa396a753d1db1d4d4a0e94192e9104d4c9e1b293269b6f36dc6d9903aa67b10ec8964e7fa306214473f533b8f5e45f26bbcd771c2d4ce6442914aa65f0554997533793263fdc4ca5335863220ca999cb8103862e0a6aacd551c314cc612c9186a65f01c47ee532d8272) (ReplayFast.packedGroup 6 0x294497d881d26c248fc52d52fb9ca2397c528936120862972a07d40f103541de83b882725f640cc4145089950e4222743c82b0e1e3a1aa6bc555221a4602728ce5129ab2834a1a8a0aa667204c70b902b0d924022819d03326662042a69ce2f212953467798df8a6072edc5ce8bd3176639bc9815389a712470a705ce0f1c1640d2a67ce95001e339aa66cc3f1e46310297ecba717762ef45d692fd17414ef674e908b18a64ef29edc42f27b54eb631593ac9f5720a418a8faaa997082490b54c9832e206aa63c30b06223862a62c457298714c474b54c19a7e34e48d791c324863a6a6c6ce971b1a464a68ccbfb1de62fe2678ccf11a3152fe2e49190a97b09ac88454bb81c63dd26fed1411bfa44faa5cc195106552de2e38816a92f20c42e59496a96b20748849230a873464c74b8df31e3149ae9359439103152ce0198f0f2919528e40a913929463f22a58d1391b6a4daa972d2e506b63d72a44c82b102652243709256a64b3c3c21f8812a87f0d9ca1f4f91973a43f45dc8bcca7c74f8c40e5321a642205a854d0a91f2134ae7e68d2b22654a1e40f8b2327524a1a8f4c8150e0647a2a4ad4951025526e40f8f1929364c628fdce6108ae47ec99254afa3ea209aa56c81d1eaa21f47e25445905608fca2254ab8672458aa54c19f2321529e41a8d3f072e3b5aa52d4a510253846708919aa94b09446b154a38e0a4252796c81d1d023fc47969150a6e34dc44144e079d2e381c89e54a1840220daa4fd43501763b3aa4ec3c706ad3fae7f58830a93737748cd5499a3ea20429efc20d27bd3eee9bd8fba9cff205c7f88e7ea88b20ac1ea828b1fd94ab688492ad2889525e41887b110023c9291dc81d1fba442491d4f0b902e00ac7855495804a3f3284dcddf1bc2206477582752135524e19b9090a8f351e48255255835e3c74767919111924952a48c82b07b64e728ffd1ff231d38e657e8e5114a2397c5348a8921a22b645798f8521b23ac48d98f7d218e38e45c791db1d5a4ed45268a65150a433c56a8aef1f06435c8778b8d174e46dc87f8eab2196415c75e8ad115d643e48798e3d17162e8c5de8e6d1d6d523e2e587b922f952369fb8826a91709549f15489886210fc408802b104d448e1249122a90f20ac84891250492404a903cf4d02ea44ba6b8c8270c4245948ae8d710846481aa42c5a50ba63a12a41c87722a947a623091389de73bcc8f45481902600cc898547f9eb63b5c6939162a8fb46b4372882aa86f093c12a88270876204a8f2c44d23c94db69b68f5b11160d527a9cf53286e2052882c81702924412908cd27242151ee409902b223551e671b92a0a037406c415547781aa4b92a3acff1209645d2a39cf1d25b24602a38cf21227151be1dd83549f3b20642308f9ca8db20ac88e937b23d551ae0c8881ea62f4c5c40e54698322207aa33cf531dd609dc89c546582463f12a31cbaf25fa2eb2a30c8271abe4574319934ca8bf3fa440e545d832a065c41085ab1031516e82082f51dda0bcc40b91411026209c12a927aa8b33c742d292d9257d515e78e88310b4a4b648a5817723055156418823d23f1514e40b842f0862209c785c2fd2301414e02c805b20a54e660379398a86b50d47858812a89700cca258826a8a3354c84f5449a8922072a26c813289a01a402c91091e5e44caa27c399074648026a4cd491a063862a26c8131f9a44bc0388f2ea8973c3c012903120755126253906aa88f20cc28181991029414e8298814a88b3854884807d245d510e0129441a06242c2a1fc24b00d209ec933543d903e3c6484a919b118e4632a1dcf1923294ab6039922e9c8b00940138e45255a205a722c0251e1e4502745c8130d9e127488d5343a33a458c1bd9342a38341dc8e05379a6f2206a894c589225135166a28e8aa10f421c7224ea1a10e3a8272fce5f14dd4d8672f8a6c9ca339449b04e69932626549798e69103950e6299881101e6206aa1bc27f106550d605a88150a1a02f44104f0b8a223c2c410529788f64a5a83fc6cb20fd4e9621693a4a56f037495b528f8fda4a3a77ccef9103149d62f89274a0db41b440b5083a106205a9b1c02526c5502e2d5940aa7db16ac9f653afa75e20c2977c19525dd4f7e2d593de9f733ee441053e1a7c2206a9edd3db102548661889218a62b4c5440d527b887649ea95cc05f257147ce6cf91f2a0f3175483c4e259d9a3892993c31b264d39fe73f8816a5b74b6c408543386ee3852a18c81108b240eaa17c87110354fee5d98bb527f62ebaa16c255235a3472a15c26d04e6442296fc5eb20154f3e1de8feca6c73c3c0198faf104d3fa641882551fd13ade8ed8ead1d6e4d8c40e8afd25e63e0c87f90d71d5643bc75993cf171a29fc5d08ebd176e2b445e98aeb1d7643e496f93969b7f444c6df8df8a85310cc7d751a1872e4682a13d16310fa4582a12c2fd049e461aa11cba1173a2edc5d98bd326053c8e3868f22a0ef4bec83b8828a8434f54409541f9bde37b481d50bd869a42f4a0f4f1d9e3a507e0a78820a83b20842f29198a837422c62a541990621dc42e98fe0a82f41043b59368a01720d48058ed0a82b17c48cc541390622014419883507ba0d7482f52bfa57e205aa08cf1d02923b3aa07cac722222b22a06c0e506d607147ae4d259f9a349489753b3903a05449d95409a812)))) (q (q (q (ReplayFast.packedGroup 6 0x206482b953e9ee34f8470a51979032464c4559196a41f126490750efa4123d42a5dc02529753b7676e8826aa2f206c0cc8832a67720c4367933aa4db207c591926d21e6545a75ed345272d54d66e5917ea1973a6c96d91b49c7b3aac71e90cb29e239345d19534a76b0f944194ead9cbe4344a7494df23b63ab49da8a4d14d62a0c86794eb15ea26bc81c8eab2196299c53f8ebd29e62bc487190d9218e53944098e4d211e2bb487290d721de539c9cb94f11c7a43cc87c8f7125e62beaaaacbd91a5e555283bceab20ed4c8e0139322a65f4cbc40e5177a22245daab1ce85116e463a973c82917b64b9c9cb5553aaa620caab0cead2769557e202840323294c46418876126215576176940c9dbb1a4c76e8df7222b45744539114aab74aac9cb5541902e0be4aa04dfb904e20c43b08dfaaa8355047d14f358ed23cd2aaccd4b217154f641885cb2a79459607290b91fe20dec7404dfba2f637ec8b25557a02e20d28c4d0a90db64622aaacbc3272d554e0cc881aaa6b54d4a8a5551904e2c8ca6f8a6929da207c9d48a831d8653a45798f8521b2431ca7291c51d5a4ed45268a6514fe3b04a758aef1f06435c87794e725fa42247be90e7175a46ec9438e3d29e22e8ca8a8bb721ee2f4c87a8e6f211e39348658eab21fe27244e384dd09b64beaaa7cef52551553671892a8aa97172ca0e54fda9fa432aaa4d0f314ca43e453f950115d554d6a9a90f69f234fa47c88e16aa8f205c7d1918101c23fc2aa2cdc31dc13f467e88830aa873e3c43c8fc4aa7f3af4a79953eaa834994189830d1fe154fe575950aaa7b1ec47f5506d902e0094836553b902e209ca9c8033036e3c52a9cc82700664942743ce871dc138a697b8e292999529e69c94a6aa6f0554a565533aa66205aa9ad08f21e954ce7f88f74aa63531c7d05077a19641dc87a4eafa76a3ab475789e325f243fa733ce67103154be7a183bf1f155106409949528823f3287ed0fd29c554b675590caaa5720c417a93d4aa372bbc7c191c0a16b2f6c4148d3f25ae42d4a8d5529a026451aa93ca77026629d2a92c82b1de6081c77086dd104d548e0e49118aa2f393471e908f29e243d45d190f72a2d399e78c8e66a0db205c78f90731f2e04748365521a7de4602919c3e124654d3e9a7882aaa3f38f4a788ba32a29543ea879196a46720ac28783dd07a6203c41888350dc248ca9a7c6dd269d54767f78f8aaa374e5c74d55199c2a404c11d9146aa2f2ef4a8a4ed7862220d4a63837b1dad545671f8bb927f6544e5e99512a99f533c408522d903a48b470b550d904e4bf46488f6b1d362e8c9cb93032a19544e73793e8aa2323248c854aba4aa52aaa87c8b3227954369068e16a1f743eca77550b992243e48798e3d29e22e745d98bcf27ce4fa476494e31d36538474e8c89190e314c7e78ea124a63144726908b211e53bc87a8ea721ee38ea9c4d38920c1470686b91c12a1343bca73526d94ee49b453a52fb904e2eb483a92faaa0f1b743448736a607209c5d69387260554168c091b3804a46ca97dcbb725f54fe614893f89c7338f471c550387ce08249b755019d7a53caa7fcdfb222553f687f8eaaa9f7264c2508994a9eb53d41ab54f99c7a53c2801ce1720065352a7bc341077e451aa7ac2a7233946ce015910d104e400c8044fb3902e460c4238fb29c7353c49cb50779c9a423a849d09310614fde31b93f6a9ab209c8048dcb27ed503e71f8bb927f62f349f38bc929c643ec74e94ef18a6422c6289086a7773bfc2b15087a10e3dac9dd4d199a32503ca6a90771c714a1ea079286a7f741dc9fd53b5a9aa4ed275bd40f29aa41dc68c8eb6a1a7346486951c9a81e47226d9cd191b654706a078d192381491ea6a92469c3b535483b8d191c3943a6a0794d520ee43a2846d40f29aa4232795d40f29aa3caa7c0d4d51f013ad6a6a8eb4a38f53548e34eaba9aa3aaa86dd07721b538ee83b8e3a9d4734647514e9fa81e535474f4e3fa0ee38fa7b8d40f29aa3dc28dfcd19237d4216a6a9084a18b503ca6a90c4a1cf41dc8734f7ba9aa503c7bd508fa81e423a844d089281e46ca864d40f21124322a79d40f15a153c683b8b8aa9df34645fe4e5f9cbe2a1a728ce5114a553b672f8a88a9d7503c56a54e9a81e2b62a73d0771719539683b8b8ea9c734645ff54e19a323002a6fce5114a153765cb864317293ac65db8b9d17a63ac27c8d38725b94ce699c90aaa29f0db4171914ea143016485052098a6214a470d53979a322e9c5d18bbd17a23aec737939724122ffca318f90a9b708241ed93fea9b341041a950a5a14a205a819c6db22f54d8688494809fa31b6c7e85329a112394472f907729aa503c54390d115b22bcc8ed8ead276a294c5348a83219e2b5457790e321b2431c5c78a4d14ca29fc75e8ad115d6439486b90ef171a4bf48d990ed21b646ec40890ff1d56432c726908f23be43cc71e8b8b17462edc5e98e6f27d22ecc5ce8e3f20ea43dc9948f2aa70b4e1452252fb973a3ac65d993e99a324fa29bacef31ea64dd2753d1e31d4d4fa65e793e8a05f0a2c8175337a08e4cdc40e4e6790323d4445991969cc7398c40e4cf59ca643fc74c89c9138e400467a8e67102946268c48826a5033c6431e934ca113397c8449281103e3ac49d48a8ea503397c8448eb125022a3272fce511cbe) (ReplayFast.packedGroup 6 0x524ca134e77885a10ec4088827005e39daa77ce5f21923df48738af31f0a436486391bb23b65584ac58a83219e2bbc7c190d72a122e9c5dd8e6d149a2f6441489ad10262e845db8bd31d764fa4a778bb318a62e7474e94f921fa43cc5e690f9241a2bac860950121fe29fca968a66aa1f543c40c55b38856114434a8e20aa4720440749522a5bb4e8496e55b190620f9c9ea541da83a207aa50c20f294156be31591169f434894a2152dba3b655847598a4d14ca2a14a7690cf15ea3e1487f952d20ae54045788f8321ba435c721950925fa2f4475d8ba3176e2f3487e8e9d18a6432487090db237646f45758c911d36542c75091b52742314496d92532116423487d8e3f17914a868258e3325413e6e7cd8816a9d310ac2d494e8a0b320d482c8fa0a4a3209c01581b924a13b161a6834f1a863b1299ec8130dba4cf2826d04d102d488e9119194ab5b384c70d4e4fa1f2477c57e908f2086393aa48cc4f105620d49c48f6d2469421e8439490a93b5274671507781d2487e189921ea68b397c5798f8521b23acc54190cf15de3e0c86b8e4321123df486d9509174e46dc7558a6514fe540457590f921e653e45d19397177a54549a290f720e241daad5d351222d5526a7c8a4d2a9156a678e81492b0d569e8d69437225956862d195a0ab4b40347aa5557aaae4662ad1cdc9222956862f38e84a0a3204c907842720a1566eacd8812ab3f204c787944cab3b205c1279437214a209aacdd11b115e3f9aaccc50b0e6d445688a8826a5bf4dcc96f55978b76446a67cccf9035153fe3b094fea53f20a422e929eab2b206c0cc8832a97f1794a5f4e39a50e38e2814c5d1102d3f6e7ed9028a14b205c3b790a4aa5308247a083bf1e853d7e415820906263d7c4158209038a54a2a3ad5031cba51d297dcf071cba556291ac82725fa39b45d68ba3272e2edc91a8bd325f55096a128830aa7b2004a9e52d5a5aa204aac9d2c9247243a47258e9aab233c6488887e522f1563e7ad8f430616420282cc8350736068c76b5009903a068c8b24eaf9646537ca788af31f0a436486390891efa439c40f93a91506433c5778f8321ae54245d391b7238a3abc5268a65250e53e45d18bbd1cda2eb4aa88bb713c62f4c26392faa60f14c49835519aa3220aa843d4db1a2a204c40e9537289a3fc409094029d97204c40d881d2a6e513408d93e0a7134e2476554c1a9823b2a830d0611d9546be8d78ecaa7d70cf41a093eaab03478c7638e9d18a6560484352239c26488aa0cd419104d49064099241248a10948044e9fa1d23a7c5da8bcf1c953b2e76593b520b1563654194ecab17293472853bfa77e20c2758cba521ae43cc5dd950929f239b45d08eb09c97478c72552b1903a378c9584eff8f161e4477f543382aa50caac4cdc3222d561e9b99562aa630db4a98558587324582ac1c1551e654aeeaa5881ca6474c8c41453b7932626549db92baab0331448f0908a9f2f3fc47cb557fa3e6457a903d0af10ea481a7dbcef304123edaa9bc81d00e254da9fdc5a5254538fe71f93faa627206c06a9312aafb054ca5654eb8a1e17548cc54e98a26114471054e7903a0c747ad8321217253967f8953302a60224a5654e3a2224c62940d2810c663c62a70c5c928393b76413875d1db943462c2919aa7134e2441a4ec394fe415c9c992a72a593b166a88f149c973b1c7258c5321aa478687d91e11d8946ae77982b1223947b68f691aaa19b385497b955a9e53206c40e883506e24cbc85593af237e4c3470a91551d0233ec79451bf849a0d848555323a6462042a0dd41b237d3a8e75190cca37f46fc8664e4b9d46392aa77d1bf1c953b1676294eea9db53b47614e5f9cbe4342a78d4ed21a139467288a6a9d67394453454dfa9be29a2755ceab1d6543ae87594f09d933b24a704ec79d8e538a721ce4329c9390672094e69d873b0ca7450d1a1a253a2760cec129d5433e86794eaa16b34e485a546da03651b29a1d343106935166a28826a0ff41fc4185165a2ca2072a7bc33f29ed3b5e44f8ed69bfb37f440b52e59a764b92a1cd439103151fea3f8834a827202ca094f0b9e16205a978cd3b25e1552eaa58820aa4b0824a92502fa05e20aa8a7d14f1061523ea478830a90b521441054738b4a51caa29c42d28a555eea1a80beaaf33bcc10a50a7a14e205aaa1d5431039558eab18820a9af3c74a6b5339a67220c2a13d427106955de0ca8820a43303c490c4e939d9a3a4aabac8131e5e4b52ab9ca77026e29d2ab5caeb14ca55aa922d20d24894ef661f93dd188155c6ab89336a9e72eec97e8bae9d7f3afca79522fa222405c9174ebda36a386c75e8e9a9d773aeca7050c7a18e5392753cdd11e35380641a87b10be238047059168a48b483c92255139766544a975d2eb10213c2e0718f0aa0fb2914521854720f94f9e9f38ea7277955c671690c193262654a7d84931c2d4bc640b8d3f25e1393ea968e4ca07340e472790c0aadf1f9c70b52f181aa39fa737ca5d102e26bc4098a8d1032207457e92f3247e5542736ce6d1cde4bc45e8555b90522f6caad556d90561c4c3438ee09f233dbc7c84ee59dca2042aa0c81700665502ab5ca7f2a014ef6a7194ef277955a61f0882aaacf115c81d52afa55e20c27ebd111233538067008e031fad5596702878b178a2f6c9cb553f951a)) (q (ReplayFast.packedGroup 6 0x17442e389af15fa2b8c8aa8191238a4224888815502a605dc40f8b232ac2477452192f927523df47598a4d298243fc72f8a8321ce2994a968af3219e4a1c7268f8515de53e484790d91f0643d486390d721ee46eca8494f31746545461f8c41254a1fbc38c8e2d26093da61f395871b7a2064a6482552bbe3da42e985cb0baa205c40e915505ea21dc1ca881f26ae05dc9b99435017657348c74f6987ce561c6de881929920954aef903727aa54ac96c88170ba2171c40e915526ae21dc0bb817b286a02ec40f8f69231d3ef66998d2d1f15561e6de88192992017c40a80631022115c73595df07ce561c2e388bf0ba614ac40e90972b62515499a82f32142209c2198faf207620a49d6820904d6448469a8f8aab0f0f9c6de88192992577c40b952b118a172c3eb87d50baa2074ac3881f032220caac3d5df04aa0f9c40b82f5072a0dc441a85eb2bbe09541f3881705ea0e541bb90a100be2054031881108ae01640348e6b106609b40ca9587286a0234a39918eab0f205cac388291f7a3dd40c09132ab0f20cc85b831524223e2a7dec033104e510c7c393ca9e970bd4ad84dbd832e20ca9abd35722a9535e13582712b53428470a815f22a957866799154abc70954aef8375206e0e542e982e5102d532641994c92bbe204c2ea95e3229a172440e88330322207c9b983df06ea3bc4af085d1102e565440a88b7103256a478e860729ae16aca2b95cd221e455407d88291cd6531c23094671f16528c7f78dbd1e3556a640995df0baa578c8a695a91e963ef4ac34f4b906620a413a8bdb10261754aef85d1102e0f7ca128bad15c629742e4881d247e537caca89e1102a26b4af19049048e3d2cab08a4d14ca2a14a768af321122bf47c290e1151a433c5778f8321ba436c40c93a914fe540457590f921be390c8dd92871c8253cc7368b23229a4dcc1bb9001104e57848d78cb1197e470c41a8803100a182c648910f189e2d6c10483150282052ca7c8f8b17463fbc90b8bb717a63aeca198cef132626540c084af19da3d32a19cbdb10522a3440c8375247e2b8c8aa93e1262605eca1992a51c32264c955955b1c66487c96d4ced97b653cc5d18bb717a63aec4148e6d1646091c7358cef13264cdc6768ce11a6a4a949739019271e3a6c40885311b1e46d2677d0ff2a5a393484790f521ee38fc5e790fd19de43ec86a8c531d464e0a677cbc923c64aac8748ed3273233baad4c8130baa577c2e8881710660f7ca128bad15c629742e4881d247e537caca89e1102a26b4af19049048e3d2cab08a4d14ca2a14a768af321122bf47c290e1151a433c5778f8321ba436c40c93a914fe540457590f921be390c8dd92871c8253cc7368b23229a4dcc1bb9001104e57848d78cb1197e470c1ba8835116e1184ad491551cd606547e4913923d2528c5ad956309aa13343828c4f29f64e1ca7c8803277a43fc5d08c912a5a2edc5e98f912a165304719879129863fc470c919310223d349968011233d56a640985c915fa2b8c2e88a5d102e207491f94df2b2a278440a89ad2bc617544199049048e3d2cab08a4d14ca2a14a768af31f0a2a348678aef1f06437440c93a914fe540457590f921be390c9438e4129e62c8caef83df284a2eb484490e121b646ec8a6937306ee4004af091af196232fc8e18375106a44440aa815302ee05eca1992a52306264c13690ff2a5a393484790f521d62e8cad48803100a182c6488c4f16b6531c87b8f8b2a2a0e7c7f78e9b1c3245e46448c871c663f3c78c55a9ab52204a8a6d14d22954c3e9878ff4a29b22548a655e39026174417a8816abc3204c2e4881d0ba2205c2ea95df07b20bd482f55df86ba20caaeed2d92179576e03188129b17205428184b30d9a1b5c9264e499026140c2e48e48a5c7206440b875f25c63b7c6c59142abb30f9c1ab55d784120d62aeac35d1065440641583e72201419640888152552385c9879172a987530c40c52ff902620ac81e803325fd569e4139159226e06ec7878fcaa5c302e40588836a4c3205422c9260a9333c749ec85a5293147968f2913aa4b320d480685e524b24cbc8095071a0e24b8440e923f102d50de12a88130a0646b42e894372b4e4e3423f9064a177209c8029114a7234e4485d55d384d64062710c5af08721a3422a8e20aba3080c1928350a65b15c499652e7aab64b9c03f8e14ab9f463c4608ecea9e72e9ca7955cd9e3a169496c9182ab97208428085f7231d5726408852925d94cc641882fd266135566a38d5506a1571e4138693222936f66de8dc7225557166de8dc7223535266a48fdcab83159c41392812b81570e73794c0ab83489488a55bfa5b20e52adec5ab1e3a3bc41dd93ef06a956ee17a905ea7cf38ec9f34f319e62179445d9190ab7341b44085419a35a095412894189b0720740388d82ab6f20cc18595b69b07207470c8ff11b0556de1cb8f8aab6b205ca5382ed2a65524e4158249106a20cc79790131f2a0e64a49520d9f160efc1aa52dd9e1e12d47e6538b9e22510a6a1c81723023e8c6a18ff0a477055491d50938292204c41890932716209c8d690a32259360e0b094acaa23544476750999fde42646c1918aaa5354a441554a9a01a52a275ec9ad102643e48ef8afd211e411ca7ed4fd1c994bf68da8e9b25fa2e8c5db8bd31cda3af496e93e8a927) (ReplayFast.packedGroup 6 0x205428195df2282450c6fa8461105208246f395111d9e20d43e88f5b06ae0c349df4de79cb620ca6facdf51d2e44f47038de7213936b62738fe71b5a44b29a4c8132b2a205428193d908ae11f421693491fea3f9c6d6cdad26bd3ee693588132b2a205428194c901ba038c40c881124c6115c23e8ff51b6e3ee4216952a9f73038c40888132992565440a850324d6037440c926308ae11f47fa8db7085e209c17e824f106606547dc9048aa57038c40888132992565440a850324d6037440c926308ae11f47fa8db7085e209c17e8f532bbe54ac1f38f1d0292464495b913d1066176499a8f8b10fe207a6dbcfe7225a36dc9afcdc126bd54ae1f380e31022428c2188827041a3b12a64d4c92a563d4c81488132b2a22dc2e8881701ba038c40c9263102140a6a958f5320525324aef825502da21c440c959528be038c40893d91a8220742e5955925b256c2aacd5b1024e3f34a1a80bb2b9d3506a958f53299221c440c959528be038c40893d902d205b412a90291a8244c48ab811b286a02ecaac95cf2b4a463aaacd52b299205b47a9887110325654a2f80e310224f6412a8d4122ae0ab41f3955910653506a95942b1065517ea9588170b8e2074a2f942b1065517eaef8817299205b42e89029117e517c41a825522ae50d48ff8832aa575324438952aa8bf174440983d928bd54aea958832a83743f48f18e4b21f6313c86a92bd283554ae40c952b1a82093c41a95df29920f7c81482f3041a461caac85d30baa205c409803302da47fca1a8fccaa57577c1ef952b102617442e485d5102e56ec40e552b84aa517c40b952b05ea172c9f1545f8b8e174ca2f4d41904e577ca6483df2b2a20546a0881924d620d4a10850b26b2204c2e885c90baa1b7440b881d01aa038c4088457274e10bc23e8ff50dfa1c0c39587012256474470b8dcb222a4104824914b05620dd470c830b1f16355c9c75359abbe53241ef9595102a142c40c902904aa4d640b691ff1e3a22fc2d592d92ab2205c88793d51de620a43eb87d50baa51029acc25529920f7caca88150a1640a415991ff2ab3577c78e88bf0b564b64adf90bd069e205c1859558abc7565440a5421a842565440a5421904e577ca6483df103249aca108f1d24f216ac96c8811221e115c41495e327aa204c23e8facabc716ac78e92d9299222fc40b80d52bbe0f7c6a085cb0baa207440995e304aa531cadf8355246e3e2aa10c835104e0f7c40c94c924d6577ca1094350a021424281881304aa4494779935901c64adc40892b308ae44f4703933501c620441ef8f8b10fe54ac40f87d72b814d661ef8835284250d4281881304aa44942fe88192052532493595df102e174c9ac903723463bc4a3b933525664404414950f1f1638347f79034a5671e44959547790323a5c23082091051508681491fe9a83350407288170ba2174ca1051ff832206548ff5029a99249acaef93b5118a1824305860719622d6caca881513c240a46489477106a46bc4028833197e313c8e194cb102e296c2e885c7102626bc40e8afd15c609549ea92f3211241046a082f3238a209c5d695611d6651548ee93851c56036c06c8cfd19f633fc526881110322a3453a8e9914ca115c84b84331dd253c45418a7f1ca644f48d18af3219e5404a968d9d1f0a2bbc5758e4d21c23e0c727908f21ce437486f91c921ea431ca8494f9237653cc5d18e6d176e2f4c84d8f8b276221fc87b881f1c7e4be42b68bcf1d92564c6ef941f1bda11ec89a8d5b1d2215348ea854ea137206413a82732136519c4148bd9090a4ef497e5455a0522314aef93b52996205c2e8881327aa0bcc41390410b8e2074a2a92f304aa2b8c57e89af14b651dc41a8805189e32fc4198c910c1656544f0881516b632c43038609299249ac71b94c11ab209d4136942b105242848ab91311c420a8c7878197032230fc8d18819151a426c73e90712aa13566419830b1a7e38dc52d89e1238a55847598bad104e422440b8c4f102a49acaef8f8b276221fc6ab8d59032e3df440f8bc314ea206454690e725f2397c54190ff15e6433c7558f8515de299486c8f83250e431c86b94f923765424890882917b21184a878e21272e3a5c61f8c410f221c6c38e912908524d32890ca8d1032296c4f091c52ac2205440f92f921fe3aac532928729f2209c40b8c4f24d608248a3912108c2543c7108e970ada15942b386710f2219ac3378e1b22764c2c89c9071098e3abc7b78db128c144865e18827102e49ac5ed9019224e44849cb88111cc235143158c41086638b438c87171aed532e4199029118a565440a8607276a532493595df01ba038ca12952b05ea206440888271026453477485c927b210bc23e881d1ea63ebc1ba8f8b1052532c85c5477a0522314aca8609276a5324aef9477296e205c071952b29b656dc408881310523d4c9305029ab2a20549da94c924d6577c4018835106651dca5b881701ba3e74414827525e952de46293b50ba2171ca2f8812a8ef5324a3b837106da207485c94b6a8ef23149da94c92bbe40dc8a5881328ee40a2a64d5df29920f9c7b488c52b0e20742e3952b102d5316a628818ab0f3da4462860b2b2a278440a8b5b2992577c1f393d5206e32c42ff95871b7a2a3440c92f31fd220d44018805192220cc65f8c4f2a560bcc40b8a5b175a))) (q (q (ReplayFast.packedGroup 6 0x23149da8f8b24b2209c5d694292a3e0efc7a18a5b1e764eac80884391dfe26bc40e8afd25e62b8caa85259906220cc40481952b2a20540cb88190b4a48ec43d93b51f16200441a95b710523ebc7b184610322207c6f087631c6a3db46578cbf2712202c62788c524b2204c7ce9349285220744088baf20f64f848165259906a09449e9951f24b250d41e183bd2436464470c85e5103a054c7965429905220cc0cb88190b4a0654aca881508c2064440f8de11bbe48ac83893a925f227845ad8b23151a204c7ce944728ea2bf46d294dd15c653ba92cc83527a6547ca1a83bf077a49648c84faf9062200441a88330b4a48ec7b1880b118a4ed47d79429104e08348a6805900ba4d24408514da05a54644088069269150a67359025285220427d7c277102a09cc1368e6b28ce50d42819053102608341548063104e49ec7d7523b862e3ba440c55db9cd609dc40a94670a56140caed8810a0a750d42819053261a204aa12d34721714296a1a80bb1b8344ec2ec91909fcf2054418850328ea1b3c3da9148a8eb51d440a4de1a456206476f8e671bc23ce2a8fd14710ce42427c9cf93106143c687b90f12a3d4c364158f2f26f951d6a3a9263902a498ca514e9fa38a55847598a83219e2bbc7c190d72a1229345328a7f2a022bac87c90f329f22e8c5db8e5f15e63e1486c90c721123df48738ba7236e53cc73692eb099e272474f5597ab2e45f28f2c815250a4792a2bd595102a204c6d386cf1c914e0623c9380a3cf0644419546990661794a34502d90560834a8c81bf048a411276bc3b11dad40be817882b1c2a09b48165391a0263d6c9a1532da65a4e429a0c31d06160d528a2c81310621b9c40b87710876451441887712682479aa3ac47f29455386aca88151026140c926926388f24d9e9b388149f73565440a88130b4a3d227b0d11122a950de9da94369cef39dc40c8f61106539de73b8195106539de4099595102a140c1f38e77102e3ee4aef92631cd6520c40f94e1297e51d2a70d4e12992565440a83e71cee205c7dc95df28e64b648869457286e4e32a2bd5df2b2a205440992631cee205c7dc8e6b29c24b642d58f1d2906207c23f84790a060f9c419910f10521184a2b881d093a4d9e84a9366a8af5734aef915528ae05dc0b993e110024c32a70d5df1f7239dc40b92631cd6565440a88132906207c8aa94c90a060f9c8cc94e1201a405c9b9881d27c24c32931d4c91026565440a850307ce39dc40b8fb92bbe498c767947325b244347f3912d235a37049ad86d90dce496c9b55263a9923ee473b88171026565440a850307ce498c80690a52bbe2324301883505ea509441987d328ce3ba4ace8f631f16207c9029373103a0e54123923aa84b53244099595102a140c73b88172bbe0f9ca128827119220d47dc914d26b6461c68f9373225a4f6c123881f221a20448c0948300ba40549cc8fdb295556760c88832a957204caca8815106a140ca558f62a4c7204caca88150a06577c8c8919928e64b64886912d286f1f4c9ad50a5a14a207c73b88171f72204caca88150a065324aef9437102211f422b92632b3a3fd46d6842f104e093c17e839526e64644882861ca86f429440f8e77102e3ee44099595102a140ca6495df286e395cace9093103a450c8c89511201a4dcc41a82f51dda0e5441987d3048e529c896910d1eea3fc41888f63247748ec76951439cee3ee44099595102a140ca6495df2209424ea648fb91cee205c72b959d286e429440f88132b2a205428195df297e441640b9105212644348a14e57a14a207c73b88171f72204caca88150a0639ac72b9475297e06544195475abbe4554a64881d27c220cc0ca91912a2240349b9930d906a20cc17a8395048e4c3476983111ec5395eaef8e77102e3ee473591552222204caca881508fe11e4a1b90a5103e140ca648f1d0b5651ccae6857f0c063c2c886919b104e135484a91b31b9a395ca3a881d1052515c3e89002a86f429440f8fb91026565440a85032992577ca1b8e6b1fba429c8cc94e126e617ac40e95bf106a4f841238ed320264b7ca278832a14f06544194fdd9026565440a850329923b3c0ca8832a86f429440f8e77102e3ee44099595102a140ca6495df2b3a1874767937305ea0e548d6912d221a4412852c191106556764099595102a140ca39858b221a567489c4e77906606544198e770322207a73bc8132b2a20542818e7710321694a649191201a544441a934910220f9c9b985e5103a4294123823d286e3f740aa90131c2a0e6496f50a58b4a46442f2881d26e64034a8895df21560e5417482df05e6529c70c8827204a4c5273bc197106556766d68ff4a7e314b49f84f9d9026565440a8503032e064440c881f0b4a52fa8a1c7d322593bb61b8914c9f733ee443888189b6f2054409881108fa44e46db8ff4a4c32054409881108fa11649308db71f913ee67dc881724d6204ca6485a51dda53247dc8817269220440769595102a49ac8a18f9d1052567407880db0b4a204c28195df1cee450485290a7104e5764a888ecf106a4ed43cd914f278e4b8aaecc3eb230d450e4098fb9102e169493594c91dda4d2440880f101b6565440a8503228610ec413820d10663ba4aec8f5b106a0654a88514390263ee440b85a524d6532477683e72692204407880db2b2a) (ReplayFast.packedGroup 6 0x38647f8957c9b074c34ac78d3f1b05482e40e82ad0546539c1a883af284d524e40e82e105da4ed4adb8e191fe2054ca569493010a4c4aa49d11f1cca0d147c583bd07863a02805c81d1012202c415883310024ed4433900b2b6e360ca49500b847e09b415490a12626563a9aad3b510620bd4906d05f106153d69da8801106a202c415880905da207467c88330322207c1888f6301ca53d41be920d1f160eec1aa8f1d26a94836405882b100220d441983111ec64284072827327c23852a7ad3b5100220d4405882b05da207467c88330322207c0cb8819032a56541888f6301ca34e446294f51ea609d413983b31dd63ebc9068d8b288e464495c93e12026402a906c833101620ac1398f532b2a20540cb8819100220d478e860d281641b4a3392b9055a204423e92d4a9eb20244008cbf276a20d4405882b05da207467c8caf271220cc0ca959513c22d6c0cb881903220c440728d391eda313ca7a8f1d0b4a16842d4907323ee48347f6809515c639baa7ac80910660c449da8f8b100220d4405882b05da207467c9595102a064440f8197103203947ae94f52a524f4c88f8e651052209c77983c308c24cbc9158d8b24161b9c0e68811244e1d847a754f5901220cc18893b51f16200441a880b1056207467c9595102a064440f8197103234ec462943529524cbca7a8f5f29ee20a47d7918108c202546c553559066565440a81971032202c4158801106a4ed41be83bd21423fb48a3820910523ebc2308d8b012a45540bb8f7499f3522c73b4f79832220ca7a7d2091ea13496a1a80bb23213e764138bad2742508a6c5c9af102a4be44f093a91f5e205c4188801106a3db44048caf197e4e244058c4f106623149da8829032e06440ca8a8d24562d6c6c58f5124d648247ce8811103a018c01285e522aa3dd48c88d03286a3b9c692912f049233cc70a90131d123d8c1cc826d1e9e531c7bc81ab020633e27a8ce970f223d427cec817247e2974935920910222b8c03180251c7a45540bc8f749b1720c44198195032220a40cb922b151a3ebc52e8817101220046578cbf271241848e18835101623149da8ddf20e22b8c6c5552faa5e547aa7ed1db2ac23acc54190cf149a299453f950115e23e0c8728afb29fa2bb26c5cb5b16464ea44f0881525f2476cab08eb32b1a2a0c8678af5149a299453f950115e2438c86c90c7219243b487389af1eda313c57590e521ae54245d394f3236e39b471e85e5232250d497f8827175a4e84a1194f921e64a1c8ef8afb29fb423c97994fca5ff083412892fe9c7b2c8c8ed95611d66563454190cf15ea29345328a7f2a022bc487190d9218e432487690e715d6439486b9509174e46dca79881d15fa4bcc94390ff1c793ebe4188801106a3db44048caf197e4e244058c4f106623149da8829032e06440ca959510f62064546881f16462d6c40a89e10b4a118497c8de124564ea48ed8ddf1c6a41c472f95612192562c54190cf15ea43b48738faf24d614ac571881115de438c86c90c71b1648647ce806304a2009c8aa93551ac644c4a1a91910bca207498a942b2b6e38629aac833032a565440a8197103211840c8881f10f620d4a239475232252fc717900d103a4c540aa8ed71c323d8c9aa95b69f3b20c4419819516b606445918197151a206440f93a91cbe20a42d29595102a11846f08ddf245641c44f092f923b65584ac58a83219e2bd457790e321b2431c86490ed21ce29343b18809100232bc65f93891016313c4628bd9102626b47ce94471fce51d457e91910f963694a7d94dd1f0617a42f394ef21fe2e9486b8baf2a5a46dca848e2114ce490471c4d8b95c620c43b18829104e2eb481293a1237645545d28bbb1cda362c409944728ea10ec37394d49b17444441393a1106240945d687631bbe205497c89e116b62f644148d8b135e3adc2f2853d23224ac49a9943502fa44ba7d7c831106606545ad81911646065c5468819103e4ea472f90c910521694aca881508c237846ef922b20e2278497c91db2ac2562c54190cf15ea43b48738a4d0ec621ec40088351eda20246578cbf2712202c62788c517b248ec74b950f1ec63ebc92c8ef3041a209c5d693a1285246e46c589af277650d485291910dfe19942f28e69178a2bf487f8f852a5a436453390c715c6546a9ddc8271062200441a88330b4a48ec7b18763118a4eec992927b2b3e10cc8978f2f103a20446798eff1b2645529ddc82710621d8c6ef8801106a20cc4628563277637fc40e8e79222655d47cf86231d71362e413944728ea362c21d93f6a4b320a4418883310f6065c40c81952b2a20547d785a52a1e11840c8881f1bc21d8c6ef922b100220d440588c5276a49647a99151205e204ca238dc0a05f09cc7a985a504a242948179007103a54dc0aa9321023e4552803c5e527764b748c85151906220cc92c82731ea620a443d81971032565440a8faf100220d440485a524763d8ca8784610322207c74b8de10ec6377c9158f6d195e32fc9c4880b189e23149da8827175a50a4852930d1cf2179477f87b727764544886843b200e44bc039917e9cf32074a9b90071cf2158a92cc8311066065c40c8191103e1694414950f0aca0654aca881508c23a5c404923b1bc2377c91590710ec627845ad8a8d10f6200441a8f6d195e32fc9c4880b189e)) (q (ReplayFast.packedGroup 6 0x9404594f9101a201474c8993174620d49c4908d25ee5452955ca5d102620c4a64882b2b2a20542858c4d13c232c49378b5b1cd6018c95c809123d251cc7a6882917b6463c68292ab101a20143918e9927123104756546d9b6e51b28d4c9af1026207497991c515fa20c4a648c4d1056577c658926f16b6565440a89e10a1655848d48607101a20144198cbf271220d483081970322504c17482f326aa0dc48e18819151a207c5919041104e2eb440b8a5b237e42ac9d492f91d6642a472f90ff15c62a0c8648eab15e6433c7be8a651f0a2bbc873928721b23e0ca7c90c721ae46eca8494f3174639b45db8bd3270a30fc6208e2925ee1c44391872726124ee475a8e4d211e43d487b8e3f179e3b2472590e9148a4b242a986251bf14e165d68b2315fa2a3440f88192752397c8648f7d21ce2bcc7c290d9218e46ec4d78813103a4bcc8e295611d662a0c8678aef1f06435ca8494f31cda4be487f8eab14ca4a1ca7c8c9120b23e749c290b508c237828d4c831299220ac9379595102a142c40e88132bbe20cc0cb88191dc620d41b8914b21564ce496c90a9104e463c80691a9289e3b4414a8fbd26f63b82771c191103e065c40c88150a1620c4aef91ff1e3a4b64a2c91871022096422b882726ca3eec3878ee2a4df206c0ca8832a3f320c412191f89b3320c42738ffd1afe366470b92251b8a45ea6dbc7d726b54e2e0198827004a204431091f122d648946ed938aaa8f050caa382ed2a65416640f92f9275238f2765c81b1026345402c8ecaaaeb09cc1369574a10f204c10490869b0717547a4500bab2a20749da900b241a360c404880b1066205482c8db7102654bc41484611032065c40d4db7903620cc6db8197103136de6db881d276a402c9068d831066205482c8ff7101620ac2308eeb105249bc7c54ff7862e0c549b85059902a20749da900b241a360c4008809101620ac82c8833118a3fdc7d68315062220a47f894090a06206c0c88cf91f5e413440f8f7524aa51d488686cf24e24c4c76b5409903a4ed4805920d1b062004404880b105641644198fad06220c5418b8a8d10323fdc7b68c4f197e204c4d7948b195e4e244f08815103a48fc40d8ae303223ebc40f8a5d209a4be49d4814916b638f27d6c9e1102a20749da900b241a360c405882b1eda313c65f88331012200491f8fad0736207c97c881b15c606540cb8cf916b620645468caf27524e24a048813135e54bc71e8faf14b9502640e93b5201648346c188332812206c0ca8b5b1f5a0e6c5918afd15c648fc4f08815103e4be48ed95612b16065c54694f115e63e1486c90c721123df4873881927522a0c8678aef1f06435ca848ba7236e32fc4009061101620ac67c8caf238629347b188091fee3db462788c50a0649bc4148bd91f5e51d452e8da91b4a38bc532928729f25434106931b06ae49541dd94f719e209149f09518a4df360c281881d276a402c90688331012202c41588c5221e0824a97925506ae0eeca7b9283235a41dc937881127b6209a7ccc82b06ae0efca8f540990660ecc7d6c81d276a402c9068d83101620ac7b188091fee20544198f8b04ea09cc4148fad1df6502440c8f1d103606447cc881f0a0651d4a338e2f1cd63dc27ccc813276a206c0c88cf91b16207a7d6c81d276a402c9068d831066202c415827510523d4c400880920b23fdc10682ad05520a84413942706823eb440886211f3220649ec88132856455c9e48e6b2076206caed94f520a93e660cb881a9f5b20cc7d6819710353eb640e93b5201648346c1880b105620241068bad104e0aa4156883304ea20a440089e1102a3db46278cbf247e2bf440c8a8d10362b8c0c8819519f23b9c40f8b2316b632bc7d7850327524be4a3a9389257e36949c394eea0b320ccadb830b072e0c74a1382a11e853fde40d93b5103a402c9068d831012202c6db88132a5e20a493589e1102a20ac7b68c4f197e20cc40080e301ba039406a88111032115c67c8caf1f5e4e247fb900900660494a1290591dd22b8c2d085a90c222d6c7374ff781aa20749da900b241a360c40480e51eb6202c415883310024d04adb8397023209cca1395372025402606e881901aa0394935881d21723e5c71a8f1d1ea2207c0a890089b6f49ac40a881d276a402c9068d831012202c41585031b6e54bc414881b01c6037407280d5102220647ad847d08ae56747fb8fad103e42e44138f991c6a4f7c7a74db79b0620749da900b241a2024405882b118a206c40a850324d620cc07180dd01ca035440888191eb611f422b94671b6e56dc217924f104e3c741068ee906ad360e4198821032a206a72cc2871cb1402e80582f51061482e1378f8aa017402c4108833032a206a7fbc8151066519cadb53259cd64c4a805d00b103554be4158833062a082413a952ea927064c40c54478542509a805c80905f2209c170880b105620cc40088c505da4ed440e900b10265654a2386e7102a4f6c40880e3292656dc70c8ff1264a3dd48129312a64b204c99292712625524e17c88271026565440a93db1022207443a82f505da4ed4136827504e63ebca49958f02a603ec78f94ad264a3fdc9c6549385420cf41d99426a0172074404887505c20bd4405882b1066200417693b52016524c136827504e650ac7d7920b1b060a8419e9427072e) (ReplayFast.packedGroup 6 0x3bda97dd5b12b2a2054281850110564aac3068601286a169440b85ab1e3a0f9c97f881b257e577c408839508ae3bc497d88290c4255bcaea926b0a5216349ae8ef71ada4dd48af8e0b1e2f47cc91291129adb20a4310881508ae140430686010b4245cc8b48d6d1bb635fc70591f31e2248946b8556f9e3a169440d92bf10224aac2d58817286a577c97d88290c4220ac1f383951de2565440a84570a064bfcad888350c0a18343008e6b090a11ec26f84eb2b9a4b74ab780e51cba352c73990b91e2e46146a892a91e22370cad54e5d869e0d5477993351e255126aca881509d611ec41486212b62140430286010b4a205c2d58f1d25523c44a248d9b244a37e4a598ef323e64da49fa556fa2ae3bc440d915529064d5c888881f26f25124ab752fb90560f9c1ca881b1e0e4bec72e95031e1244046a58e191a4e535aaeac5a5102e20a49b1947302da3f32ad8c82b0b4a205c41882f52b62575440d52aba556142caca8814a5573c742d28817104e00cc2d582f9255620ac1068ec507c220ca756cdd91e354aae2d288271e3a47da771c8312bbe3d2a9b8c6db1db6209c159803305f23b148fb55cd903603548aa8d032b99517640d92b901c6520a8c3c19510653cb6796815323b934c66998d311fd955ce387872926114e4e9c99573103150eea1d8818aad34ed441091990a1655a2946c9c9251a271aa73c8171e86500ca7351078daa441aa0dcf11217544be409881b00c6038c8978175218b21ec8aa4ecb903621ec765508787b6421a772c8110a523b92903c813102e206c031802501c6481c8aa51a9a352206a74fc813016201d489952c588564b12a89cba5173a2eeca8952eba9be4714ab08a4d14ca2a14a768af31f0a29fc7608aef1f064374863950115d643e486f950929e62e8ca318bd31d76422487090e7237639b49758e9f138e43148748e3f179e506aa31cbb9176e518c5ce4f4b9e9620c280dc82b0e02406a6dbd26b26c54ef67b693bd10693fee40980711ff54fa613a93e8a1973d4c9f4c87f1f1554fe54691c52ac2562ca788af31f0a43648638a4d14ca2a148678aef1f06435ca8494f317462edc5e990891efa439c8dd8e6d19222e74a9f8bb32a5a4fa48658e52a35346a441883dd1065406e41586d1203548362d590bca35320c4aef91a90b9220742e88817299220ac92382f5241a20d46db9595102a142c41991871ea61c043818829235620640c8945d23fe207c77985fb062a3b847e38f8b0e1e11e42668fef249a16048c551ab832e20ca8c3c8331062577ca64882b235217242e88817248e565440a850b05ea36dc40e920d106a3bd48c3916d23561c3c9c08815032e51749b89138a8bb065c8ff881928ba0c54aee5247900a4ba68058834a35320c48d485c7102e0bd48d48ae32b2a278440a92e92ac2171c52e8eb3135e20c4aef8d1f1026461c1269001248e299454294ed15e6452c40b9331175a4224a64882b0a163134658926f16b620cc65f819703222064546881f1646433c9d490ed15de29fc87390e32a02436457590c721ca46ec86b950929e63b8c41a906106e20db48e18afb25564a1c07190b929f220447568ba308ae20349b28da51c524c0a771c8051dc54aae41988312bbe452c40991a90b8e205c9988827299220acaca88150a1649bc9558d3b211a573c7718f1d28ba20d4a368f53298e51bc7c5508da55634ec69c8e33211a20c4aef88132352171c40b9331175a49bc5ad8ae32b2a278440a92e92ac2297475989af1a3e461c1269001248e299454294ed15e642244198191164643b48738197151a433c57790e321b2431c8dd8819103e4ea453f950115d6439486b950929e639b465f914b1b6e2304a64882b0a1631346588607101a201441a90612826531c8e18afb25ca4a1c87c94f9268a3d4c95c91551ec2508c61f83c71e860d546758d2ca84753cc7368ba7103e20548008bad104e2784a118f9d172e2e549368f190c6a466c26884c719ee3e94aaa4cf7a76e385487f8eb519ee54b474a95b320f94d164198f951f1642847f783bd1ec24c6461f8f9c9a5b3bcc5d18e6d10324ea45468c4d13c220547a981f322e220a45ec8461245634b461f93031f3a4d149848f511c3640e46c8cd9119cd34b614c8d2d2af2473c68b52aba11a49bc5ad883303222c8c8d48ae32b2a278440a92e92ac2171c52e8eb3135e20c4aef8d1f1026461c1269001248e299454294ed15e6065c54690cf15de438c86c90c71032207c9d48a7f2a022bac87290d72a1253cc40b9331175a422487690e7237632fc8a58db711825324415850b19624aac69f8ead101a201441a9061298e56dc18e953123863d4c7a1814b1de645c495c8f5315c6204c4158b5b22aa05fc57d928729f242d461f92f705361c446968cf726122044012932b1f123e34abd8e8f1caa030285acc9129e639b45d68827189a508c85a8b9503ea34345ec9579272e085c5e191cd1a5e345a756d1a9102620c4a64882b2b2a2054285926f2b9e3b8c78e945d268220d2846ccbf106646a44098831299220acaca88150a1632c4937908d2b9e3b8ca2e9388a11b20344029388a557207c9d48b232b2a20544188813049a400452e881715c626bca64882b0a163134aef89e1196249bc5ad8e19254e56a468a92ab22aa4c4c6848d0315f657347a69287231e))))) (q (q (q (ReplayFast.packedGroup 6 0x32bc82095b10a0227848d7883516b6181430686010b5632442d085a91c62494c8be86d50d963c4495493631ffa35fc8b98f531cca20cc65f8d332ad2470c7c593352861494e7188ecd2b62183caca88150a0620ac3028601286a169440b87af255220cc9b1956904da4e8c69883451f15400641a85a5102e16ac9ba82ed24722b8c8448ecd05f22eb496c8caf05c256c43079595102a140c4d7850113c2313c41592ab235e2d6c302860d0c0250d452e8c910b4216a478e91ad049208fc9f7921520023bc43d8925323b6207457e8833197e558491f92f32ad2470c7598a4d21fe3a6cac68a8314ca54b45798ec31c9a3e147608ebf21c22bbc57590e71f0643e486e90df218e54248dd8fb110522f64a328d15254a48d4a7c90f323922c8c8d38a8ca8cb20741248f9f289a44240aa94649f6320cc7d8882a9be33b9476685a5102e4dd496c8caf0b560be417682e1208256c43079595102a140c280882b255646bc41a8b5b0c0a18343009435192216842d48f1d1bd61e946f88833197e55a48e18f35235a092411f93ef0f5e1ec440e920727ea3ec618a827504120d447c5951f1aa6407c7de90b92b514fd640884570a061404a1a85a110524fd4a268e312552385c7fe8fb107e21a14abf8d70a7eb20a440884570a02169440b8f0f26c652cc89a84eb23e64fd279acae31d9a205c17c904113c2205441a94351dce440c408882908ae3cd4a188f0f26c641fc73584df09d64aa4a4193790fce207aa18d1031052205c773881105f2313c41588351f9a4e8c73580691de60cf4a188ffd277a3c4c8af8c871ea635ac74d8e650322065c96293dd1cde368c9a54f35824e05b47e64ee58b4a205c9ba90412b62183caca88150a0620ac95588350c0a1804a1a942d1dce20447728f350f2220cc414949baad2440a772c5a5102e565440a8503286a20ac41a937520821814a1688331dca049c0b68fcc9dcb50d4955882b0c1e565440a85032b62169440b883526ea4104302942d25b218347f0953d103a3fac3d68ee71022115c77287af0c0255a4881954d10513b962d288171dce51348398fcd1c6238dc7358f111dca386aaa6cee710224d8c735954d2552520c8aa911129354dd640d883310f620ac9ba824904a24aac30288350c1a09548d692151036169440b8f1d257e40f440888290c42183caca95b122d220cca9e881d285a1da47e18601102a55a47f587af280e140ca1a921d01ca0354aa1944d1f2e09b4185839f1f15550e04593630236550ca1e8fc4a43b206c95f8811102e46040c8809126c64554a1ec485222250f27e1c6050c02183caca88152ad2204441588350b4a205c2d58f1d24d6482429491831c6e03ec083810120aa531c1b2920d06aa3d741018fc3243945a678e85a510364afc40892ab0c0a20d4306882b26ea09548d692150c023b348b4926b0a6248248c0809129064554ac8881ea2d31814300860f2b2a205495595b110564dd412a91ad1e3a169440d92bf207a20ccab48ecd102220a43108457102e140c28088350c1a16ac2d085a922d238cc6f4879122fa1ec440e8db71cba3c4c9fa8ef30d0a4d4477d830b232a427c6b78f0f296620e46b291349b6f20cc40b94351ea613ac9b18db7289a0c2c1cf8f8aa2d31814300860f2b2a2054955882b26ea09548d68f1d0b4a206c95f903d106655a476688291022115c40b88350c1a48542d585a122d23d4c275870526c63a4c7d191810f5233ec76280dd01ca475caaf8355266a3ddc8ca8ef925da4cb4837857aaabf427c19b8d531f1545a630286010c1e565440a92ab10564dd478e85a510364afc81e88332ad23b3440888290c42115c40b85ab1cba45a489a910d2302427c762830b1aa60aa47c551699e3a16ac955860f2b2a205481e85a510364afc40886050c0256c4415937504aa46b441995691cba20a43108457106a183490a82510a0216842d491692abe386c859868522d647cc6d0915d0f824612aafd2bf10223974414862108ae205c71b878b23e2427c9fa8ef326c6384c77d955ea07b3c7441585ab221e20ca9bad4350b4a205c40d93751cd64b743079595102a140c8ab8fcd105640f427584df1e3a4afc408845725f656c495588350c0a183430085ab106655a488788291cba1884aa68d6d285609b4139881d255a1ec4700911122aa0edc93580e501aa4d4489a927322d63764a244d6d906644949e583371e263e2c2c181911fde462aaa6ce6b1d9a0d9ca9e8feb103a1ebcaa692d49b6f205c7f890551b6e3e8a9bac82b26ea0f8441951699f861e5c8595375903620ac2d58f1d26ea45a48878832a2d3169440b94352b2a2054281882b25fe3c74414916926c646040b68fcca2d33c742d292bf10224aac41486212b2a205422b9173102e56c4280883524d614a42c691811e2645a478786851bb63bdc6b68fb123e61ebc78894b31c2e1f048835375ab2a205478e85a510364afc40884572b62140c41592ab106a1804a1a8f5326ea449410488290c421c1437f88331c161ebc3d68e171e2e16342bf92090322457c7078d809e2f205c9b1918102da3f32705d595102a20aca1a8f53224a082441493750b4a205c28192ff1e3a382c9b1918102da3f32705cf1d0b4a4afc40892ab10521884aca881508ae56c4280860d0c0249ac294858d2302457c7878e0b1e2e) (q (ReplayFast.packedGroup 6 0x204441a80e31e6e563ca5690c51a0605647a3881f221a515ca704dad8b5639dc418883307c2204c2ea9595102a11849ba85a5102e16842d48f1d1f9244e438286ff1b5a443476282f9104e1b9c34290511f82064440f4ec59d8a46029c6c813106217549ba880125dd52b62d2881701aa34fc40985d52b2a20549ba85a10b523c7440e904d1cfe41cc07d81532082209c88694ad0dce1a149c6939529aa125c24d912d1e4247949c052ab90560a1c13690909e6f169479b8816a6eb4dd4811c8132b2a408a9bad4350b4a205c2d58f1d26ea4aac415959507b6205498890a910663dcc40d95b11de64f2c671827320a60a2c809815f2b5156c698892ab2b62169440b94351056183caca88150a064dd41ed881b25fe209c46686010c0a42a4419949b10523b9c408862108c21404af092dd22263b942c6929f20d213ac8f94ee5a6224aacad885a5102e50d4415860f2b2a2054281937507b6206c97f8827119a180430290a91066526c4148ee710221884af092dd22263f34230850126c644d42758ee4abc320a44088621102a11848548f731cd64284a228f53221645cc8b5858d1bb63ff46bf8f10a623169440b9435255620acaca88150a064dd41ed931125fe209caf09041223e3bcc104882928860d1430686052b6238947b1944d1035447e2d2881726223c749ba85ab2bc20bb4955882b07b620ccac780fb286a206c88f958502a650aca5655e1a6224aac9ba85ab10560f6c2d288171e3a206caf0940b069e354419090b920aa0c4441955e190664aac41585ab041220a47798f1d0b4a4c4440d92bf102e50d4aca88150a064dd41ed92ff104e1404ad8860126825784190833727d642e4787944320aa1da43b083650322207c78c8f131ea6138c8c58fef1f153c4e40888271052188422b8f13263e45aa988d31110654a86415806900b202449be5311903a4aacaca88150a0614049ba882b07b656c4a1a85a5102e3c7440d92ff104e4c4488f8ef3041220a423092a11c560354ac292bf2302204478794430c4248948f8878b09d6474c83355858b4a205c40d80d5255620aca1a93752622447c10488291de65114aca88150a060f6c97f88272b621814306904127de389419e94431de21ec47a38d0322aa01a402c90a120265612950d2ab105616aca1a9375103a4c4488f82091de6169440b9595102a140c1ed881b25fe1404ad886050c1a16842d48f1d25423d6caf082e11c4a56dc70c55e1a556565440a882908c2169440b9435105616ac281937507b64bfc41385012b6216842d48f1d257e0d544089335062e188472e906709d657248e9910d08464604807926b244a57847fe51d3a22e47ce8f98ef6a543209c40b881b103a34dc69c836505da039418892bf23060d547ae918110220c9c31580212542044c08b811523a6472c7468d1300d23e84a418e88a54320a495085490f16403c833511fa88a206c2d5882b07b6169440b8f1d223e521c1248d1528594c4640d92ab2b2a20549ba85ab10560f6cad885a5102e3c7413a826d04e620a4988823f05523e7ca16d5a902be563c79bc2ed0622502aad4c81b21423e84ac780d510f656a27d0c81b06ca03948aa5311a55620ac13a88291dd63d4c2d28817286a16acaca88150a064dd41ed881b25fe209c2808f1d1dce2044310931120a63bcc789916b266a163498f910d25ba4fac73583551ffa4104af0d1f322294c7e2c688271022188488b91f3263d414e415827304da206c28183db286a4c34829958f22ae0d9407295e0a6234aac41582751052169440b94352b2a2054281937507b6206c97f88271dce2044310827304da3bac7a995b11c56035498891f11de6338c145887b2b5147c641491f11f414c4641485a5102e50d4955882b2b2a2054281937507b64bfc41386210c0a18349d194731de64c4478991f11e6d4aae285959510294dd69ba850b2b2a2052772d1f322d54dd641a860510564dd48208ee510364aaca168df320014aae3068605106a4aacad8937520824b6491c953d0b4a205c40d8ee50afe16342c582ed05c2183caca88150a061804a1a8ee7102220ccab4949b1d5a4f748be86d525694f7640e8817103649ac77887ad241238dc7f88e192a664f749894ead903621ec41953dd82a6021c7e252398f5e1b2c8be553d905654f41f08832aa7b206c2d288172b2a2054281943526ea4b6495595b1106a54f47728df320023b9c82086050c1a1ec48be86cb0daa3b342bf858d0b16180491c8833256b20444148621102a20ac41a92b51ea609cc789903f1de6191c671906527ba3ab295ad125068a4ad2772cee5103537c66eb8ddd1e353b9630786050c0250d47728df12002494ca4d8832a473183c30294350c0220cca4dd59529362052929c5a5102e183caca88150a0650d47728df120024dd496c95b10a0220ac95588350c0a183430085ab192216842d4882924a648e49f792150f5e1ec4419881d289a049caa65239906620a4aca881516b655a436a88150d964a3440b94351dce2044310883505da48e45718ecd05f22eb465789af13c2313c41591af14ba32fc8e18e9b1e6a4cd42c985830f162a3453b9071256a09cc9db93bd2652064459152b59f1606447f792b5103d494e2d288170c1e565440a8503286a3b946f890011dce2044955862108ae2b8c766937525b2) (ReplayFast.packedGroup 6 0x11f440880e323ea2eb4413847f08f239ac57189e10b4216a49bb93811b4e38c42648dd709aa376c269928d1882207c592903f20ea0544a41815b0b26160c3c592b315f63b345468a7720e220cc65f949706ca0d9c41a93891c2a0e6ca77947f03362d6a9c0c81b266639dc41885a5102e565440a8813221a11f440880e308fe11e49ba8f1d270240ac3dc91b3245945c640d93331cee20c4ab682091052169440b9595102a204c886847d1022038c23f84791cd64dd478e86ff1e4220cc81587b9218a46cc888922da3023dd49f781790c0648b2a83d595102a1c0ca8353338b4a205c40d8f1d2b2a2054409910d08fa204407191f5104e11fc23c8e6b2ada3bcc9ba882b291220c485195df2666520c8aa86fd103e44448b88f7f1baa3e9aa44c82b0b4a205c40d9595102a204c886847d1022038c23c956d1de64dd478e880b23de5224a90510d903655b47799595102a204c9ba85a10b523c7488d912d221a207424e849128e220a4104820710564dac4138701214644744058830a21b169440b9375225a443488d8d5d103655b47799595102a204c2d08f1d1af620ac8f48829040e209c9ed90a3102220c4071880b230241cca92931d280a0d2c71295c51b123d4ca588fbf25ea20d26bdc5a5102e4dd4896910d2236206cab69595102a204c78e820d041239dc413882910624f6c2308fc9102244e46bd80e31e4246046e690412aae3b348a45471902a1184a38536ba236204c248849d225a357440a947b26d61bf4225933f22e155b640d956d106236b41ee88329b5b55b441895df0b4a205c2d582f5235236b440993751e3a4dbcaee8f0722963b149ad830d1a96443493895cd1c3155b6419956d0b4a205c2d58dad2b2a4dd440985d5271a3c7440d8f8d225a4434762881505f2209c9ed881101c63dd417692d920823474415880b2b2e20747f893ff25de20d2acbd3752b2e06548cc4d1d997e55b42d288170b5636b418a8f432b2a4dd440985d5271a3c7440d8f8d22363474896910d1d8a3b34aab94b10b0229dc2c88a8d102a112c73082f9104e4f6c40880e3175a4b6465782ed1c922f6c4f089ad14ba16842d493e91dd652e440f8b231f16449c7ec8b5b25f2354c84c8d35203e4a9c8399075266e4ff4a67881d00ba552c9528ae31002202c9c48c4f1c39347678e85ab0b4a4dd4aca8dad102617549c6956d102e206c7c68815225a443476282f9104e4f6c4088bad25b232bc17690411c9227844d68a5d280a34744058611106a20cc65f882b189e2d6cac793ff28023db4a678d0504ea4e24a5792a720e63a9402e806f202a3de468094df103a2becab09147103e2c8c53a9047149a4be4ac68a831ef629947c091c721923afc7608f7d15e22bb457a90e721c63e0c87c90d921ae43cc863950929f246ec8668ba328c63484a894f8d9026205c37086e71056209c17c910f10653746405882aaaaf204c2ea93750b4a205c7458dcd27de4ba640092e8a95f205c06a8f74aadb206c9da88130baa4dd441983d325de20d27dfc81708ae3efc408956d01c652ba9c6c8130baa565440a93750b4a205c735847d08f211fc40d881101c620cc8629377271a4ed41f183d32aad4e366d685ab062a206c2d288171e3a5774acd938d10694dde8889595102a204c9ba937702b2054c6d3881f103a179484a919b1eae16046e8913a9a0b34147c653fd902e44349fe8d059a0a3dd2acdd3ff2b3539267248832ab37500c8404e49ab2a4dd440a84611c9244ec40d85a5102e16ac78e88131b5a1754acd847d1022038c8fa88270dce3cf473b847f08f239ac91990c5221e4e3417688352b1e4ddc0ac937e9c93206caca88150b4a205c2d58f1d10264dd46d685d52b3611f440880e323ea209c3738f3d1cee11fc23c8e6b0dfe20cc91990c5271a4ddc724559b902a118440991e9227220ac41987050cda19a4887904105f2209cacd86e726d6372c8ae4dad8b5620a4aca88151b5a1c0c415883307c2204c9ba85a5102e3c7440d8e771062175479b926b24f22044930842f221a209c17c8ec49e6f204c4149595102a36b4381882b10660f8440d8e771062175437f870508c24dd42d288171e3a3cdc7e48e1f221a460417c8827085e566c373881120564dac6e6881d27de3c7c4008e489e6f20a4aca88151b5a1c0c41585ab10660f8440d8e7710621bfc38288130b4a205c78e8e6b08f24e34862883526ee3cda6d6cdad2b2a2054414846110264dd42d288170b563c749ec91392276204440d8e6b01c647d4413934f10621b9c79e949909aa207ca41883307c243141b2938d02b252b2a4cc8292b2a205478e85a5102e4dd46d684612276204c40d93d91022038c8fa8827269e20c43738f3d227211fc735930b1e064ddc41983e1271a3926a2b88349e07206c8628832a6ef1754888815302b220749bb922caa0f204c2d288172b2a2054230881b27b220440718f1d23ea209c37385d526ea44e423f913b2616202ca838f031bae4e048d98dc52a414d3eaca8815102639dcaef90a310564d3c36e8dd7223a39249234dadab2a205441488130b4a205c6d687030d124f6441388111036038ca4c4dad905220ac6d6881aa8af169440b85ab1e3a3cde79b958ea95b563c41a4dadab2a205423088130b4a205c2d58f1d1cee20c441983e11b5a39ac23e847f271a))) (q (q (ReplayFast.packedGroup 6 0x3c74a1b8827227236d47a9951ea82b172ca0a4db59b6a0c544194db58b4a205c2d5920d05da4104aee881d26ea204422b91391ea620d4ab68f1d1b6a3bc43d688331ba638b47868d33203e442407d81531f893c3643d8f8a9ba74dd489c8ff51ba620442d2956d249a385c40f8d7f02a23ff49359209218a38dc04695329b6b4dd489c90a922f636d4926881f032220ca854d56d26ea16942d58f1d21523c348d485cb118a17ec3e4881b2b2a20549b8882925e220cc18a93ed104e1b6c36586d51056440c10482751a36539ca8f881108ae3a9c9488191103d3a9e41a8df10e2e3a9c7e94d1ba6e220a42d5820925e23c3440d91a90b96207445c88c52ada42a49ba85a5102e3c740128063257e41b495d8f1f22620bb41868d552032346ca5e52f19e3a16ac2d293752ada3c348d488c50bf61f242e5881d103656549b8882910662054854881707a60f8441a882b0db61b1c369882705f247dc978916f2a824c9c93588111ce6115c8c295a70e4255ca9b8cf0d2b2a20548d487c90bf623149ba883308c24dc41e983e1105656fc3818725261644ec78d8ddd273d4dc67869595102a11848d488c51066206cab693750b4a16ac78e9371105650dc41386cb0daa545c935927924a2204423d93670322207aa8bcf0d235220cc40d85cb103a22e4ab690a90b4a205c78e9517004a018c7739131215a4312a8bcf0d23523c742d585a52ada4dd4462881b2b2a4dc44159437104e1b5440a86cb08c220cc2e5881d1022545c9258191103d545eaca8815103639ac23d90c526ce3c9aa1bc81700660be4a1b5371902a118485488170db61b1c36991e9104e39ac01982f923ee45bc9b88ec524d63bccad34f0d9e1a206aadfc81508c24432a1bc20d1d893c367869437106256fca8b83e11065545eab68f1d0b4a3c348b78811286e20c4a8b881508ae4dd441586c726ca207c0c88832ab4f20ac40a88111ffe443437e88291c2e4aa41038ff51afe569aadfd56d1e3a169440b85ab22de204417c803326ea3b147798207041a20a4415845d10165654886c82b102a1c0c7ff54378b4a205c2d5956d1e3a3c348fb80d501ca0be485493752bbe50dc88695bf106654c49778834a21b0f744194f0d8b4a205c4138f0d0db620c417a881b2bbe4d6c1ee8832aa932eb48448f7d21ce3accac68af31f0a436486391bb1506433c5778f8321ae5424a798e6d1c3641c4aa48f9c9e1b20acab693750b4a205c40d8ee310663c3441a880125dd3c362d293752ada3c34413882b221a205c40d8ee31066559ca4a86cb1b6236aaa4ac6cb2b2a205440d8e6b2152205c78e8f1125522044012949501c64aec89890c50f8e180c8568efc9b5716ac41583e10b4a205cab6881b2b2a20549ba8dab2a5e20a423093670322207aab3c83310f6206a95dc81b102e0094a4a80e3226202eca419155103e42b495d525d902a4cd47fb831510521bfc92e510d90365654413910d0b1620acab386d50d964dd4926881f032220ca886c82b2ace1b543658f0d2ada42a49ba85a5102e16ac78e9595102a494401292bf1dce018c071913105c20bb405d80b91eea4434730846108ae44644148d05038e082470c830d29b620d440091990be2207408091091d52574a886d59526ea4934886881ea363566c41a510d832220ca928c811102a115c7fe91391fea35fc6e98f10aacf55b42d288172ace20c2786d56d0b4a205c786882b24a2209c37388312acf3d2ca9cd5df10354946786882b0b5608342d288172ada00cc17c8f1d1d8a0f844194f0daada12cc25b90a926ea169440b8f1d0dc21b74418882705ea3c349359595102a47a441492512a7220440dd9566aadb4dd42d28f1d1026565440a956d23ea44348d88831266620ac36e8827040e20a48f4847d10363c2c4085333902655b48fa910d236220c473b881aa3631b8437391b1105547d62ea91a8a21b55b47799595102a204c9ba85a5102e3c7440d910d08fa204407191f5104e4ccc78188311cee428caef882b248e495a781c5a5102e206caca88151026443423e881101c639ac781956d0b56522410488292a0e313caca881508c2206c73b8caf0b4a297440b9333103a48fca6f8afd1e3a204c886847d1022038c8fa8bad104e11fc571908913c226b49ba8151103e2c8c9d492f924c63df4541958d23b653ec9c38af32ac243fc7c28a4d2a5a436453290571c9a436c7608ebf23722bbc5758f8321f2435c8798e431c822e845db8cbf1b4e18444008b5b106a4e24a7c8f6d2a25369e65f88332ada16aca44820917b2206c999881d02a22c8c57e8ae30b4a297440b923f29be207c9d4958d15e63e1486c8a832b2a278440a92f923b655845268a65135a204c4148461221a11fc9ba926329f643fca9690571d822bbc7c190d71c86393475f8aeb21f243cc72094f31e3a11f440880e323ea2eb4413938717422edc5e98ebb21123df486d91b91cda369ca838c4f1cee32bc44684790b4216a46e3933b188246cc9228bcd21fa3a7462992ef1d464e2299dc5a5102e3c748c08f7520e641040bb81732676529a6e3cda726ea169440b8f1d1b8a371c9f79504a667169440b881b2b2a2054409910d08fa20440718e6b1e064444aca9375102a55b42d59333041220a423091712276206c73b88312a0e313c657888d0b4a205c78e8813221a) (ReplayFast.packedGroup 6 0x42ec8f3881ea4ff204422b927f1afe367c7fe858d20d148e641a8dc9247217ec78d50bf9b6a20a44088d3d0b56169440b956d1dc63c74a1b9041106641fc8b586ff0e0a3d4c413842f135e108caca8bd908ae2eb462790a926ea16842d48b97222a3bcc3428661178a42fc7358ff51f82064440f50bfab2a204422b93750b4216a40c8881f25f23f047fa8401217e4a442d585a5102e55b41708191103e4ea45918cbf25b232bc820959513c22b8c84490a914ba523c40e8afd247e4bcca6f91c52ac229345328a8529da2bcc7c290e121b229fc87f90db1d8254b48dc8aef1c9a46f47c18ebf1ef6435c57591df21ea390c87990eb174a39045d19463173a2eec5e98bcd17663aec87e8bc921f643546298ea327121ebc8bd958f1d9a3fbc98994c71e1945ae78e85ab0b4a55b4a1b882708464104aca882921524dd42d085a91fa645ac88a86851f82064440f516ba6ea56547e9956d1e3a16ac2d29437104e108c414862108ae16842d4864522d6367c7e08191103d41fe2d585a5102e55b47718f1d286e36d469e904125b220cc17095951022209c414862108ae42a49ba85a10b5237e4a468ef30d0a377483f92b91fa64c2c89c84852b1e372470b92851bb6359481f858d2269563e2d288170b560bb417092d9208242a478e93ef22f6172c2fd8ecd103a4c4cac794c7206a39cc7a1507f8b56169440b956d1dc63c74a1b8827102236d44148d3d20824b641708833215252346ee86211bf23bccaca845726ea3d4ca8f930f1c5e523c83f8dc31b9220742fd8f1b22f6515c1438ecd21424c4a987c6ff10223c84954930e9bbb169440b956d21524dd42d085a91fde37747a987050dfe3c34a63830b01aa4c94961917b103a3bc407d815320e63f1404390c4a64b565422b8ecd0322065440f92912a96401440e93251fe93776aca845726ea16842d48fd32272377495490050322207a69ed59510223c742d585a52ada205ca1b882710523b8c85493750b4216a469e9159258e463441985ab1e3a0d3c9b490bd2ada3c3c73595951022188422b85a5102e42a49ba8efb24ba0c449548d4d24d6035489a91952b1e39cc41a87af287635a43b494b31b8641742fb9184a87749aca1d8191103d35368c190c51a9a340ca63510b9022209c41486212152442c88b518daada2044aca8d3d258e3c3c78e85ab0b4a16a42d093752152205c77194371052456423d848508fa39ac413862108ae3bcca21911710661da4885918d1e1a3d4c154826d055a4f5c1398fd322d64e2c789920925aa376c6c29135103a4aa46cd8d950b964f328c6cf1d0b560d54aca84570b4a205c9ba85a10b523fbc6a9918d01ca035408d9425246e49cc7398835103a49d481a90270f5e3c84984518d9aa63fbcaca9183218a35348888d031c320d94a41881f26ce3c64802918ca2172044414862108ae4dd42d085a90b4a3c7499a830b24ba0c5c188910b20ce4aa427386391b86372c911926b24124134807881d0bde388a911d22322694b1e23e8e6b1e3a16ac2d2956d102e50dc4138ee326ea3b147d1918119f620cc69b9451298e49740858107255220742e587b928d246648bf80bb258d5146419835528a23c3269bc2a9055a3f328acc47b090a209c31088170ec245647628ef31abe445431b86331a6d456623d8485288652cc34286370c7a34de7908e17250a3f4a69ed59510223c742d585a52ada205ca1b88271052188422b8ee321524dd489c8ff51a7a34dc3b091591e1e52ccaaf8ef6a2b3204441386211d8a4604779926b222a4564aafc6371afe3c8269ec8330dfe1c144088f1d0b561694ab68817286e209c31084571dc642a42d085a90a621da48ac944b1afe3b1470b8ef32176064440f4d37906621ec414959526ea20cc408845722721bfc3828f531fea3c742d585a52ada205ca1b8ee31a6e34f493580d52896531c762955f06a934f6414959526ea20cc408845722721bfc3828ff51e3a16ac2d2956d102e50dc41386211dc6460478793631dee48246bf8e371c2e34f49a88311209a20742e59469032a466269ecf1d0b561694ab69437104e20a431090a90b4216a488b90052b3a207a69bc811104e20a431084570b4a205cab690a90b563c7469b8d3d2b92460c82691811a9a042c40e8f0f069e172ca348ef71de635fc88b8e171b9254d2ae4c8291022115c40b926b01ba512c762909f1de60d5499a91952b9256b48334db59b6a351a7d8d37525de20ca6a3c5ab0412169440b956d1e3a20cc18a910f04ea440c6a382ed1cf6092443d8fb0a8033b34aef8f249b6b16ac10485a5102e55b477190a91e3a36d4a00959b29b6500ca7285cb2a3a3894a97551d8b563c748878832a9cb205ca72881c9b6b55b4059881108ae169440b8ee326ea20d46da8da91b4a1ebca8e9139106a16ac2d288172ada3b8c6da87af1b4a36a49ba80bb282a207410490a91e3a39ac4198315221e09d4aee8f4320820bb49f7951f22f617ec9098ecd230a4c4c739551daada20d41048f532a3e484c4198f530b5608248548f1d062a443caee904127de45ec2fd8ecd2a3a3c6a6dad3750b56169440b956d1dc602ec41a9415103a082478e8db51cd6374c4198315221e3c34176901f26e303540a990c49ba709d44194db5a6ea16ac2d288172ada3b8c05d8835282a02cc104881108ae)) (q (ReplayFast.packedGroup 6 0x54e441a880523524dd441992ef103554e6418953920be20c41eb85a5102e0bd48a5836d1f662044acc882b26ea16ac78e881b2b2a20548f48457105244e478388331ea60eec18a8f0ca0bf16ac41883d70b4a205c17a8f1d1cd6206caef905f22965734a2c953110655166aca88152ada20c440d9459102212142d2881705ea577c8a58ef12662209c40e84571cd646a4acc882b26ea16842d48f1d1c6603948c1948322aa207c88885e51efe4d948359175262e372c6b38f050a9615bc98c919b1066383c7048fc11f76389a7d9c5ab10620f5c2d2881705ea55b478e80251f663e6ca398cfb06aa531c419559990365664aca88150c06181c9da90a92ada4dd42d288170b5616842d48f1d1dc650dc4058801106620d4950910f1052427c735806900b24ae4a338fc92026547c779906728a202340488feca0cf39ac4148827257e20443108833276a4d0440b93350622419c6af87c50ec21da4ae49183230241348258f0f1afa445a6afc827257e20443108d5f222a367c7e091e7103d427eacc9595102a3c74ab685a525424afc40884570b56205c7718833221e20a44008835276a4d04a1b88270c06181c8549375213e4d4499a8317062249746a68ec523023c546a18fa31de649ac85c90091cba412c83391951c6a384c6cb91151afa1efc3dc9307255257226becd7d22fe372c7904d978f8a365c9124d4d8b564dd441395951066497418888291e3a55b42d292bf1022188440a8457100220d49da9341102e180c3038f0f1a9a49ac06a90b926c6420471a92a91de636fc3b4910a9a9b0c4441488110c42205440b9183218a3534826904b222239749e6930ea6a320cc78e8801106a4ed42d593410b4a205cab6860321524d44a2894251ef23c34a2190c51fde1d843b494e2a13f16ac78e95990b4a205cab68ee310664a848878829276a50dc41392bf1022188440088352682565440a86030c0e42a47a9827304da39749ec8321213e42e48c190c51a9a4444681920d26a2386415482ad28864f5c71992d50f8a4c5a950d5990b56169440b956d1dc620cc78e93b5286e209c30186072152410417082ed25423bcc1a282091052510c6848ea51a0e0aa41568d37014249dc25684b1285620446fc881d01c6187c7a390c528f245da683c5a5102e42a4ab688271052510c400883510664ed478683971a0d3a9668492a11de641042d28817215255b478e85ab2b324ed4a1b8827041220a4a219595102a0d1417682e11dc6200441a883326ea519c78683971a0f42e470c8f471a064312684d5992b2a20542d592a1041220a42308ef320821694ab68f1d276a50dc41390a926ea16842d48e6b00c64ae47e488110e0a3de488a881f200a4932950d5990b56169440b956d1dc6200441a8f6d10663c749da9437175a209c4059595102a4dd49508e6b00d20164a3390132a3d4a862d585a52ada4ed43089595102a202c4008835102e0bb4419945725422bec69f92a701aa32fc96c8caf271227845ad860314ba16842d48d091e8e340c8624d09a9be03546278833004a2b8c86290892222342468381591d3229d440f8b231d4a2a0cac692f91efa5584579903921ce29347c2952d14ca436482b8e4d218e3b0475f91bb15de2bac7c190f921ae43cca8494f929e62e8ca3195152a2643dc5cb8b9521ea18d4320908f1f82434454652a1902e035469f883302a654cc862808d25415666ab685a5102e16ac78e881b2b322074ace94a31b6a0824419831504ea443c7a18f0d05da407c6a980d501f6054ca9990c5011a0244043806900b20b049088fc4a9470f84419559d8b4a55b42d58f1d104e50dc1f08832ab334dd42d288172ada206c77195992a96567440f5599903606544194db5ab2a20546da90a910521a24381959926ea118489d8d870b4a55b440d85ab1e3a50dca5188111a7a3c4c8b588329b6b36d4aca88149b6b36d41f08832a9db2974a6f8a85151a433c5778f8321ae5424a768af31f0a43648638e2f00d2018c67a955b2a5a415aaadd0891efa439c5d391b71c5e428441491af238620d46488a8d2a022bac87c90f329f2556ca608e9b190e0cec84f8091257e297440b909f2a7600cc9c38bad2a7d36d640d85ab1b6a528c41482090b4a55b440b802501c63dd478e92bf28b2018c77193ef25863b343e191551f62340c8d852c38b5636d4a5188290412169440b8f1d2ada4afc176904128b2018c01290a9280a4b0c8fa881d20da3c7c6a3830d10ce35548988ffb203201e496754a38b4a55b440b802501c63dd478e92bf208251640318ee321524fbca518ef1291e1ebc40e8833218a05ccada54a388c21694ab68817004a038c7ba8f1d257e4104a2c80631dc642a49ba93ef2946501441992c323ea431440e90af02ea219c89854a3ab2a205c01280e31eea4afc17682e100c63b8c76687c322aa520c681881f1c32528ca3a8dbb257642549b38867227635cc9038f53245e56dc41a53efa08242a4ab693750b4a3c749f7917b0b9647d4766881d2576219c9034db59e3a16ac2d2956d102e50dc4138ee3215220446da88292b2a34f482092d905c220cc83f842322d63d4c37f90bf0c8a377493f8e6b09ce4aa4a478dc31b92207491c93ef22f6563c2fd8ecd068a4a4cadb9425218949fe414881108ae209c85493750b4216a47fa927f28e2) (ReplayFast.packedGroup 6 0x47ac7a987010dfa20cc786839b073256f440f8e2523023eec8c192bf1e1e3b8440884571fea4a442688d871c5e41746e290a1222e50048aa93ad1a064fcc70c4e25906620d47a9881b1e1a0e6c40f881710160bb47128e19032a4664aa5900d103a48c4ada8087262547ae40b9425105647a44148815223a44e48f592b91de6115c1769081102200946824d3f9056202c69c8d3f27fe4db47798e25223a3d4cadb4ef590663bd443d881a9deb4dd493c9599105656548f48829215254e440588151dea27842d288172ada206c57192bd189a29742d585a10b523c7441983152582207c59192f90bd6476cab08cbf22da3d4c380919b1fea493426684c709a238bc3d7870f1f8e3b64657924323ee5634413806321421a1c80288111f2a3f048b392c5253a359c252920f1ac23bdc7f78a45103a2bf44d791370c523c3452692f30b1e06545328b5b29d9490e78e85ab0b4a55b4acc882b10664dd4a9c880b2b2a205485492c1103e49e440b85eb22da466c7fa84cd1f8e3b6465791e9105249a4380924d0e1e1ebc65f831513c22b8c40d92bd189a32442d085a901ca037406a924328ae46bc8c291c31ce63a6c932819516b65054a758e6eab1b3c742d585a52ada5664415883326ea54e44059595102a42a4960881f24f2205c2f5916d23363fd42668fc71db232bc8f4882924d213442638cbf15c64ea452e89e125f2476cab08eb32b1a2bcc5918bdb10364af46268c910b4216a48fb8827175a06540cb907516b65054a758a8d103a2bf44d78e6f247e4bcc9b88f8521fe53f452690d92a5a435c53290c71c9a5424943908f29e62e84a7c90f528c62e7487b8bd3176638ec75d8bcf23c643f487d8e9d2116314c6288ea1238646bca2bc3d328ad466eaca88151036115c2c084e91022466c0718063222243128b6ccbf10664b0440f85eb26ea49e4acc882b2b2a47a441489e10b4a205cab6881b15c64af4a9c880b189a42a42d58c910b4216a478e911d22da4ae489c8fb71db255cc7308591195e204401292bf01c645bc682952305c2065470c8b5b282a53ac76295c2a583064440d5279903620cc0c885a5102e39ac40d956d106649e49ba9599105654e440585ab25820f8c1e98835282a20749b8923f07ba32bc8d78cbf23864af45ad959513c220545718dbb189a42a452e8c91103e17aca75929b135e139c0cb8a8d20b23a6c6448c8724861e547198fa11e323f5a960c81b24f23b3441985a5102e55b47359599105654e440593750b563c749608ef31f760be477788270d1220a49778835251e3b14a2b94252626520c40e819528394bbe93c9595102a36ec7669599105654e440590a92ada4dd42d288171dea4bbc7a9916d252e497c4088d79261635d4a2e85811f4e1fd48cd52ef8b56169440b88332b3220ac9608f1d2ada206c7dd8eef1de649e4735953910164dd47868fef25de1f0cac752c1903649e4aca89e1102a2b8c8448ecd1066169440b8e6b2b3220aca9c880b21524dd452e85ab19223c7488e95bf197e3d4c273882917b6272418a92c12356476c78690cb175a2a34ab081952762207c7598b5b2a964ea4a78881d15fa2a0c579923f26e23df48678f85149a439c57790d914ca3e0c863928721ae46ec72094f91e0e4b6417082ed195e38641cb92d7298236cc41a4f078b4a205c735881b2ada20cc93c953926ea5664415880b21524474aca88151d9a56fc41483152196207c0ca954b103a4dc478e85ab2582209c7a98f0d1dc2373c95f8f0728a220446a98f0f1d0e4aa441a8dc326da509488b93ad1ce949e6aca93752b3220aca9c880b21523c742d585a52ada20cc93c9405102e206caa9883507a63eec88e8f531dc2373c9a092bf102239ac40a95bf08f64aa441491ef1b860c549608f2528024d1ca289425104e573470c8f0f2b5e39d2aa9c81b1e3a55b42d29599105654e440590a924f2501495f881110664dd42d58e871db23c94aa987af2a9e2052743d599105654e440590a926ea3a1c23d95e2a4f320cc2d288172ada206c73595392b3220ac85493750b56172c2fd881d2b2a20549b8928f24f236e47a984e725263fbc965870307ba20a418a8f0ca597169457195390b9656544f0881523ea205c40e881b0b564dd4ab690a92b3220cc2fd8e6b26e24a3c93c8151105620d495e926f16b631348888db909ce466c2c28cbf101646bc64885a10b523c7465791c3259605a48fb52cb903e209c9578f191cde38cc9654db9a51e20d4a9c85cb103a17ec41985a5102e206cacc882b101642a49ba8db9253549e6415880b2b2a205441a8ef5102e39ac78e8fa1218a49e4408848508f64aa47438f0125321ebc7798ed9230a20a48bd8e73062a5362947c5a5102e39ac40d88332a72172c40e93712b2a20542fd95991056202c85493750b563c741e994571de64474adf8f5309ce20a418a93471e1a3fbc1cb92931f42386294dd16d223a5654735882b24be55cc6bc930b1aea20442c080e3233605448624db99e3a16ac2d2956d2b3220ac41993752a72202c854911d1db23bccaca88150b9620742fd8817103639ac2428db910224afc071916f20da4104862882722f644440a8929b10523b1441a92af251e45e498c857f0b06456a762c3d327fd3eee7798fbb102d3b661ee881705ea3bcc7ddcfbb1db23b12a9cd5991056)))) (q (q (q (ReplayFast.packedGroup 6 0x4fec41053499fee4d227dccfb9104141de1769076a9d31a54a7454458b9646a2774c8c523513fde2e991a8a08b20ac8229146a5d33bc49974e4f9032115c9048e96a0671dac81951ada8323f328f6d1ed235a20aa9b4c7a126d155ae755956b1c9d3d5e40e815125a5411682290129fe7204c2eb8ff29e9347d47a44e119c223d5a9ecc19710654926419881b2492064440f5249a49220cc40d93d925d21794aca881510f620cc9da8f0d062e206499a8ef51fee464c40588c5105634949e988271dd248a4a228315105206546c591910fa609542818f7327964284a2053d9901620249da93d92a5e20cc1cd881f25d2481440d9249105623140cb8d8b10320bd412a8ef5072a34949e753d9906621ec40d4d8b905256540cb8195102a20642308ef51b16140c8c852e9903620cc43d92e8a493206c4199249032e2062924d2491066202c41582771ea64f6440d8833076e34049248833101620ac13a8f531de60834413929f266a50bc7a98ef3249220cc405882b04ea083441388290c424f5c15082a9055a3bd413b881508b209b41398801276a0ed40c883b3032e207c8b08f4f1b1634ac6f287d323e150be405882b1a024ed4a1795d125fe209c924883304ea3bcc414862106824d741da8ef51066202c4158277102a09d4414924908b24d6c6c5881ea6bb209c3e987d126ba37e2680d42f2ba23bd4419880b105609dc40a82751052492422c826d04e620249da930d1e86016468090c5103e33cc0af91571eb609541b28d8aaba33bd4419880b10563d4c40488c5276a50d41568d2525723d0c680881f0bca5742680d0c529060564680542f9066202c4158277102a20249da926b285e206477a8ee9284a0ab47a193e510355096419880b105620249da942507663beaa12c277102a3bd49358ee9024e04949a0942510353bee9da8809101620ac4198277102a3bd49358ee904da09cc4008efb1e860c7419090b910353bee15482a11a5645841a0831d284a206a924c8332492207c0c8881aa49320cc405882b24923bac77a8efb2016204413a827710363b9c12a887b1b1549264198819032e206a77dc8331df6206c0cb88189df720cc405882b04ee205428188c52a21402e40880251ea620cc405882b118a20049da9435017602e405882a3055a402c0478efb1dea464440d900d01c64314924881f073651740ac91631a030d947ad5249906652fcae8c3b525d13bee419880b105620249da881902863bec06f83172ba20bd417683511eb649247ba8d01209e00fc8a952499066202c41582751f5e206a805c80b105602ec5ad82ad10220094419826d04e64edc13b89e1102a09d47b68cbf189e20244628801276a26bc8e295612016206454781431df6037c18b924905ea0bb41a88bad195e3d6c18e9389299e549ca4992a71ca6397c40f8b232b162934a9690c925f22a0c5339085219e29fc75f8af515e243b487190e721b2431c8dd912d15f6551c7d7881aa25b397c8e295612b162a0c8678af5149a394ca968a6714fe421475f8af121c64364863908f15da439486b950929e643e487994f91746545487b90f5032e2b82805d4352a214d6e0c88832aa2320cc40d8ef52a2206548c85511aa22206c0ca8832aa233bd47679511106a4d6c805946910354d6e40d887b1065461e40d8e5baa72396c41882f5230e204caca88150a0647d477a8e772bbe20ac9ad912d01c620449ec86fd0e0220cca3d8195248e3d22896d5391cb620c417a91871026565440a850323ea577c9ad912d1cee20ac68f881127b2514c37e8701282251ec9234d1f9cb620c44099595102a140ca9c82f5230e39dc41591e91052577c8a58d1f23ea3bd49cc8f490c3a4dcc0c7881ea7333bd44029247106620d47d2939929060654798881ea30f20c44099595102a140c8fa8ef51cd611f440d88112bbe038c8a59483103e4dcc8c391909cb7565440a8ef51066396c9358ee9102654e440d80e310224f647a98f0d1026565440a850323ea3bd443d81951b06464490292e89cb720cc4099595102a47d477a8e5b1e92065440d4e5b9026565440a8503101620ac72d946728fa1b3c36c86e7104e0be492d924d103e479c40d5467ab2a2054419880b1056204c2818e5b28ce200441a880923ea54e477a911b27223a2c248947110520c5440d8f0d240a54a40d99190a72320cc974887b1035396e4008835101620ac41988132b2a205428191f52a723bd4735881b218a396c40e92e929524dc40aa836506ce4e4272dc81b10f6565440a8813103639ac2818ef52906396ca5f881eaa73565440a95390a1620ac1f088329a7f079497055399066206ca9c8835276a3bd48ff553987a620ca77acef5106a54e41e98832aa7354e469f85cb103a17ec2d288172ada206c9ba92792b3220acaca91e91052205477a88350b563c748548f530e021bf441983151e1a4d1c1cb839b073242e4836881f233620449488e2f214243149b881551c32557470a50a9aa7234fc2e5881d0b4a205cab6937524f25664415959523d220a440a8ef5106a202c85485ab1e3a447489c8ef308ae4ffcadc4d3fa6ea49e4acc882b2b2a47a44148d3f27da0c544194d3f9dea20d41e98832a7db169440b956d10364dd493c9599105656548f48829102a3bd441a9539101642a42d58f1d268e4fb44138d3f284a) (ReplayFast.packedGroup 6 0x20344198fb5230e205c99c933d1cd64d244088ef5100a20d4aef9469103a504c1b894a9262a529c8ee533da67a47a47d58826a8d33ed487294c91056204c77a91f527ae51a4a359190a8d3065441953399f6a4394a64882b10263bd48fa93d70362464499c946910394ce6872881323ea3ed4a64882b27ae49547c79187102e4d244088805106a20cc40593b52bbe0dc499c93af294e209c9df933d1cd64c527dacfb5103143968728ef51032065c41950e5a1ca3ed440c50e5906643947fb88172a720bd4a64882b27ae3ba48c7900d23521f5ca2295df032247fc40f883526e6378cadf932f072a209c1268f3d1c2a3e9441450e5a99220ac9eb95111066205c0ca94c910564f5c8728ebd1066201440595df232239dc806852b10220644031881f1e6247e2872d3b507d243928fcc81d23f23ca273bd5df299220ac75e8805106639dc40f880b27ae4644798900d26e63cb48a54e77832220caa64c833299239dca12881720b6018c408852b032e206282dd4c924d6416c80683df1cee0954aef9037103a064440f85eb26e639fca5391dd02a6455281bd05b0bca064440f54c99cee416c80683df284a205c12a94c9032e064440c881f1dea17ac9b985e51cfe3cb6820881d294e0ba4796505ba0b63bd40cb8818a0b7416c0cb8818a0b7532473b8d2507be509440b82552bbe416c81b81951a76464468093d728b63bc4935852b0a5a1624408819100c645549ab911122f2380c731545ba66a509473b825529921e7ca2d93d51fa220044138835041a527281bc1951cee0f7c12a8e7f2082577c81b905b29923494a1288171a76464467987d31a024a24179945b22061544414948d0f164f1282dd4c91cee34941ef9425102e0954aef905b1cfe40dc9ec90971022018c174945b05be49ac93d9155032a207469d9191262a05544008d011c3220d4aba95b6a0b7065ca648e771a4a509440b82552bbe425c408806320b648ac74b923b1fa23bac9f8cfd5104d48ae778926b0a5a4554a4181952222207c679919122063404414935726b648ac731505b87be4f54aef8e7704aa509440b90971022018ca648d2520b64fc49ab81951a02464282dd4c924d6516a9f8c81d284a39dca6495df24f7410440b90971022018c692825505e6516c413927b22aa520c0ca93f12222464482d8e112882464aa12ce772bbe50949248f4aa84b20cc1ef9425103239dca6495df05ea4f94a458835032a3d640c8881ea7cb509440c8ef5299220cc40e946b032a3a12a12c19710653f4640b87711fa13af641593d71d7a439440c8197106556fe17982591cfd3af60ca88329fdf3fbc41951fba2c2204403180e323f543964108ef51d9d51ae41985e528d54ac69588ede9d633ac4872541ba8363af2728ceb11ca155ae758956a9c9f393c75e5595ab2a56fa6ebcdd71d794196aca9064ab97572c75e523ba4763af280dd01b1d7951dea3b8ebca98b531475e52eb9d624bac75e54fd9d6253f282cceb120b23af271eceb11c793cfe79f8ebcaa5b3ac4a964eab9d623aaaab0ceb12ac147ee8fd8ebca3d356548f44d199d6234627ffd5951ffd4d96aca9364a59b4b3475e52f9a5f23af295bd2b71d794c26aca9308a61756549855291ab2a4a42934d2691d7943a675890e8a12f425c75e4fd59faa3af27e9d5951fa53e1eaca8f869eff56547bf4cf39e7e3af27b2d5951ec93cf679e8ebc9bf31c1475e5173ab2a45ca9adc4611d794d763808ebcaba31bf475e4d2b8e063af28b0c4571d794f5e2858ebca85f142475e529f8a023af2680c5031d794f3e2428ebcaa5f11ec75e544189c23af2821c4e51d793cae26a8ebc9feb56547fa513bab2a44ea89cd595227143c640b80251ee94c8e75e8e6108c24c8a7a4cf6d299a20aa9bec82b10263dcc9be55a19fee56827c7cebd1f1e20647a4881b032a20ca7c7c81b032e20ca9fcc04127f14f4e41583e127a54436aca910d10553f864188fe1249320049244d49a406513c902881d221235247c7510d8d224432a69d5951d7a39ac85094d322e54f56aef93d51ced440e41583e1220539feaef83949d6356544f04ebdab2a2052872d4df29e22a0c8678af515e2438c86c90c7219243b487391b915d6439475e8eb09a77208477a8e849a47348c8ce5083a10634ec73f52b1903a173c9585095a0ee20427a4cf491041463e937918ea837133426a941b2129548eaca88151036398422b881100c60094a914eb59e324a52728ce5f23b6558487f8eab1ca22a0c8678af51d6a299c53f950115e2438c86c90c7219243b48738e4d211e2bb487290d72a122e9c8db94f32ad643c475a8e4d211e43d4795904315f956064158f6d189e56027b9cd131a2a016496a4de384860dbc1ca4fd1a4f645027f2c05f1fca4ae27f1cfe31fa244926e8c8311f5e37426e7d11d1b9e3b82924d2491069377e6ef8de320e136665d194629baf13a46eb52ffa5fe204a7a7d22b1e9d3cc6a228f30a06740cc4184f499dea3d227accf591041375e6eb8d98ab8315bcae04f299e5220c297fd2ff1055421e843882a9e9f3d3c40c4fdf9fbe204a9f8d3f1102d40ce4039032a6e34dc440d4f9384aa3e4a72cce591069362e0c8881aa9ff53fc4134f599dea3d62a5fd4bf10414ac66ef92b09e1b3c3441950c5a18a206aa41d4831035547ea8f882aa7f7)) (q (ReplayFast.packedGroup 6 0x527c414862110324d6c6c6919310623d4caba903f1cd6384c77b91731c9e48946ed8d7f1e2248827c3c19510653f3640c8ef5288a20a49ad881b256e3e3c4098fb51f9a39ac7c3882b293e51347ba8fb51f1e204c40c8ef526b639ac7c3882b293e206c07d8107106609b47329539298e05bc7de5445903651148ab9133032a20ca899c8191dea206c7c794c910623ed47678f3f286a20ac89982092a7234a28abc8191dea206c7c78813299220c47da808d22ae3cfc8818832a2af20cc0ca881aa88b206477a8f8f1f6a3f34a229157286a06cc767544590323bd47c78813103653244188fb50112511479f91031065511640d819510653f367c78fcd286a06cc7674fb590663ed441a83d328893ed67da88331fee205c77491a927a64f5cae554459f6a32fc419926f16b6511457e8ae3151a3fdc40b881d247e2974a6f94f115e63e148fa89af10264bcc8e29561149a299454290cf15de3e0c86e90c721124384873881b299232bc40c8ef5256e3ba48d49583102253148cb8d39265a29d453f950115d643e486f950929e62e9c8db8e6d2902209c5d68fd3103e2c8c94392f91e3253e487f93a11b322e74a968bd3176639345e7908f1d9243d487b8ec6a903206477a91f51dd23fdca22881d102e206c95b88331f6a560c4089197298a34e441a881324de00cca4091f7267a4b347f29533062a3d4c1cb8f0ca3ef205c4098033103653246578cbf106a20cc40e923f14ba26bc5718b5b151a20644158c4f1fa63db482c938923ee4bfc1a483432a660e5c78682a3284d520640b8813006620649968811103653246578cbf106a20cc40e923f14ba26bc5718b5b151a2ebca40882b189e3db47e9905927120be48fb8f75028208341a483432a6604147e591a11ce23a7a7e9c8330322206aa40c81910364f5c99e81911026205c019881d1032458440f85d91fea39ac862948102ea3dd27f2d3d710363f947e990c50bb23c9a69cc8191dea47d48d48ee91fee511440e881710364adc4198fb52b0620448cb94c5106a32fc9378b5b15fa2b8c546923f14ba537ca788af31f0a26bc40992f3238a55845268a65150a433c5778f8321ba431c84490e121ce53246578d391b16207c591928725f24ea478c90d729f2390487f8d9929e62e9ca968bd3236e3934736908f21ea43dc71f8bcf1d923b1c01982f1264e420c7a6882917b2342c0828f5d175e3a7c9eb933d1a5617647e94e9f95fa2a34a6f94f115e63e144d78813103a4bcc8e29561149a299454290cf15de3e0c86e90c71646435c40c92871c8253cca7c8d9917a6207c9d492f921fe54b4726908f21ea43dc71f8bcf1d922e8c83091c3106a20ac6278f6d1d3e4164ac0940f1c7643a45e18b951d32343c67494a125c24e8a7aecff7102e206c419932705e247d4409803306ca3bd495b9445103a0c4491e8f5d03b64b344158f63221244c47a290a0a59b20a469592cc9d8f20d44138bad274238ec8f18ec723c2435476e8e4b27863a8a76ecbad104e41848e188352712560436d8edcab07205c409881b004a018c862913102ea3dd27dac833288a3fdc40b881d23ea204c40d88191dea4adc77491a923da3ed49eb933d27a6403441a95831022018c86283d322c63ccc9918826a21b3d4c7864f33902e00947ba8177294e56d4a998e751e7a20a273ac1c91ce94c8e40c8ef5288a47d48d48ee91fee205c40d92b71f6a4cf441993d727a6204c9378b5b15c6207491f8a5d135e20d4a648caf2b06204403190c502aa05441e991632646092c799919325ee513c886558390663ba48d48fb527ae4f4c41a83d310323bd48b09197298a20cc7748ff7102e51148d48fb527ae4f4c99e91ed197e206ca648caf103a48fc95b8a5d23ea26bc4098ae324de2d6c5469163189a362c40f93650bb23c646d48da51fea53347359059221a43149c4944f2b063b72886cc4d197e20cc5468819103e41642ec9389227644347a98829062a3c328b1c835201a20cc40b8813103a206c43382a505563b2c797944f1e1a458c188830b06720cd48264fb5a3da20cc40d88191dea3fdc40b92b723ea204c77494451056094443388271f6a20448b0919728d235c474b9229231e4f4c2ec883522763fd476583d51ea6102420394d1290d3ed64198817103a204c012912f1ee935c6a17929f23ea204c4158251104e219c8f688331fee205ca2288191dea4584a6291971d2e51a42b6856524523c6494095c11ae23bcc4148fb5106a3b2c1ea939c9f6b20cc415827523ea204c1288827047e47b477a8ff7102e206c95b94c9288a207477492af2a720c54766951f1f7a3cbc85093e0a8d3362c40f53d390323bd48ff881aab9720ac419881b10323bd495b9445103a200493795cb1f1e204ca1a942f0bfa3b9c7b9881122c253148cb8e9727a654e488192ff10521884a34856d0aca48a49408d710daa504c89293cb1f6a444c698959ea827204c7a9826d29a655d2a34c8331b16207a9e9c8131056209c019944d04da4f4a7aac81b201a405c7aa80872189577e8b09290a67b3bd49eb918ea673065c0c881951032207c41085e51dea2084a228e849f6b20cc0ca88211d0a3fdc786928b868e0c44185834520994e8e4098ce327460a4494550e59e9e207a905d44f241537e66fc9106a993532441593d721ca204c8fa8f8f276a) (ReplayFast.packedGroup 6 0x4ed4786839916463db465f8caf0f3e4e241048fb516b6313c52d8a8d23b6340440989af2a3e4edc80993b915c63942680d1db276a3ebc41594c9102e374410492b7266a1e7c72f8351103220c441982751ef2207c9d492f9100220d4786839916463db465f8caf27123ed45ad8c4f1fee296c77a8a8d1a024cdca5f92551a464ee48a389ad15c639428a3d51f077a4cba691c8351056404c70a8d23228d476e40893b51f5e20aca6488171ba2082495b93350f3e397c1ab904106a220c441982751ef2207c97c91db2ac220649d48801106a3c341cc8fef164632bc65f906123863db49c48fb516b6313c7fb8a5b1dea2a34689836700de071c8169123104e204c4d6902320f241ec21d94bf24aa2b8c8628def0a4e44fc40e8afd21c65524521878b1a1605dc0878ff919ca4fe48ce4e5f9f6a2d6c95b9335299220c47d7882b1066205c6e882751ef22c8c5468819103e4ea472f90c914b64be48ed95611d662a0c8678af521da439c9da8f0d1fde32bc65f880120c2470c41a8f6d0f3e4e241048c4f1dea0efc7a0951f228e50d440989ad269252fc408881d15fa3e1486c90c72a0238b40378245104e2eb483c907b23762b8c86285891bde149c57792952a923e0c795878b1c0a43045ed8bc521fe47047558a64aa034adc99a93b51f5e20ac41994c9102e374413a8f0d075a3ed45ad88311ef22c8c5468819103e4ea472f8a5b25f2476cab08eb31506433c57a8209100220d41df951f10263bd47a09435297e2bf47c290d9218e20749a48811135a0eec1e090c921da439c1cc8fef195e32fc83091c31eda1e7c9c48c4f266e43fc7558a6514fe54045788f8321ae54245d391b7278238cc0788ae321c64a1c83894f92ac94f0699b88351eda4f045718e509f6b065441953b59f5e20ac1f088329f5f3ebc40b8ff710323bd479f881b032a20ca7d7c8312992206a95bc81b1ef2207c40d94c910624adc419880b1056206492488171f5e09d49da8809062a3c347f78f7914b632bc4008cbf271241848e188351f6a3bd47cc8fd5102626b48118ecd1f4a52e45ad94bf103a2bf484b901127e23a5a84bcecd212e204418a882b041209d440c926b0a5a438c6ef92c928720724730935b1ff1438e5918ae3151a20649d48e5f15e64be48ed95611d662a0c8678aef21c643648638f8321ae5424a79908921da439c5d391b71cda20444158f6d189e206c5268a65250e53e45d1951521ee43d48478e4d2a5a43fc81c93372ae24ee40378f2b205a43147ce8eb4a493532441892491cb53f5640c93a925f2206ca648831256e20246578801197e4e2441a880b10563db44198c4f276a2b8c7da8ef5151a3ebc84b827504120c544088f791e1a2c8c7f78399072e3e648c38a5b1faa464c74b856f24d614b476f90711c6a486470c9111218a409402e806f2a32209a888d4c9106244440a99204a433476cab08a4d14ca29fca808833243252e44138bad16b64e847584fd5a046204c40d94c910623bd47ea8827228a40947f9907b20f2207482190c50b0e4a527ccc81b299220c495b8801106a20cc405882b1f5e09d49da8809062a3c341cc8f791646206477a9097102208249d492f9195e32fc9c48f6d189e2b8c7da8a8d2492547c7cc8a5b07860ef40ca8b5b208a39849ad8fd91ff2404c9db81c92772352472891911a0226ba822c81b10323bd484b881100c6532441892b7100220d4419880b10563ebc13a93b5062a3c341cc820923263a5c2b7926b218a44448229205903a481495850459036018c862882b04ea547c145815510f63cbc70a81c720894ade40d94c910623ed440c8ef5256e3cfc0ca8832a56f4adc40b88191dea511440f881b1f1e204c84b881100c653244188fb51056527ca5288270ee239148d694191fd63c3c6fe856f23264d6c4149103106539164198ecd10363e3c40988191dea4adc40b90971022018ca649445103e391493591551f6a20aca4f94a5175a209c6278b2315c6422454693a91cbe2bcc8768a5b25f2476cab08eb31506433c57790e321b2436c4d78caf10624ce41f08195103a2bf45ad92a31eb2568497981551f06431c94f942f106a418487f957521ae46ec7b694872ad6542410490f329e620a45ec94f926b6378491a8d991bbe4e845e9952d173a3aec7268bb3211e2f3c87a90f71c76560465f91c29c8b206477a8817212e20447da8f8f102620aca4f94c910623a5c722935b28ee20a4419933904ea0f8440e9091289a0a1c41a81951eb1511640d8191106546b67c78813293e46b295bc81b256e207499c8832a56f206477a881b256e3e3c40994c910623ed4a229097102200940318d8d1dce4a2ca428f3f201a20ac7c994191fbe3bc47669155202e20cc1f08e58a5174a2c4194d8d90362064a2294c9106250d40d993faa88b206477a8fb5288a50d40d98ecea88b206ca6488311f6a206477a94451e7e20cc945c19510355116a2288191dea206c95b8f8f10664ce49458fb51032206c6c5881f032a3d62945c8131056206c41a83d51d963cbc955826d07324a2c786544590323bd440d92b71f1e204ca6488311f6a5114414935b232636347e68f0f006600944138811259a1884a62882b2a72527c7b98f871d9e4a7ca178833207e44949e5906f25164894786911310fe4a0440f503f9026204441392cd1056))) (q (q (ReplayFast.packedGroup 6 0x461c95b9335103e17ac41a90dd0f3a1e847c593271fe254dc797917b297620428bdc83126ca38bc3638e15214245ec1b392672b454c9e41880e506ca4c9c9f99077104e4eb440886db206645746e49364a1bb3fac9378b5b276a206440d92492672207491f8f8f135e461c97991c52ac229347fb8a5d14ca2b8c5468afd250e53e4591881f27524be487f952d1c9a423c87a90f71c7e562ca788af31f0a2a148678aef1f06437486390c921c2439c86b8e41174e46dca798ba328c64cf42f591fb1a563d6c5ed9539256e4cd4869c83504123d0c192832704ea403440e94c9195e32fc7c58f0d27120eec1df90d3265e4a0c5e28bc31e5e0bb4a0681ef216e442497081051f513d6e10491bb10324ed440d9249267a4f5c99c881d2a72461c95b933526b61e3c3388f431f164ae49b88f5b01ca0d94176940d1cea520c9f08e151022207c71793649a5746ec40c93b51036492499e93d724de2d6c77a933915fa2a3440e923f1f1e26bc8c392f3238a5584ac594f115c62bcc7c28a4d1fee29745328a85219e2bbc7c190dd218e432487090e7299232bc4189539256e4cd44148bd926b61e3c3c8878b1a5632fc7c592b922764dc476d8f431eb603941b282ed1f42520c9f09017103e2c8c9438f2f106a4e2497c93a90bb2435ca7c8e411eda43fc89e8ba328c653cc5d3952d17a646dc7268ebb1cda423c87a90f71c7e2f3c87e8e9d1d46315484590fb23c648f49b051e3951a20649d492f921fe54b4726908f21ea43dc9ad8827175a478c8748e3b27423d3c6c88e1a9db734ac779820d05660ac476d959f1dce4b5475c8737102218bcac49308a37720649da881b24924cf49eb9539256e4cd477a92032a224074414878f1e860abc786501da66a09d478651fb90324ed440d9249267a4f5c7f594c9106254e495b93351dea31348fd88270db63cf44148bdb203a46ec7aa92032a223d0c779910d223946ee648926f16b6206440d93b524924ce457e8a8d103a48fc7c789af230e4bcc8e295612b1653c45718af31f0a29347fb8a5d14ca2a148678aef1f06437486390c921c2439c5d691bb104e4cf49eb94c9195e4adc99a80e52a460bb4a068e751b16204440f8b23250e4be49d485eb26ca435ca7c8e4121fe20d48308da5270e2e8ca3194f32a5a3dac7148b9d17a639349818bb31d76423c8618bcf21ea418c87b93e71c8d3d5680e91fb104e206ca6488310db63cf44148bad10324ed4924933d201a4f5c7f58ef526722074a9c92b7266a3d5493580d501c63d6c4088f4322c23bcc703913d1ffe3b849ae8dd71fea54bc9348f2326853d5640c881b276a492499c881d1fe2532441886db1e7a2f6c4148c4d267a40347fb9539230e4adc99a8f7521e23d5440888352a6e5334786881d04f609bc96894b4a99b20648b093b5103649249eb8ff714ba2b8c9378b5b2672207491f918725e63e3c4d794c9195e2a3443f881f16464be49d493651b5236949c394cd1a3232fc9c4501da3f6209c40d94c910621b6c79e882910324ed4924933d201a4f5c7f58ff726722074a9c9187256e4cd43d0901d203640cc7708dcf1ea63bc43fb8dc51e1a20d4a53839b103e577c408802501c656d473a9532a3f720649da881b24924cf480693d71fd63fdc77a9339103a53244189539230e4adc99a82f9006656544149327287e47ec10392751e861e747f1944f240652d4a998ef1217245ec6a79188a4eb4ce440e95111eb60354a995595a76a0be462688191036492499e93d71dea4ce440e94c9106254e48c392b7266a1e3c6959595197e4ae477993711e8654447ad80e506ca3e8491e927527c2405c97b8834a4eb3fdc52e8ae324de2d6c9da88191036492499c881d247e3e3c4d794c9195e461c5468fa11b16405c6a5d05927113d6e70c8f5b1fe2352c93a8834aa230c748ff88349fc74cd43d08f0d1ea63ffa7f5c819276a206c9248f8f2a72461c77a8feb104e3f8c9eb95109fc720aca4f92fe9fd73fac4148fe310324ed49eb95109fd7206ca64883110323bd47f581951e7d3fae40c93b5103649248c38ef51056527ca648feb29fe065469d54ff90324ed4a9c881b24923e3ca6492ff10564adc9ad8ef11dea4ce440e8831230e4cd4806932f1f165134acf8f2f004a204431094ff1ea609ccaba93b31cd6207c8839412a9ff20649ad93cb29fe06448724f8b84da3e2a7f1c819276a206c92494c91dea4ce47c788312a72461c95b882b293e09d410491031fc647b48438fe1106a505c0d88f590322207a9dac81b276a3ebc41588171fee4adc99a88191dea532441888331f6a37447c793391f723a1440e949f25560834104927d104e20a4810878b1022018c8918fd11f260aa46fe8f0d289e567a7e8c8331ee64b54aba8f8ba89e3c32891c8191dea205c7fb94c9106240844088063293e20cc99c881d256e4cd41b382730492448c7c58fd1039a480c98a8ed51dbd4aae419882b255609cc1249124a55740347c788331fee4aac41a85eb0322207a955c81d10564aac9be930d25d23e4a6e8c833299220c49da8faf1056205c7fb92b7266a206477a879f1ba220041048275106a3c3472f835720823de4295902126924504413951f274a50fc17583c3077a35246924f7990324adc99a94c910623ebc4158833102e374413a8f79103e4ea497c8801106a) (ReplayFast.packedGroup 6 0x6448ff8b5b1e7e4fec40f88350f9a29749b28da91b4a3d2482c93890f425514ae3535ba56e3fac40d8ecd10324ed49249339103a3e3ca9c9187266a20ac9ad882904ea0824786951f1a6652e473d939b289a4284038815527c2046c092812726e23e847e254b9a56e4cd47f5881b10324ed4a9c882b26b620a413a8f0d230e0824a8f8d331d9a52e45ad8c4f197e2b8c77a92492672207491f8f8f135e53246578831286a527c43393fb231e3a0c8ff87cf0f9a29748069201106a3db48a383bd05161e8469190a124ce3d9c41381c5275a3fc48588f7502d23a029adc81b032220649da881b2492461c415935b01765324418943527f629745ad8ef5231e4adc3c78c4f197e2b8c99c881d247e3e3c4d78caf151a38da9adc819256e1e3c648935b189e20ac7f58cbf10362b8c6f58ecd276a3bd49249339103a48fc7c789af299232bc4189539230e4cd454692ff1a2234547b18f8b254a20d48d781950322470c5ad9485103e2974903905910223a6c7a78de523694bfe40c93b52a72206c9248f8f29924bfc41392b70f164d6c4158ef5267220744189187289a40c43b093a10cd6440c8f69442a74320649da9539103649247c794c925fe209c77a918726722074415935b256e1e2c81893a110621d84a268bad0f1e313c546923f135e4bcc8e295612b1653c47f58ae315e6432457e8f8521c232fc5268caf266a2f64acf8f0d032a06447f793b116b6207c86c90e725f24ea486391b921fe2a0ca9690cf14ce2bbc9438f8329f2435ca848ecf1fee1f3c52e944329663db49e585eb1fda4f42767cef51d9e3a147ac929f285e47f4a48559f90324ed4a9c881b24923e3ca6492ff104e20c477a918726722074415935b256e1e2c81887612b3e3fac8f8922123da36bc7b994130322207a8f8cf5310324ed4a9c881b24923e3ca6492ff104e461c77a9339103a20aca26802510221884418935b256e1e2c81887611bca3fac76687cf0f8647c4a598ef31bee3cbc02c93e1024a049c9b44f2f905609cc7a99339103a3e3c7979575261a385467192b9051a17f48c24feba76a206477a881b24924ce440e923f1f1e26bca648caf2a72461c95b9335151a3fac9378ff716b62b8c52e91fb1056313c730939325fe209c65f90f11ea609d4136827310525134acf94c10f1e1e2c81892d5106a4e247658f5720b143c665f8819276a54e440d92491f1e47eca64939325fe43c495b9335230e3bd499c881d1fd63fdc4158e6114ba2b8c9378b5b1e1a37ec77388290412440ca8f8e7b049234cc775944d214244240aa93711f4243147f88125024e3f167e292372bad3b9e7f78827189e20ac40e923f135e32bc41888190f1e1e443c58ee723da3db49578e1b20620e8c40f8d8f1ccd40c6a26959f004a40c479c4fed9d960e647974f6d951a20647b688349dcf3fbc4138c4f1056207491f89af151a20647738fed279634c4408959f0c423ce43b0911327a20f147b6cf6d0736352a6fdcdfb23f6313c4158feb1fee2974571926f16b64ed440c881b24924ce440e923f1f1e26bca648caf230e2a3465f95109bf74e4c8fd882b1032206c9da924926723e3ca9c9187256e4cd43c781911052207c10491030bd6547c7758ecb10694e4e8788819256e4cd49da9187103649247c78ef5267220747f58ff723f620ac7309539286a219c8c7900d272620a413a82092a3e37ec80e8f43289e1e243c68191103e17ac41a91470516404c85083671ece4dc40e281c71c32204471a90ee9bf747ec40c93b5230e20ac9c9882904ea54e4104951f1036492477a9435231e4adc99a92019e1a06441df9200a72720649da881b24923bd4a1a918f23f6313c4158feb1fee2974571926f16b64ce440e923f1f1e26bca648caf230e4adc546878f197e54460c88e37903e17ac41a93891eda4162878d1fb105620649da881b249254e495b93351dea43c4414878f1c6e50d48c792032a223c341568f429c6f4adc40c90f1105232fc3c78c9117b238dc99a93b5230e206ca6492491f1e3bd499c881d1fd63fdc8fd882b1cc2313c52e8ae324de2d6c65788312a724bfc4138bad27263c347a9826d04e65134acf80251022188479c92d51bf620d48f6937d063a511a96ac81d24923e3ca648831255e47b436a8f7325aa512ca69881f1eaf068c7ab4f39902220649048f392602543aa25c025102218849248f8f299220c47b992d51c2a39ac95c8e2f2896441c8b985fd241241943d68df0a98330fc952829f1ee54e4e9c9881d247e26bc97991c52ac229345328afd151a20641cf83a1072e513440f8b23250e20d4a60802525f253e471e881125d63dbc9e78df8a1e347ec415881910364ed49249339103a3e3ca9c9187256e4cd413a82092a3e43c4741943522063bac7868d1502aa354ca2690c5024a049c1ac4e8390324ed440d92492a724adc77a918f24064072878d1fb10324ed48c3882b04ea54e4104951f1036492495b93351dea01a402c9013106a3bac881943523fd3bae4158f2f1a663c32730ce6122c24d6c77588111052018c01280e321e20824a918e832a6644bc0828101224e33a469f51fb9fd63fdc40c881b276a492499c881d230e47ec8dd8d2b21ba4584a9188111fe252ea86ec81b032247ec7f58d2b04ea46ec40c93b51036492499e93d71fee4ce440e94c92a72)) (q (ReplayFast.packedGroup 4 0x5584526883127f62974532928729f22c8c9d492f921fe54b4726908f21ea43dc71f958b29e22bcc7c290d9218e432487090e729fa435ca848ba7236e3664a7985e91e7e1f343e78deb25224d94a74872b21a6570488a8789227a18dc9044e93a56e3fac6f5881b10324ed48c3953929923bd4924933926b64f5c99e900d1cd647fc0c8881f106a54dc99a8ecd24163d4c7168e930f564764a1f8827032a2d6c5718a8d15fa207491f8f8f135e4bcc8e29561149a20c49fd8a5d14ca4a1ca7c8b2327524be487f952d1c9a423c87a90f71c7e562ca788af31f0a436486390c921c2439ca7e90d72a122e9c8db8d9929e6179c79f87cd0f9e44ec9859139234a4d94a74941b0f42434a7a9c8351d9a20747a98e151c5e0df4a5394b52a463dfc7b255379cd620649da881b24924d6c99e900d27ae3fac7669339103a53244189539230e4adc0aa953727c2046408e80e322ca4d0440891bb240645847f14f53903a3d4c9ae95d12b6e577c70a815522ca4f82aefc81d1c5e0df4aef9095296939ae40c93b5103649249ad933d201a4f5c95b8feb1d9a3bd499c9539230e4cd4735806900b247a441491ff02d6482c9698834a6cb20648b08c4d26b64f5c95b8feb197e206c57193b51dea492499c881d247e3e3c4d794c9195e20c48c38a8d032a) (ReplayFast.packedGroup 3 0x206c9ad957710654d6e9ad8833032e206a9adc83326b63fac40d94c91062206477a81951e7e1f3c9da88291a56565479e8826a76b20649da881b24924d6c9eb8ef523fe20d4a9b94c910623fac0ca8f3f0f9e064440f93fb1cd64cf480692b71d9a4ce440e9539230e4cd49058f5304f650fcadb9077102245849b28e931eb62f6a83bc02501c641dca994e939d26206c0c8881f26b64f5c7bf8819276a461ca9c94c91dea492499c8feb256e4cf48068e6b23fe20d4a9b93351d9a482c7a9943f104e38b40ca8b5b15c62a3457e881d247e3e3c4d792f3238a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x1000000000000000101000000000000000020000000000002100000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000000000000101000000000000000020000000000002100000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x1000000000000000101000000000000000020000000000002100000000000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [56, 61, 113, 180, 188, 252] 0x1000000000000000101000000000000000020000000000002100000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ false
    have hv : Q7.OrbitH7.ext p d 30 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 90 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 61 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
