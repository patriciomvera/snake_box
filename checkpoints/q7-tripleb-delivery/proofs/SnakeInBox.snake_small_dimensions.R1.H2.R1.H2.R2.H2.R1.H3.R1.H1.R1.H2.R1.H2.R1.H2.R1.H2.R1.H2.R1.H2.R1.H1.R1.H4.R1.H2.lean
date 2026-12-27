import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1de33c4784f)) (.fork (leaf 0xd619c31843) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1ea1d439865) (leaf 0x133e604be))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xca58d240)) (leaf 0x1762d459833)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1be35c6789f)) (.fork (leaf 0x1d61ec3584b) (leaf 0x115623444))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1be35c678c7)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x128820)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ee35c698c7)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x133836))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1de3ac738af)) (.fork (leaf 0x102a03) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xd95ab248)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xde19c2782f) (leaf 0x124e42274))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xba56d236)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x6b056)) (.fork (leaf 0x1ae27c4c897) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xf25dd256)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 2 7 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a233448851)) (.fork (leaf 0xd219422825) (leaf 0x105603262))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1622b41882d)) (.fork (leaf 0x16a2a4528a3) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1da3ac728cd)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x140850))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xd1d9c336)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d639471863)) (.fork (leaf 0xfa1b43284d) (leaf 0x138840))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xb255d2b8)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x10d18f) (leaf 0x1478de))) (.fork (.fork (leaf 0xb215429845) (leaf 0xeadce252)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b634c6589b)) (.fork (leaf 0x1d21a433849) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x13224444809) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xdf5b736c)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1e61ec39863) (leaf 0x12c651278))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xc357f23c)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1322240c809)) (.fork (leaf 0x1b627c4d88b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x12e8ac)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(prev h 9 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 0 5 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a233c668c9)) (.fork (leaf 0x103163) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x7e0dc17827)) (.fork (leaf 0x1c22844f891) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ea1d432855) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xca15426845) (leaf 0xce595242)) (leaf 0x17a2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x2023846c8d1)) (.fork (leaf 0xda1ac3282d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1be36c6b8d3)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x19e27c4788b) (leaf 0x14d693524))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe75c738c)) (leaf 0x17e2dc5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f23646b8c9)) (.fork (leaf 0xd219c32829) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023fc4087f)) (.fork (leaf 0x1131a7) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1de33c5786f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xdc5b1360)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1de39c63867)) (.fork (leaf 0xf61dc3a873) (leaf 0x128649276))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xbf57723a)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x640a813024043084)) (.fork (leaf 0x1422644b889) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x109159) (leaf 0x12d82a)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 8 5 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 4 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(pinD h 20 0 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b635c698c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x10960b264))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x20230440841)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1da394668ad)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xb212422809) (leaf 0xd5da4246)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e63ac718a3)) (.fork (leaf 0xe21bc2782f) (leaf 0x1398c2))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xb6565234)) (leaf 0x17e2bc5588f))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x4e01c)) (.fork (leaf 0x16224446889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xee5d53a8)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1d61b435863) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1da3ac568ab)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x19623445883) (leaf 0x144858))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xe2dbe24e)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1e23a4728c9)) (.fork (leaf 0xf21d439865) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xc6d8623e)) (leaf 0x1101b1))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xde13c1780f)) (.fork (leaf 0x17e2844f897) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xce19431823) (leaf 0xfcdf23e2)) (leaf 0x1ba3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 17 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 6 4 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1c61cc33863) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x7a0d416825)) (.fork (leaf 0x1822844f899) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1d638c6586b)) (.fork (leaf 0xf21d42a835) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xca15422843) (leaf 0x121812)) (leaf 0x1762dc59833)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1fe37c6789f)) (.fork (leaf 0xe21b43584d) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1da3ac668cb)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x112a23)) (.fork (leaf 0x15e27c4888f) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe65c5388)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xf61cc35863)) (.fork (leaf 0x1ce2bc53827) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1de3ac678af)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xdb5af24a)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1de1bc2782f) (leaf 0x126645274))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xbd5732e4)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x79072)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xf45e1258)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(prev h 3 6 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ae35469893)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x106e06262))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1da3ac5686d)) (.fork (leaf 0x10c177) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xa212423809) (leaf 0x123896)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d639c718c3)) (.fork (leaf 0xfa1b42682d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xb4561234)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x5)) (.fork (leaf 0x14224447889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xea15429815) (leaf 0xecdd2254)) (leaf 0x1111c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf21a432849) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1de39c578a7)) (.fork (leaf 0x1d62bc568ab) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x19226444809) (leaf 0x145e84286))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xe0dba24c)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1d239c728a9)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13d84a))) (.fork (.fork (leaf 0x10813f) (leaf 0xc4d82302)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xba1340e80d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xfbdf025c)) (leaf 0x1d633c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 17 3 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 21 5 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1a233c66851)) (.fork (leaf 0x1ca1d432863) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1c629451883) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xfe1dc39867) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x122894)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1ce394718a3)) (.fork (leaf 0x1da1b43584d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1de3ac738e3)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023f46e8bd)) (.fork (leaf 0x19e27c4780f) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1298a2)) (leaf 0x1141bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b235c4c859)) (.fork (leaf 0x1d21c434867) (leaf 0x1348b8))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1d22a453889) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1161ef)) (.fork (leaf 0x18622c41803) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xdd5b3364)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xee1cc31853) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xc157b2f4)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x12620c09803)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x160eba296))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xf85e925a)) (leaf 0x1d636c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 16 1 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 12 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e636c698c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xde19c27847)) (.fork (leaf 0x16e2bc548a7) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e23bc758af)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xd216424809) (leaf 0x124898)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfe1bc3584f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xb8569236)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x5b036)) (.fork (leaf 0x340580a012223846010) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf05d9256)) (leaf 0x1ae33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1d61bc35863) (leaf 0x114621440))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x17a2ec5a8b3)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x15a2444688b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xe3dc024e)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f23a472869)) (.fork (leaf 0xfa1d439855) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xc8589310)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xea1541a815)) (.fork (leaf 0x17e27c4781f) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xd619431823) (leaf 0xfedf625e)) (leaf 0x1da3746684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 2 3 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xe619c31843) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x760d419823) (leaf 0x13e26c0f81b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1ea1d439835) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xcb58f240)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1d61ac2582b) (leaf 0x1368bc))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1ee39c6b8c7)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ee39c5b877)) (.fork (leaf 0x11218d) (leaf 0x14585a))) (.fork (.fork (leaf 0xc214427849) (leaf 0xe5dc4250)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10c611266))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xd219c32863)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x10c17b) (leaf 0x142854))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x12581a)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1d239c718c7)) (.fork (leaf 0x1de1bc3382f) (leaf 0x125643484))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xbc5712e0)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x72064)) (.fork (leaf 0x16e27c4b893) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12c8a8)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 3 4 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ae354698c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x105e04406))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x720dc1a833)) (.fork (leaf 0x16a2b4528a3) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x108177) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x107147) (leaf 0xd2d9e33a)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e6394718a3)) (.fork (leaf 0xda1942682d) (leaf 0x11de34270))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xb355f2bc)) (leaf 0x17e2c45788f))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x2023e460881)) (.fork (leaf 0x11518f) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x12a824)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c23746d8d5)) (.fork (leaf 0xe21a432849) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1762bc568ab) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ea3cc72875)) (.fork (leaf 0x19224444809) (leaf 0x145683286))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xe05b924c)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12d653278))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0xc3d802fe)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x19222424809)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xfb5ef25c)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(prev h 9 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e2344678cd)) (.fork (leaf 0xd219431825) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xee19c1b827)) (.fork (leaf 0x1822844f821) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xf21dc39867) (leaf 0x13766727e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xcf597242)) (leaf 0x17e2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1e639c728e3)) (.fork (leaf 0xfa1b43582d) (leaf 0x1378be))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1d239c728e3)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x110a1f)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1468dc))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe7dc838e)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1f23646b899)) (.fork (leaf 0xe21a433849) (leaf 0x10e615428))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1622a453889) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1101ef)) (.fork (leaf 0x12622c41803) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xdcdb2362)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xf61dc39853) (leaf 0x12964b276))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xc05792f0)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722844c889) (leaf 0x14b866))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xf75e725a)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 8 7 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(prev h 12 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b635c69893)) (.fork (leaf 0x1ce1bc33863) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xda19426845)) (.fork (leaf 0x16e2a4538a3) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e23bc758e7)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13be704de))) (.fork (.fork (leaf 0xb214424809) (leaf 0xd65a5348)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1da39471865)) (.fork (leaf 0xde1ac3382f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x11b806)) (leaf 0x1de2bc5582f))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x5602c)) (.fork (leaf 0x1a228448889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12b826)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1d61ec3686b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1de3ac578ab)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x19623c45883) (leaf 0x148689288))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xe35bf24e)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1e23a472869)) (.fork (leaf 0xf21d439835) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xc758730c)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x7a0d40e815)) (.fork (leaf 0x13e26c4b88f) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x12f8ae)) (leaf 0x1da3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe61ac31823) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x15a29416825)) (.fork (leaf 0x14227c4c821) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xfa1d42a835) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xca13424845) (leaf 0xcd593242)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x2023846e8d9)) (.fork (leaf 0xfa1b435865) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1b235c6a8d3)) (leaf 0x1da2c45688d))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023e47a8d9)) (.fork (leaf 0x19e2bc4888f) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xe214427811) (leaf 0xe6dc638a)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1c23646b899)) (.fork (leaf 0xf21a433865) (leaf 0x10d613424))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023e440879)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1de39c678af)) (.fork (leaf 0x1021fc3d83f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xdbdb035e)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1021c434831) (leaf 0x13b846))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x11d80a)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x610a212422843084)) (.fork (leaf 0x1ae27c4b817) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xf55e3258)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 8 3 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(prev h 12 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 19 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xf61cc1d833)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1021e43b839) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xd212423809) (leaf 0xd4da2246)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d639c71863)) (.fork (leaf 0xe21bc3384f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xb5563234)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x7)) (.fork (leaf 0x1a224447889) (leaf 0x1488e0))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xeddd4254)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1d21a432829) (leaf 0x13583a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1622bc568ab)) (.fork (leaf 0x1762b4558a3) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23d4728b5)) (.fork (leaf 0x11e23445883) (leaf 0x146685286))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x12789e)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1d239c64869)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x11f88e)) (leaf 0x3603c0600b115c2a048030))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x14227c4d897) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xfc5f13e0)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(pinD h 6 1 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1a233c48851)) (.fork (leaf 0x1ca19431825) (leaf 0x131832))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0xde1ac1782b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e23b4758ad)) (.fork (leaf 0xee1cc33837) (leaf 0x13866927e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xd159b244)) (leaf 0x1ee2fc5b837)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d6394718c3)) (.fork (leaf 0xe21b43282d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xb155b2b4)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe615429843) (leaf 0xe9dcc252)) (leaf 0x2023045e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f23646a899)) (.fork (leaf 0xf21a433829) (leaf 0x110619268))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1d22c454889) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x2023c4768b1)) (.fork (leaf 0x18624c41803) (leaf 0x1438d6))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xdedb624c)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xf61cc31853) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x11e88c)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x18620c21803)) (.fork (leaf 0x1b627c4d893) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xf95eb25a)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 9 4 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 0 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 16 4 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 13 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b235c698c7)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xf61cc3583b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xd85a9248)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1de1bc3584f) (leaf 0x13a844))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xb956b236)) (leaf 0x1de2bc5382f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x6704e)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xf15db256)) (leaf 0x38c398670c818e30843046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1be36c6789f)) (.fork (leaf 0x1d61ac3184b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1da394668c5)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x19a2b44688b) (leaf 0x14968b288))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe45c124e)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d239454869)) (.fork (leaf 0xea1cc32855) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x120890)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x13e25c0f817)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x168eca592))) (.fork (.fork (leaf 0xe619431823) (leaf 0xff5f725e)) (leaf 0x1de33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 2 5 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 18 5 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 22 5 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xd619c31823) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1da3ac5586b)) (.fork (leaf 0xea1cc2a835) (leaf 0x13466127c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xcad8e240)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1be35c6785f)) (.fork (leaf 0x1d61ec3582b) (leaf 0x13683c))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1de39c678c7)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ee39c6b877)) (.fork (leaf 0x10f18d) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1288a0)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ee35c69897)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1338b6))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x20238440861)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1de3ac7386f)) (.fork (leaf 0x104a07) (leaf 0x13f677282))) (.fork (.fork (leaf 0xd613425843) (leaf 0xd9dac248)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1de1bc3384f) (leaf 0x125643274))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xbbd702de)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x6d05a)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14a864))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12c828)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 3 3 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ca19422825) (leaf 0x105e04262))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1da3ac728ad)) (.fork (leaf 0x106a0b) (leaf 0x1408d0))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xd259d338)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e6394718c3)) (.fork (leaf 0xfa1b43282d) (leaf 0x1388c0))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xb2d5e2ba)) (leaf 0x1de2c4578a7))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x2023fc60881)) (.fork (leaf 0x11018f) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xb215429815) (leaf 0xeb5cf252)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1d21a433829) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1da394568a5)) (.fork (leaf 0x15e2b4558a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15224444809) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xdfdb824c)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1e23a4738e5)) (.fork (leaf 0xf61cc29833) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xc357f2fc)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x15222414809)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xfadee25c)) (leaf 0x1d636c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(prev h 9 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(prev h 0 6 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1c2344678cd)) (.fork (leaf 0x10a163) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x760dc19813) (leaf 0xde19c17827)) (.fork (leaf 0x14227c48821) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ea1d432835) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xced96242)) (leaf 0x17a2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1d639c728e3)) (.fork (leaf 0xfa1b43584d) (leaf 0x13783e))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ee3cc6b8d3)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x10ea1b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14685c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe7dc8250)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1b235c64859)) (.fork (leaf 0x1d21a433865) (leaf 0x10e615266))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1da3345688d)) (.fork (leaf 0x1161a7) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x2022043f861) (leaf 0x14267d284))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xdcdb224a)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1de39c53867)) (.fork (leaf 0x1e61ec3a873) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xbfd782ee)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1722644b889) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x12d8aa)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 8 6 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 12 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 4 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ce1dc34867) (leaf 0x10960b414))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xba15426845)) (.fork (leaf 0x1ca2b452825) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1da3945686d)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13be70280))) (.fork (.fork (leaf 0xd212422809) (leaf 0xd5da4346)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e63ac71863)) (.fork (leaf 0xde1ac3384f) (leaf 0x12163b272))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xb6d66234)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x4f01e)) (.fork (leaf 0x16228448889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xeedd63aa)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c237c6d89f)) (.fork (leaf 0xf61b43582b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x17e2ec578ab)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f23dc738d7)) (.fork (leaf 0x15623c45883) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xe2dbe37a)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1e23a4728a9)) (.fork (leaf 0xf21d439855) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xc758723e)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x420740c815)) (.fork (leaf 0x1be2844f81f) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x12f82e)) (leaf 0x1ba3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe61ac31843) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xda19416825)) (.fork (leaf 0x1c22844f899) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1d632c5586b)) (.fork (leaf 0xfa1d432855) (leaf 0x13f84e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x121892)) (leaf 0x17a2d459835)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x116a2b)) (.fork (leaf 0xe21b43582d) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1de3ac678cb)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x19e27c4888f) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe6dc6250)) (leaf 0x17e2ec4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1c23646b8c9)) (.fork (leaf 0xe21a433865) (leaf 0x10d613266))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023c440871)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1021fc3d85f) (leaf 0x14167b284))) (.fork (.fork (leaf 0xda13425845) (leaf 0xdbdb024a)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1de3a473867)) (.fork (leaf 0x108a0f) (leaf 0x126e46274))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xbdd742e6)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x2102202402803004)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xf4de2258)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 3 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1b6354698c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0x107607262))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xee1cc1b833)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1021e43b859) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xb212423809) (leaf 0xd45a1246)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d639c718a3)) (.fork (leaf 0x1da1b42682d) (leaf 0x11f637270))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xb4d62234)) (leaf 0x1de2c45788f))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x85)) (.fork (leaf 0x16224447889) (leaf 0x148860))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xed5d3254)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1d21a432849) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x15e2b45582b) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1922a444809) (leaf 0x145e84506))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x12781e)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1d239c72869)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x10b13f) (leaf 0x11f80e)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xda1341680d)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xfbdf03de)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 10 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 21 5 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a233c64851)) (.fork (leaf 0xca18c22825) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x7e0ec1782b)) (.fork (leaf 0x15629c51883) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e23b4758cd)) (.fork (leaf 0xfe1dc39837) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xd0d9a244)) (leaf 0x17e2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e63ac728e3)) (.fork (leaf 0xe21b43284d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xb0d5a2b2)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x19e2bc4780f) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xe95cb252)) (leaf 0x2023045f8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1c23646a899)) (.fork (leaf 0xf21a433849) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1be35c4f897)) (.fork (leaf 0x1722c454889) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023c4778b1)) (.fork (leaf 0x14624c41803) (leaf 0x143856))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x12689c)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xee1cc29833) (leaf 0x13c848))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x11e80c)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x14620c11803)) (.fork (leaf 0x17627c4d893) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xf8dea25a)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 9 3 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 0 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 16 3 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e636c69893)) (.fork (leaf 0x1ce1dc33847) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xa213c2684b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1e23bc738cf)) (.fork (leaf 0xfe1ec3983b) (leaf 0x13de74282))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xd7da8248)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xde1ac2782f) (leaf 0x12363f272))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xb8d6a236)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x5d03a)) (.fork (leaf 0x16625c49883) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xf0dda256)) (leaf 0x1ce35c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1d61ec3786b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x17e2ec5b8b3)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x19a2444688b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe3dc037e)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1d239464869)) (.fork (leaf 0xfa1d439835) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x120810)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xe619431843) (leaf 0xfedf63ea)) (leaf 0x1ba3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 2 4 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe619c31823) (leaf 0x130830))) (.fork (.fork (leaf 0x760d419813) (leaf 0x14227c1081f)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1de3ac5586b)) (.fork (leaf 0xf21d432855) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xca13422843) (leaf 0xcbd9031e)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1a233c668cb)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x13e2444788b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xe214427849) (leaf 0xe65c5250)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b235c6a899)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xee1cc33863)) (.fork (leaf 0x16e2bc53827) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1021f43d86d) (leaf 0x1428d4))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x12589a)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1de3a4738c7)) (.fork (leaf 0xfe1bc2782f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xbcd722e2)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x73066)) (.fork (leaf 0x1ae27c4b893) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xf3de0258)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 3 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x106605262))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1da3ac668ad)) (.fork (leaf 0x10a177) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x123816)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1da1b43284d) (leaf 0x11e635270))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x11a804)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x20238460881)) (.fork (leaf 0x12223c46889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x12a8a4)) (leaf 0x388350660c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1c23746d8cd)) (.fork (leaf 0xe21a432829) (leaf 0x11161b434))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x17e2dc578a7)) (.fork (leaf 0x15e2b45588b) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x15226444809) (leaf 0x145683504))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xe05b9370)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1d239c728c9)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12de54278))) (.fork (.fork (leaf 0x10413f) (leaf 0xc4581300)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14c868))) (.fork (.fork (leaf 0x10aa13) (leaf 0xfb5ef3dc)) (leaf 0x1d633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 21 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a233c66891)) (.fork (leaf 0xda19431825) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x620bc1682b)) (.fork (leaf 0x1c22844f821) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xf21dc39837) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x122814)) (leaf 0x1ee2fc5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ce394718c3)) (.fork (leaf 0xda1ac2682d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1da3ac728e3)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x2023f47a8dd)) (.fork (leaf 0x15e27c4780f) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x129822)) (leaf 0x37c3f8600bf16c2b84f03e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1f23646b859)) (.fork (leaf 0xe21a433829) (leaf 0x134838))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1de33c5788f)) (.fork (leaf 0x1722a453889) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x114a27)) (.fork (leaf 0x14622c41803) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xdd5b324a)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xf61dc39833) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xc0d7a2f2)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x11620c05803)) (.fork (leaf 0x1b22844c889) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xf7de825a)) (leaf 0x1d6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 12 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b635c69853)) (.fork (leaf 0x1ce19c31847) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xea1942a845)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e23bc758cf)) (.fork (leaf 0xfa1ec3583b) (leaf 0x141852))) (.fork (.fork (leaf 0xd214424809) (leaf 0x124818)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1de1bc35867) (leaf 0x12263d272))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xb7d68236)) (leaf 0x1de2fc578a7))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x5702e)) (.fork (leaf 0x1a22c448889) (leaf 0x149862))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12b8a6)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1d61b43582b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1722dc5a8b3)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x148689510))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xe35bf37c)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1f23a4728a9)) (.fork (leaf 0xfa1d439865) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xc611421803) (leaf 0xc7d8830e)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xba1540e815)) (.fork (leaf 0x13e26c4b81f) (leaf 0x14d86a))) (.fork (.fork (leaf 0xd619431843) (leaf 0xfe5f525e)) (leaf 0x1ba3346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 2 2 (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 14 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xe60d419813) (leaf 0xea1941a825)) (.fork (leaf 0x1822844f891) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xea1942a835) (leaf 0x13666527e))) (.fork (.fork (leaf 0xca15424845) (leaf 0xcdd94242)) (leaf 0x17a2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x2023846e8a1)) (.fork (leaf 0xda1ac3284d) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ba36c6a8d3)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2023e4748d9)) (.fork (leaf 0x15e27c4788b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xe75c7250)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1c23646b859)) (.fork (leaf 0xd219c32849) (leaf 0x10de14266))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023f44087d)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1de39c6786f)) (.fork (leaf 0x1021fc3b83f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xdc5b124a)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1de39c638a7)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x11d88a)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x2402803004003004)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x102159) (leaf 0xf5de4258)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 8 4 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 12 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b635469893)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1021e42c839) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xa212422809) (leaf 0xd55a3246)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e63ac718c3)) (.fork (leaf 0xe21bc3382f) (leaf 0x139842))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xb5d64234)) (leaf 0x1de2c45782f))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x87)) (.fork (leaf 0x14224446889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xea15422815) (leaf 0xee5d5254)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1d62b4558a3) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x13623445883) (leaf 0x146685508))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xe25bd24e)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1d239c54869)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xc658523e)) (leaf 0x10e1b1))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x14227c4d81f) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xce19431843) (leaf 0xfcdf225c)) (leaf 0x1d636c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 1 5 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 17 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 6 3 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 21 7 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a233464851)) (.fork (leaf 0xea1a432825) (leaf 0x1318b2))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xf61ac1d82b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xd1d9c244)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d6394718a3)) (.fork (leaf 0xe21b42682d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xb1d5c2b6)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023fc778bf)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x14785e))) (.fork (.fork (leaf 0xe615429813) (leaf 0xea5cd252)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1d21e434867) (leaf 0x110619430))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1d22e454889) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x2023c4748d1)) (.fork (leaf 0x18628c41803) (leaf 0x144681286))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xdf5b724c)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xf61cc31833) (leaf 0x12be50278))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xc2d7e23c)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x12222408809)) (.fork (leaf 0x17627c4d88b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x12e82c)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 9 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 0 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 16 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 13 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1a233c2884f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1de3ac738cf)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x13e675282))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xd8daa248)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfe1bc3384f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xb9d6c236)) (leaf 0x1de2fc5788f))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x6a054)) (.fork (leaf 0x16e27c4c897) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xf1ddc256)) (leaf 0x1151c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1d61ac3182b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ea3946a8c5)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x19a2b44888d) (leaf 0x14968b514))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe45c1380)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1de3b47586b)) (.fork (leaf 0xea1cc32835) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc9d8c240)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x4207c0e81b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xff5f73ec)) (leaf 0x19e31c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 2 6 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 18 6 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 22 5 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f4c5e750339fa62f32818cfd3179540be7e98bc8a05b3f4c5e34fc59f8a2f02815cfc5177d40a67e28bbca04f3f145dd50259f8a2ee27dbcfb71745408e7db8ba0a0433edc5cf501f9f6e2e7280ecfb71735406e7e18b40a0333f0c59f50179f862cf280acfc31675404e7e78b1e9f933f2458750119f922c327e5cfcb16013efe7e58afe9fab2bc47ea8fbf15c5403e7ea8adea01b26bc3de500b935e193a804c9af0b3d401e4d7859ca00b26ac2c05003935a0c8a800c9a902813ffe43689c29ffb0c543d289c49ff71edc46a4ff99066270a7fbc9b70da2295c3674ff5936201040644ff38c761b3a7f8c6d50c561a6a7f7c60f0c2227527f6c9c50f46239c45e4feb8f46239c3e64fe981fa26ca7f3cccd199e3f963dd89c09fc732bc7cf8cb09fc307444db4fdf93720b5416c89b70c8a1c827eec941127e26dc02889bc9fb701f40394fd9915e22c47c94fbb86b23a6c1b04fb58b9a27027dbcb971f3a2e627e2cbb5176e3f067e086470c9226e40b089c69f8326dc0ae815f1372192c4e34fbd974a28345d34fb997a22f4c7e3c18b032e26d433589b69fa72f0c7d28bc49f9b2dac06b8b6c9faf3f5c5be8b6b16da3f347eb8fd11f862df47e98b3116822d4c7eb8b7f16b62d927e6cb45140a2d1a7e9cb6d16d62c9c4fe8b289faf3f5c7e98fc316863f4459a8fcd164a3f2458a8fc71f723ef47e08fc51f6e3ed47368e6b15493ed67da8ab29f6f3edc5604fc59f8a2b2a7e0cfc115b13ef67de8ae89f733ee457c4fc79f8e2c1a7e9cfc31fa23f3c7e48fcb16ae2d645a28b4716822cc45998b2716522c845878b011fa63efc7dd8ae115c62b745688f2b159d3f4e5788aeb15da03a47e94fd796b62da27eacfd5159a3e645674fd59f762b427e9c5f513653f0e59b8fa316713f467e78fcd16453f3e7e78fd11f863efc7dd8af315ea2bb45708ae315ba2b447948ace9fa33f2c5814fcf9f922c427e6cfcd1f963f1c5824fcd9f922c4a7e5cafb1f422bf27e4cb091f362c2a7e3cfb91f862bda7dccfbd1f722b9a7decfc11f7a2b5a7e0cfc51f822b227e2cfc51f8e39ac7348aa29f8f3ed45584fc59f6e2afa7e1cfb91f7e2b927dccfbd1f722b527decfc11f7a2b1a7e0cfc11f8639a47338aa09f873ed45574fc19f6e2af27dfcfb91f762b4a7dccfbd1f722b127decfbd1f7e399c7328a9e9f7f3ed45564fbd9f6e2aea7ddcfb915863eec7de8e631cc22a6a7decfb515513eee7db8ab69f733ee47dd8e651cc62a727ddcfb515553ee655c8fb7935a2ad27dac9a9154d3ece0048a5100153ec60048a4f00153ebe0048a4d00153eb60048a4b00153eae0048a4300153ea60048a3100153e9e00289e5000d3e9600289e3000d3e8e00289e1000d3e8600289df000d3e7e00089dd00053e7600089db00053e6e00089d900053e6600089d700053e5e4d789ab13a13e564d689a9139d3e4e4d589af13993e464d489ad13953e3e00589a700113e3600589a500113e2e00589a300113e264cf800a9f0f26740054f859332002a7c1c99700153e064c7800a9eff26340054f7d9316002a7bdc95f00153de64ae800a9eef256c0054f759122002a7b9c88f00153dc6446800a9edf1f2c0034f6d8f92001a7b5c7c7000d3da63e280069ecf1f0c0034f658f82001a7b1c79f00053d863ce800a9ebf1e6c0054f5d8cbe001a7adc65d000d3d6632d80069eaf19640034f558cae001a7a9c655000d3d4630d80029e9f18640014f4d8bae001a7a5c5d5000d3d262e980069e8f17440034f458b76000a7a1c5b7000d3d062da80069e7f16cc0034f3d8b62001a79dc5af000d3ce62d680069e6f16ac0034f358b52001a799c5a7000d3cc62ba80029e5f15cc0014f2d8ae2000a795c56f00053ca62b680029e4f001c2b580049e4b001c2b480049e47001c2b380049e43001c2b280049e3f001c2b180049e3b001c2b080049e37000c2af80009e33000c2ae80009e2f000c2ad80009e2b000c2ac80009e27000c2ab80009e23000c2aa80009e1f00242a9800a9e1b153c0044f0b8a9a0022784c54b00113c1e2a380089e0b14bc0044f038a5a0022780c52b00113bfe26680089dfb0ce40024efb866e001277cc33500093bde19980049deb0cc40024ef3865e0012778c32d00093bbe19580049ddb0ca40024eeb864e0012774c2fd00013b9e17d80009dcb0be40004ee385ee0002770c2f500013b7e17880089dbb0bbc0044edb82ea001276cc17300093b5e0b880049dab05bc0024ed382da0012768c16b00093b3e0b480049d9b059c0024ecb82ca0012764c16300093b1e09280009d8b048c0004ec382420002760c11f00013afe08e80009d7b02b40024ebb8156001275cc0a900093ade05380049d6b02940024eb381460012758c0a100093abe04f80049d5b02740024eab81360012754c07100013a9e03780009d4b01b40004ea380d60002750c06700093a7e03280049d3b018c0024e9b80c2001274cc05f00093a5e02e80049d2b016c0024e9380b20012748c02d00013a3e01580009d1b00a40004e8b804e0002744c02500013a1e0028023000d3a160028021000d3a0e002801f000d3a06002801d000d39fe002801b000d39f60028019000d39ee0008017000539e60008015000539de0008013000539d60008011000539ce000800f000539c6000800d0005) (ReplayFast.packedGroup 6 0x3f0c5c98b81172a2d145ad8fcd168a2e0458b80c313613f3658f8b331f9a2d1c5a28b8317022c9c59480d50bda26ca7e6cb41165e2cfc5aa8b651f9a2de280cd019169e2d6c5b1501b96b6406c5b28b7b1fae2e527decfb917b946965f88bef234a2f7c7de8be0a34b408c5d7902b20663f2e7dc8bdaa047408c7e58fc916f6469480d8b669f972e447e48b7516d62db45c78b83140e2e027e4d1a516b62d8a8d4d0171695469680b901916a1405e80b91a523523f247e591a71fa946a67f38b1ca34b465459651a7a34e46944d98aeb0b322bb28d3c9bd234e46944d98aed0b2e2baa8d3c9b715da015c57551a595d6446457651a399423ea465151a199b63e9c66e5167938633a43f78ceaa223270c6d091111b3d45de8bb9167138a380c4998e04a2ef26d470184ab1c09459e70184a71c0943068608e2f22ce38b2860c9c5218238bc8bb8e2ca18343044e450139c9e3ec4728519f9cae3ecc72c501ba0322d5480d91951fa22cc280cd019233e3f9c809519fa32a2cba7f3cb171362022458c4fb997a23ee44dd868b17a546764e0919d199e33347f38321138d46764de8ccd0f72333a8cdc245137146664db81e3008a419a8cbcc5704ea31628cacb27210a2ca2765c9b703a23b2c0ea51939f2e3e8c7ca51919392258c37c8960a31f18ec366518d8e621cbc82d518b922a2a2c487518991161efa7a1cde708b237a28c1c9b70d96460c7a18f96a30f271445e8a7f117d46168c087412149460e4db91231ea61b2a8c0c7430e8e416a8bfc39b07263e528bec9b70f1a18fc891517b849e26e28bcc90f14ea245a8bbc50122eb459c4e2517389d627228b8c9b30bc645be3c185faa2db26d40c48497038145ae44e889f1f2545a634b89b49f8f3f1c33a89baa2cf259428289c8a2cb07f40ff8f90a2c70d847dd89c5085e109c77d8ed51f2945863b682bd1369457e244849313a545763b28769136226d401f80caa2b727e41185159936a05fc4da813503be07128abc255026a08ca8aac03f1369454e8278f950076034a8a8c50904b208ba8a7c159048945360ff8072a2971f843f38f92a233446402989b6a293271424883f7084d3e1622784511f293d867b98f611f0a27528a3c0b901763e428a2c40d08163e428a1c48b092a274a8a0c81f10423e5a7a3c9b30bfe3d1c2fd513f938e3b3476d8442a27b40fc1ad513b9172271289cc255049944de122824b1d9a44d612b8f94a267249c4918929138a0c441ac51318eda26c41ec912f810e0322896cde711d637a2895c90d225644b41f9890ca25b243445689c6a25722844e2512992421f5c4875127845a27d41185125826e427a891c6c7136d44864e28451026e10b288fc9bb05aa44760bd9068a237111c5098440a23301542cd89bca22f04047cb8fa7209d44564db89bd21ba12ec863836f03a23bb47658f94a12720ec84951138faa3e4a860ce2d1c5e43044b489bea22321ec4e0510f90962752886c85910a63e5a885ca1103ad442645588a91f25441e1b989bca20b3034611510398ae096c62c5101937619943ae50ff8f6e253484d50fd852e26ea87dc9b72156284c83350f98c4e187287bce171f5a386287aca29052d43ce1fa84eea1e3379c6f488ed11de3e5a877c10113653fa63c687911fd143b61f689c49f6b19a44895085a10a3ed44d950eb9a86355a874cdab1f5636b2873c9491231436e71c90daa1cb290427650e38e5226e2870c3f509cd437e2658324a1bb26f425d8372a17742ec72150dba1763902866d0cd137d436647288e313a9435e44389c0a1ab13bc51384e49e9f236c4e34f639ec63d3a869c60114aa180a868c503040213aa867c6fb0c3942de4c090b6a19b0edc51b83b8a197252448850c98dae1b3a863c9b70976419a862cde708a637a2861c9b50d4a1ac434b50c19c5a144471750bf901a295c40550bd90aa275285dce3d1f5e38fa85cc9270fa219cc48850b78c8a1c7a85ac7b11f2542ce3398914a16318fc7c950af9376085484b50ad8cd22462855c1db136d42a643e8862a14f1b1c53686c8a14b204c40a89d4a007400c7f2cfe5138d428e4da869514da1a4a7a7cf4f1f2542863d88802a13f10ac51b842ca13b3da47cb509b937a20145438802a1330a644dd5097852a26ea84ac7830ead424e41c8f92a123249c33489490fa22442847c9bd211628e41b9508d8fb22442845c377137942267d78530a10f04fc31989c4a10b024c4dc85cf1381420e4dd82d5053d420614f89baa0ff13a44e4507d86820cf47c8507b937a3e5c82d87ab101541e64e28427085e3b542278f94a0ef26dc0ad84b51fc1414e1a29052a0eb056c21e507393620aac03d80cca0e326ec1558209053541be4db86410d8d41b67ce86250cde1872835c1fb053d41a614f8a2d0531419e0ea89b6a0cb1cfc82d50638ede1dc44ea5061900e2a0c405505f92ce25ac1d9505d9362021c15580cca0b7205c4088f96a0b326f43f4893f1005415e1ff851d09c94156435886513a9414e1a18f90a0a326e428e80910489413e08181051f29413641288291f25412e40489bca09326c482383d91f220c141ac504793620f6403e80c8a08b0e7c1ce8f90a087208c4e150419046270a81fc37b07023e5281ece5f1cdd3f8e7f18cbaa0773f8c65c50399fc632da81bcfe3196940d67f18cb29fa7)) (q (ReplayFast.packedGroup 6 0x467c72d50f7a1ee38548bb8e0aa1ef43dc70f51a7a34e384c8bb8e08a34f43dc70e500fa01e38448bb8e06a01f43dc70d4fbf9f7e44446d44fbfa1d236d2808d0112222369a808d0e91b653f9e7f391111b453f9e8748daea03f407c7f3919d19b13f9e8d08ce6a03f459c67a5027a04e407c8ce8cd6a03f46846725027a2ce33ca814d029204e467466a5027a342338a814d16719e140c68189029233a334a814d1a119c140c68b38cee9fc73f8c81891df193d40c68d18caca07740ec81891df193940c68d18caaa07340e481891df193540c68d18ca8a06f40dc81891df193140c68d18ca6a05f40bc8189021175a40a2817cfb917b146568ca902f204e407c5d551959f722f5a80ad015232a3f9c8088fbf201e469a98dc04113613ffe6ca8d931ffe364c1ed8d949fff3ffc4df50d7a1ae26cc1f289bd1106270298cc9b1007e032c064835713e645fa88bc5cb136642142e19116a62f06a40d58ed7227944de89b89b8a29b3e6c048914ca62b3e740c88155024d4c4e4dd81892369463e4db86d5231d4c467cd807b00e54c3e4dd878323a54c367ce83f10262049a985cf9b016202440395309936a248c319869aa60f474c4dd515b84aa04d48ad9156a1e7272427e90f2a1f33e7487c5125938a114489251399372053c89c53059f3a063c0ab8126a1ff43fc4de4ff19fe226d27efc2cf1fbd4c0e8db8796a60346dc17252ffa36e0b8a835c9bb055641aa7f5cfa71fd5415e82b89c8a5fb1b740fb8b83170218348f1811113614bee4dd90fd14360a6a97cc9b5038228240e152f7939213bc51684e8a13f427c4e250bfa17e26f297acfa3015d4bce36589b6a5e313b44e452ef89ca2722976c4ef13914bae21e89c6a5d31c9c4dc52e78e4626e2972c72513714b8e39089b8a5c31b344db52df8d9e26da96ec69d13694b6e1d989bea5b322ec4e252d791ae271a96ac8df138d4b4e46c89c6a5a33ebc4c852cf9f4e1f32966c8d5138d4b2e46e89c6a593200c4de4fb19f621522963c0cd13614b163ac89baa5871d544dd52c19f46176295fc8451381402e7e0900aa57b42144d68094a5773e7c17f52b99f4216e2830d06113794ade40689bca56b202c4de52b3900a26f2958c80713794abe43189c2a55b109c4e252ab9f3a049a954c3b1137d4a9e1da89bea54b0edc4df52a3877626fa950cfab07d14a7e1dc89bea53b3e94330529b9f3601ca94cc0c713614a5e06889b0a52b03244d85293819626c2948c0cf13614a3e7cc802ea51b075c4db528b9f4e0cea944c42f13894a1e21289c4a50b10a44e25283885a2712940c43f138d49fe22389c6a4fb11144e3527b8886271a93ccfa502ed3eb67d684cea4ef074c4db5275838e26d2939c1c1136949c67d08068a4df06f44da526d838626d2935c1c5136949a67e089af0c99499e7ce861ca4cb09244dc5263849626e2930c2471371497e7d482f2a4bb09344dc525b86e226f292cc8bd1389495e45f89c4a4ab1a644da52538d2626d2928c69b1369493e34a89b4a49b23044e2524b9f62266a924c3791379491e1b789bca48b25844e44fb39f662682921c75b1375490645b89c4a47f03ec4d9523d81f226ca91dc4e7139148e614d89baa46f0a744dd5069a0d226ea91ac601136548ce30289b2a46317ec4d9522f8c0626ca916c5fd136548ae3ae89baa45317fc4d952278eae26ea912c7531375488e7d98550a353115422d89d29f9326d433489270d3140868108fc917162e345c18b8116b626c408589b316d62dc45af91a924432d145a392018bca270a7e4cfc916d648044d88b5b16be46a45a280b7168d487e0fd921d859e0a8290dcd71221a35ca90cc9bb0eaa29cc3ac5217837e26d290ac34706923e42909c9b7032205547f05211980e1b6c604520f87f23e42906c0ff1365482e7cc87d30b2615da7f9c9b70daa3fca904c85b10ba2752903c941240b2454544890ca34f469c5774fc99f922dd2860d0c11c65480e8608e30a4033f245bb4fe79fce2c6a8cad195165547fe0f386e1136d47f649a8914a3f700f4750835aa3f31b244db51f79c1a383c8f884c3138d47d61178a0f046547ce25f84ad13a547c670689431c1d47be69083831a4547b662b873518b147ae6b888491ae547a662b873718b1479e43c89b2a3cb0d64779835aa3c71b7c0fc8f9723c33e9c7ca51df992a46dc64951dd98ca319c62b8c59189628bc62151db9a42206469151d98e3e26e28ebc9b1019227fc06351d58f061d4a8e9c5e30ea5474625e89bd129e12dc4e351cf82b611128e6c36113d20d728e5d1190b3226ca8e4c9232315471e0ec89b6a38b2714188850f084d470e4e2830d089e10aa8e0c9b101a227a406651bf938a0c4427e8426a37b26ec0c482a9053946ee25d817f090d46e633786771f2546de8db91b905c21e1c4db51b98f1626ca8dbc9bb05a60b644dc8795136546d64dd82af21f946ce4dd82af052e46c610e821b1f2146be2e585faa1ab43544e451ad936e191489151ab831243f27ead087224d3f361e28849137d3f0e1ba89bc9fa31a1c3448f929f9f27141fa848f084d3f5e22089c6a0333e642bb501b8d0619ec7c95087827a421c4da4fb7937218f439787229f8b20bc4158f929fa734841c78d229f7b270c5478862a34b46947de8fd31f8a408c5d98fb7203640647eb8fcf1fa2) (q (ReplayFast.packedGroup 6 0x1d494d544f997a3ff465f544d832a425aa25c31f25753cee79d8f33245950ae4da9445136a50ac4dd50af859e42ba79ed24f1e7a4942a24d1b9121d511e2bf89270db23f267e4944594c245a2a21c941235951066e68ddf1bdd50fe3db893f256d50f67e68f94a87738342628e0ea8734cc488890bb266640cc86d9020a23f447c4dd54378896274aa1acf391e8248b288fc2af223d50ce3988f96a863249c3348941122150be33186671f2550b661a8c4aa857494c92a82b51f8e41a287fc59521fd50a639885c325c9509e4d988811366172c2ca9230a84b26ec84b8a192471508e2bd90189eaf26e431c872f25d13d767ae8f5725d148ce9198a5b245150864e2892111264f72a0fc9c904125076281923aa83726ec15382c7247150664dc86450b9626048ec51758a2645d29eec9c527a24f729ead3d51371505e3b293f30ebd3ff67fe8313137d47468e884bb2591505624b803f06b1504e9328a1124c550467c993fb2031503e31e92e8a81b246c48b540b8eca5026332875ea80f26d49398a0b24e950164da91e5275249caa01d08501be48c2a00c11b0232274a9ffd22514de4b129fec9b7129a46b29fdc67d0cf23e4a9fcc1851f214fde4e289d521b224ac92c53f5859a0a828c1d2c925623d948c153f38ce219b47c953f18afa40629f7c033225d45967c8916527d14fb645989c9081222b44e353eb82ae4aaa9f4c12f02f24aaa9f3c67f129224329f2c35b146a0d7a9f1cf491e9648d29f0c66d21f14f7e7cb905b0f5a4ada9eec9c5249a495c3d1862f1f2d3dae92b8f6b22754f6e433886f21b14f6644b88991f254f5e3b286730ebd48ae0ca817f136a1d947e3922aa7ab16fc39893d3a1c629ac97253d191ce23a47cb53cfa36e0b3496253cd936a078c01e92f8a21726dc8859066a79719cc4918918a41f0fdc907512f93620aec8975287938a04ec2528311238a291494353c99392140c1079172a78f26fc281807f25b5434686889c8a78b4b0c3af821527871dfc4dc53c18432085c7c853bf93620aec03d9294a77b00dc9d253bb86124aea9dcd1b7059a48929dbc17b030248929dac2af058a4b129d9c3071f2204c41fe82172763055495553af880e10147c853ad936a129409d93aba4de285c90b53a983be078c7ca53a7810e4b6a9d2c311094a0d629d1c2cd055e05ec150511ba236271a8e4c67323914e864da82bb025e485a9cfc9b523ca0d6c90b8e9f02523e529cec03503324a3a9cdc087137d4e6645188a51f254e5e43683db137d4e564dd86650eca490a9c9c9bb0cfa17a4912539193624a5c4fb9292a71f26c4088938d81064b1a9c5cdc71bb94e266e38dd89fcf36ec6cb8fe6a70f35d46c353859a96359a9c1cd4b1ac14e066938d3aa2cf459c688537f99f634428d0ccfb1a2d468e8d191a0a63f3174639532798ba31e281ad31d188d40c66188c46a06f30c4626501da03a308a7dccfb917fd4cae5f28bfea65b3ee45fc532f97ca2fe2994d329265e35da994d329265a358a994d32926563532994d1df265234f28efd19d23be34a28ced167233a344a8b3d167206e40c481a8cc4a2cf459c67e5037a64a40dc9938c8aa64b4c8c9928c74a6474c849918c5ea6434c749908c48a63b4c7498f8c32a63b407498e8c24a03b409480e8c0ea04b3ee48128bfa9fb73e6c73b90451fb53ee68168fb917cd4df67398e711f32013483e802ea6f73e6c05c807d042601ca8c9c39b103620741c99192a3c71b740fb91e2a19f19e444c8f9d0c8218a48675379911616929bbc9570ca14dd64c487a8a6e726544aa5371932a1bc29b7c9950b454db64c986eea6d70bb4175536985da051a9b3c3e707a14d961f38098a183132c0a250138a46050a8bbc54305cd46562a083cea047408c5b8919522ee2e22816d023205a404c5b950f7a1ee430299ad0f726694cc69989334a6c737946fa53619bc637d29afcde51be54d766f18df2a6b737046e953599b8237429abcd8f1f7d4d566b78d82a6a735b46c153519ade36029a7cd6d1b014d366a18d58a697347469953499a3e34ca9a3cd1f1a694d1680f8d069fc731fc7f1534399023f8a9a0cc5518d14cfe6298c68a67b3154635533b985630f28d2d1a51835405e8d28c18a047408c80b8b4ca0472d245b0503d9c8e40f2810ce45207940ae7238e4aa06739147255339a672300a7e5d3391801469699c91a5180940be8178be8a6734ce47e59033205640848118bb0a67340bc5f65337a05e2faa81ece49207942ee71d90baa18338ac86053359c524302901ce2724054cce7129202a1ef380487b53319bfe43da8d3cdfd234d44466fd91a6a01f37e48074fbf9b3a3efa808cd9b202143a66cc90e922223692874d0e91b614cbe6af932d9a924cae69c93299a4a477e687919da2ce33e280fcccb203d409e6649026a053331c81451a1998640c28b3d03522ce4684660919d19a146868d08cdea2cf459c6764fe399223f8a81dcc8f207540e66469038a347322481b5035a64e40d48d18c8723be325a8d1d1a319494c9e638932598b64c8e6229321985e4c7e610931d981640765fb90259f722f8a816cb8723293ee68bb8fb9205a40945d48b8520393ee67dc8bd4a2ef2dbc809cb4916b9405656e9014a33f2b6c80a503da07a467c8098e54a33f467c72e503da07a45dc8098e52a2ef) (ReplayFast.packedGroup 6 0x199484a559f80763e52aced39710d24b6aac8d5911375566e2f5947f252d563e2f5947f2b1d4b3e47892ceab330114acbc2db1fc156563329250ab27178c4d953938efa4e4aa3fc5e328fe26c2ac8c77d2729563e4d887650ed226d401c9292ab1b1d943b49272ab1705340c292aaab1304dc2288430ab0f0c147c85201816e48044d955859a1626f46958d2d23b633dc9bf5583a52a3acc9495581980e30240fb81f91f29417e4b1905f06222712abfc311091e0d62abed2171da249caabdc9b3245229649174ed384563b4c117557986160d82abbc1070212274aabac12b029a4aaaab9cefd1f2955c64da848f138a18c4499924eaadf26d43188923249d55ae3c1940aa1c3272427e90e0a397015c8e589bcaadb2724ab6840d2ad64512ab6c9c90a064bc4976820d208955ae82293c8aad31ee419089bca05b408c81694df16d53f9e2c893f0a6af0d5c51e835ea873140c96d50958bc6425280ec9b702a2077c946532d9f4a3e5aa4fd1f117e626c4a4f8b5b265a26dc88294f5203940be8f88bf5136e26d45f09493205e2ff460851f7a3ee50e27ffcfff26ad50eea1d8fff1fcd403e8fb900ea1d33ffc8745337a3e24cda8d1d44f234540a6a279028a64747c480a932318f1409ea279026a68b513c9a24fcba3e23f2aab3d1f1205d3ee680a91f11f714ce68f89338a33b47c4a2790152339459e80a91f1289e459a81ad1f1202a40d2990d1f1202a4c828efd01523e2513c8ef8d3aaacb40548f8932ca64b47c480a9324aac740548f8932318e555868f89015203940968f89015204940b68f890152059408e8f8901520454c768f89015263a313299dd01726754cc68fb9330a1ef47dc87b5335a3ee4cd28d3d1f7234d44468fb9110a6b750ec9ad5359a8764d62808cfff20213efe7ff8d911f7d557ea1d8dbcaabb50ec6df555b82b24aaaaacc9bb059e41aaaabc18f03263e428ead1d5137555560ad925caaa706740cf8f90aaa3440c632554f8e921d147cb554d8fc626f2aa5d29113ce4b1aaa4c4b502ae3f82aa3cef51f2955164da92dd14c645a2aa1d277143a42aa9d6c9b5007e0aec9d655419a42464c691553f806a4a52a9ec03527c954ee4de8595129a4b22a9ccc5704e63162a9bc38100760d7aa9ac941138d54ce4dd82ab25f554c64dd8183236954be4dd81952a5b0b3491b552b9bde37c48968dd71bb554a66f394ed1bd1549e4dd82cf016a48e2a92d01523e24094882901d24222fd2a91c35b2a430df41bf89d2aa3f26c494989f5252154762c385792031545e09d9516a25f26c401f83d9225d546e4db82cd2a33056c8e354818a1e5202a8bc03f094a0722a8ac9bd23de34baa89d1ef1a5552b68fb8de1295a4d8c99a91112a2342eca87d33321b6540aa86c4ff0412449aa85d2e314ee4762a84c8eb08c6271aa83c5e52721469625d84c90fb254064908916aa0b021c4d85017a3e2405ca828bf3233e54048d255059f9646928cfd49317bd50ee6db93ed1b7147c65d29087174d47de8fb89bd23e2271c707943b2991405680a931b233d540e726903caa0340bc99c54ff9d5a3aac96354fd831253ee2598486a9f317842c793f0a9ef26c405d82af00664a52a7ad21117c153ce25992eaa9e304ec90b54d1830e5342a77c3ab074a4a52a76c8fd11f63e5aa75c4c5096a2442a74c3d307ba274aa73c195032e243a88fc9bb016a447aa72cf932036538e2f0858f2031538626284b5122d537e5c1810b17013d9e7b392caa9bb26cca6dc5dd0bc23e4a7b6cf6d1eca4afaa21d443136d3f264da86d90cd23f22a6ccf932212190c8365429a85226e2a6bc04d29a153564a492c8a9a720cc4e454d180664a3aa67cf371e7e48b2795cf2b1e5248c2a66d2351e6a48c2a65c4b5090d51e64909478a99325244db54c7924e42b2a62c7b711c1428e4da89310c62428aa61c4a71389530618494bca97f26f44a48595259152f618e92baa97700dc94750a7a14e26da7b3cf67259952e6305860913a952de4dd82af031242627fbc9b70daa18e47fb54b587123e52a59c9b50daa18ac7f88a5325b952c60469450a89b26ec166944ca95f1b547cb54ad9bde37c48628dd51bb552060439480a957301c0f88c08a953315c39c8c58a94f48445fa932ea94b1284a51c50b1f61408e5ad9022a943020c9d4549fa33e010480a549d9a56526e67f8d14a933301c3738c08a92f379c47e8de8a92b4b1c74b9294a927301c0f38c08a87f50fc4de5491936e18ec9658f5b25bd3f5e4e38fd7147249f2a47c9b50c561b9c928548d9b92376aa45c73b1f2d51e64e28927094e51e44da5461a8c226daa44d44524a9517e4db91ad0c8a517aa43cc070dbe3022a42cc2d18693d664db89b90c724b7c7ac90e2a90726dc4dc863925d23d6496f5481827608aaa3fc105136551f616a9098a8c746e4a31547b98ae1cec62c547982764a0a7aad2e51eaa4762a3bc927121d51d626289b6a8e70b2416b9436a8e30ad415789b5124e3fc2a37c21104263e42a36c205040e3e42a35c08f25e9412e4de92b11502412aa34cc070dba3022a33c04524ed50de2269436a8cb0acc15389d2a8c7187c93354618c8a25048d6945f9e6e4b7aa2ac72d28a951762ca89b2a81f26e4397940ea8b72e0c5c094598222045c7ca5457a4ce3e4aa2ac73313a9514e6b48d7ca8a3)))) (q (q (ReplayFast.packedGroup 6 0x4cf64b692d0a6834d0499e8c5718b2313c6218a2f18815ade3f6890ead6b0aac10482a0a0530854a934f7da2763df492c522193662dac9109022aa47457ca91555d938a43644ea896d25b159ceb3989c4ac9b1f64b264fff9ffe55727dfcfbf2ab94d667df9358a07340e48144fcb9f9630529add339182d5576aae935aa03f55746e75027a04e513c80f8d08ad67409c68256b1a04e340a808cd8d20215abea3a89c7128213244db56ad9382261c28f89b8a8eb130c4de895128e95aae16089b0ad5358244e154dda47e26ec05e909905aa53729efd3df13793bee38086730eca4f12b42d16b2d095a0e73c9682abef3c5478887ed2c3151ae742946aa92352444e34ffb9ff6271a9d3c9bf0a1e4e9aab8c4972ae1562e094958aa9f3199ca7c55178576545aa6bc0b329ad55260c89548a9830fbca60539d868a4e728e7c9c70a3a473a7edce711fb552f61a394bca9b33c6ca6c5607880a581a996c81b22fe2074996520b8afa482a7a1cde71bd23d0cafb55c188da570284bd09713754fae20193eaaa87550c4db54d181765342a52c3d729494ffe9ff89ba9ddb271c7768efb087d5a9e37d86250cda499ab52cffd13561e9a995d33726555a8e8db877f20d14e369c689b0acff2714253967ead433e747c8569fa36e0b3ca85d50b13715a7628e89b8ad371fb43f58f92ad33128424d89d2ad2f10042018f90ad2b27248a2923aad27272429e923aad23451495d54bd880252f2b47cd8b20215a368a589bcad174fb4453923aad13064cb43c04f251d5a167c9901b0c7e1bd4b3d5291936200d4948566bacd6270ab41d3af29795a064e2849d2cff112c94453bba7763e42b3ed31b252159ee3149266acf3271c47387af25a559de36c92e0aceb1ebca308f96ace74a149449087094e493ab38c2092cdf0aac117566da9b23e4ab35c823138159a61fd83fd1f21585eb0b89c4a9b33c5c78986f529b1599e05f80c11f21480690089b0accb45ac8bc56639ffe4d62b30c9bb0efa1fb433f9654ac7744b44e35639ac7258ec4e9565fa04a5584882949317e543be24b95212be55916b2289c123d626fa8e5d1cb0b2e26da809d013034d48364d9920d13de43ba755ceab1d5e08bab2ec9b101024702b2dc7df0fca592ab2cc893127e4f2a874cd792abf557c6c490e8acaf26ec7428e7d244e4b0c8db8a7b226e023c4dc5655ac964892b29c8f51bd1594660381f31811504ea0989b8ac9f3adc75e822e9d673acc75c822ea95f1b64a57564d8fde1f8c1b095211379592e38287031f2559267ad8f96ac8f3a147418e7d226a51aab22cd71079635caa95ce851d06516c4d85503938a370c6e48de126c64cc485d950321b64ccca959110ac8758c44e15641ac62270a8b0c9bb22c258fe9138a7b258558f6b1889c2a1e3431487889c6ac7734841cc8d22ac73348c1cb8d20ac6f348451f8d22a70f4e1ca1d5635937619943be9242aa1f372c6f094ad26c6370c998938b217637c4a875633938658c641b89c0ac5f274c25881e520cd543e888950eac5b26ec91392c3236e29ec93151138fb6444ab15c051136d4ac64de887d0b2a4ac2b14c9b7032a57a2b13c5e90bce4422b12c9b310fa48c2b11c6871156243282cc9bd0f6e4162b10c9b524ea27ac935561fa5ca299c973561d938e11440a98fd6a05b26c45ad9201168e40b27fdc93f1ff5586e0c181871f21552eaa589b0ac33250480d890cac2f18c4491913aa86f50dc08781151f0958564dc8c4123da584e6258c60ac23143c0438234ac1f26c45ad902ca8834444aae9440ac1b0c349d4546ba09e51aa89ac2552269578ea9095e2ac1726c401f82bb25314bae9758ef124f942de85b89b8ac1320c441a8f92a3d3315c62c91e90e7a2752b03c39d2c0b0c1419e94bcac0726c405a80e5272158060cf8e71068a00d4afc55ff806a0d628d4c107021246a482751dd98ce47746208c4aa12f48dc5009096abfb20cc4e150d3a1a626caafdc82d138557e67c89147251d52a6a54947b1f2d57de22f89d2a417199c90555f585820aac84ad0951375553e62b954f18b13f964da82af24e555a6ab48fe4abe70d74519835a9d3f123c89e4e9b9d363a7c94c55f1816202cc7c855c188a611ac4e38f9511da57028fdd1e523f63e52af7d55d1b9957b63b287692bd726d40c295ceabd312ec7f055e78ece24b4925539b90d24e6caeb55e586163e52af1c48922be55dc1ea83e12541578651992a4abbf05647eb55dd938e12d497555db938e12d493e55d988c223ac4e3523f8bd2179c7c9523da47a27fc91f53eb83224faaaebd39710d24a92ae4c9bb0bd25722aeac9bf254627dc95355c99e2a3c44ae489baaba71dfc8ec50dd80a24372ae8c9c725aa29a49695115936e44544de89b7009212ec8838ea1218d573e4da84972b8d5736a768fa11f294e4e9c989baab973eac4e955c98eca4fcc9615599ab3226daae3c03f242d44f619f913cab8b00eca8f55c3808a3e52ae0cfa11f2d56fe4e2831122c551fe2f5947f2b5956f64dc925d13f64992addc9b7251a27b48e355b98bd651fcaa555b7825e56d615d822aa22b014488a55b387b25052ad8c133255956beacf835aab5b26c401d83d9252156ae1ec957eab5326ec37f87652431531e4a087d9298d569e160822aab4b0f6496d55a38eda4a6401d89b0ab43) (ReplayFast.packedGroup 6 0x436ebdd90dab00f5ee469f5805af5e30a2c01d7af184d6006bdc8d40afff4c6c3489216affb3f4448c52cda212190c96657fba0b6412a832c9bd110216449645185a30a419485257f980864a3abfbc9c925da28ac91d54338e5e50cabfac03726f95fce4c096c8afe304ec27f92acafdf2204a5f51df82964aaa8ced7af2f725e148ce93812f7a477aa88d7bb266a5442bf6d10318814f0e145820127864892a76d5d91f4653b27d4cfa913a55fae6318c2d20615fa64918673121d571eb8089232b8e26d2bf3c87d2fcb1f8c95757e3af5e5e14ab29105233e5582bf0c9b70b2a252497954238b0e508abefc04120314c9e9939038afa726d401f97d2afbb5c0448757dba3963f82becca3b06ad5f5e75f9216afab3e5481f830106bd5f4e4da81312fa3129490b573d82665cf2be7c92312295f3677e97cb9db63e52be4c77f0de64f5abe3ce931d3a43eabe2c5c52f455f0e2bf8f96aeaf3d1cbab57c1829a04a495557bf894a0d5abdecd0b2c6e3432bddc9c12f76271c71a89831c6d5eee71a96ad1c6d5ee669b96311385477662891dca1bb43744de57b78e6a09944dc57b584e609bc7ca57b38d0a06044db57b182624ec2bd7cc1d2f5a307aaa8c9b91886313caa857ad841626ec384820313715a3678989bd0b265a32bd5ce9d1f295ea601e83812be55e9e01e913caf4b57bc6ef57a38fbe1f947c957939e4a3c849e888ed138a123cbc957a1a6360d62affc3d92bfd5e3e386978eaf3f249c7da52078cfe481abcbc3d92f2d3f3e4e283111f9d4fe60c693f8af3b4c7c8d14e9f9f2a00ec74f579b938a0c4427e9288af330c441b0579780760d8abcad5f113655e4e27e831107ea4a22bc8cc5704c23162bc7cc2d220630d4b09578d9362020c1ec954aaf170b3c0c482af016a14f41505025af0a26cc5b694df20495e264e08a91257d5a36b46904aaf0f44d48bd560fac1e5e165a29201168d5e0e61b8c4b2e6d5e062ca8881101d5dfe41189c0aefb5ac468c577b89fa0fd48708a2b25d95106b479440aef31f5c3ee8f92aeef04ecb7d57758df61bf47c95773a07e09a4a9057719376082cb4954f98fb653e2bb7c19527e94c169d79304aedb1a1c9334f4f9e9e2a14965541993721e34a0c51ab93760aa44dd820923555d3e4d881052e9d5dae690917f1a455da681c8c6118ed4cb6690932d1a455d9e76b8f94aecb27141f691beaec704c49564eb7a5b63adc951530d82b24c3281cd3392071468e99c91a2a0774ce481d5343a6724d0a7f1d3391fc5467699c919ca2cf4ce48b351dfa672477abb0c9c509fa0fb4944575f8cfe1e0c979575d87b226fabadc93f122d528695192a506165282bacc4f309f25b8ababc9bd10fa460abaac9bb04120aacb5d575389f23ec2ba8c9bb0a7a54baba7c9b100724e42ba6cea71d52466aba5c15b08915d2615493f4ae8f20b44e456d59e363c5c4db85952da95d1644f967aae87271409c845125055d068f58d5ca90b31948ee91ed29095cfe44f91c8ae7b143c11555d9abb254247ca5483894e22d49f692aca89b0f6441689beacef26dc2c69676aa5f26eca978a0128993d664dc8f5914ba520ab9dcc070dd63022b9ccd21103a348ab9bd10318c15736a8495ccac933cf4b249250a84f509c3c689b2ae6b13ec7d857338fca164c9645731938e4b3454a92d6ae5f1bccac854b58f1a191439555c19bce37a447795c09fa734846918fd329694b7696e8a5324a15cb63b1876b13a95cae2c686d925e55ca67d38f96ae4f1bfcab555cdabb25732b2eceb32cb95c9605a89b2ae4727147e7848f2e433b54944571f8b8e48c2b23c0812c8d5c762c791acae374f443d792d4a9e753cc4e3571984b2094c4e95717938220dc4e15715ad5e24fc83a5713811e4832b88c9b904aa054cade5249937a49244f78fc2ae1f1d843ba9242a28334848a08d22ae1b18ac39786d525395c2e4d882ab2e1326c4081965cae0f179c7e85703ae06271ab82d6af08de2452b81c4c120e95c0625384ab138a248c4da5339990a5aac641535ba6b64ce4a3a8bfca6734ce460a5475980e30245fa8a2317e557066f395c11bd15abeb579475137a24fc4e35399a732515a920d241152a44eab7fc60d0c263e5ab7ec1fd0806556ab7dc087057608ac5128228adf3226c4e256f793620aacac156f58b965332777ceeb1dde4a7ab79cefd1dee4a7aaebc869272e575c77a92daade30c6495d56ef81064a6475d929eaddb26d43b2956ea0eb271c28e9074add71f64449894112422462a0ec9c9208a5072a6bc18d29ad5ba64d883d9007e475ab73d5f11fb54b664e292d914fa495ab72c5db0bbe3e4ab71c1e503c2274ab70c9c1151a4afab6fcf95226a0214b6eceb32c9e3aac97a56db922e29c448656d99d263a7493b56d797c24cac4da8c111826524c5f9932ea1eb26ec87a9098a15f42bc4dd56d5936e406c89156d3936e16548d653f583f64fd2b68d1b7059a4b92b67cd791af647ac6ae9382a15b252485656cd93760aac8a390fca17b213485e56cb928252bc33486d2a23326d436a862d24a1472e8e59119136555a6ab489c0ad93271c322894125995b1e7ee8fe0ad8b021c11551ad936e1e348d656c39bd6469ab60c83313855afe62b826f18b15af64df929f13f24a8ab5dc9bb21fa280c91b56b98efe4892a24c9232891)) (q (ReplayFast.packedGroup 6 0x61cbfa58bba61a62ecaad58f98a06411497b58f78072468e08281e3008a49c298fd31f234563d6b3498deb1e719fcc7158f193721c142e4877d216d631615798c4adf7140cb7d58ef8c86574ac58cb83170262c4a2d5491938e2604a4855d39372172cae952bb862e4aeac76d6ab055e4b0a8a6c07f22993fee4e386431ff561860459860a6071e64981574982f65d22c75c17d02f23e42ab1d563234561f6c3e8de6b1d31f8c48658e78de61d7ac72d19b1d5e4972c18c97d30615fcebf989c6b1c71df43799224b1c3318499358bdb17a5e0a81ccd5b1ac94c8e9919038b1bf13f482297f6b1bb26e432186f525cd636eb34923ab1b321d4a1f5065937a1edc83258d7a2b6140cb6f58d59372542c91886432ceb3cbc7c9523793760aa41049236a9235244b3a58d3a03641a42e4969e9eb73d6c96b58d1acd25fdac67d105206d4c7e81a9103263d633681f835eafdf26f43f197eeb1975c0425297053193224c4e256c9938e26043da88a92d91626e2e390d2afdf26f43db97eea4db26e44c085cb0f1a1914a855779aef26242935d26b13ce49b2817d02f30055b5eb6b9802a413482496058079a5a601abbcc9210d0e1a24bbc989ab18f26c401f915d25260abc92158c5ac364872bc2c1092f095f4e4da82af03065f4ac61d8913183179cb4d5785938a0fb4bc29078b17f33fcc5058238cfe608ac5ed8b518c152fe4de887d297d5b564db878d2da94bf688292fd1811621e5c18b81310e516ab42c7ed0fd65a12c5dd08724ad62e64e2928914164a12bfac0c12fe962de16a82a0a3f30a0c91256b9adca5ae2a07d3d5281e3e5a79fcf3f1e6a47e2c5ad1ed188562ce490889312294bf65f092fd136962aec5591a2b1633e9cb7f585b938e239c3d692d4af6305e4bd85737ae6e26e29b1c46b251152b66ef94ad26c637246e2912d30b53a967529294b15f1f8cc4851d38efe474ac25c1e1309562b680f8ddea013472c80458aba1b64c7ac24c6f53091543e67b89bd1a1a47bcc1b58a9b15226f2b9ccd211a465ce4a8758a9a0361ecca9d58a797c226d4c52c9b717ea524cc4158a3936a0abcbe855859376451c8da5637b00e58dcac258a19a2a6232c4fc2c928da0a82c4ed7eb22063182c4dd16b122d5b5631f96d4afa326d401f97d0b133044ca1b58979f4a3e5297ed1052f5e4bf4603589598f640eaaeccde72bb237a2c49cc11300562464888a9712195be6b8084a52df22452c47c37b2af1478e8f18c08b11b34acc03588b807e3f92c44c081207d621e7d296feb10b3fbc9e85883a65e4412c40c20d041e3e42c3fc7ef138555664dd80b52ab14a2e1bd928ab0a31f44c28587db0a637a2c3dc63d11d218bc397929cb0f308b4504822eb0ef08246365381a20a30daa41d4831221436e8829030a407480c86d532da6fe4cb49c058759a023452c39d55f19fe35e468a8d6530e334acc038d4eaa27544cc03586f936a0aa40bd9620b0db6024c35cfa729515fae61b97eab0bb57bc711985cb0d340e461b8c772fd73104b0a8c4b2fd5619e6b290e8b0cb31dc81c5863a20a30dc625586180ee4a6a8d6d1cb235a26cac2fd135046961766ef985b9bde4444a885859ae022452a80c8932a015276a4e9806b0af0d844f5835eb0ab271427f813b094a59a49565325a64a468ac29c46b08da3e52c28c893127e54027fbc9b70efa3fdac27cde729da37a2c26c6d50c5a4952b95d72b136d612e15c9272b093190cb3d5847809602cc9ce5845adca3e4c2c89018a30b188431b976caf63085cbd85181a3024612c21d36f0b05610601a937cae6b0afc1ef9734a43f02d4155921eb07f5eb41049224a18715f486193f0b07b1904b5355b1938a13fcad8583b8f06475453c9226a2cf459c8f79380afe35fc44e2583989ea4bc2c1bd37f2701492e3b8924aaceb271c4c089b72cea5b22c1ac6f50dee3e4a91ed23d136560ce3ec8918a0cb452c83257b798ae5edc62c506d8c8241b2c13c9c70f5e609ac18c7851f6560be0478f94b05b0824961582ba10e4942933c63f24cd60668759818b05326d433489232231609e47692d6b04b25cc4ea58238efa1d7ac10c9bb0ce64b0ac0fd1b7212d607644993cab0375eb410a92c2b0334d3cb31549d9a1a26f467b91ef29393fee7fd89c6b02f19ec31f9744b02b46c497757f38f6e5fcac09c593203160369ae95ef30193aee75d8f94b02324843e88918aa2734344de8d011a2a544ac07c8851f6560366ef8dc92d8737bc6ed96c32a21602e36e86df1f2d5bf609796fcb013315cbda8c589ff726047fd53299f463e5a8f8c64321f1405680a89baaff300c4bfc5015854a0b1c91b544fa2ce4e02966c9c7259a3e4aa1dd7f3138d4ce64768f96aa1f206c7cb52ed939213c428a92eca6674ccc86d565f89725482bc2c4f109ee274abd7d7af2f0a597abddd7bb2a1d5ee6bdc97852f5e4ce4a1d944f202a47c49948d86aa075eeca8154adaf7652b2a4fd7852f5e527aa92d7af2f0a54928fbd7bb23ed4e06bdc9380a6475e14bd79322a69b5ee49a650ebaf7243aa7dcd7851f71459ebc297af22cd40d6bc297af20694c86bc297af26415596bc29564a64b5e14bd79324aac75e14bd79562aac35e14bd79560a0475e148115105af5e441298ed7af2f0a4c7299dd7af2675405ebd79017185630fa85dd7bb2175) (q (ReplayFast.packedGroup 6 0x4a3e059928eb31f053ccc759eb82b626e2c73c77f31cd67a62f197c8b3cf43ac9a759e59baa10ec6eb582daf5a60b2cf1c48906fe4732b9ac5332e69435e86b8fbcb3c3270441189c2b3370dec1c0999ab3bf6204a0e59dd8b824afacedc53d244d67660a78f94b3af44d41c59718b3ab05fcce9d3a903b96746a6b8f90aee71d943189250b337666cbb951e780a2479a909c2db2425673e28d83e3244567361a9835523ad672e5c186151701672636c9254b38f26e4b2595d2b38b172c4dc56a78c865a9a8afd52122be0d82b24d64924ad670eb4d981cb10b48a47a39884adbb44d4b6e8f94b38348bc52f922cb37f271c0ad95dab37b65a47c8804f20ed66ee0f68f949dd73bdc77559b784aa66dacdcc049220d66de12b8e9ea277248c44d913aa183430480059b588be11644e94eeb9dd64a02cd9c1eb03d2274acd8c93d13a966be4e99719056e08bacd6ced5045166ae12e9520b35321f4bd18fbcb34f065492159a585b641dacd1c89d247d668643c85e332be3ef437d969aa457178c379877f245565a60cc99689d9f3b3c76c95bab33f3f0435c8fe0b33b1d94921599b84e209b47ca5999a28a121accbc9b905b665daccad4a73327467cc49590793660d9cc83903eb3235cb43b99242a5430424950598f83da550acc6d2e325ce29ec4dc5653aca6379acc5c51722bd66260409296b30f07b4cc2c15124ed660e4e2862d11d24962cc0cf3b299e4952b6ec0812db965fea8e8f92acb31f8cb2c597d9dea44d2c9bd9372f454fde08a92709efb3df49fb588591c62394c42597ba39601449185979841a083c90a5977937214740ad919aae971474ba5555593721474aaa59758eca5dd49615613986a584cc325973892e46eab9ac4932e69529e9959893294e600acb8c77f235d65beb559298b2cb14f405a9964ae2726cc08197129de73bac779925ab2cf0954cb3596d9dd63bcc924596b9dc23e42cb4c1911f21659e09c9126b2cb065416a96b4b2c71bfc3b2995eb2c31f44bfec92111265ff2cafd2c314be490acaecc612075656e39c97292f6965669f6890cb1df26e44c098eeb087610c80459579fa2227cc22916aa597583c9655955ad564e42c22c9b30efe6112ca9cfd1315d4f4e9e989b8afcf5f9c4e15951ac9e3e52812c9b116b6409281ecd2f30015d5eab190352ead3d768ed8cf6aeaf47b4bce57c583be5882965d32b3125622ec4589b4a907520c486571dae3a26da7a4c9b71372271c322945f23b23d2497454b7816a52da7a4cf49259545f64de89b70efa26cc2f1859522fa5f14bab59279f4e50ca8a0cfd31f464502a14c841285161aea42986b290e624ac35cc6530d6649ac50c9bd1a1a47bcc504fb390ee25fc3c78fb29ecf114cbb054f1857653c2965d2cb1ece3d747cb5625a8da5b32a2ed45d2c49649e63294852a72649aa54d4a91f42602297ec9b316d64bf285dd0bb2079653e3ec8910a3a3472c8e8594da36262daca5d201016a509aca4d7ad0dfe4bba7abc9b90efa1bcc7ab50ff937a220487f553b937a1edc440953ab16b4c9cc5a9322b28f40ec9a159458b2a3d1aca1c7830cf24fecb72971eb28335e4808593f841262de05a98b6aeaf26f44db89b30f0621f4bab593dad663462c9dc03925f14c2e10c930ab2730b0cba94f57937218e43978f56b26f3e6c8a25457a7f6515ac9aca5d21c564ce2f3916aadfb0614b7e5237937606248d58a03246d64c68d882af054164be10c9056b25b55f47ca50218c8a3d9a819d033204164ae4e38645322564a631d92d6b24f5604c4957c593665f14b124f57a1c629747ab5615ac2a6192c92cb832dfe2e02c22c9b30b9622047959844b247291c91d5921afea581c8d858b7855e05ecc5b591fa0464cbac8ecd2f3009646e6ad9382b17f62fc6a7552d937605eca9659198a06021c11758398a2a60e2c8bc89f0e06188c31a976cb22b4fecc1d5913938e26043db9730b22355a4b98590f808e49c2c4ecc2d186a40dcc4e590d9ad635f2c85c97f301d558e61693212f3a5fb4ab159098432640abc2c103020e0414bc25907811e48f292fc1f524bd5dcebb982672a416416742808f226d640e4dc82db20a1478e8f18c06a69b586c83455cd9bce57346f45027ac0e411c7c8580b980e602c60452f38b124bcaa50c9bf07b252829e1d2012f5a4f0ab77c9b12dde26fa982c21b1cee4c12b73ce771cf25b9a8c2c8ab0df64612b00ce751ce658029a1d343204d3f8e7f19026a68b4d0c9a2502b9fc64d1285dd0bb205540ce85d9032b00360049a65901b0023552c02d8011aa53f2e7e59804a6b74d6cc02503b98fa40eac01cc133005578e24995e2b18b02d4c625673b17259cac7cd8f91391637ec6f89c8ad735ae44dd583f8ce660faa72d69b29c94f16bd693c4b1ff5aac06658e3b1c626ea8e9d1d3137560eec1d89bab09b61344da578b842a5e2abffc4ab2ffd5a36788968caef75dec4e4575faebe26dab99d73313795c9e2f19726a05340a44dd56618fd65982b41ce752d0556e6adc89b0a8d73a0ca3558fda7da103abd8c3fd2f61612644c9848b02f1bd4c0b5841816661027a7cf4f138d5c16b809704ae5f5cbc4dd558b8806562aaa4d549136d63ee38188990c864f82800d0872001401e8e59006a01b55a480658bdb17a5faabe6cebd2f995e0ebc197eaafeb) (ReplayFast.packedGroup 6 0x272487292eea48b27245499244ac3f587c4dc52e9b57a26ea985c39f261551460589450a9470b0ca515935937264d497459c1b38226cab1fd63f1375656e39d995ab2bf657c4dd54d78692535ac85c79332154c167399304a87b50f46b85a95b52a6652a53d4a72dad40564dd821520296bf6b2780852bc16bee7408e7d2b016be67438e832b016116c228f92a74300fc9d0519ba36e1dfc8cd5af7ae0268faa06c93528196bd60209294b5e724fcc0853cf85b6564c9e75961927e6582b87d70f13756bc690389c6a38b271409d84a523894eae9d589b49f77123c7dd5aefa02235e46bd91eb1a8e4e0ad6bdad7137d65d64dd867332e96bb6cba89bab5d73e9490d5ae9924668dad73d4cd1f2d5d9e8e38e952ecd6b96d72987f32e56b963f189bcaceb26ec9f99974a4ff271c93f8a1524f55b0e4e28dc32d853d467a89674b5c73af47589260b5c30c3cc5c5adf9ffa4b6ad6ec25503be49e2a1ecd732c8a50f2d14cb5b13622dac4d991052a4a301c6049499345262c2d6dd5812ac55b0e6e496c2ae373c9479089c712825c6a8b7c9b30b1e177c8b756bda95e4952abcc9bf061655e477c96bca74f26fc18893a6b5b3593c8a956c3938e375489696c2b5af0c1496d5ad58092419ad69c9b705aa4662c4cc421026e107caea8eb72ae550dea1b9899021a3e12d68c10327195fee4de89492ff56b3eb798eef24f5518e31a9462b59b46dc8e59066ade30c0cb785acb860a52f2832c9bd127e4192d64c4972be56a9ed5389c6b58f0dec1af835730fe0d04b809a3f3551676688591c700926762d62cebd1d620942d61c93f11265b6ad60c03b06ad3a568e38e951fc16afe4e185e310fa3ef2d5ed22714f24892a78c9b5057604eca788a1724dd68fed1f8910b577667cd5cca1724ed6ade7e08fe0b56b248c01f89b4b56748048975ab1a462042c3035aaf936a125cc455995b32a5b5ad56c9b50cca4462bc3d78713716aae41989c8b317146ccc55691ad223e42985c07d26155e662479798b553271c9d79aa786365c0ad52c08530f151de3399476b54735ac9aa966326ba4cc485d933322226a866f78ddf2bde5a3cd4fd0391afd6a7649f87e32db5530e49994c2b53745d44b197f6b53307ec0c7813327616a5e4909178b52b624c90896d6b527062434089bab1072fcc4db89b517be4844c415a91b4e608a476b8ecd2a855b16155850304125b12d47cd731ae21dbc3b89a8ab51b08242818ed2b517213c42b89d4abbf271c28e95deb46f224cd1b5781929a5e02820d041138165b64de996d06f64732d44d1eb1a8d67ee4e399fb1f296a1e4dc91351f2a449c76495bcae63271c4a69730b50b27147ca830d20f16a0e4dd86ff272962764d8803b020a4a4ac5ed8bd31396a06d119864b4ff54e4ac05a7d810e26c2850c875214169ee6bd955eaa0b5aaca82822ab4f326c4182830b2be23e5482795acb4ef0b6cb895a75938a0c44b915a739d923b44aa15137abc24b6c77a8f951cfa3ac489b5a7193620f6401a91d6b4df270c41989c0b4db3e4418492acaf6b0c2cbda5a6b9f2a40fc18d9248b4630214d189878af4f125c73e8e7f2f4d5c661c29718b27764ec7ca5a6985765b12d33c9b727523e540a895bab4cb056c16d8250b4c73ad4d185a619362077c9d4904f34bf020caa55a5dadce674690a99d0b4b7077c0a791c6a8a3022ca285763aec62712d2cd72f1371695e75b9162b4ab21c49575a53a8d6097c13189d2b4a33a4c94c5a4f8082475ad26c9b90efe542ad25c9b702fe12ecd095a4993620aec01c91d6a5cf3f0497354578c82515ad23c2bb226a5b7409a9126b3fb67f44e45a45936e12ec0289212b4875aac3b296e91369528e1ee94a2b4834234d1fca99121d68f64d8808307a6043c94c5a3b93620f64ac15a3982f65ecc4db9a3792822452a12c9bb228e509410e934ca23b26ec157911cb46b3e4483e9a32a1db4fb4b6d8a751282687487689c6b467555cb4355e1937e57849535a31937e3af4af09a2ab32b4cdc4db8bf517fa6652d17cc352aa23144a42534d93760abc9a6592b938e2534c955a2d937a21d43f187b7259168ae75e8eb5254d5f3e7e397ceb4531b6c0f689b6b44f5aacbd68277258568967c994db27e166a6cd489c2b447583c99b8bfd312630dc98e98bd2645612ec2589b4b44337bca88d1112a2152ce4da86652965687e4db91c725d64ea2d0ec923121d686e41189c2b16b2d6c98f5321a64262d2935d26b136956d603d95b4b37726cc5b694df2ac957761ff95dca76f1bccbe493b7136952ae738904500fe4a6aac0cc07181256044da9211136e52accdd5a199d923b44add5a17a80e55f4bd55a15a3722462a78d4f11369684e0f180492215528e25194a2b423209c4e05a0f939214f4a0f5a0d93760aac0fd9526b41726c404382bb2dd15fb65ad89b113662db4a6f9562a647583c99b8bfd31264cbc882989d185a4c8499197ed264d53f624b94fcb4135eb410493feb40f554c90f5a058afe5512d01d6bf316168069fc8497090d67fe2f198e6b3fb147483f59fb9f0a0c6c93f59f9b2ce5b72adac13b2b6967de41189c0b3eb04cc89359f388ca11a4abb520d9366413c7ca808b24195c86b9092acb3e33e44c4095f130c1523e7f8948f20cd67be18d8448b33f46dcccf588982726222cf6cee532d1))))) (q (q (q (ReplayFast.packedGroup 6 0x23248c38ee92ddd3a3e3ec8921347d5bbe4df89b101726e444e2828f04fe0f6401f96ef2e023a3cae356ef936200fc4df83d927da270cc7489bd016a26ccdc889c5051e0a1c13f9b17121e2454c3f969b2d5e3e74c779ad534b6451cbea8ee32ddd3a3e7628e8f228e6eb67718358b757270c34386892c116ea68a288331391615e81f9856a64f40d48819326b0931a1cc245233a46626cac2bc30b30ad41364e289711052461c92686290f4241347e88f2d121d603e4be8789127a603ad5bd67b219e6ada922d24513916e9e4ea896d27b95b1eb5796c6b74762846a74ea7a75e3a9ccbb5b91b7226e8c4e483fb07fa451c4d85ba5b51635cadd1c9c11066270aaa7c419083a08aac74c93f31d16ca63f19b289d1f3b9c7478f90afa326d409d97d0a3c35e448f0954eb74319fc4a0890cb6eb249cdba5b9fac663ef487089beb73b123ca7d54cb891e532ad7bc31106c25e64d7b5b9b8f6a4b4adc8db91137e0a4c1459b9b139213f44e1963124756e6eb6089c0b73304440419298a74b0f6401f93a4b72f123c25d8486b72b26fc28383c725516e4e7688ec936d56b564db81e335a942a64e187cf215141b637d88ab20d96e464e1882313816e3e4e187e3357d477e09691dea60f46dc16682db260e26cadc6c7ed203146a68d4845708ba55da933c9b30f06178ca2e5363892e0cfcbd45853938a13f4c299363213e04dc7ca5363938a0c3c9b14f419f2a4ea401c8fe4a04340844e34f479e8e48a47a08f96a85f50bc9335b8b8c626c4adc4c2b3054145564d896ab0eca455494a5b87937619cccb15b85ac1e629ad10cddf26be6882dc1c30b06bd6e061df96e2b6ff29bc92956c39bbe5b0adbec9b70332012ccd25b7b8a7a26ec9ff85e313856b864e194db22264aba892d12535c23a14d2f56558efa59529d0d3a1136948de4dd853d246d6de67428e87137a0cfc81f831b09664922a5dc18d068a52eac0fd4ef1d1243d2d8dcf1122266c6abe1c9b52f865222c94c8ef32516936d26981f2a156ddebd682152831445688a89bcb6eb1f64db157ab9db25eaadb9c82313856dc6cca86692dad6dbe4e389810f6e4b5adb6c0bb006a68cadb5c9b7238e27c48555aed937619ccdb185e30fd61fb4d765b6993761bccdae5b678402449adb1c673347d6d96db291b936c61fb4d1f5b6591521fac48b5b63a372442448a599d8de66672db0c9c90a36272429d821525e16d7e4d985cb10f21dfc2f19234b6bb26ec33991d29d5b3ab475c9260a65352649949580a45b26cc2ca88810f1a172c9165b5b8fc619a44a49482a14342844de4fb185663ec27dac4a52e023ed44da5b59a2d64f2a922c89b24895e364d881032f196d5e4da817b3115616e4e3893f30b56d564db89492e5552264da8669295e5222da9d21b1f4250f2da8d76702a23e52da7c9b5138a18c44918f6b2372592284cd1b70efa4262a2fc82313813d66b56897b21c942de4dc89b7216e170c4c086451eb2517c7cb93d10f5e23827a4c9b913023d22da6c94930216d2e0439a8cb69327248d890e0a48b258c9225811a2d66042da3c07901164a6ada2d4f720896b868929ae0b6875ab454990f2b683270c4e085e3106626cc4d8996513916cfe4e491b132456cf60fd9b3d1392270c41989c0b67b480429e93a3136146ee90a91bab67745d496c5b3983be04dc0e45149938a0c248a45b37b0fe1f3c8f2c497007e4792d9acdd51196375ad99d7b32d5e29d4d094f6b938a18c44918f6ab663272427e83ed33f96cbe4d882ab258d6cb64e3851d07da5872873c7e321cd6cae4db89411fe547de4dd961b23696326b809a3f1232123cc645aa19a9e35ac9aa966326ba6a848fb59c5936646dc16699c52461504e7569412b653229cd93c93f12196c964dd82ab28da42029fed1b705aa4ff2d91cfc10c8a58a2d90d55f3237646c6bd5b1faf5a425a795c5cb1e556c768db82d525d153c6a7889b6b63719c49f859239392648c8b95b19938a0fb4d70c9c51f2a3e14d7051d99f82056c8ec5b178cfe68dad8ac669346d6c4e4da93f3249d6c463be9100a0df26dc2ca894d20dd40768e5859520396c3e16d805103b96c364e284912249697e4d8904f34be3e529cccf1b1e2e421c09d9399138954664db84b52a314ef61a293bca9030aeca40526b936a04dc0ef926ab61705fca655525aa4a5ebc4da56adad5a271c4c189c0b6133c9479194df324a26caa3dd10328f626e2bd0c33f2f413f2e7e58c0726b6559c5f08bdf14423022d83c9b51f8e0682d82c9b51f8e068ad81c9c713722614290500593620104802515f867e457acabc89d32ad688e4d9918120b622249f159d9b3b226da9dbc77f276d68968899a24a6434c8499154579e26515acded9bd136d641e1b49906b13f0a8cc4f54639e2e518aab0d561344568ce73a9a32b603271c4dc81532b7a3b6c7eb5a81aac26a02ca1d943136541967889064aa6b0fd49f683ed2a6a5e7acd2d9a5136d684ed0989b6b4ef69dc4d955ddabba271aa55c20f2955696ed2d89b6b4730624d1c57718df21bccbb855058eca5412cb1d9631375678e19f99e2a427484c4db598fb31e26dad7fc823138565c6cb889b2b2e70cfccb9593987ba64e2c97d92f139160e6c1c89c8b063252cc1858f3b1e626eab7cc4972df14bbeb578952aab7101c10b955aa1cb) (ReplayFast.packedGroup 6 0x5eb4dfb89c2ad075a0ca2589c71382224ca1d5c078c7e671ade9dbd325395e063db9780a48f014425d9246af4726f42ca894d0cf24fec4de887d0f665e8c96456d3929a5b4ae02d60f265d700e41189beb803172c4408606b7ff056c7635bfdad5e25044a492eb137a4ea4d875bf1a5626fc481798692c1e629adfdc9bf01060efc1e9929eb7e3270c5f0960f2dae26c4c3494df37e15f96bf289c2ab2f26dc0ad9596b7f363bcb045859928219fcc2c5bf78cfe4c3adfac9c50f46239c9265737ae6e619290bc21f0442485a958c20913753d964de94bf12923d949585bf397fa624adf8c2092f5a19fc9878b6d16b654927bfd60913813dc6c4a820918d9493692689c4b0d308241008c6d30d13e0e7c18f711efe2752df7c9b1007e0f64d1d91fab7db5a6c8849ba0aba34fb41ff95d0ab4356844dd54098efa5022df5c3452bfd4a6e03e929ab7d33a147438e81138a13f4d8c53ab936a4eac93781f72fc166d610a952ca113274c84488eb336a271adf3c9b135624b1adf2c2c705a2274a920d24113896f8e1559238b42f4a4cac19a16a20326ec3c19100b7c3271c9698a9925ad6f7e4a487e312216f76b429664b7b71f8cb4d89bd1f3a581c7c85b9d867e6e72795cf1513661e34a7288791e55422e18d908ab7b32524c575bd78f1a172ca855bd5989e3192de9c8f311ee2752de8d16b34396f3e4e19375106a5a6ade6c7d9352d6f264dd9bc9136202d44e380bb017227244e09201275e2724281821b1f3a26cc4e189c710f220dcb0499fd0b1e46bc4dc5bcbb0fe5ea2becc9212fb15c3631c970cb79326ec4d889c7139202e405d93af379226ec4d891470176480405a89b301726f2c2e589c0b797271c4e493af208a26cc3c689c328ba58144de5bc993721474c7c5bc793920854ad251af93661e348d7508b937a422c92d96af20dd6f16dd489c0b7871dcc3af5bc1a28a65ca994d73b265150561829414b77f4cbcd145bbd93860f6441689beb7775ab4a07519192f24642dd1c9c30fb24f6c957500fafd263ecb4d519b927e1f8c48b55018fb25402859c92321656216c4289b2affb1f64bfe5833924260ca914c9b3245248bc842919aa0df61fc19f9890a09b41344e352b3829e077cdb54f47937a26cc790858b1e8e4aca7a6c9b30b8248d47a692beb28726cc43c89b70f0626f4a9d945d0b2a1f943ef85c7328641bc7c95bb790466edc4df5ba993866ea4149828b106620dc41189c92476140c4df57d9b56a5c04bec5b518092078c0ee4eaf9372056c74a955532ee3abcda85203807a078c93950f782b6472cb7790773121545668696b31a324d1ca8a90eb300a35a49aa966326ba35f4b4795ef1bbe37bc88890f72066480c8078deb1bb63724aaf8d7937463592ddcd701092e24528add15b092e5e9cc478f94b76f20cc41b941e9f5335c46b983c11f526a2ad91db23137e208c4e14ec79d8e26daddadb8d2c116c8e1499ba9138620cc41b941eac571914b159b229e9726cc2e5877f1e953ce679c92b6b5cf3e5ca1985c30e553d2edaf88791e966b9add9c94133856ec611d9918ad4b421c097924e9eab26e43bf85cb1ea9413631e89c711d2224c969517b936e0144bffc9b702ae3b1e2608fe0a637045c94c57d9afb24c6aad2c9c90a3a4392771c31d24914fa60aa93e8a5770c0c95d4ee99ae20f046b957dda7da11c4bee586f9d0e3a0c4da8135275261ba803c9bf2c9e0214d3192f4a6df4dbc8034f2dae02248c9e65b8386f66e0add4dba91362270c7968ee91d8a5b1441189be9dd326c405d80b91e5a270c7c88ee91dc6208c4df80870a06569298dd701356a0d62773c9bf010e140cd6b4f2d938620cc4e44fd3937a34347e9934aa7cf1f8c9f358cd9ae2591490d83a11f4a6332dd4d3ed37521bfc37d86fd13923cb477389b72636101c202914713614c6e4e39ba12d36270ab77d1cb2d5e1b147f04ee7b7521bec77396a8a49b493453292589dcf3cb4dd486fd0df61d3c9f68ee737523cb43a793ed37222714b7789232d6e270ab77cf2d050e0a2cdd486f30dfe27247cc8ea7138e5bbc147893f137a1bf437d874f0e9a4fb4900827f26360a1c1459ba90de61bfc4e48f991d4e472c7988ec713854c6e4e1969b2d6e6e34b80931b2ffe49cc7638051039e26cc43c9231210a088c8bd4ee7921a5a6c4e15bad8c5e1d0c94e4ec79e5a271c4a09ba90e9e68fcb57828f050e3f84763920126ea6eb4773914713616eb69cb9b91138a2484b8089b1228e6ad4dd65ba399fe6e8a9baca91255d3cb6dd486ff13921034205914713616ebe318869eaddf6ea437f89c92dde1034205914713615bbedc889c5136a6ea437e86fb27da5fa4b4d89c2b757496479e93d0b7534fb4dc889c5051e0a1c4d880bb016a02e44e189b3375249149d789c7375663a44de8e8f2dde1d2c3c189b7375e20d44e15bafb75e26d4b76863112466d8c7968f3d24a224543f5969b200a5abc7ce967b0b0a6adc8a38fc111924dd40248ee91dc66dac826925924ae5a940f689bf22ea3e9c7ca83d91d6d6b1e1859ac6addf270c90093d7136a20d4dd7c9b1372227144e180bb01726ea492293af138e0a3cdd58e8f04fe6ebcae38ec5228e3ba441196eeb75f6e444e289b1138602ec05c9ba9248a4ebc4e393ed37563a3c48789152d363e74b3d8629228e)) (q (ReplayFast.packedGroup 6 0x40b6637902b205a615480b9c55391a4d04a378c39185a6dc4637902b39227234a379c5517be0abc5f080b53846706cb079336b6e32dac8119337332a6dc4e0d817b059a420405c914727d24fb48769a1d139272244e2930d138d61569ad960f266d40b64dc946f22ca4d6c7e5933717e6408c8169c2316d5459662189b9202e440c99f5747a6b6583c99b5ae998767154aa89344b8ab405c61d9340a0831bccd599822a12744bc5ef5b39894a6ce2a17d42f378a424c82089bea90b30ec6279484ac1b5834a8b5093a25e2f7aafdc6f330462d6cb4bc5e3276726cc5b694df1f7150beb07933726b6405c5ef82af17c226f4e488c6f205672349a08c39187630b4e0d9995220607ec0bd82cd267e54b4a1790811886270c05c93b302f607ec15782cd210202e4ba889c90df25a5cafd9245138157ee8e295fb137d4ece9d981fb332a4cdc5f09c1b17be26f484984e127d2451ce2a9ae92e05424e37c909310765d1a9d9c9c927666ba44e3815b275e5c0c8b253b3938a4eccc2a50939e263c4479589c0b9137224849569793924fb4b4b920f138e46444e25133a09e034aa17cc6f285e40aab65c5892d9550be05a9c8d059e41aaba3c9c917be00fc5f08fd92e8e50bc4df87eb07b244cc8bc542f9fb250bae48c9c30682583ce48960f266e4d6c80b8341391639c46378c6d36da5344bfa89b717e6472c4d98bfd0bc66a5461d9341268a5544e2b89c0b92340ac99b935b202e39c49a09c8d187630e488196d7332a30b499f9c1b18866db4b975c8f9f9630b480b8c392681723662089b9202e4cfc9a091ed185a30e2e45d33726b6405c7388bdf294e30ec9a0902b268a31b48ee9b6d310630dadbfdb7f1369722645395f69dd75a6c48c4eed9dda3bac1ab5c87ad560abccaf50ab82f205548555c85ae9a3a347c85c83b11a601caa09af9263d72066858d15314171fe5c1861717014b7696e89b4b8fb45fcbdf54ab9cee52aa95bdb471f2942964de90a513aa24ec95b56c79fba5abc4db9277142e5b1ad5dc9b7236e3f04d5d5149a2926742e3dcfa330f971e61009966a48f491c4de5c77867e65a4dcb5c759dce3e42adbc0870a060834adb55b187fa56c2affc3112bfd71ce4e08833138556d673c8e71310256d2e13da69057604d47ca904f384d417e4df83d920be4b6c7fe83112c2d47f648e91fcb4db26d44e284fd24d605f4b349a6cb8e33b6c89356cfa70a5b3a8face851cfa0aac89a808103f647d2a64c9b3016a0b3cb895be3aaa6425ab69d6d3136d4ff64dd859327fa26c405a9be2ae2b5c54a645467936e07c4a335c49936e0b3410a8195389171be3399962b57326dc260815b38b60b6c0289ab8a8cf26dc16d9466a55704ac0a4840d255571b64da830b092e64b2e35c041007e493ae1bdc37139145a62bf9168b02b60544e45611827244d4b08591b9a8e4e14c8d52339366163c3c19232b7871bcc3b09bc29e733ce496452c18b7a1cc442392c0b7af6f5c4dc5c6993721bcc3bf93d4ac6f3f1c3329076b1436284b1b988cb8cf272427f83ed040267f2a17cf930c4a50ba9bfc50334df69bce085a078a7a681ac03d88d300e5ef49bf5c65810e3b4ae31d0cf37d9488e1f184bf244570c6e1889beb8c35e74e2fdafb2e7661b29d3c9bf07b24e9ae2ec9bf38626202baed75d35ad716e4db80510982565ab81c9c7063a5c0aa2ec9b30bba1714a2e5c599e323c4478b89bb0cfe48fcb2a5c57936621e48d75c55938a39e41839854b6ff6dfc92a53dfa21a2702830c9bd20b641844a6858d27bd714e1e183bd2dc571469ad960f266d713e4dd964b23a547464db90ab23a2471aa9fc9b1010e0f64155953eb89b0144863567782fe3a1c7418e7f096a699a8abc2bb22ad626ec4d89b2a61b51bc9868f90ae575cac5339676b8974c2c8a25b13936a3c5478889310afa6c4ae24c9b71372271c25a8ef0b88f5aac3b29238a29b02fc8a65c45ad5a25dc8725c43a4026f149125c41926a246c48c5c3f8e72096c4dc5629936e0144b145c3dad5e12d4c485c2bb12270ac4865c3bb5723f82e1cc3ff121d70de1ff95a4b86b34344de91ef26956886af79a20ad8737549ae96c2aeb71f8cbad4eb59d6e3ad426892629d6b3af475a929ea29f26e428e914ea62f4c5c9375c33826a6d9ae18c3d91dcd70bed1b89c6b467451c7c89215006668cae16c3872e3170ae9f691c4b8530414e13c03901a570064e085950f1a7002e12d48113894c46a369310b84705ec8415c219136462aa71c6830fda538ae0fd5f101a570760c490f4a97f46c429e9312aa9b5534a5f5bf7b7ee26ea7b2c9bd0fc63d92e0dc9b717e64844df95c19b45e6252e0bd551290a313c90f8c40a56726dc0bd92b2b82b208c41b89bf0a067042e09c9b9138e0ffc7785c11a2e6292483f55e982fe57a2849d4d921255f164da9b932f89703ebba940ab81b4acc4db5c0ba6c619fcc2c906f2f51480e90189b4b81319fca1dc941123161a633f96eab5d76baca1e549f96da26cc4d894df293d5cce4de87b7129a5cca778c9b7138e473c83a8ef11d5d6e96dd28d70a4ff271c18d844f24fd6ba6b6b9b7135d15d4e158853509525d4a9e3c9bf073e4f1ad93c9c9324648ec4e393ed07ea6c9a9a4c4ff07da4bc29a3d34726925ef468c5bf1b7e22dac81196d730d24ac4c5389b30412) (q (ReplayFast.packedGroup 6 0x705cb078b5b25fa4cbc5f9976f36462702c9fd4d32b2e50bc815934518de1bcc4da8c6d055e2f84ab3935b007e64fc4e187e324421df44a4867f27ce5be489598af3652583c45888af138a271cb6b923f37224eb409d91c318765c5cc11944d17e6527c9d591dd22ba413cd145221936e4eb491089c4b27f534cacb942f20564d14be88c6d18de2724c9f89c30fc62f84ab3935b136a252433f960f312270acb6b89c5137e5c5c9d69b8f293d57ee6168c39345e583cb6b5165a2ca4d14aa88be12ace4d6c61d960f2dad62965f0956726b626d44db902f316e6292c9fcbe12ace4d6c4da89b7205e64fcc52d71716d6408cc5257d1936a31b41578c6f05225f444e289c32bf631b44e1853d139220cc4e055fbb91a26d45f0956726b640bcb8b960f3149723633f9bd8a443270c5f0956726b626d444d93e7205e5c5cb0798a4a85f565c5f0956726b67154b0796d6ab2f565c9ad960f266d565ea6990172b2e534c616942f244230b4e46902b268a31bcafd8c2d285e72348158c6f38464d14b4b89c327ea6cf44e455fb988257eca42522193724594815934518de724461d92212c1e5c9a910c9c92442270c3f1867336d2408c99b94a7332a706c5ef894937be6f64876817b3856530c4e297f1137e6e44a8b830d371e4ea4b8589b2ab2f30e49a0902b268a68bc4e18c6d18de7244acb9c9118da31bcda092211882313c632986f20464cdca53986b17be26ccdc789bf378a44bada0c9c30fc631bc3399c9118da6d044e187e30ce657ecb079337294e6654e0d8bdf37be6f64876817b29862714bf891f52c196d066208c4f18ca54e4c379023266e529ccca9c1b17be6f7cdec90ed02f6530c4e2960d2fe1565e4e495971386272438382ab368227245b580b52c1e529c8499a11137d6d068119337294e6a54cca9c1b17be1df43328195007e125cda08b5b27663ee4a9594df378a6ef4a2e912f137e6afccd487e5366e18fc9cc97aeab2f583c3398707294e66545ef93e737be22bc458868f247e608abd7d3a9039161beb5f9539138631bc63682ab16da2dacdc785e32fce02d44df9633272e021c28191ff22a548869fa9220a67f408c99b5b69938619cc4dc81fb16da2dacdc785e32fce0b3c4df9633272e021c281930b274e6b5c4e298af37b24724b2c96af136e4fb4aab8ef0ae4f4cdcd4a99952e4e2d6c9d95727ae4e270aafdd60f0eca4cdcd4a99952bf6270ad9ec83313814fd60ca82ab0a7a6f149fa569793865a5c4e189b7367a5c9c61d9b68ad2f2724cf489b316da5a5cbc590231876620c99f5221b8365a5c9109336ae2f30ec99f5c23985a72348158c6f384672348158c6f0ce650bc0fd9345185a534c1679717139261bc4e199e90fc62db4bd782912b2e58c44e15597ab2e270ccfb93a6ab2f2714b2c89232fd26f64acb89c729d64fb4022815b0a3a471c8e799fd25d63b641129a651f295ebe81180b529be5d245ef94a71876477461b8b5b2a4961be4e199e930de30ecdb45c23936667a44e15a65811e6992acbc7e30ce659644919bd9138e53acacb5b69a93e4cfe61b91dcae2f639c4e29717104e2702b8bd717274d639e44d91c8b91b50bc1558c2d29a67154e4681fb31ce4cfc4e158e7b1ce02d4db49c2317be583ca5358e783f60aac4d98b6b20464cdca53999538362f7c2ca82cd02f642044e1920138ae2702db4dc1b2c1e4cdab4bd9652f16706c5ef9566a67f47b4cf48b6d20464cdcd4a999526b6405c9a0933f1872310c616877d0de62d6cb4b940ab67b1bcc3b2986f2c1e529ccca8bdf367a5022c37dc1b2c1e4cdaa17cc6d205671548b2960f185a5cbccca54d3a9a650bc4e154d398da40aca69901738aa45949a08c39185a61bcb0796d736d2270ac37cb6d20465b5cb979994a9a74d6cb079336b92326e4621910337a968a65b5902316b6529c9978c3734524bf2a17d42f3922559c9ad94d33922559c9ad986f3922559c9ad901731ce30b461c9341268a68bcb0794a6b0df26e4621916522064d146328c4f1876583ca5354d393662dac81194a738aa30ec9a29a2f23ba55446168c372412534cc379bc52f5d61becf498a6a9a7534c4e057af8de62dac81189b30bc667a4c11867f136a2d6c89787110ec21c3c3b397af25fa26fce3f932f105e2fcc9d6986f2e922714c58853d2d0a624431c89470d5e6f4a904c9b9188247b4dea5ae98206020c06951e1af6e6becb9d91e0a3ff0c2c96d586bb2ca26dc5f99c1b17fa26d4c35978b1882313ade1c5cb130252d2c73d8e7136a50bca6f9c912ace4d6ccf48b6d2046529ce2a8c3b268a477461b8b5b2a49639e15594df137a50bcde29c912ace4d6cb0794a738aa30ec9a291dd186e629433f8b5b225e5c24bd789bf16da20bc2f199e931ce6f0c38787670e2647fc41793ad138a5a147de8879138147fe5f9932f220a301c6049af923c656048ff903f0b7e6ba443f85f324116ba67de987f0fb25a144e284a5205b0c348e6542fb922559c9ad8c6f20567154b0794a6b92326f4e488bdf17c20abca17987f067e0cf44e1902d17c22f7cd748bdf13866f14c3f960f266e6a545ad912f276626fc2f18fbd10f22702d74dae92e8e270c61d9c55268a4774d178c37185a67a4c2a89c30eca41044df8823138161564db8bf5292644145ad99bab5d36ba49ad960f266d) (ReplayFast.packedGroup 6 0x4c7ce419561234334048d056cfad9e646a93dc9c72502291c93d5c2b82ae4114d5589c0b45326cc43c85e30efe5bd2cd6cedb3359492e498896f10de492aa3ec9bb016a51f2c30c0bf040e61828aec9bb2102287c91c582f937260bcbc35a939f8e066c4da9a93136d4f364da817f092e4f329d5cde711f237a2b9cd73923de26f2a26d60f38362f82c11d211323e436ad52c25735494d1e5f99346a3874ca486d57bdb23a6014bde8d14b72368744e2547593760b3405c906ab0076db47c8502d86f640b2cc6c18905520a82920c9c50c6225bc4979240a5cb4b94ccf998c9f9f421c31889c509fa3f3a99cc03b1f293a5e9d48f951d2e4be28fcd7ad236e47e2c94c9c725ae64a499c560fac1e624cc01947538096ca64dd867f30754fde9d493f71f2944868909a84b87770ec4db4eefade63bbc940512bb8a64ea2b7cd17512c645caac8c6f32b214886b56851d25a96c8e28b851b2a41705e81f803b27c96296c67976930ca485e8819112b27f557cda98d78afa326dc02882d51d954b06c49919f204552b680f94ad2a055c2686d919f20614bf69d48f9503da4b72c2bc3d930ad573eb5784bb122953ce200831d29e56abed578ed12b9d527e4dc93c1332d448e0289122afc726dc16a9628b52b6ae44da514f842e453adc2db5f13714c764da893126395b5e7fe9240a3cf479ccbd5a49a72e6922cebd04522095dcebb989b4ae335c641c69134ae335c64ceb5995a64e5542db4c2cb04be023c931521f939214f4de352d1a5a221544288f96a20b1474100937ea14715f48514f63b80a436a98ec57d37155c2e43a89c0b17b20d44e05783906a270abf5dc3f2539444e62090dab77f25343db880eaf1f12d4cea5947a50628d49425573af365c84ab9532f9372310c8818ea598966572a6ac7e329a93aa67548ea4b807700c4e05023a046624cc019475323d4d1e99f8bfd3006706c5f0991ea59726d45ef92112595706699d9c18a85f40dc9939341241250bad7ed037264e4d04aa8942eb56f2264d5b5abd937e48949139abd2f5a5aacd7e4fb9a67e3ee2c02cd31300964066989900b00334c4c0056b3ad664d1ab8bd6b31a355ac6b589346b8ab5ac468d503b98c640eac32cc6330c93f2e7e58c38a94f3f2c61d50179f96405a9add35b18714c9e9ad8c3aa06f4d6c80b5525aa4a40da818d52520614caea928c36ac1f583c9955337ac1e4cda811d023265543de87b89b6b343270c41499a09de33bc44dc4eaf9d5e26da7a0c17b1e815586ab093269e933d244e359a78336669a986d61b26197056e0a89c8af8b5f144db4f479e3e3d1a7a6cf4d13816e5e19f9b96a9970faca65599db33a26eab2ad65513754c86ab09320a8af3c6ca2b56c792825b1ae24dc4913714aae0c892aaae575cac4db55e9abd226dae26dc4d136d66d6cda89baa6934d244e45ad1b5a226c2af3c96f2bcd57ee41189c2b25364a44e35af391266bcace2c2d533896db61a09b6c9f6b123c7da5b1b9e266c6aa31cf1b28c552dea5b89bab8df71bc4dd5677acee26dae08dc1113915d4e1eb9752b10720d44e05375a6ea270a832cf1320c945968b29bc5310644bc4df9aff1381620e8b2988316b6583c99b935b2bf62724acb8cf717be529ce2a9717136a565c67b8765265e1bcc621960f17be529c4dc933726b6715461d9551328e5e3c8b2874f0dfa1bec3a89bbf22255c5e4d98b6d29be02d4a929717328e5facbc198bd18866594b8589c3136a19cc49386f316b6583c5ef94a729be549461b876536ea1f64ca789c728ee5abc28e815b27da4bacac0931d17ea1df4a0586af0bd2179c7b192dca227270c889937513816efe3fd87f9249d4cbe4da932f0f06502c2f189c2a65f2d6cb07933726b62f7ca538c3b38aa26d48b298832bf62724acb8cf717ea4cbcddf89b533d2270addfc9b918865544ca39783377e4414a6f80b5180e5494cb2970b2b02487c14889c336d26dd4cca89bca43f65943398927243e270c0e581cd0fb26dd448789c727da14749755995b8b6271a8b2cb5b2766583c8b299952dae1d94332909513854596636960f266e4d6c8b286f3370a1d94339995eb70b583c99b935b18da4594dc286f30cfe474c4e153b398da583c99b935b13662db49d994df352a71548b28fe30de66254b8b97e32a4a56445f0588396b6583c99b935b136e2fcc5fe9a9538aa620c63691651fc61bccc4a95912e2e2f84a4f932f220a4bf44db86f32b2226d4d0589bf057663cc90085ef0bee5c248f192c11381620ec419bc5138644bc4df88231381620e5ad960f266e4d6c5f98bfd352a71544db89b517be620c3b292110cca5c5c61b99472f0662f462197d133fe270abe8c9b316da537c98e54d3a7da51da8b2dc5522c940ae9d4910ab71726d43b29b8aafc72fd44db89b316da537cbf158a7a05e2fd47e597172c1e629aafdd5fd13816efeb079bbea3c32ff48f09892b70b2fd47e5902f38aa31b47f19895370a5c5ae0cd341383145967f19165312970761579c1cb8a371446379c5518763f8cc4a9a0d241150bec4a8fe2b83370647f1516598765542acbd59717c2559c9ad91652b2e2f84ab3935b285e4d14afd9597136a50bc8158c6d268a00fca6997d1327e062424b9217314a705cb0796d6b82f26d46368189055e5f446378be12ace4d6c61d97172412)))) (q (q (ReplayFast.packedGroup 6 0x26e44c098490de6224c4d8803f38d267a47aa8f971f4e72ecb80849739b65822969d2d31366682c4df52d393824b4c0ad89bf2376178c4d891cb1066484cad29b29086a70ec8db92e91e5e1a1cb0452d3937e46ec44989b9309227044dc99e90efe1bcc4d8803f1302503cae98fa711a672ecddc8f2f2c11494e1ff9972b0873ca4c219004b47b68f49d451bb938226fc4e396c12c66140cc915cdb9e5e5adae5dc9b50bc626c41ec86f30efe4edc9da92732752020cb74929902226d7ae01db3d2c1173364e189c1399a700c4e388930fb22484d9e9cbab99b6784e6689b53806271c4e19659138226f4e6689b50eca24c4318959539b6270c4df89b1239646ece0189c7399a26d43b289310c62494ce6d92d3032a11fc4df8931388a72d2969dc03138e73344da87650c626c4ce6d91cb137a270c25d883125a546ee4d9930b348a48548dd840b228a20c4af899692d0e010441a9b8aa377691441991bb033250728ddc9b50c6224c43b29a4526164854339924f008220cc947941cb96b270c3ec9cb4b99b2704e0189c7399a46ea909dbc52745644e4e399130c8658228ddc9c33806271c0bf9cdb137e26c48e589bd097646ec909840b081a20c4e5b89b30b0e4b4a909d1bb136205fce6d89bd0976270ce0189c7106626fc8e590e51062145c28d9213138e472c2c392d39386178c41a9cd6a37726c40bf9cdb137a6eec25d9c03137e472c8dd93ed07ea102c2069cb725a626ca8ddc9bd1386700c4e3883339b626fc4d891cb21ca145c28d921339b6270ce0189c7137e6b940bf8921388a26c4ddd9cb4a5a7270c43c85e3138e20c43ec9869301e4dd441a886f10ce3f44e2092e935761ddc7c39ba313aa4b4c4b6883d284257a63a3933ca42726cc985986913660b6c25d817f2216484caf481e1237609048a183e1247972d64e188790bc620c44198893301e58cc9ba9b9f106a6a6c43788671fa272d4a1092e938821ddc4ea9ba325a1736ee6d9c031382271ce66c9c3112624fce669832b9b727044dc89c33806271ce6d972739b2700c4e18831081a102c4de89bf136262dce6c840d08160fd49f689c33806271c4dc8981137a1bcc4df89b12ba64adc9ee9a2901ee69729eec92127b962de4d998b733a257c47cd807d1386271c4dc87d930923f4491f93752c7e4e5c8aa5cdb936a1d9431898fb36265822972c9b90de6170c39892e4b9b365cc4de54178eee505a9eec9b938d21bcc3bf93dcb9af5dd47e88f9327726adae6ad6091385700ee0189c0b9a7270c3e786732f06727a8ecd6a72c11445ea47911723b173468b594e705aa3f847e088312e8a3e4a7c4c9b50c621d94d8989310fb219ccbb99c9f1f12733e2f393d6b75f1d943399baeb8073fe44e196313246140ce015ccd93863cbc3439608b9972d6cb0789b129be4cacb0a996518d973269f6889b21c9731e7979608ac93472cb5786c53875674ec7299d29ed727144da8673124618c47b59648b7770b341579bc5042a0a8295bd1cb1f821aecaf457d1afa24ada9eec9c527ba6fd4ddd96f8b98b601c6a75cc397fa4b02e60d455326972fe8e58fc10d76550a7adcf531eb572eee5d8e8eb97b05ec0c092e8b9773cbcb045cb9842a6ea49d15cb7a6166742e5acf1f1e464f72e58c215396161ae621986b13714cbe99f9995304a524c5ef932b265d72ce3a7890cb897611ce255cb1859a6ea415052d18e8e4b42e57c67325d156564da86ad2b2972b64549774b04b4e049974f879f0e6092e55cfa503da1bb2e54cd473239729ec469900b94b25b49685ca3868e5302d6fd24d22ea6b7ac68c9c909fa6342e50d20137524b0ae4fc92122d6243a7c4da3f12223e249775c9d890641dae42c40739095346a68921aa5df3ddc9775c9b862213f475b5c998fc619ccb2c90f7138d725ec019c95937e0f6403e9bd2ac1b64f4b065c939ae20f246b957bd99fe5ef2abfc9c5237e06d4abf512b937e0c4427e92a31d6e44aac35d38130d5633e9c098cea9a31b94dd25c8b986a3a92929cf371e66494a8c8cb6d0bf22daa9b4d3690a51483e0c0817b32bd72260ad84c138754fa6af796c2af7b5c5cbde5b718c564b72a37cc6d30dd6a866a39aa0a08324dc48e8910b17f5da4c5f585587fa5d8a9b7d36f0b054a8e4df831109fa4a8aba3c8992cf5431e0bf90c6b7a726fc18884fd25b569966379bc518d95ebe27e963325ed4e664e2966925116cde33f9b4cb20b26e473e9904b77b4fb4bd9847f121962ae4dc8c43220662aad08d93f1b9167e627f99f8a1275544d17972f185958368f7991ca3eb440cb0958a5a4224e049088c6d314a5cbcb0a8c4330d7312cc37d1032ed1629661698a4b4b35b3caaf4fc98afe3f22b4bc9b5242231b45ef969734b25fb2da0c5190a2a274aa8bc31106c5681623b8358a23326d44989119295e68147cb5a21a70a5b3c6bf901126b26882cc4c9b102066622c1dc9bb0bc660eaa1cc08728715c9eb1889c2b45b24fcd1654859d0a3a0c73e96ab0eca5b744d854139d72504ad9ec687121d49c60f1804924e14fd64a0906eb8ab33fce2a5123a396448ab4bc9b11366537c5ad8b6d18da26d49088bdf2fda4c7cb978c42b72f0fd4dcb5b898a6a6e22e11d30b1f2152cea5989b49fef19947fb54b38eca52cac8dce7327824c52e41ccf7188626e44da8be12926) (q (ReplayFast.packedGroup 6 0x6ceccfe5939892a64e2e5bc4bb02fe72dc0aa9b0eb0cf619cc06573b8de61dfc9da5415a6160f6482994151f214c567c8914502524c52cd5d9ab207d5266a4c973b2e516e9e33f983ab397672c4e28b8317026c24e3f8613374d632e4e1887310ce4aba86cd03f136a00fc4498f95275249c4cec90d92d5e632c062906f06b544a644e9128a04325048105cbfaca64eac4ea52ed91264722da1c4072f816a1633f89493121432e33f90caae87271427f9743350964ce3b298212b9264cc8e45bcb808a43ea902cd0b137a64f4c215705b4265abcb82890d240a6f2a86cda132e0a480ac42d24d310a1ddc86c5271a07e49c47ca53198fe64c62c50cd011a2a6282ba1c9c509fe5d0aa27cf5d289d445e62c9c3f18ad3e2e7438e852ed557ee78e8f1f2e7168d67928f272e713e2673e8e7f2ed5610ec8e8f5d2f794db6e5a89c3355627029bcc07d20a54026e5a89c11d53272437f9244b9a3714ca505993b326583ab94d7292b0171764df820d208a7172e5adcb539a23aa44da900933d2270a804c9c31d5226d449186730eca18c479e96ed1e525654804937912b216849b689b33086443c7c489b124a272d48e587d9346a57ec4e0883522d64764dac89c7097626d43b297ad1eee4bbc7c5878112fe72ac92199a70506445cbf158439d5226d4c2199e91385734610089b8abf75eb4900828b30413e26e5a82011f123aa44da89b933d2270a7c4cea9136a19ccb768f290eca72d4bd698431f120854afd89c29f1326e47c489c2abf71f64afd4f899d5226d449186730eca18c479e96ed1e525654804937912b2610ce5a97ad346a3e22887dcb50402443aafdc6733042179ce4f510f937a26e4d1a89c2b023486c3719ba4b46b3aa44da99e9308619cc4d996ed1e5272d4bd689b1346a2704bc1916b30221ff449b8945221e5eb44da9659138e57ec33996ed1e521f8cbc19811128a24dc3fe8765387a67a44d989230c624944aca91cb39a26d0a887d965136a492c49186730eca18c479e92430ee65824ba299170e2e1c54bc490bd1ed63e5c4b6910eb68726fc4199659138e0ffc92586730eca490c8db87732e4e5824da190f325da5d1428c9cbf0e2a07cc0f7978929d26a2c9515a359d5226d433998432dda3ca4e6989c0a6df26fcb7197592752020c1e392a49d5372d41008ea8abcf21bcaf34ea993723aa44e1936f309268d44df89c138d2161cb545a359386208c4e04ea99d52270c41189c09d5326ccd0589beb99b0c2cd2f536fa6de270aa5ccde71bd2594ca9488f9297146ee2549938b9770544bc7536fb96a4dbce5a9cbb137e46ec4d889bd399a178c4e3960707b200fcbd6877f276a3aa4d1a8f2f0d0e58244e05a35a3a6710c10d9a34a6df08044dc5ccdb41626ca8dddcbb137e271ce5a91cb0fc646ec2c58595399a178c4d883d9007e5eb4e1e9c8723f270ec7e0815b02a226e43bf93b723a6419c14581e32b063e547d39433326a2702dccdb991361733634391bb0b2258244e051bbb97626fcd0589b2b977208c4e05bafac0e600a799d23f25d171be0be9840b1cf271cc739c6f07fe7122e5adcb513853cde31e94c4b08726d43b28631124619cc79e9842b96b5dfce5a5843ab2a610c927576daeea18a4bb65cb5938672d479b8f33137e6ebc4da9cbb0b16682c4d95cbb938272d47998f37375e26d44df9cbb237620cc7118d47396a3c7478f9739399a33dc6868b5b266e3ccc79b9baf17c2583c9938c0926de4e048ee89b1242626d44de93a318da6254bbe991d22ca4d2c87589bf277a370c79a8b83225a472c2c385890bc62fd48158df734424e8ce4491b725d21a1cb545a219baa682c6868f1d1e3e5ce467b8b6b34526a04621949d263e353cc1b9a20b977682c4d95a219ad64d54d10502b936226d44de89bf007e0f640bf849732e60cfc81599393096623cd64808339766c8ca09960aa42772d47998f37375e26d44e089bf1372682cd14536fa04a70142c48bf4b75f248cdd758d9b1b226f2e5ac9c3399a72d48dd89b50eca18c44da89232cb219ccaca924f1e524dbc8025cb5b96a270a7aad21b21d172d6e5a89b3341626fade0d847378172d6e5a89c0a7476f149d15cb5a37672d47aa893f0b221f8cb1196089eab178c4d88f5524266ca45fa91bb396a6bb45f08df7292631b44198e2325a67334d5089b11eaa484c8dd86f33092474c7979608b543351c4de91ef19ee343499b8bfd31266654c4a977d323a26c44df93bd1b8645949a590eb1baa44b4e02986b293a3614d505aed92466bb29dec03f07b20c449d28a3b2f7d72d699b94930bc626c47aa921336522fd45fe9893264e31b48dd88331c464b4c4499ccd137e0f646a3916519ee472ce5a89bd20ca24fcb2c87b717c270149c091dd312a5ac487593bd127e644a9ded86b2f7a4ef4e2288e924364d446ad98831062720cbba8fd123224892e41cd4716b64cdca498bf517fa624c9938be1380a4e048ee989519ee61acbde8d691b8644b447388e924366494e418d7d1a9e4d646b28d7920224fa46c2955eb88b3d3c96a9c4508fa11e4ad99abb1ffa4ba4481924ca05705fc23e847923ca40aa9dec3f52f624ef4c6f5cb5892e05fc449803f07b212ec19f9b97221656cc0ef91fb1ffa3e8c9e8924d11fe240c7a79abb25d13d564e091bb137e71a4d0589b2b8d3) (ReplayFast.packedGroup 6 0x3e647bf50d1904626facd0c9c1138626cc79a817f10662724ddd9a05334226fc4e089c3106627249098f35237605fc24b803f20126eecdcb8f7330960cfcd649b232c664342dcdc9b90de66a2c8e9853d39694f164e189b3138220cc4e49213374e68142f18497007e05fc19f84bb33424f144df83d9277a6e0cd64837d2c664dbc88591cb1ee6612cd91952109e641fad02c9c30d0e1a24b044f739382270c90989b3301e178c43c833f11261d94cf08673124672bcc1089bf0eee1bec37e95b3379e5a6cce196a91ffa24d4a8e8f729e6b484c19f84bb1382270c41989c9136a1d9431899e1137e0f6479a8051340a3ad44c089230ce671ac9289b832b566e6c7d192e505b6712c29e84752e5e663c89e5c4bb08e67844df89c110662724e2592e6b73726d43b289230c6219cc79e889331f627044c086f300a212ec9e89b9b05aa58aca4796791f2d6e6e3399821248648fcccf9b9ab5bf6b7c92b4eb5b08e26d4cf089bf07b218c43b2833f138220cc4e489b93896224c491867338d64944dc195ab25ce14f475a90cf0d527024c609226a5cf26d43b28631124619cc9288893138220cc4e492e7219e25043549c093386630437e940aa5cf26d43b28631124619cc92882db00a267844df84bb348a3b2c885904503e26a6c7ca8fa31ed53ad619f89bf07b26e0c4dc930b05b60144c2384bb348a3b2c88590451f2207c41828eb4b40b26d44e189c1032a681437998fb2b925822906c3d9067e623c4c089b50c6271ac9288f3d06b257cc7fe8381249a483447393d103da50cc2e192e72a856526c2389bf261671d2d02cf35242626d4cf089bf1382270c41989c91f8e0f643188765067e26e49859969060a248ce359a049d6b26e44df83d91f2a08040478eb49e6b26d44e089c3106627244d988791e6a6cec8049a8a9e6b270c4d985e3136a3cd4867878312824f5c37e99c29e6b26e479a89c31366178c4e08879242626d4cf089bf07b218c43b2833f1066272444989230ce655bcc079c6b24a23cf4ad599490a7a11d491398212f421ddc37d86fd1ffa6f3c77596a91eee3ca47b95949a42626d4cf089bf067e18c43b289230ce671acad589b31382603c4e185e31066272477d956f112621e41ec84bb201265241669ba939626e24b4482a733160cfc2068471208a5e84af98ffd36465be4b0b598ba1ca121cd91998b26ae3eac7fe9241310965264e089c310662724804833f136a67844df9b830eca248c31886731e7a49444d9980f1126178c43c84bb395e60848db87770df61bf4de78eeb2d523ddcb198f151ee63ff41ac935708e20df4d4d9949369e662c7d181ef33b13dce4d98631248255749268f7333824f4279ac9c31366178c4e09213136a67844df83d90eca20cc7e3819524563cd496186fb2c12120ccf089b9033226fc4e48191208a3f1c31890092ef64064491847f08ee6a6cb6b97a09e6b26d40ca89b313863f1c2f187651e6a270c4d985e30eca1becc104f35a5861bf4b4d5787937261ace3a8c0735f656040e5808d2f0d484e4e089c3106627244de8875242626d401f8f35137e40ac44990590fc614f47fd93a338d226048c986f3272658228c9d677127e1204a1f9ac9232623a479b5c69b08e26f43f183d9007e05fc3db887513724c2ca0a82172b1671a4b999608b8d326e428e815b05b66394cd29c6923964d5c8bf92b4a7473fec4e089c3242626d4815817f219e61249d14ffb9382270c4d98ffb1382270c4d985e3242626d40bf902b137a1f8c37d90cf31de26f43439a2d277243da7fdd0652c1141664e089c3106627241ff8497137a21d4d85900920b140ae79a89bf242626d40bf89c1137a1edc4e18875106627248158ffb32562604bed9937209a26f44e187e52c11413682689b5308e00fc0bf89bd0f6e0b6c985941502aa085c8e88e7b262a079cc3d8481344250fa826c93f112611ecd16904d30b63ce48e592e51f2d64de4e189bd242640ac7fd97db308e64dc4da5a21a3266b22bedc9c110ea26ccd4585912c113fee8158f35137e484c4da89c1138620cc4e489b91ff6611ca0a8155326e58244dc82db136a05fc4e089bd138621d4b99847b2fb668b27fdd02b1382270c4d990652c1164de4e089bd0f6e270c43a883313924024c9b893f259140ae79a89bf242626d44e089bd138620cc4e48f9d113240acc2394151ff626e2815d213136a1bec4e089b331de270c4de85e302fe40ac343847b345a4ee48e59ab6a05727044e189bd201268b279ad04313814e8e4de89b9334a472cd165ae59af2356c6b25937b26e6b92909c9c32cb226f2e34c4b5060a0c2ccb48eaeabf757ecd755c75937e0f648229c74b51726cc2f19970b3831704ce0580d937a241c485980cae5355cc951580da5921ec47e85051937208544e3815b059a13040bd80512fea4144d5499d2b0ab61544e24ea5937231048f68ea49d4726e428e815b278265dc7788eaf275e3a8c77754b989820124d099c89236e72f2825c9bd20964ad4ab49714b7d70c44df54fef82a2055ce158f95368e3e429d5c48d0a160f747d851d5a7f64752854d3972151594eb2993ab1fde52e29f5d88127d63e42b84c9b329be2db4cdd9708b6771bccd9d51c3a3865e72d9dc77f36f553b68e5859520ed63de40c881731ee53b2c8dc9c907fe39ecc8d8217210e))) (q (ReplayFast.packedGroup 6 0x52aca8f8fef01b23f829f5c04106b158de4e096371046270ab1bc9bf2c6e0f641ce8ee6ac6f270c90989c72b2a26e4e5789bf2c6e26d43398e7707b22704379876539425bb4c2393eb010e089c7fa5637937e270441983ff308e677a7e3c483138626d43b28fc70c622704b1b892338d6208c1a189bf07b20c1423b8358ac6f58dce579847310158de0c89caf2426271c1ff9847138258dc4e08823138558de4df941d1066270aacac9b50eca484c4e383ff395e611c25a815b05b6565402899e12e0658dc4df930b32d23e44e2d9b0f2ab61b6c9845595a426271c25a83ff0a3a056c97591cf395e41d44da89c32b2a27044e189bd10ea484c4da8765395e0644cf686f33292669acf6d213395e120c4da8fc7138e0ffc25a90750eca67b482b97ad334e248c77d5057832a26d47e390573506248c77d5595ab2a14f476d972f2b32080416d89c70a3a056cd6296469db7080476d5599ab323b3c7ca4edb938e12d41ff851d02b64bac8e782db136a56f477898e51db619947ca804503ba1b6c4919772ab2b27044de88752ad20b6c28e815b136a18c43b29847096a248c3f195952b323b3ce4c8f9525923e8c4829963136a1d941ff8219042e4f048298ee529966a6c7b55963b58a591aacac9bd2b2a5352ca4c71d0e36271c1ff84b520ea55a4b7099489df71aa4bb959ed938e0ffc25a851d02b64bac8e78201136a3f1c16d851d02b612d4ade98e51db6248c7ca94672ee5415e0ad9057320667b2e57c9c11d5272bc4e189b30bc6484c4e384b513820ffc77d817f24a6681429e983b25d246dc3bf8ef11372086410b970333793bee90989c707fe72bc4e189b3138212d44da9b3b1372473cd538efb137214740ad99e1137e581c1ec8765067e178c0cc8fc7032a0644cb493c132c64114c979a6f0a7214cc239922709e646dcc72955533563b6cad74efbb40a26e44da8765138e0ffc2f184b51df614f491382012b4246dc7784efb936a67844df87650bc6270477d9c370dfe6e1c9839ca12d6940764dc9bff1d5e013c9e05caf93823aa44de89c31366178c4e088792426271c25a9caf02fe00fc24b87e32c664dd4d5f9397137e40744e089c31366178c4de9213138e0ffce5787e302fe6afc4df9375272e5b0401f84b502b6147490f9a05344d40764dc9a8b36be6cecb9d901d0b22480c9399b992c1240249d491fb38da3e7429c853338a64de494f5a27a5d6178c4e3983b25d246dc3bf8eaf343e689c0418ead253172be4da9b3b13722704e579043137d72be90989c7096a0ffc83a9569136a6cec4e189b331cf271c1ff89bd0bc6553477d98e7389270dce57848338256cee4e089c3136621e4d459b3b3969704e8db9c12a427270c4e088331392484c79a922b1d6a4b944e089c31066272479a92131d6a494c2998539245672dccea89bea5cb26e4c2492e524a614f44e1817f092e00fc19f89c12dc65a9cb1f86892c114b9682189bead4f17a4b044eb5a42648ac02898471e6a224c19f84bb1382270c41989c9136a1d9431899e1137e0f64b038eb513722604b53867312465bb4e358f3d2b564b944da99e1137e0cfc31887650ce6248ce3595ab13721bcc4e09ca133d20654cb48477334e5cbc8db920ca5cb4b947b593d122ea49347fe97a108ea58a42f49608ac531bcccf089bf0eca5024b1f9b1d2c5270acd9f4eb5938220cc4e489b533c226fcb0383ff243e4c2ccb49c5b2e5e3ad2915c9c1138620cc4e48f3524260cfc25d89b30bc648ac0bf803f24a6681429e92e9307646dc3bf89b9393a013cae58823137d48ae4e189b30bc6270441989c91e6a0ffc909833f097626d43b2863133c226fc1ec922b1382270c4d9887910662724d459b3b396948ae4dc921f374e72bcd0289231df646dc915955cab9726e41ec960737064f04757555db8d66e0c757522b938220cc4e483ff136a67844df921f0a3a056cb0383d90c621d942f18893067e12ec0cc8191245665a49e09045325e7254cfe85390a6611cc91384f3311e46dc3bb878931ca5554cd5835b239a00ec0209c6b1ffa3e54aa2892f125607b412e8edb2aba3eb4ae54f35a4260cfc4e089c31e6a05fc01f849737366f04b718823137d6f064e09bc113726124dcb89c30d125822dcbc9c1138620cc4e492131e6a6f044dc9b9b372e27043799ca1308e00fc0bf833f07b256ccdc18305329a490cd3091b70efa7132dcbc823137d5b8e3b296ab07b2690c0419404b29b14f4ca65bc19382270c41989c924263cd4dcd9bc10a7214cce5b89bf1382208c4e159d59382208c4e15cb785b60144c23803f067e12ec1ec95b337066b24a0a830506fe0df40aa9cb733aa5b8c04183c734a56f0679a9b9b1382270c41989c924266f049858823137d6e6e4e189c1106627244d98879340a6e6c4e089c3106627249098f35136668142f18893092e00fc0bf9b970a7214cc524853d374e4ba48db877f381a4f14b5587652b1a612c7b981e5092e00fc19f83d9277a56ccd64913d1ffa0df4d91952101065d6413183c725324224756924d1f8223fc7a74f73904626fadcbc9c1138620cc4e492131e6a26ccd0285e310f2125c01f817f20126eecdcb9a8b374e4ba47b991b730967034cd096ab14f24344cb9840b067e224c24b803f13860f64d6491bb227a6c8c04192991d5a504c7e093c12cf6) (q (ReplayFast.packedGroup 6 0x4efac53c9c71baa44b44198893347e24fc7119a1d2e026ad44de8d0d136a2f8481798a723de524c9a59bbb138672bc4499a1d136a624449f89bd347e6ad4b8096af242626e44e08ea905b63f74e3796c702aa053c86b85e324025c4c81f91a31f2a65b483e882334f1435e4de9c6f05b66ad44e19375272e5f64ac389bf1f7a435c43c923d1de644dadddc9b316d621e42f1991f2c663ef49ba9825270226fc6a393972efa312c9de90eb323a5f646e19aa30616353ca4e986b37e251bcd3282af02f60b34ddd92b3371214ecdab8f4126de020c08780d2a26f023c87d5587a616561ab05d849007e6244b5789c11d5224fc7769891309226fc4dc89c11d5214740ad92e9236e59241009139010e140cb059229022e44da776c9b90a3a056c0bd82cd042a3bc475797dd1dd961264df89b913823aa44da97e904024fb428199fca81326e416d89c11d5214740ad98912d5e26d43b289232fd25dccd1f93ed113a227ca3391cf25d648fcc0d95bd31ca5f2a909c9c31382484ca0488352d095026e5792130cfe270c4e098910d8a5024e579213138619fcc24900f13826c7441189bea81326cc43c9a8ab63b19fcc488941391a26f4379877d3886605c4e08ea907b2631cd8e85e92c116c7608381092c0e71bc02884c1007e63ccc769cbd363a5d4cc989047204e14ec9d7815723523f5c0ee81e53681484e4e0921313861a1c3449608a42761249099408b093271cc2489c313824edc41a969aa76f270ce5789c711266124807803f0de627047549891347e687449a893d2e024edce5789c3347e224cd0e98e9137a2704c24900f0de667fcb80803f13820f6497797d906160c14b5393a931da49ccb74807d31d567fe41189bea76f26ccdaf88790bc64edccff877f23a65cecd459bcf1f7a49cc7b09c43201226fc0f28faf272214ec29a9400a427270c41189c0a1f7413c9385409a812403c01f86f31386270475489bf21f6403cd0589bea1f726ccdaf88790bc6474cb9d9a8b37525d4cd1d91cb396a4e4429d8289023643ec9d4975938a658cca5052ef81065e34c61da4339415026807817b13861bcc8e989c1104626ccd0589bea01f1bcc4e19caf136a1d9433989232ee6403cc0b94090d5e630a807c9c3395e26d44e0900f25de72bc4da89230ce65dcc4e199e91366484c02884c1282a4dcc16a906703e245ec76386310eca71ac4e086f339424df475483d92c0e70ac4e09caf1d52484cb0383d9136a18c43b289230ce671ac4e199e913661bcce50941526fa130402897732ade20cc8c5993327da0b548d8906722f66e24b1981f303de409c140967d302a0424da05c2ba36270acc0197d100fa4a6c1bd831b365e037492d52efa5de26fa807c9c7112620d48075373936a19cc3b286f325864dcc2f39627201d50564e19caf138226d4a0a8893106a403aa0ad213395e26d43b289230c6219cce3589c3136a270437987650ce6728475493732c6e208c4df52ef9386208c4e05373936a1d9449186310ce63cf4bb9956f0de664ccae492c3248640142f387810b0645ac9b992ef122958de13d8193031e409a909c9c3395e26d4cf489b30de61d944e086733942248c3189c6b1d5226f48c599332e7e5e0c8b582d50bd2410cde789bf272e484c140808723ad484e90996b4acfb021cb3e521384f6021c8eb5caf93823aa4e5798472426271c25a83ff2c6e05fca0a8051399a484c4e39637282a494c29e89c313821bccb3b9393302e5822b3bc9c12cee270c34386892c1173364dc815b0a3a0b6cd5397032782674ab3bd213138e58dc0bf8497282a494c29e9caf2cee0cfc01f84b5138273348cc5415a426271cb1b83ff395e611c25a89c1282a270c4e09b0b0d0e1a24b0454159372056c28e92eb293e39eca0a9043137d527e4dc82db0a3a056c0bf84b5293e4f04047809133a64c54ae150a1a7f61acc35a90a0a21f26fc975830b38a6134426a95d4b6171bccd85853d2c6e484c4e3817f092e00fce5784b513821204e6692430efa59dc8cc5ccd9382270cb718823137d46664e186f33942490c8db9199399a208c4df5ccd87b27334ad95b0ba426271c4e1963702fe125c4de89c107fe5e0c43a9caf308e12d4d858343221e603477c89c32c6e484c4e3817f13821bcc4199caf308e0ffc24b9b0b06866534bc1803f096a4024ac8984b216a56547ce81572b7607940f193eb2bda3b0c7e396ab092e00fc1ff83d92376690c87280833682699ce36839106ad3f1e82189bea7d758fc2f49608ab2b484c4e383ff2c6e125cd858343395e57c4c238f912b22270c0bf994d138212d4b3b95952d56480c4119a78ab2b270c3799243236e46644119a789df326e483a82db278255a4a6a8ef0a16b26f443a9817272642d4a6a55919386484c4e3963702fe125ce57984707fe6c2c1a1994d0de6270425a87652b225724e5092432cee46dc8cc8ef91f3a582277cc9c31f22208cd3cc03f137e0f64bc6904500fa697cd3c83571df24a7ab1bc9c3138258dcaca8823068626d44df83050ce626fc1ec96ed08ea4faaacad5951382208c4e15595ac6e56544dc89c313823f1c7ce86f3136a14f4ae496089f8f26d43399caf308e3e444df904500fa57c4b1b853d2b2a26e44da83d913865cbc3b28fc72426271c25a999d2c7e46dca3f96ed090211d4020957938ba) (ReplayFast.packedGroup 6 0x1d9433986f30c6272bcd8997e339a6271c26089b5138626e4cf489b300a227043b286730de672bc3189b13333e26d43b28673138626e4cf489b339a601448db89c11d52271cab7804138de0ffccf089bf2a92120ccf489b310660f64e2d599fb33e5d14b0457e3a4865f8c7e097452c11669e4e186730fb220d4e4f5cd3936a270c4dc99e9136627043b286730de67284e5786311d526c4c4de9cd3334e26d433989b90de627044e19caf0eca18c4d8989bd0fb25e0cb0497451f82645c7ce8ea939a659644e383ff096a6d64d0d89bf10ea67a44d989311e7a4b748db8fe1137226d433986f31382270ce5787650c626c4c4de87d92f065824ba287150e2e1dcc8db8fc1322e3e74d0d8d4717be559c5ad960f264e482481b934133d22db44d994df26563a949a191db1a164d2c8758ea912623cf4e699ccb240a579cdac894525ba3ddcc0893512cb2271c1ff84b51bae26fc43a88331c4631046c2819909061214822900920f6356c7d190bd1ad25e246be95692d1e577493d8fff0a32145490981ed03e607bc0f88f9529d26b3cb78807d32d1484e4d98bf5180e550c90980451a027204c278f851a9e370cc334fe19fc2471c74a96ef009607cc0f7907b208a3e8c97e92eb0a321454a749a7d359d669e92199a70a7a0b54b5a574780a2663c4e09ca109765d1cd5b8fc1032a519ccaf9a771f2965de94690671f8246dca855c638df6657ae37c05103320d249475ac7936621e4b8f5c0f938e6df4d22930b314d649ec939934b8b7021c8eb821f2839484e4d994df16da5d5ccb28c6cb95f270c4e09caf1d52484ce2d9c8d137a703cd6385e30bd2179c4d99c6f38c658dad63c9c3395e716c90989c1358e208c4df563780a226e416d89c72c6e64264dc815b321158ded549636b58f703c01f9c8d137a19fc4e08ea907b26b1c43c9ba70f060abc0bd9ba932ee224c9fa8941347661648599404b2ef26e410a82cd02f6271c0ad851d098265dc82898e5210a45c4cbd86c533a641bcc2b5ac787b2703c01f9c8d137a19fc4dc89c11d5226cc16d805138de4c2cd639637112668dc86793f530b257dc49197d937da0c1437e98eb31da5b8ca029ca12e25615e7439856ac6f26e44e398a702b614742608179042e674ae07c67f136a248cbb986af0d522454c48889d113e1fb4c609c0eb8b7270c4e09c5b0d0e1a24b045c5b938627044119c5ab14f271c9d797031f21716ee2d89b3138672bcc5387eb0fda5dd4b1b9c87007e484c4dc85e327722dac3f189bd30fe27047548d85137e351c1ec9b83258226e40ad851d09827224b03901d009e05e4c75974d204d4b064e38dd5225a20cc4498e23137a4ef46e18d0d19ee565c8f7934b21d6721c01f9493267e2fd45fe92c1264e55444dc93b9188637dc4e08b5b25861d945f0991f27026094625977d323a6a8c6a7949d2ac251bc959945aa5874ee4e5092c3241e68ec95997051f2958de4e189c11046716c4d989c30bc672bcc5387eb0fda5dd44da93d70eee61fc3f189bd13821d94e5096ed008265d431889231e7a5dcc90989b9277226fc1ec9b832c6e271c44991fd137a26fc02083d9370640142c1937139564f944df83d92ded4f9681f8f9506be4f940f88ffd33061bb2b1bc9b30bc626d4cba89c11d521304b0396372039716ee5789c3314e1f8c4de87eb0fda5dd4c3f9213137237dc6c289c138b66ae44e3912d1066388c85585e331862d6c4df8d4523d64cba855dcaf242626e44e198a70fc626f4e2d87eb0fda5dd4c3f89c131da42ac41189bea15700fc4e08ea907b242ac081808334867284069532f9a1a33dcacb89bd23de4d2c87589b91ab64d3ca498bf516da4cfc5fe9893357237544e3803f05b6537ccdd932f2efa64746b48d7d2d1e3ffca56935d2abe54446bc8def1aca377c6a795ef293a370cc3584a5205a31b495994c921f5630e16d89c11d5242acb898083318542ae01f83d937064c2cd5c89c7112671bc02882db275242acac38f912fb254dcbea8915029e5b1ae2dc9c3314e21844e19caf1382484cc538823136a248cbb987650fd61fb4bba875f1ebe61fc3f189bd13827284b76804132ea3aa4e2d89c71126573c8fe86311e7a26e44df83d926166b1c02087e3137a01443f587ed138240142c193713956413c9c8827b106a735ae2dc9c12eea1d94e5089bd00a226e416d815b0982716c93b946703da606c2f1971334d5606e4de84c1137214740ad82db32ea606c0c78193320663947c8903f1dc5629e5fa9213188626e44e19caf13823aa46fb8cf72b2e3614c4898a7395e270cc4896af242626e44e08ea91bee2d6cc249213395e270ca0489c12086682c4df5849936621e42f196c126ea58cc7de8e23272e26fcc24803f2c1626f47768893119a68fc4688935127a687448f97d90616664c157817b37520b349599a3b21b1664e6a389bd23de343467b9493266e2fd45fe9993264e55445f09c05304a5df4c8e8c432702312cacb934b21d6270c2f189b91b0a270463692e928de1ddc9aa8b8338fe621c2f889d510a25e229aacbf51a8e26fc4da949317c227044de949d357252e46a78b6b1ad66a7c98f93552d1e543c7df96cf2abe407cbdd9503094a0fb427e83112b1250f49c38d5b27053bb64de89bf1372581c01f851d02b63bb497491b73876013c75198eb2e9a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21d4dfc9783214226e47ab86f30efa638c29e936d29aa50a4bfd5bf9b62672bc4e189c137f266fc4d985e32bfa27244188835301a5de4cdf9b13138226cc4e195fd1392178cdfc9cb9323646dcd0292e8aef324843ec8fd12ef2243c7479c9f2d5e4fb44e38f99239e6a9cb81815b0a3a52e49e094f3236e0b3497454f3936621e4b249a8b31ca5f2c92e591bb95e270c3ec991b29e62704d899bf9395e66fc4d995fd139272e4c0689c3106a20c42f188792bce632cd028893301e710497487771f0e6e8c4ea9cd72396603425d9b1302fe2704e5799bf1366646cd0294f3112671044e185e331966fe4afe89c939724ba43bb95e71f0e21e4c079ba313aa57a47e091c7106220d4e6b804f12424dd4d7f89bf2c6259d45f0996134b627544b69ba3112624844df89c91f3a18a4d9d92571ffa0fd427e98df2baa14e42999c52b4b73e4cdc687f73676493484383f5092213f418784311dfa5752cb0dcaf138266fc4d99aff1a8e6c4cdfc95fd139272e46368b6b267e524c5fa8bfd3126270c2f19a0525d21dfcd7e9961332a6254e1a90eb301a692c0bf84bb34b650f4686991f30d658349a895e729e6224ce2098cb301e1ddc4ea8faf10f26e8c6218f8726ea4e5c5ad991b225a26fc41a96311062388c6c2945b1f2a4c7c7d180832a26353c6b59a9f2d1e3ffc863804f2cf23f048e39ae52abe407cb6183f52f62637c86685390a666e02af4dbe12cf220f4af45cd792da12ec0bf89c139ae431ca118f2325a159e64e188310bc66f84b3c883d267a1d0c7cb94232eda5aa2863c893097605fc4e090c739ae6aec0f394232cf26eb47cb5675b63659d2c8ddcaf138266fc4d989c30bc6646c4e089c3337e6c4cdfc9caf2bfa27240ad94f311266034d7f89bf106a58c441893972e9642a41a394c1297a2484bfe8ffd11964932c8dc7d926e95d2e4e483ff097626fc18d974b11d6113cb798ef7323601f4a5e99bcb2c32704a799caf138620d44189960a9e72704d899bf9337e26ccafe89c9397260344e185e3138e056c28e83ff29e66a9c85491b7340a4ba2854c4bb02fe26cc43c9c3b203a472cd45580d9382270ce5799bf136620d441895fd139221e4dfc89bd0f9e6034e5789c1337e26f4d8989c3106220d4dfc9961215160364908fd1121e727c9f68591301a412ae5cc53d397142a64e089bd138626ccd7f89bf0bc657f44e489c707fe487c85491b7340a4ba2854c9b32bfa27244e383ff0a3a12d40ad817f13866bfc4df85e3215221e4a769077343e6a2c0418ead1d463a2caa559bfb7f26c4ce5789c3138266fc4e189c135726c4c0bf9bf905b672bc4e189c136fa20cc4e4930b3806692ce0694d7348a713490a99d1228a411495d8f95209e020ca8c89c310625e0ccb05519b34a1f644e19375097605fc43493972a32121c29c853337f64dbae01c9c113866df4e578831137a5e0ccb05ab9904626facdfc9210fb23aa4cdf9ab9138e3a3c4498689380566fe4e187d905b626f443a9a1b2f0661444df9779138e4c2cb57815b3876592402593af2096603434386892c1160364e187d91242243ce4f889f0bd26e343f89bceb34b178c9009712b7f70f84dfd8ee1248d54660dc81b725316df6d89817f37f20b6c4e19caf2bce27044e3815b35726df425a9519334a26f40f391cb10ea686c3e797831d526034bc5851d07fe41d4cdf92eb343e412cab48fa3011e416cc7b909b106258c43178905128a460494e949f322e1c64799549fa93e49847709a2b22ea13f496c4ea393861f3c4e384b502b605fc7fc9375139258c49cb851d07fe41d47519a1f1dc2020cd71929eb7f36c4ce5789c3138226e4d5586f337f25cec8719a0b36255cee4d99b5f345221e42f19aff0b961dfcb9d9a8b106220d44df91e7397a72d47a889c113721bcc4d9853d381d3d467a887d9334e3f444e3937537520a24e1e9397271e3b1c83393a91f82649a7a8c9c30fb2248474788930d12700acd3c9c3106a669c4e150e39386270441189bea82f178c3bf93feb72b26fc1ec831106c640fca90808337296fe64dc86f313862704d559b13395e26f443a87cf2f066fe44e09b133436505adfcc9b33516178cc6591cb396a16444189bf9138e438c7e08f51387a474c1449c3aa1c726e44d9877f0b96178c37995e72ba6438c4bf8841107e1cbc7a59a2328aa1e8c967598980666622a0bda0b137d703e4e19ccfb40a474acd3c8311fa2474ad89dcaf138626d43b2863136261f6433992dd334e1abc3549b590dfa733acd3c9b50eca18c4e5789c13626669c4da86730eca55bc4e19caf0fb218c4d8989312bce2704e07889310626074e209775127a505c4e189b50eca734ce57863136262704e0788312eea4f3c33992dd2e8a67844df956f00823aa49859a4538de451490a8f91208a4aecba39608a82f26cc43c85e331964dd441a87f7282e6cee4499ba313aa25b44615c0f936a72bc3b28631362619cc96e9cd32e8a67844df89c11d52271ce0783ff13666cece6a9c4938c55d1633989c313823aa43ec89310eca26f4d0d96592f0658244df89c736b21becba294eb07fe2514b8a956926063d4c4de96590e323d7c93498e726ed4c0e9218833243d4dde9bb9302b9a726d43b28631395e270cd8989c11372669ce69889323b1734ee6989b5138626e4cf489b31382) (ReplayFast.packedGroup 6 0x6694900827d050a0a3405d80b92c6620c48dc9bd10b226e349178041373255d2cd2d107395e26ec29e89c3137a270485087e32f0626fccd29b47395e0aac4dd5b47a0d26d1cde8866f2c1155d69d789bf07b250e40439c7506164a64aba97c71f2966963f183d91376065c13c9bd10bc21644dc680871fe9441eb939caf138226fc4e389c31066441c4dd80bb01724ebca0f5107a20e72bca995107b95e08244dd590b928a642ada3c8810bc21644ce2578f93825364b044ef1ad5e25247784ea99382410ce5789bb05aa02d475482ab20d13aa64df9caf13763aa405a90a1031e064c13c9c75010e52ac06f91c0b7234fb41f69b909d5372bc4dd82d5016a41c2cbfd4db32fd629e4dd818f0436425ad20c9270fb26902cd8c9b50c62224c79e891523fa1dbc3b899b0b213271c4dc9909314d428685089c11046270abe5c9c702b614748e792eb2f9542868509caf136665944dd50a19386428441989c0a14372bc85089b32ab226cc4df90a1261672bc4dd818f032671d2e5cd69b289142864d99caf13760b5405a90a1055641a2850dcaf1366447c4da89b921425364e5c89c51246270c4dd8197031e064cd1f969b1f3671d2850dcaf1376428451689c313663aa44e39cb9138a26fc16a80b52f1e41a40c78193208a581caab96e7368e41ce4df9caf13760b5405a90692c0e555c03e83d90326063c8228197223e26d431894390616454c0a884c100a226d449182d5204e41cc7fa834d069e037492a910703da594493b5605937e064c0c79045204e0d44b02578fb95e0aac4dd5637b22a4a2a850dcaf136626ec05a82d520e13aa6e5789b313760b5405a8ea9055641a2b28c66937b13aa6e5789bb1bae356c754853b0a6a09e46c296509d5372bc4dd89b305aa02d483856519a8e72bc6378b6d267e26cc88f8bdf20464c9c90498951a16537c5ad932b2c2a5834e5c89c5138626f44dd819737b22fd44da892323164fb44df8193031e4114a178f5d21d631044dc8dc31bee02d41ec989d35a25764c2e8d4f31425d5c28198f9010e4174b288ea92bc164561de83c313a572e64df9caf136626ec16a80b5274e0e741cf9557055641a2a32cd711ae60f041e49464b423375c4e38def1be2379c6f494971bb6118cd085caf938627044119caea24327142529120b1c746dc16a9242b6a35274da85c97b6da26fc8229c96ac0b26fc1ec92db2c0a01f4aab5bfd86d60d94950519fa33e6fcaa79dadf21756d466a7985da6a63594b31934130b9730601d838106ad72f641a969ab95f270cb189caf274e27127dcd023233e3ee2c2ed35d2d1e6172754cf012aed6aae8038def355640caceed10d33b96aae8889adea883401ca2990bb28826b7abb1c3a9074e5d8a9afd3612bde43146ea57199b925c627aecd0b137a4d2c7ae96b0b6e3647ca138bf4a9a326d490d94d136e14e269c48deca03f407c9af5457a03e3782af7d5ef26bd5c66af78de0a68335ac6bf53539ad24d4a81bd0372681405e80b9340a6774cec9a053319c424cc2999ce212665401e7119330a66b388c99a5adf9c464ccabd7d7af13914ff633393fcac5f58bc4db501d89824072d5edabd1375461e8c39ade9d2f3a5c4da56119cfe5842cbbd10b32ed47568ea89bab3bf677c4e44f419e8226d2755ceab1d66401ad88db111375726ee4d89beb7ff6ffc4db5439a87226fa98ecf11263970b6e169718a7674ecc4dd5c1590667052795cf111e263caadcec3eb37393c5e78b9456a75714dc9d559398a6664e2dd3dba713753fde7fb89b6ab6356c44e25b69b6d226e2ca3d9471389453e8a789b8a55708349555525a6565492dfcc83113816db67389b6cb63717a4d8d560dac1a4812995d60f26557346a4c9a80aeb30aec09d808130bd508603d9152b0bf080427f985eb1270df49b74fb99f72624ace5c9410cfe2452d84c92111262e0c5c09b093396184c4b79420b1774ebc46598bb22ea67f2dcac3052fb14dbe9b789bea4d700fc935584ba1d64d42777c9c702b6147426089bf355201f47775703938e1014b81526b894a49acc259b94a6df4dbcbac9cd0aa2f1294a8b5b13875e67f28ffd1ff1f29534690d86e329a168b6d1689bca7e717249f95caf9382270ce5795e736266fe4d559bcd12421f6475498690cfe4fb444e889f37be271cc48923f137a53ac36186bd1272251c9ba9cbd25d221a44339397055e6ea44df9cc1239e6a9c0ad851d059a0854da894f335a26ff2e60c9b90de67302d55c9c3395e6aacc349bf8b5576fe4d8989c313826aacc7185e32bfa2724418883539726452c71c9c33626638cd5589c702b66fe44e089b329ae014416d90a107fe72e4d5396372f1e6694c7950a19386270441989c8b5576fe4d8989c3138226e4d5586f30efa428443c85e30b964ed4d7f8831106a26fc8ea853d375272d4d589391302e0104a7250a1938642842f49bf913722704c0b9608a143638c4d980513626535c4e389c3138226e4d5583ff37f21df43799caf276a4284dd482d50fb265348719375068e0e74ba793972de26b44e5d9a5ea14326e4c799bf8b1c76fe4e5789c3138226f43e798e30bd2179c8509b4cb1c772bc4e189bd0f9e270443a9bf936265e0c7fc90a11392638c4e383ff096a2704e5c907525d255a436086c32135638ee5789c1137a270c3e78ff91392)) (q (ReplayFast.packedGroup 6 0x63c13c9557208a3e6c7ed807d2616583c77794b116d64c9cac099850fc61fac3f6969b2d0a34348b598352cf6518c5fa934b0e32647c87599812702486c8ee934f312a598cbbe991d28a65a3cbd29361200e42ecd6f91111bde613c01d96d8b30b065c4da8923138e539cdc8889d330a473ab6cd6d901a56d5ee5789bb059a26d4bc789c520ca14f451690a11382270cc859b570a7a1f644e3815b2e060b344918a2d0982065c0c7819304f2555ca739b91208a3e6c03e930b296245ac8e79aa71e5617849f891cb23825eac93b5b57a1025aac41a87d9138a26d4dab86770cde58227f3c9c3395e26ec832853d13825e3c4e288332142172c4df89b5124628b443c990b138e20d4418963123723f9c900827d050a02d414680bb01726f24ded9bd112224dd49cb96073006055cb779019245e0104dcc95749fcf270cb1889c1106220d4e5789bb20ca14f4bc789c51066351c4df8bdf2ace26d449186311b8636146fb8a2d1bae271cc858d5b18de3f9c67b9b6d23de0f64acb911b36e26c943f187ed37b65a6cb428d0d22d660d403e946317ea4d2c8c396f321d623eca84932936a66fcc9a793272cc64824c4a977d323a514cb4797a526c2401c85d9adf222268446b28d4f293a58549c0991f0556420c5b55b71937e3f9c1ec990b23de72bc4dd9b6d1386270441889b520ca14f441a91b92f1e271441990a11a8e370c6c28df7145a271c2608dd71bce6c943f187ed10c26f6cb4d968522d660d47ed807d2cf63f0493d831b19ee565c686934b21d62fd45ef9caf18de26ec1559b70b64b446cc8589c7137e581ce5789bb36da270c4e08831136a419429e8835237258c4bc789c5106642842e589230c626e441ec9caf13760aac0439b250a063fd497b924f2d5a1c3c38596d0a2373f9c67b95973216271c4df960707b247bce5789bb36da270cb1889c1106220d4832853d2f1e27144198d4717be559c4da89230c62370c6c28df7145a13046eb8d5b214231bc0c782792aae3f6c03e911b2de666143f187ed2d365a14686916b306a518c5fa934b230e43ac47d950926526d4cdf9934f264e598c90498952efa6474a29968f2f4a4d8480390bb35be4444d088d651a9e5274b0a9381323e2daccf89072a23726fce5789bb3216271c7f396072aae01f48328a2d1fb609e467b959707b247bc4e189c1106226d429e8835237258c4bc789c5106642846a38bdf1b8636146fb84c11bae31bc6f3911b0fc61fb4430969b2d0a34348b598352cf62fd49a58fc121d649ec18d9b70a23709e450d89b50a7a46e44918631138e1304a739bd13722227c2f08ff529fe525492a94e5371a446c8e5831b330e3e5288dc9bf138e49ec88d815109a247facc2ca1b136a46e449194e737a2227c2f08ff529fe525496394e5371a3e54bd591cb33096dc667b8d5b138253fc963960f380a560406f938136e23dd27f3c9c3138220c44da9caf1376419429e8835237242842e589bf2f1e27144918631145a21e4c8589c709821f64e4f8fe7211a6d5c78985e12a3a15f4a7c93f12d566b84c65925523964e5c7bb8ef12c0a420cb5199772a1648d40f881ed0dce402c9c786531f2a46247d3900d1e9a3e5ab02dcaf1376419429e89c30fb2270441a88312f1e27144da91b936ae5aac4e39b91137e642c2819604b1bb1dec3c989d49eeb5854da84f39906658c4d98578f9382270c41189c32c624e9adabc9b537a215f4ab7543fa1223432832c9c11386208c8325b7196d6559c9939209312a5ef4c8e96152efa4e04db88d0ca0cb5c9c83289c1137e270c4e388330a06648a832dcaf041226eabd7c37d07aa0d8a895cdc329193bc64ba897f20c53f9e3e89449237245ac2f08fe6b2172704c8588231385642e4e090a1137a2204e5789bb137e0f644e187e3321626e416682152ea23bc44da817b055e00fcba9911d212e14ecb19978322562714bd79065127e50fc88496a92a025d6c7ce9701228e6d5c182978f26dd5ebee5789bb1de226d4c8589b9059a08544e0911d2c663fe405d89c70a3a5554753822525ed5e3e1cb83569de372bc4dd990b13720854ba889bd13861f8c4e090a11de2419449f97832f1d3bc6c8589b9138e1474e5789bb137e270477889c507da5b04bd7578fa2125b6ac68c9bb042a0b344df9097314e064c8229c9531a1501e3f19ac29de372bc4dd990b1372085416689c70a3a056cc7295552ea226f44e187e3137e270477896511246271c28e815b042a0b343f183d9032e539cdc89c3d39925f2c146827900765b649494ef19de219dc33796089de3271cdc88ef13121642e4de89c30fc626fc4e090a1110272bc4dd85cb3216501c83287b7127e50fca9d8981345a62f4bc796091e723db441988312c625e248e59109136a1bd43219433259a3dd4a62872b31ba5b447c08f7b0ef608540ad9b3113aa70ec4e2891f29c1501ee5789bb214227044de9407017602e475485912d523e74e3a4ea99d5266944da89bf138627044199caf280e6f241ec89bb220e05ec157803f214226f444092012c66271c05c80bb050a28b42e5922f373255d2a03d9a5136a00fce5789bb055e26fc1ec808725293d0eaec81151e8544ae4da912b280d6696cd289c52c664e9acd2dcaf1376441c29e90a1138226f44e187e32f0628b44e385cb137e0f6475488812ca2) (q (ReplayFast.packedGroup 6 0x5549d8822324b9695e6a389c12e06642ce5789bb137e270c4da968b042a5d44d2b8cf72b2e501c68691ef269643ac1ec889312463614d608dc30c6244b4a618df717be356c6378835106620c48dc9cb936ca51247ce987f332a6254bbe991d26a6598c8c389bf07b2370c4da8923112645d48968df711d26cd4cd8935d1ae251028c3cd7328a65a3caf7900721766b7c8888def2f4a3754d9a9baf00fa461ada8ccf72f7a6d42ccad5672c1e66528f0cc4323c1629eb819caf1376270cb4582152ea26b041669097314e064c0cb8e8f136a501c49194dd30fe224ca618d8538ea33dcacb89bf07b25c0cc859caf13760854ba882cd212e065cd1b8bf5314e064c8228dc3136a18c48968df717be559c6a38d5b138231bc73c80b900fa4c2cb0797cf388e461c5b599951baa3cf4e3588e9323e625490d9b832f0e54528f0d99523c26f528bad24d1ffa54dc4da89230c62224c4df9257230e45d404195d5078a625ccd85ac1b95e26ecb45990b137e26d4b819b6d07b26b047ce9c97208a3b9ad60c9c11376270c10a97511062224c4e089c3106a72e2cd8c9b51246215c42799b12219695e747866f221d530ee5789bb2d160854ba889b51382642c4e1970329b23edca619caf1376270cb8189b529b23edc4e0968b042a5d4444988353971530e8879b6d106a530a887da410cee5822b45c9b51382642ce5789bb13865c0c4dc94d92d166db4887853d1f6e695ce5789bb13865c0c4da89b929b23edc887853d1382224c41a9cb8b4af20d4a61c9bf138a0c4427e83d92d3646e4b199a3f392a4a8ce4d94c32cd2695cab98a3b35813ede41889c0a21f72bc4dd990b36da270485089b5137e270cb81910f01725c9c7db90a11382642ce5789bb137e270c43c910f24025c0c4da89b929b26f3cb9380b9016a6db44c085cb1126248c4198fe731b66854e5789bb0172642cdb6818f38e9685684b9a4d236e18f47a688351062217cd0a4fb7938a3edc41998db89fa636a7f3dcaf041226ea887d10f395e08244dd4fb7937e26e4a6c89c11302172c4e197ad043646c47db90451f3e3f9cd1e969aad175c0c4da89b929b22704e5789bb13865a2c29e9a410cee5822b45dcaf13765c0cc8589bf13861f644da892729ba26e4a6c89c1130242842e5926d2d164804b9398cb26ea57f441a88312c1246e4d12997f0afa68fc8e584bb32ee539c43789b5124e1f644c088930c6260ccab79c4124aa24f43b7945520c61b9c9ed9ca4a9cf271484e90e0ad175c0c4df89c3136a249c4dc94d913825a2c8879703138242844dc85cb13025eb4e5789bb136a249c4e187d929b221e4449883129ce536ca3e89c113865c0c4da89b929b241947cc9608a0cb26fc27e90a11382642ce5789bb138621e43ec9703136a26e4a6c88312c66249c44994e70b962604bd68fb7043a086cb3490650612575441a9449055646e4cbf92152d46503c9ef944b1eda3faaa3edbf5055651f4b5194cd281d5a2e4e284fd213a20d441988312c6258248dc90e12d165ada84ed90b395e26ecb8189b91382260485085cb2f5a3edcdb6821d043626fc27e892713861f64a6c89c11302172cb3491b1208a3e7c18495d5106a46e4cbf9a3f27be4854a259788a9bb06540cb9a3eb36b5c0c4e2889307b272bc4dd990b36da270415799b51372260485085cb02f6447c4e18879236a5a8c8d997ad2a163e7c182864329ba5f649ead4cd27a93d36a6688cf11925e247a6909d24994f564e289c1137226042e593d5281e4f443d7924d1ed25e227f3cfe7237268f641a89c0a21f72bc4dd82ab25f53f9e19e89bf060a3e7c1ec89c10b964a8c1fd944b106a5e24cbf910caf9f27143189caf137606540c795572f9e411403e88cb230d4196e5789bb23620aac97d57039382270c41189c3138220d44df9703395e270c4dd9065138220ccde489c7017602e49d7828524023f9cc859bdb26ea58cc9cb89bf055e05ec29a853b138e130401f9baf02ae471c8879a3d26dd5c0e7f3912f137d3f9e4e089c3104672bc4dd9065145a642c4e38fe713720b34b81955531ca0a3405d8ea7228e088c9d858e5b95e26ec8328a2d1fce26e416698e505564202c72dcaf137641945168fe7138e26e4166851d02b66394aaa990b2e0626fc29e978f138a26d449190a11382270c260819704f2555c7cd807d2f961fb48b583d92f9e417c3578ff52855417e8329caf137614f44da8193137e063c822990b1fce26e4b81955700fa270c85089c1138e1304bc789c5145a0b34aaa851d02b6639413c8f9b2f961f643f6916b20be0f6477791ef1a8e33dc6378bdf2ace583ccca98950fc63434bbe991d35fa70d4875990916d6370c6c28df71bae356c5fa991f2f0e52746a7985d292a576282fc4d320bd5f2e0cb89b51246271ca739b9137a2227cbe585e1379e4e5ca4a4fe7937e26d4e5789bb20ca42844e089c310f2642c4e384c10b9620cc7f382cd2e06056c835920104fa02d414680bb01726f248a39aa9275e6ffca8d8e951f3a473c8e58ed91f2a6f3c9179397310620c4b04885f373246e4bef506b9fce72bc4dd82cd20d626fc7f39b5719ee565c1ec990b23de72bc4dd9b6d138e056cb8182cd1386419429e89c12f1e271441990a10b96351c5ef9567136a248c3188dc31b0a37dc51688790982375c6ad8c6f032e) (ReplayFast.packedGroup 6 0x18fc87c5add829e6b728d2d32b18956ebea4989b4b51343a4d449384a04340844e3561f9372170c398961eb4df13cc28a9a6eb67b227cd9e5ae7930219143be9ae6b79705ecde558bb89e6145ce084ef7a75e5692a45d63b1b856c864dd964b23a9672e44999caa70b4e14d905039a0724d02d6ec13535b965f6c3c92a532fa4b6abb7dbc52edd70fee1f948aa43b0aa4dd4921caf8b54e4be254a9a9524672e30cc2d17be310481889b9136a7184ab1528388ca11a44e952ad938a127495692831dee119c7ca53a193723e4cb25863f326969aed3589bcb3df3e14cf78f94ad9719143c696cab6670ab4a5257c5a8f65262afdcf892bf55866339963ead83123c19f830d06f60d82d78c3ed35e144761c0911cb48319a4d205c758b82434aae9d7ad0402574a81dcc2d306e3e2c7c4976b301240ea7d6d1f31f595d465f99751136d447601e9516a07754ac8ce5287938a143c943594f8cfe246c49c994eaf471f44d42517d936645f4a2e97a2aa83342c4de98952efa610cc8e9769222e550290bd95d242e40eaba8c9b517be48447b158a1b142353ab95c9b7129219a4b9550a7936e253432290a6b1970e741cf9552a8af372ca2b509db15660da9bfdb4126fd634649186691229513e68589bd289e4672996d5ef26c244b46eb563ba18a58ead3dd0e934f659149969382a89b4cdca2650ef807e43ba8b4d4a72aa1428685089c9138620cc4e05bcb83c60b54de5579787025e5aa92c9b316da537ca92513b9ffa0c444e2863112c644eaa68c9b5351e6e94a6886e922d14cce99990baa367102c20691b313755c0e205840d2b096aae6fb9aaaa367451c8d9590b89ee3ec2b7ac8792de96c564919b14a86f50dc9c8519fa33e583a888cdf72221428685089c11046270a850d7272142642ce5789bb138627046ad970331a242744e28dc331965d44166911d017202ec41a969b1f3a71d2ba8c9bf07b233dc4dd82cd223a02e405d89c3055e0854ba88893225a447c5b5933f02f6524c63796c1106a20c4a24961917c240bcbe28bf5323e4c9c9c091dd312a6cccb8097d9060a4e848a35b339a8e565cb5890eb23de36146fb821502f626fc4e19a3f122e5d6cd998d0d287a5df49a7991d2cc6514cb4795ef200e42ecd6f91111bde5e946ea98bb375d4286e5789bb31a2632c166911d017202ecc8589bf1386361410a97511bee5c0c84e89c5112644b46e1911f16d64cfc0bd9493214227046a38d5b18de1f6449091a5221e5404de695fd281a5d6cd098be1205e24f45fa92b316b66c246869327287a6a04995903723ba62549a19c352c1a43ac9a994532cc65a3caf7900721766b7c8888def2f4a375428e98bb275e63e2c65d09d31a226fcc859caf13766db4c65853d32e666d405c9144b19772bcc6889bb02f6632c7f389bf07b25d4c01f90a12e06642c4e182af138226e42e589811f6e542c84e89c5223e693429d98d530fe624c4dc90a12e06642ce5789bb137e270c7db98d50fda60d4c6898cb0fc637dc0bd8d851a8e31bc88f8b6b267e524c4e0926d17ea6fcca1793272412625467b96b121d66db415785cb1302542c84e89c51066224c8968dc31ab64f54b5180b92c2a26e44e094d92c1158565f0991f27025854da88dd5106a6f6ac49c9232e02622cc4995f2b1ab72bc4dd90a132165c0c4df89c331a2447c0bd82af213a27144e089b90b9626047db950b319600fc7f39a4d0a760f64ba98893106a5124c6a97012fb255f4c45830b26de3d041df850329416356e578c6f31a2524c88f8b6b267e4284b8189c124da2fd4df9990b137626fc4e189b91f6e42744e2889302f621e415785cb1302542c41a944917c2647c9c0961526ea37dc6c28d47285e4c9c904989519ee5ac48758833225a370c6ad9a3f122e5d6cc6a893d126a6d443bd96a31baa6cd405c9baf11a24c14bc490871f06495ad26c3d913723edc4e089810b96224c43c9caf1376425cd2691b7338a190c91a9609373220d43f69cdb28925c04bec92032afa5792c65d0a12e0672bc4dd89c331a205ec15789c11372172c4c08fb72a1642744e28893223e21e43ec8921319614f47a69caf1376271449087d921425c0c0bd82af138226e42e589811f6e542c449911f10f2642cbd6821b043a4f5490a9a33236e1dec3c9840b37464dd49268ffd0fee52f4a259be125aa190c95b890737693d3684b9a4d236e18f441a8f4d31aa2462c65d09d138a2484e5789bb13861f64c68911f21425c0c4e0817b055e26e42e589811f6e542c4498879281a3a3c9ba98cb106a4e5c43798d531ba23949268ffd28714f564e089b90b9621e49ea509dae4e642ce5789bb137e634415789c1213a13f4dcf95fd298614d429d817b392a5f4c83e926aaa1726e490094db2d46190ca8554c393764bec91d80bb017259a2dcfdcaf041226ea84ed90b395e26fc4e198d1277a2704b81910f31a2642c4df93bd124e72bc4dd89c30fb242844e088792e0626e484e94d91f6e536cdcf8fb7138220d48dc5b9fb47e14f4afe9b9ea21f249c3ec89bb042a5d44d1f866f221d6346e5789bb31a2642cdb694c3138a5a2c4df98a709ba6a6482258a7a9864e9c4e25613b7e6584ac68d4c3138a72bcb4589c1138620ccc6854c3a98672bc4dd968b042a0b34c8589bf314e6db4d2b84dd09aa0e741cf90452aae)))) (q (q (ReplayFast.packedGroup 6 0x2504a8054699126531a7aac8231385443e6e19663138a40e48878d65349a3c8c78e8f549fbf272429e82ab341e08247ef5af9a7024cacd7c94693161487e4e483ff243d3d6602094e2ae0714f4d0782092e0553d65b6934717e626dccdd91a5a34a53d4c3152f581060efc97a5c3793920854e1b5945936621f4ca258d392420abc4499a3931a542de4e482af214226dc0c4931331a66f2284cc9c90a060824c9158d3937242844db8941112619149368831130226cc05a96bb31a64264bd690b6a8673c9c7918f1f0f1a50ca989c20926256f5e4dc863937ae08247ac59c98afe6722792c9b90b863c9478e90a1136e49b4322883113026b9c4d9969f2c3e02d4a5b97ad306a711c8515771a14226dc93689b3137226043228f1d1e4a587c2e19ae72f5a5dc4b4f98cb212d463e4db86691282463adf1c9c9042a0fd4bbd90e5073e0e7411f9be2a5eb043c97a58d38d0a634ab9ccdc5138a5ce48788fe6a8e342844db94713656463cb9290989f933f244da50c9936e1de48645b49b69227227efd8cb21f9408685089b7138e49b44d980b5137240847ef974929213f7e85089b724da26cc4dc87310b86587c7ef9b1eae935f0ca389098b6935d54104819f033a5072e51c9c9033e06748229ca33691584e9a38bf3136e26d45ef9211323e618aa4ccbdf2ace26d4a29942f1ae235ccb22949b10b25264b0951c388a2114cb869b52a1c358c48705b5191d25c3287ad55321e96b76d6e8f94b46b3e2cd1a9b5123855e46c4a9790b8bf5da4e2f9112a83f4fb444a941ea37b0b348de9bc52e915e4690297912a8145f64db877d137a25348be548ba916371280bd4a7202d730ee6194a69ecf537c4d858a9a1d26aaad6bc08534626b5cc405113b19e61bc889546f98da51bc889d11330c9452e4de867b229662a2da8cf8b1f126022d6ddadb36a16aaeb4798ad35556bbe6ad9aeea85f514c81c91eb285d6bbec4690391aca6bbae59cdc3336d6936b479a4cb06321dcc18583db07a6fb2a27dca719ee543ca2794f2b95b72b4e595a4d9f7e69329ddd66920fa41149dd57f3938a19144a089812fe63d9ca625733937a21d4b995b3fac0e6cfaaf7d5ef2e325282b70c5c32dc146be8d789b2a57f61fcc6457b7a93666dac00d91d207a598cc38950b20723594ae0968f2c8a60027f9d77d1b8a647481e96631fe65da462b8c59222e5edc3a49b532b82514c982d35d2d1e4c127f9cdc52f7a66d4a4d8de71bd261c4477846d20723594da98ff2adc35b8495f88592545476e4de8d0b31f2476cb1d4f83938a370c89695ef260b5e94a50d00723ba6b7c85d55a587da5692999c94111266342cdbdca7207a542cb318d4726ba47accdb530d842a6cc4b03839f261953ce81c968f207a3594b319a8929e5444609d985eb00343a4d26da4d30022712e62d1a1398960066e2935eae835a3c9af5351a6a25d04c005331af4a57bc99852cd8ffe164c9664ff3ad1e3fca9afd71926be401c88890ba9fe743a47f958a19a1662827f9c9c51b8a3fca998d33123ba4ccad3dcd0b34f626f29b7cd0d29356f6e48a89110fda4422da8cd7321d13fceb8c935f200e40cc888dadf23ba44448628dd5291953ceaf7971929e5463e8c78a551fe55bf6b7e99d6ac2b61d48d08d0d2f4633dab51c7832eea4f5a9eadbc5379166d6bbe949b394e40f4cb996631a8e4d748f599b4b2e761c4ab1903932e56aae7df9aaaaa17729cc3895632072542aa17cd4730e16b6e87493851ae25914a878fcd35b550cea198f970c721caac49d16b21f173466f591a6aac7356cc005337a66e3ee4993932b312a5ef4a2990391ae235ccb22987110b25264ab191a0a1f3592c87c563bb3ce58eacb9d66326ba65ca7f3d91d1fcd6aae9b09aaaac775c5cc8e94532d1e3efcc3a98711aca43a4c569361200e58ec8195345a66e3ee4993903726564d14c4a96b133ce43ac6b88d732c8a5ef442c9cd0aa17598cb47950ab1ab5a3c9c29a4db15a4d8480390bb2c776b7c8ee963b222166dea2990072d1e66dc85d550baf4a57bca79d90123ba53ca7f3d35d336b514ccb9d0072d1e40cccdbd7a523ba6b7a887cd6526825a3cbd2932d200e40ccd6f91dd22225734887948ca33f4cdc8cf944cb9874d1c99f9cc2a66b37c499a51119be244428d3cdf1234d64066f79334a3bb37bc88853539b96376a9c5cdc927155c5e6809716a00f37dc80353319bee4cc281ed03d26a56006c009352a1d743ac9a9534fa07a4d3a9a8d80126a14cae99591dca7034e048ee5807b00e6402a27d8071aa16236c468d50b5eb6bd44d85167a2ce513ad73c6f335cd48760fd921ca03b40744db4fa9b9263ea2b60d6c1336d5846b0489c29def3bdc4e451b3949246cac7ad8f513913a1e74396109d3f5b0474f54fd8a7a53f28f0d1e113716e461ff9b90adeb5bd44d95417a82e26ea98ecf15263963e69a18f5caccf0674aa9966729556f2ede589b69f67251c7d95b09938a0c4427e84a530aa5fd4822514d873e4532959c503040267f48829b90a1f343e47c954fd87fe53f277ed91525514a069408efd2551503681f9516ac6f0c2cb1b5b9daaa66e728d7c58f235d4c36bfa930c9f733ee4a2654fd867e53f2c3bd8772ead3d8e4db8bf51ec55e46bc89768a21f5914874512bb02e5822b1dd63b22553d8ea498f62a1f3) (q (ReplayFast.packedGroup 6 0x2d44e284fd06220f64157803f094a61549de9b0935d254d4e4a972120fa5032b36d0a1136e270cb488f55138a6d244e08d5b24222fcc5b69347202e730c4d980b529be351c6e28c6f139236144de966d2e5643147f889c5139242844db89c32d2227047aa966d07da26f44d980b509fa0c441ec82af007e5d4c25298b935d25d9483c81b320d251cc1ca90912f7d3fc65ef991f270262547f18f5d2fe6375ccaa99e72cc64d7480390bb35be4774bd2968f28a648145ad9a80b2ab27141f686692386486cd75979b00760414b8099551fe15fce4de89490fc627141889733317a44247dacfb52fe53f961f092a0b6936d244e05015a8be270ada4c823138552fe3ec9430a84b425c0c194249eab3d544e057419aca43a49a0cd651b8a271487593412cc65d02c37cc431372584cc3751b1b7b226f2982cd852696583487594532609452e4db89bd2da621f48a54f559eaa26fa8d6cd853096643498257439fc650faaaccbf316da4d1c80b9cc3138a43144e483ed1b8a537c4db921118de66ec9c098951fc650fcd408bdf094a5564ba181ad321f0414c87543f9b0a5acca1f4fad8db655dcb4c8faca87f679cb31935d200e42ecd6f91dd2f4a5a3ca2997bd287e5832e0ecd852e2e6474c25966326ba401c85d9adf23ba5e94b47990d30e27314c3a943fa87e33daa5bcf912352577a982d66326095a464e4853d2d22102c20694b71372085423f96cca96f2724b4883ff138e102c20691470a7a42844db94b708fe707423f83ff138e42844db8941081610348a3853d0cd246b48d882ab21f970764da9585383a52fcbd689b328322702a5bc9c92d220ffc1fa89c5214226dc4de992b13815a46b4889c90a7a52dcda489b5007e0624ba990151382270c4e49691296e6d244da8189055e6abc24b803f1fca5aec1ec90a1136e5cc419f957f1e56605cb04573193925a44a5b9b49136a06241579aaf092e00fc7f296bb1366270429e89c3214226dc4de9731245a509cdeb95071eca5bfa80ac9b9042a5cc480a90e5067e6c8cd645b49a96e2704b488cf72b2e272429e8c6f1b0a270c8508bf3136e4844da489b91886085490f90e5138e37546ad96ad0a36145cb9891ef2a4e26cc5b5918f268e730caa898952d624eac4e28dc3225a224cb8d9925215a3434bbe9033067e14f40c49753202a43ba819cbdf323e61aca4d9ca72ac650bcb31968f26ba5e94c80903335be7344a469beb1a8e61c49c2950f16b64c7adf5c823138542b64498923136e1f8c85653ab867e272429e821521ca145c1ec848f06224eacdf5979933c6637c1be819d37ca425aa93c33f042a0f6429e90a1136e02d498582cf2a4e506c8579c4705666c8c3429553060a0d841af80412ae15cc6a5b89c90a7a085487296ad243e27044e1973121c22712b98d0a1136e271c4de87b72e665cc43209608b69352dc85089b736926f247ef590f80760e04c875ca3867e123ce515b49939252dc85089b7138214f4da48215243e6f8c87289c5047e090cc959097137a067c0ce833f208a4decaa983052d056d2685089b7296e27044e4853d24da6d244d954b79382270c41189bea3f726cc5b694df206959b64e396c92e6662f4b3651adb08246b4b0056bb8312125c01f82af07b214f405a96bb35d2086c10e905323f55a464e4853d214226dcb4889b5031252dca7e89c7138264a4205840d23665614bfa90feb25364a4b4894b7138226d44e494fd138e0cfc4df9753031200fc1ec853d214226dc8d28215202a4394d9195172c3e271287fdb77136552deb4889b5325226fc4e490a1136e52dc90f978b138e26cc87f89c0a96f52dc4e29691136a64a44df89c90a7a270c85b89c0a96f5a444da9929137e27244e190a1136e43844e094b737924c4ab48d929137e4284b48921f214627144e389c3214251a44db50a3a43e271c85189b6a1c3272410a853d21c15a464e49929137e42844db96912e1a0cfc4dc9929137e272429e89c3214226dc2478311394619a4bcb89c70c8a2504879892728e25dc444989c11e4a2604c69971b2f855dc64e389b90a7a0fd485089b7091e19a44a09471124e19144df84fd2f3627044c091a52ee24084c138fc8ad235a444e289311392270c4499bf5138242844db89b936a224c429e98d31e4a5f0ab48c9c737920ffc7ef50f3937e272427e831107ea123c1ec853d033e06748229c95393643cc95196912ae65ab4c88570da1422724c9489bf136e5c344e39bc907fe3f7ab86d0a1136e26e44e189c129b25cccb0459299eaa27027e4c9271f92271c32299292f862314b865ca393920fd429e9ca329f552febfa94bea88b26d42bf86d9288a67228f1d91f222562c615581fb20ba3a1c82759fbac3a67ea989c53d26256726ce489b4aa63272410a89c32c6248ea895c9b90efa1bcc4da93d70bd244aa8dac9c9042a46d4a989bbd030e637a8c6d18d2f01602ec058e873161602e5f989b735026becc0591e31f4e020c88859f393862504a8082af0fb213f405a82cf261640a4834934d0a7614d43429bbd061262e4a418137035e4e44cf9904ea147270c3ec89c9042a13f4a1895352c625a4aa5bd0a1136e49b44d980b50a7a4c4a8d2d0a1136e49b44d980b50a7a4c4aab2d44d17e626dcab291a4a9a326d490d94d111e65c32b0fc9c32dd619ec3419608ad3f) (ReplayFast.packedGroup 6 0x27244e2954d2daa26d4be982af007e59b4b039be9228e26d42529027030e685ab36d66d138627247aa89c536925534b6a89c110f2172c6ad9691136a4ef43ec82af2fa62f848f790a1136e1e346a384fd062237141ec8c6f17e6271c6ea96c9128219144c0926d36ee54d45b58f2b268e730cc8f9835202e6f0ca198731231a34345ad9af9301662547f19b452b824c1490d8589299e50d479d8f3f25716cfe4e489c509fa5fd4d849b3eb68b020cda28eb6b1eb02e405d98f4aa6b2714cf993bcadab55348f790a1136e59b43c69b491a8e3d544e489c509fa0c446e291ed2d2231bc4e18bf3242219a44e085cb10f2356cb6a8d0d2a6a2f7cab39c1b294e405cbf890c507da5c746eb9bc937ae42844db8f5513865a44b3689c1138a6d24b8e9bc913925fc41f690c517e654d45ef95673836529cb6a8d5b1f6655348f78d471b8a47b41ec8c6f25e65abc49c9a8f250e6254904927f31614a1e6eb901724225d0cbb49c0530c64a1c62052f393865c746eb89c52fe243145f98bdf2ace706c80b8d0d1ab626dc334878d1a8e37144e48d8525e66554dc689b717e62f7cab39c1b294e4844e029380b71b62547f19c3533ce598c9ae900721766b7c8ee97a52d1e514cc8e977d371a33dadebcb6b323e4e04c4a8fe3386a6f5c29d94471ae235cc7749c9323862164429979b250a5c0424d9699210e5224a32998100824e440899aeaa88f272485089b718de5a447aa8bdf2ace706c86283ed17e6647c90894a72702625480b8fe337ae28b44e197432ed2584c79c8c40b7af19a490889c91b0a6f1c6209bd730c65da4cda930519ee511c90d5a8f938a0fb433484fd0622470ccaa9a8f2f364a1436c970130554a1e93f98b0b71b249c84652f3936e1b6497957e1a696271486286691b8a27246c29305336a6554a238cf6ae3b26dc334894129b25c72bf8c9b70cd2271c4a094d92e3b5c74b045535a14226dc4e18f55138a55344e48311094a4ef43ec95352fe15b5685089b72d222704b3686690f1a2524b6a97e1138619a4def868d29c65822aa6d0a1136e59b43c68f552d22270c4de954d129221f4b6a8595371a26d4157803f1382172cca587b129b66ac49c85b8da14226dc4de859512925b54aa6878d0cd25f844e087b129b65824dc6868d37bd59b6da48f551392271427e831107b226cc05a966d136a5f4c157803f094a6ba494397f536127254951907d2cd24474ab952879eaa59b44da90a1138626dc4e092872fe62722943d287138d59b64e090a116da26cc05a94df3692351c7aa89c92d2231bc4e18bf3136e48446ad966d1fe250345ef9c7b18de42845f98b6d268e405c4db92113986270c4e496911eaa6d244d9966d281a2f7cc8f9381312a3f8c7f89c351a1a47bc4e289c11ab619a4a6f8d47062237141ec8d85128219148648dd5218a6904c3f87d92a6e33dcbbe8b5b323a6a04a4d9871289e35949a0975721d26ccc620943d145a60e2d20c9c513924284b488f553692351c4d98b6d138226dc4e1966d1fe23434a068c6f17e64d1c80b921139862f7cc8f9381312a3f8ce1a90c91baa0fb44a08669016a13f418891ed07b26904958976930c631041558e87010e53248a98e81319241e2d20c9c513924284b488f553692351c4d98b6d138226dc4e1966d1fe23434a068c6f17e64d1c80b921139862f7cc8f9381312a3f8ce1a90c91baa0fb4322894123de356c3348fb309fa0c446c2960d366614ec29a9a41347e33dc48e967f124a526c7d49740b8f771ec5ad9a80b8f727144e489c7218a375c5f98b6d268e405c4db921139862f7cc8f9381312a3f8ce1a8d0d23de26cc6e291ed1b0a583498290eb32aa598c78f9c7b36a65e74d968b5b188247eac1cc2ab1d0d5d06c389740b66727144e483ed016a08248389349366660e48db82d7059210e4219843b22465484bcd925b07c25a62e3dc9c5218a34343348dc5139261d4c38942f1aca5a3caf790e935126554a23950ea19331bc4db9211268e2fcce618bdf323e4e04c4a91ef1ab6537c4e283111b8a0f646c289c3219261fc3ec953719ee5df45ad9a81293666dce3d9800a19326dc33489410c8a43246378bf3268e4844e618bdf323e4e04c4a91ef1ab6270c7d994df1b0a6904d1f8cf7123a2494bbe9ba5323a679ca299a4d21d23594c38949b16b66a02a06c9c5277a1f64a064ff1acda42844db89c32d223d544e29b491382356c4d980b529be2db46a389c91b8a31bc3f1972b281a3fc463790a117e62db49a39017136e4844e6189c91eaa6d244d9966d13865a443f1940d17be647c9c098951fc65cac4e08875138a356c05a94df1a8e37141ec8d85317a6dbc86283ed32aa3ed4884859316b6429cddf83832e2e27141f689490fc619a405a84fd06220f6429d9a4137be6324d7b967f06da0dacbc28fe8ae2f6a04b8b96b330315c5ede38c411292270c3f1921118de27246c297572e2e610ca29968f2bde43a46b29cc519ee5e7c884820927f96dbec5e87b7130226dc322887512921f8c33496c936de4b34ddf92e11ede52bcb1896e09fe3271c6eb90c532aa3fc462094c916b655627f8cbf3268e405c4db921139862f7cc8f9381312a3f8c6ad8d4723da3614b0997692d66679cb31935d200e42ecd6f91dd2f4a5a3ca2998432e2e2d6cbab4fb5929227141888fb4a81b))) (q (ReplayFast.packedGroup 6 0x26cc43c97ef37ca68dc4e089c3214226dcb489681112657dc33d96a8b46f6244d1b9bb920de5f64af98305311600fc157828d0306061c824588baafa622c81f91732402451c7ce969b3732626a8b9c2af37dd6f964e09691214226dc4e189c91eaa55344dc9681210226ccbf789412a026c544da9753007e0abc449821507b26f9485089b72d222704b4089c3112657dc33d9608b7cb68dcddc906f2fb257cc182837f06fa5094df284f30a2e4bc48b9839f3472571c7629584a1036c544da82af042a02d4167930b21021a14d1c91b0ad0327044e4954d137208547aa89c3138a5a0479c89c6ad035a048f79691214226dc4a08c6f2a9a2fcc7aa89b913826d845ef9567136a4844df994a72aa26254d7e89c50622371462183d9139236144e194bf19ee5ac4ad2944f10f25e04686977d353a5914a958d5b269e598cb6d935f010614d429d831113720f64b35946b04c6097cb2695211fca5a629afcb6b30de526ce53942f2d1e4d7c8748d65311a62d4a8756dbadb622a445594db1f7a58cce4d5a9d98de55348508bf3136e5a447aa89b913826d845ef9567136a4844df994a72aa262544e194bf19ee0f644e283112d02513cbc08d0d2efa21e43348941257e6bf4b5891ef139213f46e28d8530fa6a74c3f916313865a4485089b713923d541ec954d13722704db089b5138a0c4433489412d0252fc95f944f10f26a74c3f930b1eb25c04c419bdaa2c72dacc37949b1ab666dc6ea83ed22c65c04c419bdaacd726e404782cf042a59ac75e9c9b09aa498a7acc9c509fa56fcaff9668b53b250433489c509fa0c44b6d90ed319222a4455957329b63ef4b1992a2af03270ca5f89410cd21f8cbc09783353a63241c191091eb20d5aa27c9c92b4a14d429d96911eaa0f644e28311214226dcaa689b913826d844da866912825a044e194bf257e31bc5f98bdf2ace4844df994a72aa26254d7e8cf72d6247bc6e28c431b0a26cc5b694c929be0b3c985986f1ab661f4e2a944f016a0f644e283110cd22504a5f92bf09fa1f8cdad90ed319241a494497212b7e55cc1538f9537fa4a0aa27cd0d2936513c5ad931eab4b5a447aa83d9138a0c4485089b72a9a26e44e09b61136a19a44a09681138652fc95f8c6f17e62f7cab3921137e6529caa8989535fa33dcb5891ef139213f46e2821518863614ad28d5b1baa50c44e189c909fa1f8cb199b26a8633434a188e831d0a020c1559a0d30be2dacb09986f336a04cc7f98de71a8e1054bfb941d0176607aa18cc6f17e62f7cab389b7136a4844df994a72aa26254d7e96b11b8a27144dc8d8530fa66d4c379a0d16d54afea9b92bf39816d6ea5f89410cd2271427e83110fc66d6c87698c91d8241f4adf5681aa9a42844db96911eaa26e44e09b61136a270c4de973313866a7441a9108b6c327244e284fd0622085401f9753094a6154db0968113862724db08941138a4ef43ec84fd06221294c2a803f055e0f64a189b73368a63d4a8b80b901760a3483e96332732628c88e9898ad03271cde49b3107da5d84b409607073e113483e934d2f5e6f92a8bc9c5094a0c44823907d2a2e0dec81f9a17377a5c82c7ad8f523696d864e284a513925d4c01f82af09fa0c44db089bd1292270c3f189c5094a00fc15784fd062208541ec97ef31b226cc05a82cf35d24204dde99f32e4271f2db0c9c737920fb4bb09b61286d68e644983d92c366e54d1c545d936e1e344de945d2295553685089c313925a447aa954d136e605cb6a89b52496580c4e08f2b2c1162ce4da961b007e0abc4db8941112662cca21906f3772472c9cf95f8ac0700fc15783d9136e02d4b01904727224d34834810b1f3e0c1434294db385e70044db5c2f937a581cbec9c2ea4973d54b6a89b5341626cab6acf552d2242844db954d362a6f244e096d50556605c1ec89c3010e6bd4a719608b687271c28e83ed1f0a6cb4cfd95df207e5abc83e8f91211a54f2b6ac2ab18de42845f98b6d268e405c4db9211398655344e189c12d225b545ad99bb270262547f19651386a27247aa9b15138e26f4b0391ef1a1a14d429d8a2d1366537c6ad9bc90cd20f64da18bdf350264f492589c310462702925cd472c1a40f4925975718824c2ca9f905d275e52da925c9c32ca234347d99b151bae248c31886691b0a61d4a1798712d1e3efcd2698d51aca543c874924b33925342da1c3d9313a6b444de9607007e5fd48239391204e586c9a680e301c26d0c81f908b34bd5b561558c6f16da2d6c8508bf31366537c4db92111eaa5a44aa689c3362a6f244e489c72daa581cb3691f717be6a049a39cc333764e04c4a8d85138247bce2896b31f623434c9e8d5b1bae248c318866907b240a4d689239313a3104aec82d705925d5cc3a9ca72ac650bcb478fbf35564d7480390bb35be4774bd28dc309fa0fb4a52923b25e21454c54952107b26b44c4e8f8529de0eac0209b2f24aa04247d658a99a8e61c4c549385288a543ada4c07d1fb6036c0694fb1aca226dac54d68f1f7e31bc5b68b5b1366537cd4083d913926b4487e989d315257646b2935d398a401c67b90bb35be021c281953f20ba50748ee91d7339a3b04bd283511f62370c8d48430acdb08244e456d5ad2242844db954d138659444de58a9b5a26274aec9aeb315147de157803f208e47daaa6cf5507b2) (q (ReplayFast.packedGroup 6 0x270c85089b7136602d4e5697612c0e19fce519209391a605c4dc8215059e4c2ca6497f513663d24bb09cad302e26e44e4930b2412728c85089b72a9a19fc4e19607016a0f643b29b150c62248ce358ef70a7614d4148828130824ebc7c895df23524a4a77bc9230c621d944e4851d2616085485089b70cfe6f1c77b98c539926e447cc925121661facbba86a70d464f84c6093d6afeb26d4157803f2fea586c9d78f912f82453c81f989d2722697c06c80dd2115605eaa689c31e9226cce569761214226dce519209391a19fc4e49607016a0f64379877d302e6f744da82af007e5d4c4e097f52e9e631cbc69921208e409c9d78107372a586ce5e97c1312240fcd2f831b32625abc29d91a92c6e49ec24f97d6b263041c08480b51392439428a993123e60384071925ab7bb1df4379892337ba4f5a904d0a1136e55347a489b3395a5d8433f89c92c0e02d41ec89c509fa0fb490482152616532428e9bc736624c341488281136a61043b28f9102b2477c4e28311313a3e14cf78f952ce628e494583a335e94826e5689c9138a0fb4c858f4909fa0c44e5190a1136e55344d997610cfe02d41ec89c313724824148828130826b44c4e907922423e14b80849b136a651c3b294d9210e71ac9c890270212041c75f9b411fad48268508bf316da730c90489b923da31044d994df2a9a3d24e569761138626dc5ad94f532ba1df44e289c11eae356c4e483ed09fa0c446e29ca30cfe0f648b28d85367e26d45ef921129b240d46eb98e12d665f84686901536aa6f7c8488d4724365c0467b9cc133ce715483c96631f465ce2bf0d54d22ca42845f98b6d398648244dc91ed188226cca6f8f49395a5d844e189b716b653d4cae9b3f17be26d4908903531c25acce5194d91bae27146ad89c113920fb486284fd062237148f780b51b0a5f84cda993d1a8e33dccdb987530ee648c1d582ab2a7e5074ce695b0b94742844db954d1e9272b4bb089c31392487ca7e9ca3138a44ac4e05761937a270c7a49cad214226dcaa6867f2ec26f644e289b313921f8c4a4995937be5c04bcd844f062213f4b90904f016a0f6482e5761938626f43f190a1136e2524aa69cad136602d47a483d9243e26e4379877d2ec2605ccd189b5055e00fc24b818935665d3cbc69aaf38da5c2c4e097e52d524c64b465761b95a3d244d989c907fe02d41ec89c5062213f424797612e46113c827905cb95b26cc7a483d92a9a27244e190a1136e271ce56867f1282518498594c92f164eecd8a889330d26c5c83789b530b2702cd5a82af347264b29ddc9b31e922724e56946126160b3c1ec89c5062213f49dd978b2a9a271c4e19b7519ee459485089b729b248445b6934717e645a4e568f49138a4ef45ef991f304a5ac44d99461299219fc4a083d906224afcc3e8c431382356c4e48dc5261647bc6ea94df1b0a55844e289b712820c444e489b3261661fc83e98c92b6155867ac970137be3434bbe99b729362d6cab053bb936a5f4c01f97f5094a41f49dd83632cd25c84c83592db11e64b2bc5dcad13665184a648f4913924c2c4e390a1136e553433f89c32c465e2c8a289b513821d947e7906d34ea20d4dd95a75867e0f644e2831109fa123cd3a95bf207e249ce358362a8c342844db954d0cfe270c4e380b51e920f644e489b90de61df4a3094d9136a0abc01f97f52f1a5d3cc639047372a27147d99b09062213f4b3484a52e516e564db877d0cfe0f64d8b9b953165518685089b713721df44e3867f28c219144e489c11eae2604d7397930f5e6f827dac9c92616451410a853d340e39eca0e5623809a5802e56c9c71e9255344e489c3214226dc4de894d395a433c4e287e31156588c4e08fb521c226e2e56d0a1136e271c4e189c12e665822c11c9b517be608ac1ec5e90bce589cc1e56a38bc62504ab596a30fd672b27a4c9c3137e208c4e0575f8d1a5d7ac85c3df094214d4c8554d98efa1bcc9eb85e70bd25364df65bdd8bd2179cdee4fb3a14226dcaa6867f138626e43be86f3138e19144a092df138220d47d98f49326a6f6cb1389010e5a1ccc7bc905526e9668e9eb99a3279555361558c6f2a9a42845f9908117be26dc4da92112d02270cb489651138219a4e5989231eaa5404de49a37214226dcb4889c12d0242044da866939666f9467b89c32ca234344de892324222f7caa695011eaa6f246378d8517e626e44e4930b2ace6fcca539551312a5df48f79afd2696271cb038dd707b26274d689c052bb26d0cc358d5b1b865edad1bcb6b30de559cdf994a72aa262544de91ef35fa34349a589c9138e581c4dc851d042a0f64d1b958329fe4e3401a8fdb1d723e440ac9264b46f3434df28cf729365df44e489c7137a581c8f78dd7042a0f646c289c3346e00ecaec8d5b336e370cd98839f368568de1ec8087252972ce1559681214226dc4e19691210226d4b288d0d18de55345f98bdf2ace4844df994a72aa262545b6986f327a310c4dc89bd299226cc8f79afd2696248c33495011eaa6f244e08d851ab6272498594df138e581c8f78dd707b22d6cc4e931f2bb26d0cc3a9cb2b6270e9cd895be593861f648949bcd113e536c41a93750ff65392840d0a1136e3d54a809bc9225d5406b4890a1136e5a044e19b15136a00fc1578893128227044e4954d13723d541ec95012102) (ReplayFast.packedGroup 6 0x204c4a697333062490cb8796ab0ece4294ba789732c12190496f92d71eb6614c7d19060b4377344d0d849109fa44244e3851d2a9a56a44de89bb2f0620cc97485e924020ffce5789b707b26d3489295b92b1e490cbd690e53662120424197632ff1686e884954d2b5226f44dd9783395e26dc97485e9369a2712867d0cf2c117346884954d137672bc4db89b50cca1d9492186fb106248fc91351099382442441189bea2132704411910939a2686ca6b89c5092213f41fa83d9067e0c448df979b223a61548229898b437686caa689bb395e26dcad489bb136a1d9453987d9124e531cb1388a9218665d2e68d54d137672bc4db95a930d2686ace7c5390972673a884d1091381608e5f99823136d482e2f4920ab4ab1f3c4339a54a21355344dd9caf136e56a4d0d89bd129a1f3c43a87b7217e5ccc539978322121fd448c5a1bb4362702a46c831247d686eb189a1aaff35fe48225a1bb43626fc88289c6b2036404a469cd0ab53270cb1895a8aeb36404e68dcd12eb157267609044ab5356a44e15c439a1a61caad4c9c110465534ad489bb395e26e44db972f0de619fc3be89b5388644bc4df590d9046270ad44da891381612ec25990d2cc65a3c9ae97a5200e4774bacdadf21756a06aa689bb395e2fcc4d994df16da31b4d409afb2eb25602ad4c9c12086270caa689bb395e26dcad49ba7137e682c4d9539593761d9433f93952b9260842f39bd122d66304c6886b727c156a6ad489c9359655344dd9caf136e19fc7a489bf07b226d43b293c112824864c1e906d138a608418884fd2546726c37e92bf37b65a6cb8099592ae54f06aa689bb395e26dcdd389b3137e56a44e4930b1e920f644e39607278256a44e489c71e9226fcb03954d137672bc4db9acb374e26cc4e08dd719ee45946368b6d268e2fcce6189b521266254b58972f30de71546a397bd0eca4c2c33f83d9391a248c3188d0d2ee63cf4a4d86db2ac6643cc2798291b86726cda158299a8e47bcc389039137626d43b298290cfe18c44918f3d24364d649ae900721766b7c8ee97a53282356c6b253c1938a726cd969b31207e085c9e0907d2a7956a6aa689bb395e26dc4df95a9374e682c4d955a9aa9a26ece578bf3136e6b2cdd38b5b33761bfc5b69cc3268e3d248f78d4722ca33dc63689b52d2e56a484995c9314a73148d0983d0bce6254bde9c5520723f64b5889c127ce558ca879aef1f7e49144da89bf22760f64a1c5245a48a4cc44e25acb93866b2c4e052199376433c90c5acbaa9a26ece5789b735966e9c4d95acb937e3d2419f9acb136a56cc182803f35920f6441989c932725e9c98594d727f24f04c5d9a010a7243bc15c9c6d01065ba2d00c305139226d4a6b93c131764c2c8a293f906fe0df4c9c803f067e6804b4a84b92cbe0eb41d79760b59755344dd89bf07b23d2419f9acb10662724e5789b70cca1d94bbd85390a6656844d999ab277a00fcad994d7138a6b2418290cf06fe4f04c5d90ef2aee0b2c15c913d2e26728437e9bb2b35755344dd9caf0eca26dcad089bf07b23d2419f8833139226cc985866533560c442479c9b2f425bb47ac59abb59655344dd9caf136e27148679218a27b125c89e99ab24bd4866dd98f111e32179ccba577baa9a26ece5789b7359626fc419977b243226ec4e290cf0dfa6eca90cc9bb0eca271486792190bce6ecad65c9c113863d244e389bf35960cfc1ec954d137672bc4db8833139214741ff90d50a7214ccc1d89bf07b23d2441989c91f9e271c1ff851d09660cfc4df83111f76726ccfd4fcf938a4354aa689bb395e26dc33287652e5e3f3cad09b01136560ee4da803f092e56cc33f9ac930760df41bf89b32616535cce893c12b167044d89913d075a694ad80c9c90a6614e44e383ff0a3a6b2c19f84750906248cc209c6b278257ccc5d9b012a426da481f50d5938e27241ff851d21a93d264e18f49137e0f6490f89c9010e6f4abb0da53057271b27a4c9c11e922714aa689bb395e26dc86797332c11487e4e1883313813d269d38f49137a55344dd9caf136e2714e4689c29e93271c7a489c9220a26fa7a4cff91381705ec3a91ef30e162eec5d89c8b0270104c0959439366178cca15b9d8a7a6e72b0ec9c70a3a0fb4b0e9c1733f55536aa689c0a66337144e38dd7218a4cc2aa6d54d1066270ac4ec0b505566272ad5c0412b56370aaa6d54d1e92487c4da89c1375244ba90fd21f2ec255344e190a1136e72b43c185e31e920f644e499e9307e55ac4dc86fb0dfa5a6c8769bc705120a0414989c110f25aa4b198f9929c6163cd988041138a4a4ce469403137a453c813521faec242844db954d0cfe270ce5687830bc63d241ec89c9243e26e437997c9136a53f44de859510fa6f144a487e32306631c2df9ab0aec355344e19cad1e92272485089b7138e2504bb089c12fde5a8cbe98893219e57dc41a9becafa726d401f82af3752270c1ec89c5062213f4be993bd0fb26bfcda29516ad4726dc4a085e32ad65a8c37e94e30b1e5d7cdb25761938e55344e19cad1e92272485089b70a7a5d84de2833f138249b4d5789411386178c836956b0dfa670ce515aaf936a0abc01f849703126abc8b69bef139214f427e83f52a616fbe4e2986937dd728e4e296332ef55d8685089b7395a270cbf789c0b95b3d241ec954d1392))))) (q (q (q (ReplayFast.packedGroup 6 0x623c182946ca22f6a4c33290fcb0cb6194bb491172061652e7388e792c496afed5f89b0b4ff26fc04283cb25494f2e44e93cab57f6afc4df89c310462702d5fdabf34fe00d48a289c30a7a6edc4e05abf810e6afc05a82ab07b24a52d5fdabf138620cc4e0552fa402178ca99576f85565dbca975abfb57e26fcbbf89c2b57f26f44e189b310fa69fcd5f89b70b2a26c4ca5853d386e4bac4e3594b9372652c4db89b30f1a26c44de859513865b4c853917d2c621a14b8189b4b297271c1ff89c13516652c7ef5abfb95e140c1049a7f137a270c4d9853d0fc626c404382ab351a6afc29e80bb2c665a52d5fd533357e58c41ec954728714bae4db89c3137a1f8c4d9953b13813b9e41189c2b4ff69fc4e188231381645682189c0b4ff26c4aa689bf34fe248c4da83d92b6e645405d9147208a3b9ac8ac9bf225e26d2d3fc9bf34fe270c4de87e3322a26c4aa689bf010e082415599192d8a140c4e189bd0fc60f6497596311d565d74af094392aae451c77a95b71d8a3afc4da9ac32ca2271c4e09bb72f0620c414291b929d65d9a975c9bf13620f64aa682ab3696021c104850334fe26f497d92eb2a8e50e2c8ac9b72ca245e44da889311366f2489752eb8a6a14ec4df89b107b255341559b4b010e0824c8c96c50a06270c3f1839d09aa1374897953f238251b44da90451dbe0c2cd618ebf2552271c97584af3229551e95294952c9e551ad3fc9b12a9a082415589c3137a1f8ce4689b734fe5fac4e05a7f937e140c0439b4b34fe62bc49f89c713826ea4bc19c212a9a0aac4df9b4b010e140c10489c32e02248cd5a89b507b205ecb18943901a668c41858e96b8436cf4e10918b27da227491f93752c664e5ccfe9439254a26e4b278ef522a66112d3fc6890d0e2704b0489c2afd7208c4e15baf985a6ebae03c9b91e36701a858d2ff22ee06928b7c9b31372172cce3916f2161671e4d989b90b9645bcce34f97a36e1e0c83854afa7a252bc7cb863b2fd550ee332892328755f16c6797c4ae2326e428e9710ad973c74b655823b0466382e45c9b92206310c616933f26b67244e455999833a39cc73b853d333158d6b5582bb2c693b267668ec9045172bee5789b0a6d74dac2a25ba79da26e9a9a5ccf723de565c9a551e3a04626dc5f9921123c558d6b1a89b4b75f5f14dd79216b7ab4d6cd179bd534fe6fcae45d023391551b6a9f949528da59747ca5ba79dae08a2d01c10907a6034a88bd117340571c6102973caf8b30b4cae97c5242d4c5eb07942d30c630b498b9c04a63700e498d5317b95e2fcacc8d991137556d627f95b4aafb26d41ad903f026a55f498b82329dab3b54e38572f810e0afc286822eb95f5534e5789bab2035e94c8051099382442441189bea21355344dd9109137272bc4db972f136a6e9cd0589b2a213270441189c12a9a26ece5789b7221256a43ec867f2766481cd1f96270ff24dd29d9d54d137672bc4db8bf32b524424dd38b6d268e351c7fc8b5b33764ecce5f9091296636144df9cc31366537c3ec867f329e31b44e38dd70a3a4314d788dc537d2405c5f0932b35026254b5998f32a9a26ece5789b722126e9cad48b5b276626cc5f98b6d138e4d1c6a38ff9337672fc84894b3137e3614d789be92402617ac79d8f325d24dd48db87750f0a21bcc829ba530961fe4865584b9a1a5834e0b984aa02f351c7fc8d85221256a4aa689bb16b672fc8489caf136e2fccdd38b6d268e66ecd788dc5138e43146eb901739864cfc3ec867f329e31b4b97892723c262948469895128e5d0caa689bb395e2fcc4db9109374e2db49a395a916b666ec4d99091397e271c6a38ff9276652cc4df8d8535e26fa4900985eae874ba49ba877510de6e946ad9742b5e3271c28e8dd72a9a26ece5789b72b524424d789ba727662fcc5b693471366537c3ec867f329e31b4d4b97a33122579c894889f1a1a5abc4a3923f24fe63cc9748c4322d246dc3ba86bf2aca6254dd28d5b2e6e70d4cf3960d28a669348748d65382e64145f09b1b32e952ce4dd9ba716da730c99f867f18da26d4a59969736ea5cbc8f098a5138e375cd9698952d6643148a09b53383a3714894931d2eea4e52848d54d137672bc4db95a9221272fcd7889bf0fb226f48489a85238a26d2e5fd54d137672bc4db9109374e56a45ad93b317e63fe46a38b6d268e26cca6f87d90cfe653c63689c51b863a3cd4b97a33122579c8948dd7113e26f46868947247e63cc9749375188645a43ba86a710ce5594c4a9ba51ab63024e5f9737386a50fcb0691ad17c24c7ce0b59059886537caa689bb395e2fcc636931f2b020804c82585f857604ec043974f30bd6bc69f69af0a21355344dd9caf136e4424dd389b2a21327048848823137d4426aa689bb395e26dc33f954d137644249749a1b0df65a9ad0dd54d3436442497496fd2a9a26ece5789b739a24c2c2f490cf138a13f485f8f9d2292421c4558f16a17f17a4b0456fdb4367344a6b96fd138d686eaa689bb395e26dcad49a1b2e66734488490cf138a0fd424890bf2a9a26ece5789b734365ccc86789c5361a5eb479c5b0daa9a26ece5789b72b52686c4de87cf10ea7344b9990cf37d227141fa9b0d22124ba490092432d565d3c7ca96091f46461483050bfa17e1becb0450bf93764ba490089bd0f9e26dc43a87b7217e) (ReplayFast.packedGroup 6 0x3a0473f8e7d137a1f8c68582011b0a410cbc193752c6626fc6a38831272e4e9c28180871fa227146e19a2d27f2271c6eb89b517c24414cfe95b72eba559cca99bd938725f744d98b6b26b625144db8bf5391e40bc490891f323e3d04d178cf7319e51bcdd78c6d2efa526cbc898f930e2558ca8590392cc6594cc6a9b5f21394f364d896ab055668c4b1f89b9057626d47fc93f9937a1f8c8219633137e4e9c95993f8a51f410cb1989bf274e44149fcc9c5345a271ad18c673057626d2d16d0433039719eb199c66b03b26c44de893f0fc66074c48997d137227048848e7b137e0f644da95b7007e021c2819a2d2c66472cb819a312f5a0824107988123a64fe4829928f13656b764759adcb46326fc1ec89b5007e0aec0438ed334623e5489993cd28ba26cacbed1091cf626fc1ec89b52b6e00fc15d80870a0608048ab89c12c665c0ccbe9133279a650a9e4c9bf137a1f8c9e489bd2cb22714e4d89b0a793271cb1892b2b93726fc1ec9633393561e619e89c322120d0451d987f23de0f64043850330f20cf44e191090682140c9e48341147661fc1ec85032c4a0c449c489c4ac4b58942819388ac4b2714099941d27da105ca3b8356a7934f24adb81b32c494f269e48ec52c6248ea9e4c503010e26ecb3782ab06820cf41ec907d208a58948a393c9262254cc83880d3047a6c1476e8f0d01b642c2c3cc9b517c20aeca4095b730f204d483e9045283a4f24c9193ed31fa271c6ea841122ee5094d599ba1136e40bc9e39109185a559c9ad9a2f374226dca498bf5138a44b46e195b71b0a0f640bd97b3036231b4c748e8f312a3434e0c8cf706ae5df4185913313662dacc8f911329362704c0288791f7a351a9e3d3c71f7a5ba44d9887913814f1e4da83d9010e140c9e39a632e060d2c74b9270a84b26eca1296251dba3c34da4823714364bfa9c4d7e927da58cc91d577faefe270aa45c5e3244d4406b5582ab2201707e01f82bb137e39ec04383d92b6e707a99ad64b282d709e4df85032c7a698aa28c20f28a202c403f85032e06709a9a9d3532eb24cd4a459389234d665e84285c30b82665c4d94f8da85a717ad6dd5a935b6270282ec0b520b9551eaa392daac3b58744d84f8f9f1e3e34cc851bd83f646f2988c0b91cf24c4273dce751cf670c2d6cdad91361652e73b994b137562e615598b9369555364dd954d13614cd699a9adea84357c4a105c23b84666daa4cd49913816016c029c2332e551b6c5c946caa17708ca855557aaae26c2abed5a92af96d260589b48b5af6b5c4df51b9a372624a87cc66521f145668ac89b4a58b4b144dd515da2ba26eaa12d42513753f7e4dd9c231fbd68c6d1889be9e873d0c4d853efa7de26c29e5c7eb27953c4e7899c06ac4b58944dd55c5ab8a26c2b65cf212d955dbe0fd976ea1774c6c4d851dd9046270a8f8c89923e171cee3989c8b4ab69544e159cf85ba673ae38d8b938e14266e119098a85f50bc4e05a0fb846683ab37d8b92cdd59c6c5c9670ad270824e119692aa1b62e4a8653c9873e708c9e45bafb95e6ebae0bdc1731415b16c5c96c4a00f208c4e057c5985a5f12e0cdc1938695c9ee1f9726a3c72f7c8f157a5af4a4d7480391dd35bf6b7c85d539d809e4e72e47cbf5136e72bce475a8797ea26dce578c2d1f9562e6aa689b0ab5356a44d85adfb8466b7ac80dc2332015d66e119758a21f708c8875305b8464c127dadc231f696936e119a4ca66b708c99a58d5b84663528eddc2323b54acee1192b2a00f708c80355efb84657baa79dc2329e54f56e1193d49f07708c7c159dfb846677ae33dc2338cd7046e119c10b793708cde45349b8464d22c91dc23324567f6e1199fca83b708ca0e5695b8465a52afed5fd139155b6e11956ca5e3708c9784ff99ff2272291ddc23247541fee11907eaf9b5f34c5c54219f2267c4a105ad9855601ec05c9294aebb5d7401f9132b2a33b4cca85a8d810e140c1559a8d016a6b62e11cff913815af688492012aad44ceaf89132aaaf26fc0439556ae7b69c4b9e8f90ae075c0c95255db938e72bc0a88ed52bb5417684382ab010e6bd482e91d7209e06ec7d396bcaa8f3b4caa35a45936e6914c239c22a2b70f6415d915ab8670804e199a87136a26eca429656a44b1df49125109a21226c2b72d6e52e3e3e4ae3ac9b310f271d28e6c9bf28da473418584891df945768ae9097033a451a87ac9bb055643d2cfac1fd33e93cbe90085e32a7e26eaae2c1052b8958d61559634b27726d44db921117be559ce0d8bf3380a444ae19d135057670ccb6e515bb54a456aa1dc8932875456615d817f22b264ea962d63f258a3cbcb255c39a7da70e2853c2ab22c170c64df904538616566cac9478a2fb270c8be882313815c9e4dc86450f1a16fc971517da2fa270277ac9bf0a06021ca1c92a51dea593cac0517da2fa26fcb9389b1010e553485389b7242226d4104850334620f64af097032b0145f64e4883313853c164df8509045e3c1495257039dea50e2853c9b11386270485389c92e06208cb1889bf010e140c8be8ef507b250e2aabd54728715c0e85389c9138626c41559581010272bc10489c12e06140cb2788232c625782b81c9c1104626fa8bec8232c625782853c9c310662702b69c83313914baeb62840d200170de05c9abea39b26c404382ab239a)) (q (ReplayFast.packedGroup 6 0x3e6c6368d0d290227149198b5b19ee56a46168b6b267e4d6c7dc9a2f312a5df44df89b11cf66b646c289c32902370c4e28d4713826d7ce3a89b918865734881942d2ed2526ca858dd71282702a748c209137644bcd05867f278626ca9d2d5a9136252044e295b7138672344dd9147225d48ce8b5923313813e6ead495b7228e44bad6cd5a913620aecadb808707b200fc4dd9147252971ce4d889bf07b200fce398e7b35b226c4ad489bf38e656dc73d8503185a3e6c5f98fcb136e5ecc15d808719ee565c1ec803f1a8e4e94c3f8e912afa4114e2e8f9135ae5dac9d397031dea69a4a2889c51b863e540d98b6b350a62447d08be1268e26f46868fd31282647cd1798791bae633c90b829113863614bbe8c6d3566444ca4d950b13825d74a9453a5936256a44df9c732b6e140c7cd89b705760f6401f93a5138a270ce4689bd225e3a34abe904538ba6b5cb4d5ad993766b64b0d575da79a71d2b4dda69207e06c4af94f9b9f36270aabec9bf010e140ce2e8ed29f3705ec4dd817d02f25ecc4d895a9057626fc04383d935663fe42818e7b208a7174b819a691da63aac7c893a7036206cc7ca8f9b138a55f49f68893113e41fc4e3969b138214749ba975d137155f64d88cf72b2e31b4ad48c2d17c2559c9ad89bf010e0aec4dd9ab31ff239ec1ec85032e0600fc769913316d6408cd1798952d6226cc9d38dc3138a3aac7ca976b2926351c4e08d5b10f268b4938957d28b241bcdaf8d851372310c881942d2ed27154bde98e90a3a056c914964910021b148db8d0d17ea48d4a4d991f332e61c4c5595cd2a1e53cac74c9c71baa44b4c74936f384548a6914957b33d55cbedc78d0d137a67e4c6b8ff9221244d48818201185a26fc6a38503010e6464b979a47224e3f54b3796ab3462429c15b95f5136a2f7c6369227188626dc5fa9c8f2ace46dcdea98951382356c9a191392c5a146c28b84d92c726e4c9f689b5137e3e8c1ec9bab28716e4eac08f9537e671e4dc98ed5285a27146e1847f1bce5da44918f3d35d64c1289ccff9040226fc28191391ff267e4dc789bd2212080489a89bf323268c428180872cde5aac91391b731ae57d44e088791f7a5e94d238fd5136a248c92780411e7a224c3c482b7224e5cbc28d85172c6248ecd0e96ad1246224c4e08879137e021c281987f0fb26c8c1ec95e106b60d7c23a8ffd21664964cc188c733ba4f42d0eda1d090612049579b93272e4b747ca92a52a463ac497a4fbd938a58cc9d35139ac7a41fab16d3ed2212080489a89bf0a06021cb3799192d56489c8db9a47136a429c7ea91272c5a44e47ca83d91f463ac49549bab9ffa106c4e2892337555e968848201226a26fc281912708460f64b199438a6b34d64bd25555a36e1dfcaaa5b8fb3f2635c43e87e3371e3ef4b1993a6b71f67e4c6b8ff9221244d410089c5371e67e43f18ff922126e44ca989beb71f271cb2c89b505766464dc789beb72344d41008503323258ccd2399fd34626e444da5953b3f26e3cc6b5967aace6fcc63687eb0fda5da4889942d323e310ce278b6ca1b75da4c708c6d22fa436acfcd9f9137e208c4e059f9a792208c4e05c25a8ee243c4da892138494f267fc83d9010e140cb189702b2b3656448857e59ff221d482197e52c6626fc9cb8503010e5c0a7e2d8d71ff23f1441189c09f8b26fc281808707b258ccb8158d79ff2442410089c131ae3fe47e293c933f2659c4e29953138e224c4db89b300a20b6c49195cf24ee69dcc1781552be2678473d582f93664f24cfc89b700a20b6c7fc9953138e659c4e291091f8a224c49195cf24ee3a0c4e09135040260bc8539919104626fac6bc9b50576635c82189bea4ef44244e089b7226a3e540a792771da26d9c2819043137d4b768849135040221a44378867137e140cc8c8fd5348e5aac96e89b5244e493c7af87f71ef9659e9e499f9136e26cc7fc9109226a080427f996733ea3e54d3b99f72be167e69e48fc51ff2442489a89b3040267e4ca989c712823f149e4986920de3fe4884913513660804d8a8ff92212080415d98d733c226fad8ac9b5362a248cce797352e26140c1ec991938663f54b5582b70a2e6c8ce35952306b64d5c1f092a108e211d41d0923aae2767844df59f9938a13fccfc996733ea5aac1558f95244e46dcb8995f133ef3fe4cfb8e7aa79326f47e29953138e3fe488482012792654c4e389bd127e3f147fc9109057667e44e298af251e27029e4c9b52cb2271427f99671f2a270482193c89f8b3fe4884913504021a1c3449a3132323f144df59539366654ca08867f0ce66a52a08cff9221214744d99c33137e208c4e05c33a26a08042818087323259bce1959f9840267e2e19d0a73865654e7fc851d221244d44d9820132a6056cade89c12f06410c4df883132323f448535953937a3fe44db89491382719e28e82012f06719c4189c1532a62712d27cf11349e50427fcd6d313814c8e4d98b6d29be4c8a940c9bf138e0c2c18d9280abd726d415d812f2bd568b6d168ff8a79b516494c5a2db45a26e49e689b1007626f43f190432f064dd4b1989bf10624e5c9d380871fa22714c0e89c72eba26d4dc891d71fa221d43f189b332ae65c48e48591341e713abaed109137e021c28193971d0239fcadb975d21766d7ad16d109185a4f344d88f8935f6) (q (ReplayFast.packedGroup 6 0x26e44e187d913620aec01c80872b363a0473f89c134d3270c9ba939734d15ece49089b703c626c44e182bb0072021ca5185030fb20804ad4890f122e5eccb57910b07b26942ad4d3ed112656a2e12d5fd137e270c884850313620aec0439c25137208048ab99f92dbd7096e1289bb2bfa270c88489b1137e56dc73d9147225d70964e19631136270949d389c4b84b70944de89c32bfa26fc884850313620aec0439c730fb22484d9e9a6d30a22704b0485e926ea5f949cd995109ae41fac28d5fd137e70944de9c7330a2271cd3685033246270ce399c25137a5e8cd4395fd221230b45fa8b5b233e68bc6ad89b72926723cc288dd70fb22484d9e8d851362351cbd6820904023dc46368c411eba505c33990b9208266ecb849129128a444c91f8f8f34aa60843b589c1374a47a4bce91da9ebb270ce3989bd2f466a1cafe9109185a2fd48cf9a2f391e3dc49a18f5d040231041048c6d137e356c4db949330a2375c68585031362021c6c28d4717c26fc47b19205327a62844e191092f3a5fb4c0485e32fce5904aeb58a1b14261d4ab193ad221e2702d36d631138570964e195fd137e442428189b1010e56dce3987d9384a69b482289c135ae71cc4e195fd221226c490085e3136656d449085e90fb26cf4b0455b5937e56dc82285030576021c4e295b5027659a4cc497cd04516b5e9ba93972bae6b5c7ca5a6d936200cc7cc9c25138657f44df85030576021ce3987d934da44cc90085e30bce4a5c4d99c9f02066c648275133936200cc73a9c25138657f44df91090a060aec04395b738e61f64a5189c126ea4e5caeb93cd22666d7ad8cc9c5363204ec1879483138e6dd44a084a529e169b67cc8687138258244e154a3ac62270ae12dc25138657f4e3989b1137e528cd368f990066270c88489b10576140c0438ec9374e04d4cd6927904de3b4c10782012f5a62e43ec9ad523a665644d996af28ee49d493797012fba68fc89f89c7063a2704c7589b738b24e82d36c9bf38e657f44e194a3221226c4043850305763b4c10781351d9266b4dd395b71f2269b433f97b31fa226dcdb591b728f257f44e1910913620aec4df8503010e3b24dd38135335a49e41378ed304025eb49e985c9138151e64e384c128f169b628187d932b25abca3c8941347e3a3c4db970136ea69b44d85479938e0c7493d53a18efa4e82a3bc9c32212140c4d88087057666b43ec9ba7026a6b54764927904ce3a0cdba9477138e4fb48eb9479272e0f4c1ee89c136824dd4956889f247d528e4d89109010e140c15d8ed32f5a04d4cd69ba7317256dc3ec8f9f310200ccd6a912923a627144d994a32be2680ca6989b105763b24dd38135335a49e413682672e021274bee9a3f13a651e428c89c6a9a749bca69909eb5ab5ecc3399274b84b7094d6a8f1b39aa2702e12c9c32bfa26fc884850313620aec04395b738e61f647cc85e9208a41fc26b89c126ea575cca8939aa0ff26c4afe89bf13864424adb8f99208a1a242819c730fb241fc4d895fd1f32717283fd07f27da7092d6ac9c335aa4e5ce3987d92e0e48049ba89c0ae0f270cd6a93972bfa26fc884850313620aec04395b738e61f644e093750bc65c1c2f389b3393e2714ada94810276137c26b84e3045251e4cc497cdaf9a4a9acc4c2bb06120c3c7c899891f2951e6cd68ec928f268fc7eb5ad5938626c4afe9109057626fc04395b735aa6f14a7b5ad5abfa26c44df9ad5073a50e44e189bf38e61f6418489c512426cf4e6a89c0a9ef08244df850329ee4114aa35ad5ac96270cd6a89c3136257f488489bf2b6e57c49f79450b5ab26cc8e9868739aa2702a28c9bf2b6e4114a288f909d234e14d2653599a8e73148d090392ac65a3c9ac55a9b3fa271aafed5fd138171cee3989c32da62702e39dc73136256a415d89bf010e00fc2818e91136e6b5409a81df367255f4c5c8ed32df658844e289bb2f5a26e4339973f136261044d99b5d13855cfe4de91c92e7e2274d0596b8b5ab26c4ad489bf2b6e71cc15d808707b200fcd6a82090402083ce2e89bb13726accc20907d370669a44e05ab3b5aa08044dc8209137626c415d89bf010e0f6401f89bd3416270c4e0929935666d7cbf29458ad735ae44d95a69938626c49e69b5eb5ab26c4ad489bf2b6e39ecd6a95a9137e140c4d89a69210e52044e28e91136e56dc73d9c730576021c1ec803f1fa650e495297031e0a3aac7fe8f951f423cb476f923b32464fb4c7e89c724b2104c474936727be4e94938811507996b564dd9147225d3b7e4d889bf2b52021c15d8e7b2b6e00fc1ec85031fa65c0c8998eab1d223c14e3993a51f2a26dc9d495a9136252044e282bb323200fc9389459022a3b7cd6a84a913864be4bd4867320de5abcd099b8513816b56d6a89b70092274cb1784b10512684c9b553a5ab5226c44df850305763f4c755808707b25c0c7ca89c3356668b44e0536ba6024dac29f5ad5936e131c7859ad49fa758c44e14e91ab5226fc28189b10576021c7488ed3136256a44df8503057664647e989b11cf64e944df4fd39fa6590cd314fd3ac66270c4d88cf72b2e3f4cbb595a9137e56dc73d85030576021c1ec803f2e06516c8998f9513665af4d6c867f1f364c3c98d92331e8a434c43c89c0a46726c44df83d9010e0aec98d89bf136256a473d89bd35b2) (ReplayFast.packedGroup 6 0x140c6168bf50ce6248c5ef89b11a8e270c6c28f831b0a270c6369c8f136e72bcd439c91312a3f8c4df8e81136a55344dc92ed386a34344de91030402310c2818c2d17ea19cc49189b11a8e1304bf4912d36ea6d8c67b987f1382356c1ec91ef2efa6474a4c90eb2d1e3efc43098cd009254dc1c083111f86370c21b95ef1f4267f2bf4c9b7137e3a044da954d13724bb44de84c102b614744e182010a0626c404386732fd226e44e189bf0402140cb1895a8afd35fa41ec92812aaa351c4df8e81136a55344db9caf13724bb44de89c30fb247bcd439c9118da62546868cf72efa64744d883d930fe375c6c29c8f1fc670d48818c43185a2fd43398bdf1cfa39fcd7d961d32ce27046ad8dc3293652648759871292e542aaaad1352aaa56f4ac94f83938e3754dba9b6319ee27046ad91ef2efa6474a4c90eb2d1e69347df8f83274e71e47d0943d2e5e43a42f18d6516b65494c5f5873937e4f244d858cd936267e4aaadcaf040226c489a98d732325554b55948a9f43270c3ec91ef137e26c41ec8cf730fe36144db9caf185a2fd47408bdf1a8e3e84d7d803b32ce6334c3952eda5da47244e393ed23353b064e189b11d8270dc4de954d1d0226d43398923137e59643f189c73872466c4dc89c11d0226d4aa68673240226dce5791611d8226fc90096330a0626c40438e81136a19cc1ec8e7b345a5784b819951041a4f0cbca519b8a060804b1999fc9d83553490089b11d0226d44919bc534ca3b044e3889313866dd48cd8cf71a1a47bc6c2934b36ba6254bbe91fd2c624e9a8fecdc3138e3a044da954d0ce6248c4498915127a26dce578d5b13826dd467b91fd36c637546168bf517be351cc74991d21d6598c7c1968f28a635c46b9964510ae213c7e695812e5a659cb1f910313716d764db9caf185a6a1c5ef960f345d3b067609b5d13853b064d889bf07b23b04b1889c2b6bb08044dc820d2f5a5534de289b11d0226d4dae89b31cf657c2760c9b709825534de29201137e140c4d880871d0226d433997031d825aac8b09227137246dccfe851d02b63abc2029c849d8326dce5789b1287226fc0438503254a5c0cc91954d378a48047408ed304566464ca884231d8226dc02484c1136226fc0438e81136a19cc73d803b203a46dc7858edd244e568c8eb8e9d22164a34980815721820ba280ed01d2f8e568cb1f4ec19d823a348009013360d55364d889bf1376553410482ab010e140cafe9333138e64fcbad83d91cf65784b81995125f66f2405c8285051a451cd5f80492ffd4bee4df954d13760824c9f85031362021c1ec82ab2a8d5d6ec9f9333137e55344d889bb055608244db9bc9137e140c4d8808707b2551ac9fd6311385525ea4b8d65327e6932999ce8117be559caa68c2d26b626c44dd8d85138645f463789b51246351c896889326665d6c4db8bf5137a3434df99a2f3832625497d89c11d1e33dc8f79b6d2efa49646e1950b293670148895259937e021c4dd82ab38e241149d352fb93824bec74089b5124626fc4e18893136226ecb62908707b250e47fe93a724b26cd441a9b649d1f270c747866f0cee582297dd631138557f67408bdf2ace26fcaa68c2d26b626ec8be8c6f136a57f44d889bb05562fd499992faabfb6fccd1798952bfa26fc74089b513824cecaa689b1010e26ec15582091386553cddb533baa9a30b45ef956726b64cec4e189bb18de3f8c9ac96b1386a33dc3e89ac3138e58c484c5359937e26ec4e18dc326b2271cb189098a5f726ec1048bf517e66f2497d5359938226c44df89bb055655341049919185a36144e1917d18de3a044da892317be559c6a3912d11264cccbad89b717ea343497d9bf3016a2dacc8f9113327a58349ac8cf70fb220c441a9448a6b33a044da8d4729364d64a858f8b1f1268d489a8c40abfb26ec4e18dd52c624262740ce812bfa270c88489b1137e566c4dd820929022714e1282bb010e56dce3987d9379a5a7c44e889f37922704a7b974f272e26cca6d93749d03566cafe89b113864424e1289bf1d0226e488f9201225d3a064dd89b702f60824a4089c5010e140cb3880391d0239fc73e82bb22a20b34129952d28ea14ec29a9abf385a01249fb962ea23f57f4acd89b1136e447c4d99c2503c626ec0bd89c3221226fc1049481138a00e47408e7f0576021ce3987d9246a224c44f89c713824dd443c9acd272e4f34abd9cc7387948d6e1289b703c6566c4dd817b2bfa26c488f9c73138644244df82092902271449080391d0239fc15d80870fb2245cb5789c1359b26cc4e1937510f2172c9cb93cd2af66b3491a559b9362709401c8e811cfe57f44e19109057626fc0439c730fb2566c91282092902271449097b3138644244d88209290227143ec82bb0072021cacd94a31d0239fc2819bcd2b5226e44e09bc52e9e69a2bd9c9b72f6605ec4dc9ad313620aec04380391386566c7408e7f1126271c4e09bcb34d16b4e48b96af35a669a44e05225937e71ccafe89b11386442415d9c250072021cacd94a30a06489433f9777138a6f348949a510cfe270c3ec965513823cacd249374b4a326e410095a8a44b26c4a5192251362270c15d89bf010e709401c959b38e669449578a91138148969d389c4aeef5204bbb97ad244a26e2957c9c30fb269249575a51937e71ccafe9c252f66)))) (q (q (ReplayFast.packedGroup 6 0x26fc4da9a7d1dce27044de960724867052d38dc1513866fdc4d95505938626d490589c1395e5e0cd9b5b7f936a6dfca829544a4871994bd68209040262044dc877d24865aacd38584d9386208c4e04fa5936a19947d2984d355a413c020996e9e4326d449886651e42672488c9505a10e5412a43cbf322cd6bee12d9918acab4fecb2a5b21938626cc43c85e3235e20c441a9b20abf731b4cb28bf2b9ab515ce6a8dd726a57356e579869138553e64dc877d13863b9c4e085e329f27354d049c152d5a3c4a889cc6d17be2db481189b52422270c8848c2d204a444aa17d42f2bf6514ad03da071cea3ed290ec1892439436e616942d21b6444c62b8c5935f6521ccad5c37b86e54cac8ad9152b513c467888f190bce5952b93d727295d4ea64da93a922b147aee5791eb138572bee5789c11046270a994cc2d265252a2e57c9c5395e4e9c4d85cafac62270a7c6cfb72c954fce4dd93f322c170165ef960f136a70147c69caf23da26dcbb4921130c53e366168f8c9e4f3c9c31694aea6a74d849a9532da8ae27146e1912d265a4e2cbac51e3a3c626d291ddbc91fbd6c4610089b90412717401a89bf010e0f64bd692952d560aecd8889b4b8cb140ce325889a14e26e2a86c229144e08ca9a7c9c11ab64d3adfbd7ad04126fda978c2090a761464978590bb21613fcccd950d311259c2911c2d70a7614649114ee793823b9cad4551fa402547a7fcc7e3137a61fc01d87d907020d6c4df95a908e211d423b8ff930827174281963124753f8e7f189bd020a19cc41189bf010e51fcad18ff9305a60fce0a963f137239ecd22851d2876271a7f1cfe32cb2271c3398105010e51fcad18ff9307e58ccb1f910513713f8e41189beb07f02d4082803b2a3d599604383d901a567e6cfc98d6b99f270ce6789baadbb408c8fa4e81b21a2702e54cdc3138a6404b2c8dd6a3d725249e55bb18402208ce0a9bb1137d5b96b7289b2a07b729ca17534fa69e40f48f59ca8a1d7351c6ad90eaa3eb26e462191f4aa9b50b486d4f8d97be26d4b079c051f1956a64e195a9138a26c4b1893a6b8e30aace3855a9ab523fe44e159b9937a0e04cdc55a9ab52553474089b513865b743be9665307e26fc74089b52a9a270c8848fe313625254b6e93d50a06021c33990a71da64b1c9e4904eaccb248c2f485e72cca1fac8dc5495ab525534b6e877d27aa26fc4e191090a0626c40438e81136a19cc49189b32bea178cc1f8fe31da64b1ca4a9af51d663e54c2689c11f4e5bfcdaf56dda7aa26fc4e191090a0626c404395a91d0226d4aa68673137208047f196dd137e3a044da954d138626e41008fe327aa26c404395a91246672c4e386732e2245e4e469b2f33f2413ae46d54d2b52270ce468d0d1d0226d49088bdf1362310c98b95672c1e4c9c8848c2d345e26e4881995d1a8e31b4bb4960d327a40dc9a19c351b0a248cce58dd70ce626fc81298ab2c2a705cab19039349a4e147c1950eadbb26ccafa8ed3292a67e4b6e5179936257d496399f9209d4f564df85032a9a56a474089b51246672c4e389b124024f548bc89b3016202cc9d79c592c62270ae2cdc5913720804cfe5c599386442428189b1010e26d4339892338b21df4b30963f214e5994c1f9891367a569c78a8fe3210e475cd2780410d566dfa8bcc9c32c6226fc74089b52a9a270c3398fe32b5226c4afa892333964f549008087138e45e44d889bf138644240438e81136a553433995a92bea4f0c7f185032e064a94ca88e9b1f1208aca1c84231b86593c49199cb138e648cc8c9c8d27aa42545ef95672c1e4c9c6169a2f34ca6254e0c92011a1a36146eb92111a8e61fcb3087d91372310c67b910304a64c5cad1803b2efa5da474995f32936423c783950b1e123d0a8bcd179367a4acc44e89b9266a2704795858f349d56a64df8fe32b52270c4df89b131720aac1048ec1136e72bc28196312aad3f8e1ec89b0ab53270c63695a918823f8c4db9caf185a723c5fa8e81136a55343398bdf1362351cdae8b5b312a583ce029343285a717cb599a3f0fc61f643f687eb137a343467b9c4f2c9664f4b0691ef293626cc5b6956330e2537ce309039306e57148b0923f23e236146eb8e90ab8b26dce5789bf13620f6476095c51cf6140c0439ad134e25764c409547073e36144e08d5b2e7a370ca795a3f9d0226d47f1954d0ce63b044919a3f3122243cd9e93ed113a48fc4e08e81136a19cc4d890a72d5e26fc043987326ea4e5c8e09295374e58c475dc9bf0a06021c95297031d756e9e4df89b7395e140c0439ba7335a3b24769927b24fa083c10691f909b6471ca1c8e8932d561cea4a939726ea2702ad4c9bf0a063a044da954d0ce6248c10095a91d022f7c5fa89bf136a55344db9caf1d8219cc7f1987313862d6ce02960f25da26f4bf491ef13620f6467b8c6d1a1a30b46a387ed0fd6713cb2589b316da5494a6f95c538be27046ad9345266e526cc388d651b0a3f14d6d923f349a47c46eb55a9ab52243abf4c9bf1d0226d4aa686731246270c7c1c2010a061f6448795a9ac6656a2c39cec1137e26c44e1850331720aac04383d91cf64f24a364fe39d8226fc28189b1010e3f8c15598b913860f6473d987328d93f8e6369c8f136e72bcd439c91312a3f8c4df8e81136a55344dc92ed386a34344de91031886) (q (ReplayFast.packedGroup 6 0x3c44c608c431f3a5ee47c8932d091e57fa9a4c9bb31724d24c4e943cb15b3614c8a9a7119ee3434a4d89bd23de6234d2c83d9010e140c4da8f27067e2704e5789c71bae0ffcdbc98ad26c248ec6ad935324863e949c193871ae235ccb22921b10b21b64ae69b7f2b566402788dcaf13863c4487c590b937263c487c53499b0a6454d388cf71a1a526c4de91ef311a6964793833f041214f46ad9383270e515c9a98dd51bae12cc911932d2692642ccf29248b3af675c6205351a6a243aad46cf272c4602d4155853d04120cfc4e19109010e0f64c5c9919283a6a348a982692bc66662a28c9c3221226fc73d83d928a164564e19109185a64549908be121b6440c91b8c6d2ed226c45ad9524a1b764545b6932117c2408c4e191091372310486d991526422f844e1910918da6fc48be8bf313622d6c99150dba04a436a91bcf27322a26cc99089b5246e270429e921caa9b30b44dc8c4322065532df8d32137e226d4c8a89b31e4e270463695850a7a0b54cc65321b22a4c84889991513662704d059043137d4c869088e81136264545b689b31e4e270c8848c2d32ca537c5f994bb17be2d6c99054bb937e0f6405a89c3221239ec793853d04126634e0f945101c252eab30c9bb395e270cb30943ab22b3c9cc8a89c3221230b490085e3137631bc4d882090a7a54bc8d5993ab22b64544e1882313816456c8a89b1380a3c9c29e8f97055626fc04383d9210e5134df389b9229b4534d035be78b2a27044e188790b966f9aa26cf27210e6594155853d041251344da9117395e26f4b118fb51882248ce0d98b92d8a0f64a3d905cb83726d45ef95673836270c8848c2d285a5d44c705087ad8a421c4e1910904120aacc8c83d9010e3c9c29e944d136a445c7cb89c1395e2dacc1185cb38ae5bd48e592952c02010401d956d32b65ab411d892325c61a8492a582397be408c61689b91886440cbb7942d30455136155803f289a270c41189c0a89b26fc04383d925297016c8a89c1138670144e19109289a31b44dd89b1322a27047938c2d0cca4b2c4e089c3225e208c4df52cba59647d4afa9bb0b80b26d48978823137d51364dd8c6d1e4e270c8849a7113625cd4c8a89c1185a26e4620944d136a2f7c9088b5b380a4c5c5f9976930ca315c62c95392d7e465c5b597b53352733abdac26b137a0cfccf0903f137e437404383d907c6039c1f095ad2f6a457acd4c7831382172c4e188790b2a6ac433287050e06596ccd489c3137e021cdfc95ad32fe61b2a26c9c3138264548978823137d6456c8a944d136164564de89b1322a27044e18823137e20d44189a6510f23c9c8848c2d041e7054b56901b136202e405889bb16d645bcafa986937625b72c8ac9c3221258c44e08823137e140c0439a7107b25c0caf08e7b106a20c4d328f2737ee406cc8a91e301ae57c47ce94e5008257d494c51e396d6270c4e088351062406cdfb8823221239ec7939caf185a26d45ef91e3204665a48fa8f2b2c1245ac87c9c4f1f3a14f4b66544d938251344dc9427016a26ec4e089b9284e16544e18823106220d44df93fb23aa595404383d92bea1c0cb2d9a4eb71f3c9c4e089c32c62208c4df9c5d0a065a52a26c9c113863c9ce578201289a64ac28e9c14a89b2704ac28f271386442461691f5289a270c8848c2d138256148fa8f2734e226c4bf39b8f272e68b4bd38bdf2c1d51364dd853d289a46f4965558598de6ea46365915810e0aec9b19950adbb2f7cb6e58699e4e69c419f89c32212140c8ad4f279386270441195a89e473c8c7935a71b4e226ecc34853d322961a64e089c334e226ecc34820910466edcad4840b081a0624ac289b0b0d369c44dd89c1138661a44d88e75033e208cad44e75937639d473982092d9a14f4db995a8b0d326c44e189c130d2208c4df5869b4e226ec15589b50412270c88498b9323261a484b8ee72ada3c0c8a29a7113760aac4e19109010e61a4b629bc91dce425c4dc89c11302421c1049919395e24c41ff8893283a3f7ce3880b51fda26ccb659726a28b45148388fdf1e1a0fd49759369360545164e08ee7138602e48a29bb6b79326ec10489c737924264ae490fcb0d3270cd3889bb138214f441195a8a12f270c88489bb05560824c8c8ee72ada08dc84b915d033a102ca0e5a71938669c44e39869395d69c6d389a7d309a26fc4e09a0b225e6f14a829b212d3969c6c2689bf34fa682c10089b904126c844e05a7db09a26fc4e089c3136a69f4d389aad040226c473d9c5d24863e644d98f132c116ab6c2689bf1dce140cd56963d38216ab6e5789c3136a2704d56920b2f066cdad56c9c30a3a26e4c2689bf0a066ab44da9a7d0cca2704b0384d513620f6496d835123ae58d485387032919581ec2689bf137a581c8f789c31dce6ab4dbc8d0d0a3a31048848c2d17be53e45b69023285a559c9ad9a2f395e140c78e83ff1ab640dc4da9a7d126219949088d4713823614c91839f2dd61f644d88dd71ece2d6c81283d920625f147d28fe326866024e1a98e1327a58349a7921b309e514cb478fbf26ba4c94e0b8d6521d27354c8093871b864e0cdce9c7718da521a992c9c3221230b481893252bf65e7278ecf1d1e4153e6a7c89b4b55b26d44e089b32a0a1474a7c5505938670547735a7193863b9c4e096ad34e25414b5689c3309a) (ReplayFast.packedGroup 6 0x5b06c8c9c652d826d4c6e194532cc65a3c9ae99012cb2710a8adc9b522b626e4a0c91af1f1954ee4de953b2e6616544a687b724ce65143ef9ac72dca3d1c9e893d90c82210ca625671a3ba26ccac280870a063c9c4dd853d055659c48ae9097236e3c9c29e89c1138647744d98879395e172cb7a8645130208e497193e3387e4f443d795d1376d425e4dc90971ce202ec87a523b937e3c9cdfb923b137258f4882523ba3ba26ccac289c1138621e47938fb70c8a2604ce3851d38296fde4e191dd13666fdc8ee89b3136226fc4e18f27138e0ffc91d89c110f2509c4dc91af2c665ab47899608ac6727044e19c151e4d509e4df8f27138e58f4882587f937e27048ee89b31e4e61fc19f89bd2a76509c4e389b92c6644128eec9b123ba26c47408f27394e65944dd99e1137e0f64bc18e7d1d0a040ce1389c3137e140c4dd867f0f06178cb199abcb84f709ce5789b51246270c33f96ab31ae17a42f3951f22d60104e3595450c4e1abc7755c27937e270c8848f27394e611ce2e9c2732315e0e4d88f27394e65944dd99e1137e5e0c1ec89c32212021c19f867f308e526cafa957d207e437407992c6a9376454d388cf713623c9ce53996513763a044da99e1137e5e0c686949b07b2270c8848e7b23de30b45ef956726b6484433f98472b2e356c6c28b6d204a408c5ad93812f8a7154b58903d2d1e3efca6f87eb12121fb47fc8f11137267e498596a1247d537e7939ca732ca26ec74089b533c226fcbc19a7107b2270c73d8d4709760cfce57892324222f7c33f984729be27047f1943b138e62b4d35950f2d7e4aacceb9324a3bb26f48ee9783137d635e4e190a731ae26e2963c0e7258d5e0e1ec89c3010e72bc74089b512463c9ce539965137619fc4e089490fc65964bc191eb21ce6d644e3889f0bd2164ce339889349d3a067939ca7308e3a04a2856b1ad6271549a7542f9ab650bae53c9b113863c9ce5394bb137614f405a975520e203dc8038f27137e39ecb3354bbb94e2704a5d8e7b362226f4a6b89b52c466ea407880ed01d6035c07995f1229e270c8848e7b137e021c4de94d7136a490c3328f27067e0f6428185e322625aacad191d72cc26de48479951069e4aa28a7c665137e0f644e180870bc61e0c4dc914f138e3754a4595a32e5d588ea5d9b11394e26fc4de94d7136a39ec043962307b2140c7938f030a7a0aacc5c956d1cee103426c9703284139de79389c30a7a6edc4e04f03937a270c8848e7b137e021ca6b89b5248619941ec850322625aacb189546acc359844e3513193861e0ca4556238cca26f479389c30f0600d4b1191312915535e79394d728a16c46d3894bb137e0f644e19109010e140c73d9ca70bc63c9cd888f031cee453473b8f032976270ce5385e30b2a26fc1ec9109010e39ec3c189c110f23c9ce5785cb32566ac41ff9c1f31fe26d433299db2522677a8a6c9b9229a4c2c7c89053006a47944e187830cca44c4a4551e5936a0aec8f29c29348d39de78194bb1386729c2f18595137e0f640438783138221e47938e771ce657ac3329b7b0b966e3cd58853d31fe489adbdc9b936f625244e19c6713816dee4e18f272bd672bcb2c89c69e0752ec4e19ca71cf63c9ce5780f101d657c4af58f0313863c9ca5d8e7b2be257ac3328f9d016602c44e09ca70bc626fc1ec80870f066e3cdbd95f52cb6475cc0996109e07453cb2c89c6b62339ec10695f1362152ee4e08823138556164e097ad04025062e53dca718da27044e19585104652eaac2d585137a270c8849ca718da3c9cb1182ab0a7a082463789b51e06270441189c29e0726fc8a699192ada3c0cc7883ff36f212cc9119a8cb1e326e44e09caf1386271cc7898fb37655616e53958523ba26faac2cc6d05563c9c29e8209138256144e1910934e25cd4e578503010e0f648a698b9323226e4c9583ff21324bc41ce839f357e554c19f98413336410cc4f91ccb94f2db45f98f2713864424e539a0b136a2f7c90897ed28be26fc28183d92a7e270c5f98d47137e021c73d8bdf136a27045ad94df1e4e490c6ad91a1322a69c467b9cc51aca4844a6f89c1138644246c290e9351235c46b98ee93926214c7e6885934f64ca44e19109010e140ca6f8f2734e25cd467b89c1395e30b488199cf233a66bc62199e332560e8488253299372310499451a1a3424d4c28e9c14a3433614d388cf7322a46844e19109185a2fcc7e59347345e6254e2a9807398a40e4b4795972d624d447df945707b227044dc8c411fee4e0c9088f2734e233dce5789c3221230b48ce947b2a725afcae6903b203e72a474f8d0aa7074e0c9c3972b243554fe4dd82090a7a0aac05a98b92a7e5d54aab819d20894d4ee5789c32cb2271aa2bdcaf1386515c9a996591bad477682189c0a8bf517c4e15a0bb41626fc8ee89c0b94f2fccd388cf7322a270c8848c2d1f962db49a39a2f312a7154acb96b1138226f468691ef2936729c9a8988d3416208c4df588db22a69c467b8d0d293626f48f78b5b138272bc4e191091b0a26d45ef92112fda543cc4690392d1e3efc49186692692270c41189c0a69326fc6a38e7b07b26964c569349395e224c4a09a71137e0f644e191091cf6351c33492111e4e26f419f91ef1a1a2db4a6f8cf7138230b46c2943b27961fb47fc8d5b3216440c8a6930b33f2))) (q (ReplayFast.packedGroup 6 0x491c77089b128724e5cde7541d9dce11fc8ee8ee7136e5dfc4df81910332120ca0e5215a0ce47744db89bd1dce5c0c90a92ab1f2a0cfc8ee8ee7137a26dc25d99b8a42b419c8ee89b71dce26f490a9067137a5cd4bbf89bf0a063b9c8ee89b71cf2083c1cf807f3822445419f8ee6a22b491c21d9114a42b485486e928d207d4456b81977f137e140c77391dd136e491c88a900305b60b7c86f852536063c04af05067937a5c0c8338f95251a270c9d38ee723ba26dc83389bd32ca0144e57945127925cd4c7d977f137e6a4cd3980ef01c603d4a5599691f3e48fcbbf89bf1362021c8b093c8b4e7270c88491dd2e064e9c77389b72efe26fc7ca92ab03326a4ce57945127925cd4c7d89c11302140cd3995431dce4774b818f9534e65dfc4db92ab03323b5c7c88e7b1361550eaa18fc11d9a3e447cf923f1362021c8939a912ba6635a946c9c31dce47744db910900a212ec9468ecb34325dfc4df85032a1a514433993a6aa1b26c404391272a1a5eb4b5598e29f23270c884977f137e140cc408f9100fe08b2833d1dd136e26f44e193a71dce12ece57945127925cd4c7d89c12efe26fc281906703320644822990f1d323a8423f8483090a11dc4d899df249257cc0438ee1291a5674de7590f937a643c4d85067a3ba26dc4de80511dce12ec833996513865dfc74e9451137e4e9c4d8808728fe0f64ad19618a0cf419c07780e32b5945868b091c0ab5b5dfc4df89b1010e56b2cb2d1dd136e3b9ccb289b0ae6b5dfc4df89c3221226c404393a71dce47744db89c7096a0ffcb8185032e6a39ec73e94590bc651fc4d98f95308e4aac0a89c5d283a41147c88ed52bb614e4af09a6f210a49ecb5695692f12120c1e099b32b7551669d39451136239f4a2c86732efe270c8848ee723ba26dcc239c5d137e0f6404397032792429c8eb9c652b3d516673e89b12efe270c88489bf07b2021ca2889c12e064f249d389b336be1dfcd049459274e19cca285459a14e71947ca94590076568cb32963e9cfb271c4d8977f138644244df83d9274e3b9c1ff94512792140c73e8e8334c658c44e15a63b4c65a4c75d9abd13864e9c7739a8b137a26c4bbf91091cf626fc1ec808723ba26dc2819caf2402178ca8f939d31fe26cc02099f12efe00d4e2e59f1b3e2449c33996a4b57b6af44e193a71dce26c4bbf910923ba26dc9e489bf308e7174c8c8673214d6af64d9877f34126af4d189918ad4b248cb525a8b938658c474189c713625dfc4e191091cf66a2c8ee93a71dce26dc25a984733e206440ab95bb1f3a7174cb29735137e0f6404389c12792140caf08eab34fe70441df82b72d5a4dfc77f927b2ad25e24418923f27e567c6bbf89bf208a67c2d45c9b31382270c9d393c910ea6a2c2c8877f0bc626c49ff977f1cf626fc1ec80872e06140c9d39bc5055651b29ffd3ff0e065842a28c9b113864e9c8ee89b7136a3b9c24b89c12e064f24bbf89bf05760f64a28803f27526e64daf5619a79258649d35085841e27049e4977f137e42142e596e713655996bbf89bf274e6f141559664ae075c0c4d85451aefe3b9c8ee89b7308e5142b81c9c32c625dfc4df80870a060f64b8153c9aefe26fc4e189b1279226c477389b923ba26dc8828c6d0a7a5dba882d1051baa72bc4e3912d321a370c6c2972f1f125dfc4e18ee7221226e48ee9c8f350e72448818c43185a2fd4d3b95812fce26f4d258bdf2ace6fcca16995d268670d4686991f13725f9c4de9a451361647e5b5991f2a9a64f49a7966326ba351cb0689b11cfe516c4e098ab30ea705ca17968f320269645ad9166ae5f69dc4d891051baa271cbf389bd138644244dc82012efe26fc28193a71dce47744db9caf2e5e691c89a8f950bc626d4c8c9b67136619ccb55930905b60144cc75a77936244146ea89c72fce26f44dc977f274e47744db89c31cfa5cbc90085e334ed44164dc977f137e270c773963122095f9ebbf89bf13863b9c4dc97e7138e58c488257e7936226e4bf3977f13864e9c7739caf2cb265f2bf3c9b92fce26ccd2289b0afcf5f9c4dc5a45aefe26fc77391dd1cf66912bf3c9c3274e178cbbf89bf1dce44244e087b70402140c8ee89b7395e5f9c3f19a052cb224fc4499397303a6bcc4da8919382a4d8cd52849924420cfcc479adcaeff270c41189c0a74f27044e193a7104626fa9d3c9b1274e5dfc8ee89b71376065429e89c30a060824db6994b2c625a52bbfd77f2b514e9e4e193a7386e26c29d3d5a910462702c86d90d138626c4b1893a6a51b3b5c766928cb21b64344e05c37a3ba26dce5789bb041214f4e1b51dd9386270441191dd13663c9c4e19109137e140cdfb92010bc63cbc4dd89b138ba14f4155808707b23f7cab684d92a8d6fde4e189bf138247744d98879395e26c473d9bf72ce21e0ca9d91dd13666fdcac2987f1362270c88489bf0a06270443c8f2734e2456c8ee89b337ee56144d889bf1382270c43c91092476172c8d78fb70c8a2604b2599c7296a4404d7d523ba4763754d3891ef23ba26ccdfb9585395e44b44df89b107b233dcacb8d471ab62dacc8a8f271382270c8848d85137261a45ef9c8b2f7a5ac4b6089b10cca47744d9878337ee5614e5789bf1386442404385031e3e3c8cc8c966f2d56522ab60d6c10cca270c8ee89b30f0626c4b5582ab2915) (q (ReplayFast.packedGroup 3 0x3e64798969526ea52ac9cb892304864a9496d8f011d623ff495e9983012e4d9488691950a4e0f347879b02a2134f249d3877f138644242f19a0913825c0cbbf89bf0a064cd496289b11e625aac9ba9c6532324e5c95293cd1d7a4ce2b2cd77f2cb239ec4d85659acb2419cbbf89bf138644242819caf274e51449e4973531f627044189609247e3e64c408eab2d565864bbf89bf0a063b9c29e98612d29419eb1889c2acb3270ce5793a728a25cd4b2c9caf274e51449e4973531f627044e19067242a47742f49608a3bb270c8ee93a71dce26dcbbf89bf0322066482289bd395e51449e4973531f62704a0e99793102) (ReplayFast.packedGroup 2 0x9c313825b4c4e196312efe26fc9d3808713614e9e4e193a7279251444e09735395e63ecb049caf2efe26fcb9a89c3274e3b9ca289659136627049e49b5f1f6e178c43c85cb0efe48c4884853d283e4264dd4850334127044d149703321a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080000080000000000001000000000000000044020000020000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080000080000000000001000000000000000044020000020000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080000080000000000001000000000000000044020000020000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 77, 86, 90, 156, 211, 235, 250] 0x400080000080000000000001000000000000000044020000020000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 105 ≠ false
    have hv : Q7.OrbitH7.ext p d 105 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
