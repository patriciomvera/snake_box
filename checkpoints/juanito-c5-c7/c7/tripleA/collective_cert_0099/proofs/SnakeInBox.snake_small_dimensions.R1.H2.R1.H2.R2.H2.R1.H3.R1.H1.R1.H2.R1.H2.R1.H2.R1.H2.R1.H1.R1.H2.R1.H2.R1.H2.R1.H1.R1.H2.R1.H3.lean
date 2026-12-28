import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1021f43c875)) (.fork (leaf 0x13a26c4981b) (leaf 0x63e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xfc5f13e0)) (leaf 0x1ce32463847))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xd45a1340)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0x106a0b) (leaf 0x12c651278)) (leaf 0x1e23a4648a9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xbbd70238)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x11361f26a)) (leaf 0x1ba36c698cb))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xe7dc8250)) (leaf 0x1822e454899)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x1468dc)) (leaf 0x2023fc708c1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x119882)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x1a615429813) (leaf 0x108e0a412)) (leaf 0x1e2384688c9))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0xdd5b324a)) (leaf 0x1ea2e45a835)) (.fork (.fork (leaf 0x1021e430841) (leaf 0x13866927e)) (leaf 0x400788ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xc8589310)) (leaf 0x3a05c0b015229852088)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x11f637270)) (leaf 0x1c234450861))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xf35df258)) (leaf 0x118a2f)) (.fork (.fork (leaf 0x16a2744a885) (leaf 0x14f86e)) (leaf 0x1322240c809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(finish h)⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 21 6 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(prev h 10 3 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(inc h 35 4 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 3 3 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 28 3 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 15 7 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 128 [127, 112, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(prev h 25 3 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(inc h 12 7 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨⟨(up h 64 [60, 48, 32] (by decide)),(inc h 38 7 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 6 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 31 6 (by decide))⟩,(up h 112 [104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 19 2 (by decide))⟩,(conC h 11 (by decide))⟩,⟨⟨(up h 74 [78, 66, 90] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x1822e4588a9)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0xda1342280d) (leaf 0x102dfe260)) (leaf 0x1da3346588d))) (.fork (.fork (.fork (leaf 0x1521a414827) (leaf 0xd8daa352)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1f61f43d83b) (leaf 0x13165b27a)) (leaf 0x1e23b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0x11e80c)) (leaf 0x1101a7)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x118e2a26c)) (leaf 0x1fe3846f8d7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xeddd4254)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x1a626c4b893) (leaf 0x15b6af55c)) (leaf 0x7f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0xb65652c8)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0xf21842c857) (leaf 0x10d613266)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x12789e)) (leaf 0x16e2cc53837)) (.fork (.fork (leaf 0x14e23c43883) (leaf 0x143856)) (leaf 0x1fe3dc5b877)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xcf597242)) (leaf 0x1da2b45582d)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x126645274)) (leaf 0x1ea3b4728e3))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xf7de825a)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x1422644b889) (leaf 0x1558fa)) (leaf 0x10218420821))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(cycle h [84, 88, 92, 96] (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 23 5 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 52, 84] (by decide)),(prev h 11 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 61 [62, 29, 125] (by decide)),(inc h 36 7 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(pinD h 5 0 (by decide))⟩,(bitC h 18 1 1 (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 29 7 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 17 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 73 [75, 77, 105] (by decide)),(prev h 48 7 (by decide))⟩,(filled h 62 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(prev h 1 6 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(inc h 26 5 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨⟨(up h 67 [65, 71, 83] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(inc h 8 7 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 33 6 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 20 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [16, 32, 48, 64] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1da3345688d)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x19613c2684b) (leaf 0xff5f725e)) (leaf 0x3a0680c918c31044048))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0xd65a5348)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x13d84a)) (leaf 0x1f63ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x11d88a)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x11562326a)) (leaf 0x1c23746d8cd))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0xeadce252)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x153ea053e)) (leaf 0x43))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x11a804)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x10ae0e41a)) (leaf 0x1b634c49853))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0xdf5b736c)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x3105209411821441004) (leaf 0x13e6754e8)) (leaf 0x1ea3545a875)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xcbd90240)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x12363f272)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0x1821041f831) (leaf 0xf55e33c4)) (leaf 0x1822e450841)) (.fork (.fork (leaf 0x16e2644b893) (leaf 0x1528f4)) (leaf 0x1a624c29813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 22 5 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(prev h 10 7 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(inc h 28 7 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(inc h 16 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(prev h 46 6 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(prev h 13 4 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(prev h 40 5 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 7 7 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 32 7 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 96] (by decide)),(prev h 19 6 (by decide))⟩,(up h 96 [92, 80, 32] (by decide))⟩,⟨⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1e23a4688c9)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x105e04262)) (leaf 0x1de33c6588f))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0xdb5af24a)) (leaf 0x1ea2e45a8b3)) (.fork (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x1346614c0)) (leaf 0x1fe3bc738cf)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0xc458123c)) (leaf 0x1722a444829)) (.fork (.fork (leaf 0x1c21842e821) (leaf 0x11c63126e)) (leaf 0x1c237c6e8d1))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xf0dda256)) (leaf 0x1fe3045f89f)) (.fork (.fork (leaf 0x13a25449885) (leaf 0x14c8e8)) (leaf 0x10a20c02803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xb8d6a2d2)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xb215424819) (leaf 0x10fe18268)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1288a0)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x15226448889) (leaf 0x14968b288)) (leaf 0x3fc7d0f61dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xd259d244)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x12964b276)) (leaf 0x1de39c718a7))) (.fork (.fork (.fork (leaf 0xaa13422805) (leaf 0xfa5ed25c)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0x1b226444819) (leaf 0x18ff182b0)) (leaf 0xc21742884d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(inc h 24 4 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(inc h 12 3 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩,⟨⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(prev h 37 6 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(inc h 5 6 (by decide))⟩,(up h 84 [92, 68, 20] (by decide))⟩,⟨⟨(up h 48 [46, 16, 112] (by decide)),(inc h 30 7 (by decide))⟩,(up h 112 [111, 110, 104] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(inc h 18 4 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨⟨(up h 74 [73, 78, 66] (by decide)),(pinD h 51 1 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 2 4 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 68 [72, 76, 84] (by decide)),(inc h 43 6 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(inc h 9 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(inc h 34 5 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 21 2 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(up h 76 [68, 108, 12] (by decide)),(inc h 63 7 (by decide))⟩,(cycle h [38, 40, 46, 48] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x19a31446885)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x12f8ae)) (leaf 0x1d2364648c5))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0xd55a3344)) (leaf 0x1622b454891)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x12d653278)) (leaf 0x1f63b4758e3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xbcd722e2)) (leaf 0x1ca2d452885)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x11462126a)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0xe8dca252)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0x19a2b446885) (leaf 0x14785e)) (leaf 0x5a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xb1d5c2b6)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xba1642a853) (leaf 0x109e0c416)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0xde5b524c)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0x14624c42883) (leaf 0x13ae6e280)) (leaf 0x400788ee1d83a058070)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0xc9d8c240)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x12163b272)) (leaf 0x400708de1b834050060))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0xf45e13c0)) (leaf 0x2023045f8a1)) (.fork (.fork (leaf 0x3283505a09c13025442014) (leaf 0x173ee02a0)) (leaf 0x13e23c0f80f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 100 [98, 108, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(prev h 10 5 (by decide))⟩,(up h 88 [86, 84, 72] (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(inc h 35 6 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(prev h 3 5 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 28 5 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(inc h 16 2 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(up h 70 [66, 86, 102] (by decide)),(pinD h 46 0 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 0 4 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(inc h 13 2 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 65 [66, 73, 81] (by decide)),(inc h 39 5 (by decide))⟩,(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(inc h 7 3 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 32 3 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(prev h 19 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨⟨(low h 74 [76, 78, 66, 90, 106, 10] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x1822fc5c8b7)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1318b2)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xd9dac356)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xfa1ec3a85d) (leaf 0x13365f27c)) (leaf 0x1fe3c4778e7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0xc2d7e23c)) (leaf 0x1d22a453829)) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x11a62d26e)) (leaf 0x1fe37c6d85f))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x12b8a6)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0x1a62cc49883) (leaf 0x14b866)) (leaf 0x790da1ac35061092))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xb7567236)) (leaf 0x15229451885)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x10e615266)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xe35bf24e)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x15224444885) (leaf 0x146685286)) (leaf 0x110a1f)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0xd0d9a244)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x128649276)) (leaf 0x1de3a4738e3))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0xf8dea25a)) (leaf 0x1ca32462885)) (.fork (.fork (leaf 0x13225444819) (leaf 0x15787e)) (leaf 0xa213424845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(cycle h [91, 92, 95, 96] (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(prev h 11 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 62 [61, 58, 46] (by decide)),(inc h 37 4 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(inc h 5 3 (by decide))⟩,(up h 84 [83, 116, 20] (by decide))⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 30 3 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 50 0 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 2 1 (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 26 7 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 14 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 68 [66, 72, 84] (by decide)),(inc h 42 7 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(inc h 9 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(inc h 34 3 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 20 6 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩,⟨⟨(up h 76 [74, 68, 12] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [34, 36, 38, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x202384608a1)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1308b0)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xd7da834e)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x13065927a)) (leaf 0x1da3ac668ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0xbfd7823a)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x116e2626c)) (leaf 0x1c23746689d))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xec5d1254)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0x1a625c4a893) (leaf 0x1576a7290)) (leaf 0x73))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0xb45612c0)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x10c611266)) (leaf 0x1ba35469895))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xe05b9370)) (leaf 0x17e2e45b8b3)) (.fork (.fork (leaf 0x11e22443883) (leaf 0x1428d4)) (leaf 0x1181f5)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0xcd593242)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x124e42274)) (leaf 0x1ce38c51863))) (.fork (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x12d8aa)) (leaf 0x400608be1782c050040)) (.fork (.fork (leaf 0x16e25c49887) (leaf 0x17e6f52a6)) (leaf 0x13225c0c817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(cycle h [80, 96, 112, 128] (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(prev h 11 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 36 5 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(inc h 4 4 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 29 3 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(inc h 17 2 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(up h 73 [74, 75, 105] (by decide)),(inc h 47 6 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(prev h 1 2 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 26 3 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(prev h 13 6 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩,⟨⟨(up h 67 [68, 65, 71] (by decide)),(pinD h 41 1 (by decide))⟩,(bitC h 57 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(inc h 8 3 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 75 [73, 67, 91] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [11, 12, 75, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1c237c6e8db)) (leaf 0x17e27c4d88f)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x132834)) (leaf 0x1e2384688cf))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xdc5b124a)) (leaf 0x16a2cc4a835)) (.fork (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x13f8ce)) (leaf 0x1e23bc768d1)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xc6585308)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0xd219431845) (leaf 0x11de34270)) (leaf 0x1c237c68861))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xf1ddc256)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0x16a2744c895) (leaf 0x1696cb29a)) (leaf 0x9a11406805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x11c808)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0xf21842c819) (leaf 0x111e1c268)) (leaf 0x1c236464899))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xe65c5250)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0x15623c4688b) (leaf 0x14c69128a)) (leaf 0x4007f8fa1ec3b85f07e)))) (.fork (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x123816)) (leaf 0x17e2bc5588f)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x12a64d498)) (leaf 0x1d239c648a9))) (.fork (.fork (.fork (leaf 0xae12423807) (leaf 0xfb5ef3dc)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0x17627c4e89b) (leaf 0x2b9)) (leaf 0x1b634c2d853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩,(up h 79 [77, 71, 95] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 12 5 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 120 [119, 118, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(prev h 6 3 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 31 3 (by decide))⟩,(up h 112 [111, 104, 48] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 18 6 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(up h 74 [76, 78, 90] (by decide)),(inc h 52 7 (by decide))⟩,(cycle h [2, 6, 34, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 15 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 69 [70, 71, 85] (by decide)),(inc h 44 5 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(prev h 34 7 (by decide))⟩,(up h 116 [115, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 3] (by decide)),(prev h 21 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(up h 77 [78, 79, 93] (by decide)),(start h 4 (by decide))⟩,(cycle h [41, 45, 105, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x19231444885)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xfcdf23e2)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0xd4da2342)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xf21dc3a859) (leaf 0x12ce52278)) (leaf 0x1e23a454869)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xbc571238)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x113e2026a)) (leaf 0x1be36c698cb))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x129822)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0x15a27446885) (leaf 0x15069928c)) (leaf 0x42004))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0xb0d5a2b2)) (leaf 0x1c23045089f)) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x10960b414)) (leaf 0x1e238468851))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x12681c)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0x14622c42883) (leaf 0x1408d0)) (leaf 0x400788ee1d834058070)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x120890)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x139842)) (leaf 0x400708dc1b034050060))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xf3de03be)) (leaf 0x1822fc5c841)) (.fork (.fork (leaf 0x13a25442815) (leaf 0x1706d929e)) (leaf 0xba1340e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(prev h 21 7 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(prev h 10 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 60 [59, 58, 44] (by decide)),(inc h 35 5 (by decide))⟩,(up h 116 [120, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 3 4 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 28 4 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(up h 70 [66, 78, 86] (by decide)),(inc h 45 6 (by decide))⟩,(filled h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(prev h 0 2 (by decide))⟩,(up h 80 [79, 96, 112] (by decide))⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 65 [66, 69, 81] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 19 3 (by decide))⟩,(up h 96 [95, 92, 32] (by decide))⟩,⟨⟨(up h 74 [78, 66, 10] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1e23b4588ad)) (leaf 0x1ba2744a88d)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x103e00260)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0xd95ab354)) (leaf 0x16a2cc51893)) (.fork (.fork (leaf 0x1021f43d85d) (leaf 0x13e84c)) (leaf 0x1da394668ad)))) (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0xc1d7c23c)) (leaf 0x1d22c4548a7)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1378be)) (leaf 0x1fe3846f89f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xeedd63aa)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x1a626c49883) (leaf 0x14a8e4)) (leaf 0x670ae13c24045086))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x11b806)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x10de14266)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xe25bd24e)) (leaf 0x17e2dc53837)) (.fork (.fork (leaf 0x15222443885) (leaf 0x145683286)) (leaf 0x1fe3ec6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0x122894)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x13b846)) (leaf 0x1ea394718c5))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xf85e925a)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0x13225c44819) (leaf 0x1568fc)) (leaf 0x15229c14827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩,(up h 78 [74, 70, 110] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 23 7 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(prev h 11 6 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩,⟨⟨(up h 62 [61, 64, 46] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(inc h 5 1 (by decide))⟩,(up h 84 [83, 88, 116] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 17 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 49 1 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 26 6 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 14 3 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨⟨(up h 68 [67, 66, 84] (by decide)),(inc h 42 5 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 20 5 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(up h 76 [75, 68, 12] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [19, 20, 83, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a03402803) (leaf 0x1722d44c895)) (leaf 0x1ba2844e89b)) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1005f925e)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xd75a7248)) (leaf 0x1e22c454831)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x12fe5827a)) (leaf 0x1e23b4758cd)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xbed7623a)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x13683c)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x12a824)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x1546a1540)) (leaf 0x64048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0xb3d60234)) (leaf 0x1c230450891)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1338b6)) (leaf 0x1ea3646a8d3))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0xdfdb836e)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x3105208c11021441004) (leaf 0x13f6774ec)) (leaf 0x1141f5)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x121892)) (leaf 0x3543a85d0ae1562884502a)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x13a8c4)) (leaf 0x1ca38c51863))) (.fork (.fork (.fork (leaf 0x18220420831) (leaf 0xf5de43c6)) (leaf 0x400608bc1702c050040)) (.fork (.fork (leaf 0x16e2644b887) (leaf 0x153876)) (leaf 0x1322540c815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 18] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩,(up h 78 [77, 80, 110] (by decide))⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 22 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 11 2 (by decide))⟩,(up h 88 [84, 120, 24] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 36 4 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 4 2 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(prev h 46 7 (by decide))⟩,(filled h 35 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(inc h 1 1 (by decide))⟩,(up h 80 [72, 96, 112] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(prev h 13 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(prev h 40 7 (by decide))⟩,(bitC h 57 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 85 [87, 81, 93, 69, 117, 21] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 64, 96] (by decide)),(prev h 19 7 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 75 [76, 67, 91] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [10, 12, 74, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x1e23b4688cd)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xc214426849) (leaf 0x106e06262)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0xdbdb024a)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x134e624c2)) (leaf 0x1e23bc768e9)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0xc4d82302)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x1388c0)) (leaf 0x1c237c6c8a1))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xf15db256)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0x16a25449885) (leaf 0x14d86a)) (leaf 0x9211404805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0xb9d6c2d6)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xf21842c849) (leaf 0x110e1a268)) (leaf 0x1c23646a8c9))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xe5dc4250)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x14585a)) (leaf 0x4007f8fa1dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xd2d9e244)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x129e4c276)) (leaf 0x1e23a4738c9))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0xfadee3da)) (leaf 0x3883906a0cc19031461044)) (.fork (.fork (leaf 0x3605c0a01322584a088) (leaf 0x2b5)) (leaf 0x1aa34c2a853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(inc h 12 4 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(prev h 37 7 (by decide))⟩,(up h 120 [119, 118, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(prev h 5 7 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 112 [111, 108, 80] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(inc h 18 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(up h 74 [73, 66, 90] (by decide)),(pinD h 52 0 (by decide))⟩,(cycle h [2, 4, 34, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(prev h 2 6 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 15 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 44 0 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(inc h 9 7 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(inc h 34 6 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(prev h 21 3 (by decide))⟩,(low h 98 [97, 100, 102, 106, 114, 34] (by decide))⟩,⟨⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(start h 2 (by decide))⟩,(cycle h [41, 42, 105, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x1d232454889)) (leaf 0x17626c4981b)) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xfe5f525e)) (leaf 0x3a06c0d019231844048))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0xd5da4346)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1021e434859) (leaf 0x12de54278)) (leaf 0x1de3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xbdd742e6)) (leaf 0x15229c51887)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x114e2226a)) (leaf 0x1b634c6589b))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0xe9dcc252)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x15369f28e)) (leaf 0x5d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0xb2d5e2ba)) (leaf 0x1c23045089d)) (.fork (.fork (leaf 0xba15429815) (leaf 0x10a60d418)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xdedb636a)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x13be70280)) (leaf 0x400788ee1d83a0680b0)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xcad8e240)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x12263d272)) (leaf 0x3846f0dc1b034050060))) (.fork (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0xf4de23c2)) (leaf 0x2023045f841)) (.fork (.fork (leaf 0x115195) (leaf 0x1776e72a2)) (leaf 0x19e23c2780f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,(up h 77 [73, 93, 13] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 22 3 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(prev h 10 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 60 [64, 52, 44] (by decide)),(inc h 35 7 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(prev h 3 7 (by decide))⟩,(up h 83 [84, 81, 67] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 28 6 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(inc h 16 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(inc h 46 5 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(prev h 0 6 (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(prev h 13 3 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 39 7 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 7 5 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 32 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(prev h 19 5 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩,⟨⟨(bitC h 9 1 4 (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1fe3ec5f8bb)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x105603262)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x1521a418829) (leaf 0x12589a)) (leaf 0x1762cc51893)) (.fork (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x133e604be)) (leaf 0x1fe3c4778af)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xc3d8023c)) (leaf 0x1d22a452829)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x11b62f26e)) (leaf 0x1fe37c6b85f))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xf05d9256)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0x13a2644a893) (leaf 0x1626bd296)) (leaf 0x790ea1cc390610a2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0xb8569236)) (leaf 0x15a29451885)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x134838)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xe45c124e)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1922a444885) (leaf 0x1448d8)) (leaf 0x1fe3dc778df)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0xd1d9c244)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x128e4a276)) (leaf 0x1d239c718a7))) (.fork (.fork (.fork (leaf 0xca12422805) (leaf 0xf95eb3d4)) (leaf 0x1aa33462885)) (.fork (.fork (leaf 0x14226444819) (leaf 0x158880)) (leaf 0xf21a42c849))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 24 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 52, 84] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩,⟨⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(prev h 37 5 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 5 5 (by decide))⟩,(up h 84 [82, 116, 20] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(inc h 30 5 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 18 3 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(up h 74 [73, 76, 78] (by decide)),(inc h 50 7 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(inc h 2 3 (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 14 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 68 [66, 84, 100] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 127 [123, 119, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(inc h 9 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 34 4 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 50, 2] (by decide)),(prev h 20 7 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨⟨(up h 76 [80, 68, 12] (by decide)),(pinD h 63 0 (by decide))⟩,(cycle h [36, 44, 52, 60] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1722d4548a5)) (leaf 0x1ba2744d88d)) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x101dfc260)) (leaf 0x19a32c4584b))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xd85a9350)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x130e5a27a)) (leaf 0x1e23b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xc0d7a2f2)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x117e2826c)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0xecdd23a2)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x1a625449883) (leaf 0x157ea8290)) (leaf 0x7c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0xb55632c4)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x10ce12266)) (leaf 0x1ea35469895))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xe0dba372)) (leaf 0x17e2dc59837)) (.fork (.fork (leaf 0x14e23c44887) (leaf 0x14267d284)) (leaf 0x1fe3dc738b7)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xce595242)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x125643274)) (leaf 0x1da3a4728e3))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xf75e725a)) (leaf 0x400608be1782e058040)) (.fork (.fork (leaf 0x1ae2dc4b817) (leaf 0x181efc2a8)) (leaf 0x13a26c0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(cycle h [82, 84, 90, 92] (by decide))⟩,(up h 78 [77, 70, 110] (by decide))⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 23 3 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(prev h 11 4 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(inc h 36 6 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(prev h 4 6 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 29 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(prev h 17 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 73 [74, 65, 105] (by decide)),(inc h 47 7 (by decide))⟩,(filled h 59 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(prev h 1 4 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 26 4 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(prev h 13 7 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨⟨(up h 67 [68, 71, 83] (by decide)),(inc h 41 6 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 8 5 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 33 4 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 20 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨⟨(up h 75 [91, 107, 11] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x2023fc788ef)) (leaf 0x1be27c4b88f)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x108609264)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xdcdb224a)) (leaf 0x1722d452835)) (.fork (.fork (leaf 0x1021f43c841) (leaf 0x13766727e)) (leaf 0x1e23bc688b1)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xc758730c)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xda19431825) (leaf 0x11e635270)) (leaf 0x2023846c8a1))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xf25dd3b8)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0x16a2644a885) (leaf 0x14e8ec)) (leaf 0x11e21c07807))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0xbad6e238)) (leaf 0x1ca2a452885)) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x1358ba)) (leaf 0x1c23644c859))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xe75c7250)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x14d69328a)) (leaf 0x2023fc788e1)))) (.fork (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0xd3da0246)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x13c8c8)) (leaf 0x1e23a4728a9))) (.fork (.fork (.fork (leaf 0xce12423807) (leaf 0xfbdf03de)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x13a26c4988b) (leaf 0x2bd)) (leaf 0x1ce38c33863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 25 2 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 12 6 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨⟨(up h 64 [62, 60, 32] (by decide)),(inc h 38 5 (by decide))⟩,(up h 120 [119, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(prev h 6 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(inc h 31 4 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 18 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(up h 74 [76, 66, 90] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(inc h 3 1 (by decide))⟩,(up h 82 [84, 66, 114] (by decide))⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 15 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(inc h 44 7 (by decide))⟩,(up h 128 [127, 120, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(inc h 10 2 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 3] (by decide)),(prev h 21 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(up h 77 [78, 73, 69] (by decide)),(start h 6 (by decide))⟩,(cycle h [49, 51, 113, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x15229444885)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xd212422809) (leaf 0xfcdf225c)) (leaf 0x19231c43847))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0xd4da2246)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0x12c6514a0)) (leaf 0x1e23a464869)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0xbbd702de)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x11361f43c)) (leaf 0x1ba36c6989b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xe7dc838e)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x14fe9828c)) (leaf 0x2023c4708c1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0xb0559232)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x10960b264)) (leaf 0x1e238468891))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xdd5b3364)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0x14621c42883) (leaf 0x140850)) (leaf 0x400788ee1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x120810)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x11fe38270)) (leaf 0x20238450861))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xf3de0258)) (leaf 0x1822fc5c8b1)) (.fork (.fork (leaf 0x1aa2744a885) (leaf 0x14f8ee)) (leaf 0x11e22c0780b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 21 7 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(inc h 10 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(prev h 35 4 (by decide))⟩,(up h 116 [120, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(prev h 3 3 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 28 3 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 15 7 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(inc h 45 5 (by decide))⟩,(up h 128 [120, 112, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(inc h 0 1 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [112, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(prev h 12 7 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 65 [66, 67, 81] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 31 7 (by decide))⟩,(up h 112 [128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 19 3 (by decide))⟩,(up h 96 [95, 92, 88] (by decide))⟩,⟨⟨(up h 74 [78, 66, 106] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1e23a4588a9)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1035ff260)) (leaf 0x1da3346584d))) (.fork (.fork (.fork (leaf 0xd20c414825) (leaf 0xd95ab248)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x1021f43d86d) (leaf 0x13165b4b4)) (leaf 0x1e23b45686d)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0x11e88c)) (leaf 0x1d22a4538a5)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x13783e)) (leaf 0x1fe3846f8cf))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xee5d5254)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1a62cc4b893) (leaf 0x14a864)) (leaf 0x2702e03c04005006))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0xb6d662ca)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x10d613424)) (leaf 0x1b235c698c7))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xe1dbc24e)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0x14e25c47887) (leaf 0x1438d6)) (leaf 0x1fe3ec758bb)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x122814)) (leaf 0x1622b44682d)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x126e46274)) (leaf 0x1da394718c5))) (.fork (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0xf7de83ce)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0x1422644b819) (leaf 0x1857032aa)) (leaf 0x1c628c31823))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 23 6 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 52] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 62 [61, 64, 54] (by decide)),(prev h 36 7 (by decide))⟩,(up h 118 [120, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 84 [83, 82, 116] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 17 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 73 [75, 89, 105] (by decide)),(pinD h 49 0 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(prev h 1 7 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 26 5 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 14 2 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(up h 67 [71, 75, 83] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 33 7 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(prev h 20 4 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(up h 76 [75, 80, 12] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a02402803) (leaf 0x1422744c895)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xffdf825e)) (leaf 0x360680c918c31044048))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x124898)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13d8ca)) (leaf 0x1d638c658ab)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0xbe57523a)) (leaf 0x15e2a453827)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x115623444)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xeb5cf252)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0x1422444788d) (leaf 0x1546a128e)) (leaf 0xc3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x11a884)) (leaf 0x1c230450899)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x133836)) (leaf 0x1ba3646a8d3))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0xdfdb824c)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x3105209411021441004) (leaf 0x13ee764ea)) (leaf 0x3e83f07c0f51e43505a074)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x121812)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x13a844)) (leaf 0x1d639471863))) (.fork (.fork (.fork (leaf 0x18210418821) (leaf 0xf5de4258)) (leaf 0x2023045c841)) (.fork (.fork (leaf 0x16e27c4c897) (leaf 0x17aeee2a4)) (leaf 0x420740c815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 18] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 22 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(inc h 4 1 (by decide))⟩,(up h 83 [84, 87, 19] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 28 7 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 16 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 72 [71, 70, 80] (by decide)),(inc h 46 7 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(inc h 13 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(prev h 40 6 (by decide))⟩,(low h 122 [121, 124, 126, 106, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 96] (by decide)),(inc h 19 7 (by decide))⟩,(up h 96 [92, 128, 32] (by decide))⟩,⟨⟨(up h 75 [76, 79, 91] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [10, 12, 14, 16] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1c2374688cd)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x106605262)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xdb5af35c)) (leaf 0x1722d459835)) (.fork (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x134e6227c)) (leaf 0x114a27)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xc4581300)) (leaf 0x1d22e454829)) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x138840)) (leaf 0x1c237c6c8d1))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xf0dda3b2)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x16a2744a893) (leaf 0x165ec4298)) (leaf 0x3205404805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0xb956b2d4)) (leaf 0x15a2a452885)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x110619268)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0xe55c3250)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x1922a44c889) (leaf 0x149e8c288)) (leaf 0x4007f8f61dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xd259d338)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x12964b494)) (leaf 0x1ee39c718a7))) (.fork (.fork (.fork (leaf 0xca13422805) (leaf 0xfadee25c)) (leaf 0x1ca35462885)) (.fork (.fork (leaf 0x1b22e44c819) (leaf 0x2b3)) (leaf 0xfa1b42e84d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 24 5 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 12 3 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(inc h 37 7 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(prev h 5 6 (by decide))⟩,(up h 84 [92, 116, 20] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 112 [111, 108, 104] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(prev h 18 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 74 [73, 78, 90] (by decide)),(inc h 51 7 (by decide))⟩,(cycle h [2, 4, 10, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(prev h 2 5 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 27 4 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(inc h 15 2 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 68 [76, 84, 100] (by decide)),(inc h 43 7 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(prev h 9 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(prev h 34 5 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 2] (by decide)),(inc h 21 3 (by decide))⟩,(up h 98 [106, 114, 66] (by decide))⟩,⟨⟨(up h 76 [92, 108, 12] (by decide)),(start h 1 (by decide))⟩,(cycle h [38, 46, 54, 62] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1722a44c889)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0xfddf425e)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xd5da4246)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xf21d434859) (leaf 0x12d6534a4)) (leaf 0x1da3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0xbd5732e4)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x114621440)) (leaf 0x1f636c698cb))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xe95cb252)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0x15a2344280d) (leaf 0x1478de)) (leaf 0x5b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0xb255d2b8)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xea1742a853) (leaf 0x10a60d264)) (leaf 0x1aa34c49853))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0xdedb624c)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x14621441803) (leaf 0x13b66f280)) (leaf 0x400788ee1d83a068070)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xca58d240)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x121e3c272)) (leaf 0x400708de1b836050060))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xf4de2258)) (leaf 0x1822fc50841)) (.fork (.fork (leaf 0x3283505a09c13025449014) (leaf 0x151872)) (leaf 0x15e23c1780f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(cycle h [68, 76, 84, 92] (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(inc h 22 2 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 10 6 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 60 [58, 52, 44] (by decide)),(prev h 35 6 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(prev h 3 6 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 28 5 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(inc h 16 3 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(up h 70 [66, 86, 6] (by decide)),(pinD h 46 1 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(prev h 0 5 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(inc h 13 3 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 65 [66, 81, 1] (by decide)),(inc h 39 6 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 7 4 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 32 4 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 19 5 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨⟨(low h 74 [73, 76, 78, 90, 106, 10] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x1fe3dc5f8b7)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x104e02262)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x12581a)) (leaf 0x16e2cc51893)) (.fork (.fork (leaf 0x1021f43685d) (leaf 0x133e6027c)) (leaf 0x1fe3c4778cf)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0xc357f2fc)) (leaf 0x1d22e4548a5)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x11ae2e26e)) (leaf 0x1fe37c6b8cf))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xefdd8256)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0x2c84d09612824c41012) (leaf 0x14b8e6)) (leaf 0x3906a0cc19021022))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0xb7d68236)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xf21842c855) (leaf 0x10e615428)) (leaf 0x1ee35c698c7))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xe3dc024e)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x15226444885) (leaf 0x144858)) (leaf 0x1fe3ec778df)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0xd159b244)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x128649490)) (leaf 0x1ee3a4738e3))) (.fork (.fork (.fork (leaf 0xaa12422805) (leaf 0xf8dea3d2)) (leaf 0x19231442845)) (.fork (.fork (leaf 0x1b22644a819) (leaf 0x18c7112ae)) (leaf 0x19231c24847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 24 2 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩,⟨⟨(up h 62 [64, 54, 46] (by decide)),(inc h 37 5 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(prev h 5 4 (by decide))⟩,(up h 84 [82, 92, 116] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 30 4 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(inc h 18 2 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(pinD h 50 1 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(inc h 2 2 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(prev h 26 7 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 14 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 68 [66, 76, 84] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 127 [125, 119, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(inc h 9 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(prev h 34 3 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 2] (by decide)),(prev h 20 6 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(up h 76 [74, 108, 12] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [35, 36, 99, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1622b4548a5)) (leaf 0x13a26c4a81d)) (.fork (.fork (leaf 0x1961342580b) (leaf 0x1015fb260)) (leaf 0x1b63346584b))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0xd85a9248)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x1306594b0)) (leaf 0x1da3ac5686d)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0xc057923a)) (leaf 0x15229c43827)) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x11762726c)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xecdd2254)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1a626c4a893) (leaf 0x1576a754c)) (leaf 0xf3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0xb4d622c2)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0xee15c29847) (leaf 0x10c611420)) (leaf 0x1ea354698c5))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xe0dba24c)) (leaf 0x17e2dc598a7)) (.fork (.fork (leaf 0x12e23c44887) (leaf 0x141e7c284)) (leaf 0x1fe3dc738d7)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0xcdd94242)) (leaf 0x1622b45582d)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x124e42482)) (leaf 0x1d638c51863))) (.fork (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0xf6de625a)) (leaf 0x400608be1782e050040)) (.fork (.fork (leaf 0x16e25c49817) (leaf 0x1548f8)) (leaf 0x14226410819))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 23 2 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(inc h 11 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(prev h 36 5 (by decide))⟩,(up h 118 [117, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(inc h 4 5 (by decide))⟩,(up h 83 [84, 67, 19] (by decide))⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(inc h 29 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 17 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 73 [74, 77, 105] (by decide)),(prev h 47 6 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(prev h 1 3 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(prev h 26 3 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(inc h 13 7 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨⟨(up h 67 [68, 71, 75] (by decide)),(inc h 41 5 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(inc h 8 4 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 33 3 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(inc h 20 2 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨⟨(up h 75 [73, 91, 11] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [12, 16, 76, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x2023fc708df)) (leaf 0x1be27c4d88f)) (.fork (.fork (leaf 0x1a218428849) (leaf 0x1328b4)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xdc5b1360)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0x1021f43c861) (leaf 0x136e6627e)) (leaf 0x1e23bc748d1)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xc6d8630a)) (leaf 0x3a0580a914c29044028)) (.fork (.fork (leaf 0xd219431825) (leaf 0x11de34466)) (leaf 0x1c237468861))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xf1ddc3b6)) (leaf 0x1fe2fc5b8af)) (.fork (.fork (leaf 0x1aa2744c895) (leaf 0x14e86c)) (leaf 0x6a0940a805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x11c888)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xf216424819) (leaf 0x13583a)) (leaf 0x1c236464859))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xe6dc6250)) (leaf 0x1722dc54899)) (.fork (.fork (leaf 0x13623c45883) (leaf 0x14ce9228a)) (leaf 0x4007f8fa1ec3b86f07e)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x123896)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x13c848)) (leaf 0x1e23a4728c9))) (.fork (.fork (.fork (leaf 0x18e15c24847) (leaf 0xfbdf025c)) (leaf 0x19e32463847)) (.fork (.fork (leaf 0x1b627c4e89b) (leaf 0x2bb)) (leaf 0x1ca38c32863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩,(up h 79 [77, 71, 111] (by decide))⟩,⟨⟨(up h 40 [36, 48, 104] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(prev h 12 5 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 64 [62, 60, 48] (by decide)),(inc h 38 4 (by decide))⟩,(up h 120 [119, 116, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(prev h 6 4 (by decide))⟩,(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 31 3 (by decide))⟩,(up h 112 [110, 104, 48] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 18 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [2, 10, 18, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(inc h 15 5 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(inc h 44 6 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 21 5 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨⟨(up h 77 [78, 79, 109] (by decide)),(start h 5 (by decide))⟩,(cycle h [49, 50, 113, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x13a25446885)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x12f82e)) (leaf 0x1ae31c43847))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0xd55a3246)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x1021e43b859) (leaf 0x12ce524a2)) (leaf 0x1de3b4758e3)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0xbc5712e0)) (leaf 0x15a29442825)) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x113e2043e)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1298a2)) (leaf 0x17e2ec5983b)) (.fork (.fork (leaf 0x19a27446885) (leaf 0x150e9a28c)) (leaf 0x4e01c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0xb155b2b4)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x109e0c264)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x12689c)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0x11621441803) (leaf 0x13a66d280)) (leaf 0x3c4770ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0xc958b240)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x120e3a272)) (leaf 0x400708de1b034050060))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xf45e1258)) (leaf 0x1822fc58841)) (.fork (.fork (leaf 0x1aa2d44e895) (leaf 0x150870)) (leaf 0x12223c0880f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 99 [107, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(inc h 10 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 60 [59, 64, 44] (by decide)),(prev h 35 5 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(prev h 3 4 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 28 4 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨⟨(up h 70 [66, 78, 102] (by decide)),(inc h 45 7 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(prev h 0 3 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 65 [66, 69, 1] (by decide)),(inc h 39 4 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(inc h 7 2 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 32 2 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 19 4 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩,⟨⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x1722dc5a8b3)) (leaf 0x13a2544681d)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x131832)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0xd9dac248)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xfa1ec3a86d) (leaf 0x13e8cc)) (leaf 0x1fe3c4778eb)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0xc257d23c)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x119e2c26e)) (leaf 0x1fe3846f85f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x12b826)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0x1a62cc4d893) (leaf 0x15eeb6294)) (leaf 0x3905a0ac15021012))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x11b886)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xb215c24819) (leaf 0x10de14426)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xe2dbe24e)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x15226444887) (leaf 0x145e84286)) (leaf 0x1fe3ec5d87b)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0xd0599244)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x13b8c6)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0xf85e93d0)) (leaf 0x1aa32462885)) (.fork (.fork (leaf 0x1b22844c895) (leaf 0x188f0a2ac)) (leaf 0x16a2cc1a833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(inc h 11 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 62 [61, 58, 54] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(inc h 5 2 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 30 2 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 73 [77, 89, 105] (by decide)),(inc h 49 7 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(prev h 26 6 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 14 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 68 [67, 76, 84] (by decide)),(inc h 42 6 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(inc h 9 2 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(prev h 20 5 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩,⟨⟨(up h 76 [74, 80, 108] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [25, 26, 89, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1c23745089d)) (leaf 0x1422744d81d)) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x130830)) (leaf 0x3a06c0d019231862088))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xd7da8248)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x12fe584ae)) (leaf 0x1e23b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xbf57723a)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11662526c)) (leaf 0x1c23746a89d))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x12a8a4)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x1622844888f) (leaf 0x148860)) (leaf 0x6604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0xb4561234)) (leaf 0x1c230450821)) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x10be10266)) (leaf 0x1ea3746a8d3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xe05b924c)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x2904a08c11021441004) (leaf 0x142854)) (leaf 0x1161f5)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0xccd92242)) (leaf 0x10f1ab)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x124641274)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x12d82a)) (leaf 0x400608be1702c050040)) (.fork (.fork (leaf 0x16e2644b817) (leaf 0x1538f6)) (leaf 0x13a2540e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(cycle h [78, 80, 110, 112] (by decide))⟩,(up h 78 [77, 80, 14] (by decide))⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 11 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(prev h 36 4 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 4 3 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 29 2 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 72 [71, 80, 88] (by decide)),(pinD h 47 0 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 1 2 (by decide))⟩,(up h 80 [96, 112, 16] (by decide))⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 26 2 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 13 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(pinD h 41 0 (by decide))⟩,(bitC h 57 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(inc h 8 2 (by decide))⟩,(bitC h 20 1 1 (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(inc h 33 2 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 75 [76, 91, 11] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x2023c4708d1)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0xa213424811) (leaf 0x107607262)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xdbdb035e)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x13f84e)) (leaf 0x2023c4778ed)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xc5d84306)) (leaf 0x3a05c0b015229844028)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x11d633270)) (leaf 0x1c237c688a1))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xf15db3b4)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x13a2644a885) (leaf 0x14d8ea)) (leaf 0x11221404805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0xba56d2d8)) (leaf 0x15a2a452825)) (.fork (.fork (leaf 0xc216424819) (leaf 0x11161b268)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xe5dc4386)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0x13623c4688b) (leaf 0x1458da)) (leaf 0x4007f8fa1ec3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xd2d9e33a)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x129e4c496)) (leaf 0x1e23a4738a9))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0xfb5ef25c)) (leaf 0x1131c5)) (.fork (.fork (leaf 0x13e2744d893) (leaf 0x2b7)) (leaf 0x1ae34c2b853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(cycle h [104, 112, 120, 128] (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 12 4 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 120 [119, 118, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(prev h 6 2 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 31 2 (by decide))⟩,(up h 112 [111, 104, 80] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(prev h 18 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(up h 74 [76, 78, 66] (by decide)),(pinD h 52 1 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(prev h 2 7 (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 15 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 69 [70, 71, 77] (by decide)),(pinD h 44 1 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(prev h 9 7 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(prev h 34 6 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 21 4 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩,⟨⟨(up h 77 [78, 79, 73] (by decide)),(start h 3 (by decide))⟩,(cycle h [41, 43, 105, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x1ba3344e88d)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xfedf625e)) (leaf 0x3a06c0c918c31044048))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0xd65a5246)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x12de544a6)) (leaf 0x1f63ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x11d80a)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x114e22442)) (leaf 0x3e86f0dc1b63284d05a))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xea5cd252)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0x15a2744680d) (leaf 0x153ea028e)) (leaf 0x60040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0xb355f2bc)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xea15429845) (leaf 0x10ae0e264)) (leaf 0x1ae34c49853))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0xdf5b724c)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x3105209411822042804) (leaf 0x13be704de)) (leaf 0x1ea3946a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xcb58f240)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x122e3e272)) (leaf 0x400708de1b836068060))) (.fork (.fork (.fork (leaf 0x10613f) (leaf 0xf55e3258)) (leaf 0x1822e458841)) (.fork (.fork (leaf 0x117195) (leaf 0x152874)) (leaf 0x3205c0a813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 22 4 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(inc h 10 7 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(prev h 35 7 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 28 6 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 16 5 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(up h 70 [78, 86, 6] (by decide)),(inc h 46 6 (by decide))⟩,(filled h 31 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(prev h 0 7 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(inc h 13 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(prev h 39 7 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 7 6 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 32 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 2 (by decide)),(inc h 19 6 (by decide))⟩,(up h 96 [92, 88, 32] (by decide))⟩,⟨⟨(bitC h 9 1 5 (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [9, 10, 11, 12] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x1c2364688c9)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x105603404)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x1521a414809) (leaf 0xdadae24a)) (leaf 0x1722d459895)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13466127c)) (leaf 0x1fe3c47786f)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0xc3d802fe)) (leaf 0x1722c454829)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x11be3026e)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xf05d93b0)) (leaf 0x1fe3045f8af)) (.fork (.fork (leaf 0x16a2644a893) (leaf 0x14c868)) (leaf 0x2a04c02803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xb85692d0)) (leaf 0x16a29451885)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x10f617268)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x128820)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x15222442809) (leaf 0x148e8a288)) (leaf 0x1fe3bc6f8bf)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0xd1d9c336)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x128e4a492)) (leaf 0x1ee3bc738e3))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0x12e82c)) (leaf 0x1ca33462885)) (.fork (.fork (leaf 0x17226444819) (leaf 0x158900)) (leaf 0x19a32c2684b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 24 3 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 20 [4, 52, 84] (by decide)),(inc h 12 2 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 37 6 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(prev h 5 5 (by decide))⟩,(up h 84 [88, 92, 20] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 30 6 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(prev h 18 3 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 51 0 (by decide))⟩,(cycle h [1, 2, 9, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(prev h 2 3 (by decide))⟩,(up h 82 [81, 90, 66] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 27 2 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 68 [66, 84, 4] (by decide)),(inc h 43 5 (by decide))⟩,(up h 127 [119, 111, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(prev h 9 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(prev h 34 4 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨⟨(up h 76 [68, 92, 12] (by decide)),(pinD h 63 1 (by decide))⟩,(cycle h [37, 38, 101, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x1722dc548a7)) (leaf 0x1422744a81d)) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1025fd260)) (leaf 0x1da334658c5))) (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0xd8daa248)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x130e5a4b2)) (leaf 0x1e23b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c815) (leaf 0xc157b2f4)) (leaf 0x34c3985b0ae14e28843026)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x11862926c)) (leaf 0x1fe3846f8db))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xed5d3254)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x1a62cc4a893) (leaf 0x157ea854e)) (leaf 0x7e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0xb5d642c6)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x10ce12422)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x12781e)) (leaf 0x1ee2dc598a7)) (.fork (.fork (leaf 0x18e23c44887) (leaf 0x142e7e284)) (leaf 0x1fe3dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xced96242)) (leaf 0x1da2b45588d)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x125e44274)) (leaf 0x1ea3a4728e3))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xf75e73cc)) (leaf 0x400608be1782e0580a0)) (.fork (.fork (leaf 0x13225c4a889) (leaf 0x15587a)) (leaf 0x1422741081d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 23 4 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(inc h 11 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(prev h 36 6 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 44] (by decide)),(prev h 4 7 (by decide))⟩,(low h 83 [81, 87, 91, 67, 115, 19] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 29 6 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 17 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 73 [74, 89, 105] (by decide)),(prev h 47 7 (by decide))⟩,(filled h 61 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(prev h 1 5 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 26 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨⟨(up h 67 [68, 71, 99] (by decide)),(inc h 41 7 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 8 6 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 33 5 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(prev h 20 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x119802)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x108e0a264)) (leaf 0x1e2384688cd))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0xdcdb2362)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0x1021f430841) (leaf 0x137e6827e)) (leaf 0x2023c4768e9)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xc7d8830e)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11ee36270)) (leaf 0x20238468861))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x12c828)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0x1aa2d44c895) (leaf 0x16ced229c)) (leaf 0xb21240c809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0xbb56f238)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0x1b216424819) (leaf 0x112e1e26a)) (leaf 0x1be3746d8d3))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xe75c738c)) (leaf 0x1722d454899)) (.fork (.fork (leaf 0x15626c4788b) (leaf 0x14685c)) (leaf 0x2023fc788c1)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0xd45a1246)) (leaf 0x1de2bc5388f)) (.fork (.fork (leaf 0x105177) (leaf 0x12be50278)) (leaf 0x1d2394648a9))) (.fork (.fork (.fork (leaf 0x18e19c24847) (leaf 0xfc5f125c)) (leaf 0x1ce32463887)) (.fork (.fork (leaf 0x1762744d893) (leaf 0x2bf)) (leaf 0x1d638c35863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 0 0 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(prev h 12 6 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 64 [62, 48, 32] (by decide)),(inc h 38 6 (by decide))⟩,(up h 120 [118, 116, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(prev h 6 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 31 5 (by decide))⟩,(up h 112 [104, 128, 48] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(up h 74 [76, 90, 106] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [4, 12, 36, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(inc h 3 2 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(inc h 28 2 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 15 6 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩,⟨⟨(up h 69 [71, 77, 85] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 128 [127, 120, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(inc h 10 3 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩,⟨⟨(bitC h 58 0 2 (by decide)),(inc h 35 3 (by decide))⟩,(up h 116 [114, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 99] (by decide)),(inc h 21 6 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩,⟨⟨(up h 77 [78, 73, 93] (by decide)),(start h 7 (by decide))⟩,(cycle h [49, 53, 113, 117] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x361446588db11dd36264b8896f0fb6244a6c3c97112de25143ef89469b0b35cc6bb8c051ae225c44b7893d127e24ac496891f1212360c45488bb1196236c47588e311ca030420887869b0724b4495897112de228445180c308261e1a6c0cd791b0225b26bcc95f1a9625826c0cd811af635fc4ad895d128a251c6bc88ed121a300c49e8d7d92561f744964c039806248a6bcc947128a238c3eb88e49aff35ec6bf88f29af735ec6b888dc9af735ec60288cc9af735dc6bd88bc9b0335cc6c04d779ae635dc4554d739ae6351c44b4d739ae635146b78881110621e443d886b10ae21443db88529b0336046bb8d7b1afe35c460289431806248c4a0892d125622ac45e88cd11ba23cc48688ed11de238c47288db119622ec45488a11146031420c8786980735fc6b98d471aee35ec6028d7118fe300c6ba88f11102242c44b89251156241c45e88ed119a23726bfcd7f1ae2237a6bfcd7f180a233a6bfcd7b1afe22fa6bdcd771af622ba6bbcd771a8e22626bbcd731aee221a6b9cd451ae621b26a2c8651a8a219a6bacd75122536066c08d71180a35fc6bd8d471aee249c494891318fe242c60188f111be233c45f88af113222146bac8790f8221ea601c91311c61f544724c7f922623e43ec88fa9b0336046bd8d7f1ae230146a38d73121e244447c88fb18fe226445788bf119e237c47888f311c6237446688bd1156225c601886d1102025443c4c0390ca300c4334c7f9aee35cc442888710f621b463f88669b0336046b88c051afe35ec6a38d771ae635bc47a88f711c6237c46788bf115a22bc4508899110a221c43c886f002e214442b4d7b9a8e35ec44d4d47911e351c4484d819ae236044704d7191a6354446a4d81980a36044684c05918635244624d819afe36044604d7f9afe35ec45888b31142226c4478c05112136066c08d7f116936066c08d71113d36066c08d75111936066c08d7910ed36066c08d7d10c536065ff8bfd109d35fe6b88d7b113935c66ba8d71111535d66bc8d7510e935e66be8d7910c135f65fe8bfb109935ee6b88d77111135c66ba8d7110e535d66bc8d7510bd35e65fd8bf9109535de6b88d7310e135c66ba8d7110b935d65fc8bf7109135ce6b88d6f10b535c65fb8bf5108d35be5fa8bf3108935b65e68799179535866b08ad09ad735845674d699ac22b326b3cd61159535966b08ac89ac72b1c6b0c7911589357e00487ff0015357600487fd0015356e00487fb0015356600287f9000d355e00287f7000d355600287f5000d354e00487e30015354600287d1000d353e00087cd0005353600087cb0005352e00087c90005352600087c70005351e00087c30005351600087bd0005350e3cd87930f5935063cc87910f5534fe3c9879b0f5134f63c887990f4d34ee389800a9a731c440054d378e1e002a69ac70d001534ce385800a9a631c240054d2f8e0e002a696c6f3001534ae378800a9a531bbc0054d278dda002a692c6eb0015348e374800a9a431b940054d1f8dc6002a68ec6e10015346e36f800a9a331b740054d1780161b6c0044d1580161b640044d1380161b5c0044d1180161b540044d0f80161b4c0044d0d80161b440044d0b8d1a001a684c68b000d341e34480069a0b1a1c0034d038d0a001a680c683000d33fe340800699fb19fc0034cfb8cde001a67cc66d000d33de335800699eb19a40034cf38cce001a678c665000d33be331800699db19840034ceb8cba001a674c65b000d339e32c800699cb195c0034ce38caa001a670c653000d337e003865100093376003864f0009336e003864d00093366003864b0009335e00386490009335600386470009334e319800299a318c40014ccf8c5e000a666c5010005332e27f8002999313f40014cc789f6000a662c4f90005330e27b8002998313d40014cbf88c6002a65ec461001532ee22f800a997311740054cb788b6002a65ac459001532ce21e8002996310ec0014caf8872000a656c437000532ae1d4800699530e9c0034ca7874a001a652c3a3000d328e1d0800699430e7c0034c9f873a001a64ec39b000d326e1cc800699330e5c0014c97872a000a64ac3930005324e1c8800299230dfc0014c8f86fa000a646c37b0005322e1bc800299130ddc0014c8786c6000a642c3610005320e1af800299030d740014c7f86b6000a63ec359000531ee16c800898f30b5c0044c7785aa002263ac2d3001131ce163800898e30b140044c6f85860022636c2c1001131ae15e800898d30aec0044c6785720022632c2b70011318e15a800898c30a3c0024c5f851a001262ec28b0009316e144800498b30a1c0024c57850a001262ac2830009314e140800498a3097c0024c4f84ba0012626c25b0009312e12c80049893095c0024c4784aa0012622c2530009310e1278004988309340024c3f8496001261ec249000930ee0028247000d30e60028245000d30de0028243000d30d60028241000d30ce002823f000d30c6002823d000d30be1188000985b056c0004c2b82b20002614c0f70011309e07a8008984b03cc0044c2381e20022610c0ef0011307e0768008983b03ac0044c1b81b2000260cc0d70001305e02e8004982b016c0024c1380b20012608c0570009303e02a8004981b014c0024c0b80a20012604c04f0009301e0258000980b00ec0004c03804a) (ReplayFast.packedGroup 6 0x3d0627684e91a6a381279fc7231e7b0cc43cf4f039dde029c3e78f029e7705940bc85549e731e240b281829e6f072c2d4878c9e6b16b43c54f338092032a798c08500c602ba797c0bd1cb234f2796c6c919da1b12795c1011b513ca63c380cd0fa6033a793c78506ae20141a84f258056018c0554ef99df21d843c54f238e9620943a14f218e46142c3a04f1f8f1605e40d34f1d8e2e350a78dc63f0c8a3c6611287969e2f1d2441887449e2b09e43ce4d9d8f1215f46ce4f138f1215f4238854a9e2304746a04f0f886a1e1a786c29f01953c2e3ce808d010a34f4173827306293c2617281ed1c753c1e39182e31db61d02782c0631e0701dc69e4f018f423bfe3b3879f06421e3277ec2e7061d3bee113879698531e146128c291cce302400d4ef985f61e7277bc0d30f0d3bd60f387949883310462b8c0b1a793bce3c58eed0a4605e43c64ef18e021e54132879c9ddf02a43d980ac9ddb06943c54eeb8b56169c3c5878d02f20692774c7051dcf0c443ce4ee588e213a2771c1bd0f193896712879e9dc336140218edf9d361e5a76ec2ab053e0a9c3628edb8c7e1e5a76cc36b09693b5e14f832c9dab0bac3ce4ed38f2e08d4768c1e704493b3e3cb82270fe208aa766c6750ce234fa765c7870866201c2184ec981961e1a763c07100c234f2762c33d0f3d3b0e11c877d0e853b0610287949d7f1e1c219880f08693af619e81d69d770b8c1984eb98e521c9c6a14eb78d8a1b1c34b86a11a7d3ad617482eb0a953ace0d1878a9d630fe420187a49d5f1e1c7348d3f07fe10ca70bc48b1c2d3ab61c083830f493aae3cf82e906653aa63c787830a1e1752753c451089a0772752c6c510761b32751cd8f00ea1552750c785070e178c1a74e9f866a1fcc1994e9d8782152a74dc7210a1e13a270cc78b1c3215b274cc719099613aa74bc3c108f2155274ac27f0f293a4e0d0878a9d23124428284bc9d1b1e143dc8e8c9d1f0cdc3cf4e8d803a1e12742ce8516c93a2e7428b669d133a145b44e839d062eb2743c7870d26101c2184e8596c2355c5b14e83975235745d54e818f3e0c7c1994e7f9cd234fc28d85549c63132c7184e419c822de273ece4116f539ee7208b7c9cf3169c3d04e778536094273ac17d0f1139ce3c3842d086233ac64e8d3e9ce31e1c7348d3f07fe10ba737cd5b057d39b63c3840b0d2a10c2735c59f0f1939a61d983c71a7d399e0d4878a9ccb1a743cf82a90f2d398e6aa82e704a1398627484f11a6638c272fc78905d205f272ec6450c82396e10587949cb3102405f878c9caf1e3c22385d49cab0cb43cf4e53881a103c69f4e5189d213c469987251a85393e10487949c9b09c41338d3c9c9709b41318d3c9c9316ac2ee4e4786661e7a722c32f0f3d390e24c811b0f1539065ba8d5916ed38fe23484be9c7b114c2c085d49bf713446fd4e3b859a0afa71cc78f01ce075a71bc78500ea042400c4e358d2a1a6c69f4cc78f421de43bb8cc719a61e92719c7770f4138c62628d429c5f363c1de83b91c5b032c715c0410f0938a628b85529c4f1e7c6208e2585ce0cb2710cd5b0e3a3882711c02f06de1e12710c5ef0dcd387e64d8d3e99eb33d469f4e1d8d3e34fa70dcd3f0a360f442b54e199bea385e24b8d429c2b0f6c2b54e13838a072c6d34e118d3e1a4c3654e0f80de05f2706c7030c821d02705c37309693826154832c9c0f0a7c14e8787071a1e5a702c48108d6350a701c47508ca350a700c44d0f0e010c03680ca9bff04cc09b8d409bfb363c037854e9bf7134c09a8d431bf335746a04df783021e226fac78b091614642b64df38f1211e41de854a9be31e3c06f85d49bdf03840718ded8baa1e3a6f5c20d0f2937a65f88c009a9f353c5a04de79a9e2cfa6f2cd4f1679378e6a78b3a9807300c50a4de19806284a6efcc03142137766018a0e9bb7300c5064dd99806282a6c0cd811349360e6c189909baf360c4c74dd59b0626326e9cd83131537466c189889af335e44b54dcf9af225a26e6cd7912cd372e6bc89649b9335e44b14d7f9afe25626e3cd7f12ad35ee6bd893a9b8b35ec49c4d779aee24126e1cd77120536466c888e89b8336444734d719ae223626dfcd7111ad301660288c89b7b30144634d739ae622e26c5cd8b114d36ee6c588a49a8f351c44a4db99a8e224a6a2cd4510d536de6a288689adf35bc42c4db59ade215a6d9cbf3108536c63cd87529b5f1e4c2fa4dad8f320bf2673cce70d2234fa6d5c6c50d8e339c41c8d3e9b5306143c44da78bba1e3a6d2c0230f09368e28b85231b43069c3c54d9f8f123676238854a9b370234037826901593666247849d1a85365e3ca81e7046a08126cac7950c7e19143cb81e70409364e31f87210e8136363c4806f0301353e59b8d4f1671300e5038d4d141135fe6bd893f1afe300a6bdcd771af636326bfcd7b1afe24326bbcd911aee23aa6bdcd771af623ba6c8c8e311ca363e0398787078a01e43c24d8d9212247c4908c7f120535de6bb8d7111b535de6bb8c05119535de6b98d77117535ce6c58d731151362e45088a31b0b36141c787869b0b01141c587849b03360c6c089929b0726146a989869b0336046bf8d7b130225bc6c48d831246242c48688f911da024c4714d839af236046b98d77180a35ec6b889811b12260c4b58d8712ae24f46c188a91176)) (q (ReplayFast.packedGroup 6 0x176c3c74d4d9a9a140a87ec5d90f1d43ee2eb878e9a97352c21f50f98b361e3287bc59d0f1943d61158796a1e7081c3ca50f1861e1e72877c7730f4143b63b887a0a1d710cc3c350e9803e1e12873c01b0f0943962b4878aa1c716843c650e18a9e1e2286fc5670f1543762b7878aa1b715b43c550d98aa61e2286bc5510f11435621787869b5b3eec6d650d39ab21a3a868cd510755433e3078794a19b18ac3cb50cb8c5a1e5a864c6150f29431e6ad86e6a18b05fc3c44d499a920132861c1d90f1d43060f0878ea17f077c3c750bd86261e7285dc3170f3942e60eb878ea16f07743c750b5866a1e7a859c4310f0d42c62168786a15f0d5c3c250ad86aa1e12855c0cf0f0d42a62a68788a14f152c3c450a581a21e1a851c2290f2d42866aa8250a13f08bc3cb509d845a1e5a84dc0210f09426600c8784a12f184c3ca50958c1a1e52849c6110f29424630587949a5734d46954dfb827637ea847c16b0a521e2a846c78d196e32e42d0508b98d23502844c787054e3ca2843c6270f2d421603a9083805a029a63ecc7d190a12ea840c50b0efa3fe4791871f1d7141fe37f86f91a8541f6711836d1e621e1283dc085011a34f27fcc77d0e823fe43a250799aaa197a629cc5318b23d5a83bc72b0e5a1e9283ac6410e021d02695cd2b200541ce2b98e17097941c63c483b90afe367a837cd4d02b935166a2887e9f973f2c50d506d9f962872835cfcb143d41a65368a70a0cf29b4539506594da29ba831ca951531418654a8a9aa0bf2a5454b4fcd9f9a2aa282ecfcd1555416e7e68aa69f933f245ad4fc79f8e2e0a82ccfcb1441415e7e58a22a0ab29b453a505394da29da828ca6d14f1413e54a8a9ca09b2a5454f504b952a2a82824cfcd1559411e7e68aaea08b3f245ae50439f922d7a820cfc7170940fe7e38b869f8b3f145d34fc39f862eca7e0cfc1177140f67e58a24a0773f345584fbf9f7e2f8a6c1cd8313453e767ce8bd29f7b3ef45ec4d819b0226f2705c57f1c1540e626784c71a8540de6288c45015938fe01680391c7e1e1281ac34506861e92819cf47037940c63c38297016e0342817c67b0e0a4082816cd8f0782029c0158784a05711e43c24cf18f4233b46788776a0530c543ce5027891211bc6a1502586da0dd43c2902380da029a810c30f0f39407e28984b4a03b1e242a98ca10a95406e0408d3c9ec31e1c6c283891ec140663c48d8f076e3f640be501786e20d9c3d250158a161d02809cd2b1976350a808cd851fc9403e6c283851fca1e12806c07b1a79402e3649009885a10c46838e68a00f07140ef50058fce155a801ccb71a85400618e8d409fff1e2475c8fdd0a3215527fecd351a853fee28c854e9ff31bf475c4ef99df21dea7fbc7a11fa23dfa7facca11cd53fce6518ca51cd53fc6239838509d13fbe03780a69843397c6108df69fdb36142744feb8a2e15527f4c7a11df23f443bb4fe7982234f27f2c63f1e363f8e0f387969fc30ffc2038d3e9c4311f47104fdf8f2e011c7694fdd88f6119c75c4fdb8b661e2a7eac16d1fa93f6608487849faf145428981de9fab03ec7a84fd386a61e127e8c1c90b7e1e2a7e7c79d05a20c3a6e3c47708e239d26bfc20f042a1e8a6dac78500321ebc00f4d6f9c1a1e526c4c4c509dd35e608481869a8f113422881d69b1702ec69e4d879c2e15b26bacd75123536066c08d839b06361c6bb8d911ae230146b98d8b1a8e351443f88791af225f44b78dc3012e23e26c3cd871af635e44be8d891235361e6bc897f1b9e25f46c389529aeb35d463f8dc3123935d66ba8d4510fe351c6c58d73180a35c46c88c7f11fd35166a28d6f1b66210441f8db510a21ec44294d799af235fc6e2892d1256371c4a287dd128d3f2e50c850d142d3f367e6878d1f961e3c55281c715453f363d08aa50b722a8a7e5caa51e6e2a8a7e4cb571aaa2d627e3c79f1f8e1e1c5bf82ab17013f1e5c08e6516fd3f165d18d5b17493f0e5d88705175d3f065da8d5f176d3efe5f08f0117bd3e767ce879e9f7b2f545eb8fbb9df21e827dcc1650301323e6478c850f493ede76a832c9f6b0db423c84b49f672b4c2f28ad49f632b9457386030bf61e927d7cf551dd93eb623884b49f5715ac3c54fa986da1e127d3c47109d2141c28681db0f1d3e962838ee49f47356469f4fa18a3a05e43c54f9f8aaa1e227cecbcf1daa2f427cdc1bf0f193e6660a8d3c9f2f07f43d14f958e8a208c3a54f9385c235027c8c78902fa36a41798f8f82d234f27c6c3410f393e2e04182509f13269c24c89a89f0f12543d24f858e0a1d227c1c277006e029a7c0c34f0f093dfe3d08ef91ef137ae10387b51bd53df66a38d8a9ef71e7413c83149edf1e1c0208f6e9ef31de43d04f2b8f1205947954f7795a617c456a4f758bc61e127b9c7871d92033c0408f469ee3010c7b7c07d1d913db63bd87a09ed71e242ee85830aa93da63d0877510561dea7b3c6290f2d3d960e38f638eea1e827b0cec900fa1e1279ac78700d202d40684f379e6e3cd27afc79f05220cb27aec2e90f3d3d6e3c18f598c821b127abc79704521ee41174f558b4e16ac3c681650f153d4e288850f03bd3d460c187889d3b11e474e4f4f9e62392c7a6cf03011a02a27a5c6a30d913d263c480651bed3d1e05980b71a793d16390863f0e893d0e08a81131a81) (ReplayFast.packedGroup 6 0x3b463cb80471da144e62778d892271457669684bca2b724b405c892aa2b32c4c30e8b10a2af2b9c0ff8ae499eb1b2c41986c69da33b443cb513fa27e1d22651cca319e93d867b08e9aa2ab3d0c74951538f0a3f4c40490aea2a31c6426584eca29f3d84274514d82ce3d428a5c74f1d7145268978da6a28f1c04705514585ee3b9a89bcb89226e2e2a8a1cd430a3e1314871514187123a6a89bc6ad226d35365e1872f178140d665d8345197e0d0c81a90771a9944fe41a87429cdf07cc737513d8efe3ae43a2513b9d723d8a89cc4cb1a8544de3548d3ea26b2c4c30d8b10a2672bdc579911d16122c1458e8b191bb241b45a58b49224230145cc8d70a2630be4773512f8b561e82896c31d19ff1e842d3878c99c316bc3d050cda10e43346708cff1a7d44ae7198fbb205135ce3d08eb91ef13a0e033807f1a7940fe17c902898531e7481b904184d242f273dc27d0f3939f657f8b16a0cf2b645744d6395b22bba82dd05b1ac540ee81d90669d0b28fc8335065947e41927e5cfcb14593f1e7e389dca0bf270c4ee506b9386278a6dec99b135937464cd89b29b9337246e84d659aca36f4835905f208f411c81dd03b1d0a39f473d8fc79f8e374e6e99040a0173cb48054c27984e30a26e9cdd3207e35d47415007a00e1e3a6a2cd451ae5370e6a28dc29aef35146bb4dbb9a8a36ea6b2cd451ac936f66a28dbca0d73514835505f9a8a417a823cd45208d40ee6a2903a9d0b35147424e7d9a8a39f273dcd451cf53f1e6a28fc6a08335148204dd39a8a374a81fcd45207d3a0e6a28e829efb35147be4fc39a8a3f0a6bacd451ae944a62e08758a24f1abc1e651258e6617da891c76909ad35ee18082fe9aef35dc6bd4dbb9aee24d26e1cdc31b753df67be89309f873f0c4984d739ae624c26ddcd73126d35d66b98d749f7f3efc5f34fbd978a3ef27e0cfc1177d35c66b88bbea087410c6dd4dc19b8236ea890d0431725447e6e08b929a9f2c8c6a74d919646364288ecb211b21446e57c8b0ca0972be45874d619ac22b8a828d05120953f367e6904aa0b3414482c51199f9a416288bca37149d3f1651b8a50980727b46014e8b93da3a2a6c0cd8113a9373e6c089d29b8b37146e74d7b9af63f127becf7d122d35ce6b989169f8735cc7e14db397d22faa6dbc8511b6d36e64298db69adb21446b64dbf90a635b2822d0451b7d36ee8228b94980b41145c74fc99f922e326dfcfc9172135ce6b988fe9aef35cc6bb4f7d9ae63df27dfcbdd1f7d3ef65e48fbc9f832e7c7e04d71973a3f02821cb4f208537065a690429a9f2cd46a74d919666353a6f3cb311bcd37665978de69bcb2cb46f2506d965637926f1cb291bc535966b28aea9b7b36f456d4d659b7a2b5a6b0cac31ac135ae5608d6a9ad32afc6b44d67957a359a835d06b1ac9358e55c8d649b7b36f46b1506b9b7a2aea825ca9320954166548904aa09b2a3c8265057951a4132827ca8b209d40f6544904ea0c32a1c8305063950a418282fd05f20c5416e54090629b7b36f482d505f9b7a2a0a828ca6b20a13f365349050a0a7299c829505d94ca414a82aca6320a941265309054a0cf297c833506994ba419a823d04720d1419652c90689b7b36f4832504794b636f66de8a3ca07729046decdbd14553a166de8a2e9807280c6014e8b940a300a6f0ca011bc13a264ff8de09bbf27f46ef4e4193f6377a6eec9f91bb9376e4fb8ddc9cfb39f46ed4fcb93e6376a6decdbd1f9539f64fa8dbd9b7a276a73dc9df1b7b36f44e04fc7938a36f66de89aaa08326bc6decdbd1331374e6de899c9baf25ec6eb4dd592f2375281fd03f1ba537464ba8dd29b7b36f46e8503f9b7a25da6e7c9551b9d3f164a98dce9b9b25446e64dcb929e3732741ce831b9537264a58dca9b7b36f46e44e83929a36f66de892e9aeb36f44994d779aee35d26e1cdc31ae936f66de89149f8724646decdbd11f93df66de89009a8b35147be4de997da37a27cecbef1bd136de41f8db69adb21046db4fbd9f7a35b47ce4fc19f823f0c7418ba11f89410e821903ea08b41148204fc99f923f1a821d0431cf541168228e7c9f933f247205043a0862dca822d04516e13f267e48b6ea087410c7445045a08a3a2a7e4cfc91d09410e5aa9042a08b2d4c8224fc996a23f226b1cab71ac5412e825903aa09b4134823504fa09e4122830d06120b9418e8318fcca0b7416c53f905ea0cb295c8324c03980640f26f0cde120ad377e6ef90589bbb37748354ddb9bb641b27e5cfcb13e237626e8c9731ba137264a48dc89ae735cc6c84dbd9b7a37026b9cd731ae136f66de8dbe9ae735cc6024dbd9b7a22dc6dd887d1b7136de6db8db310a9445633d8794a2270dcc1ba91119b1e029a784ced50f3d402e80587869853307c6144f6b9ed61e3a73fce7f0f1138fe01b8e3e9d6f384475b507d86e641f27c5cd551f153d861c68f60a0330ee480c502d877240b2812c3732049356e6ad8f089daf3b5c3cf4ee180823b8274ece9d0f113bae79b8eea9d2f3a5c3c44ebd9d7a1e3a71dcd5b1c7538f671e878e9cef355473b4e299c521e226cac6411b29443e6c783caa21b363c1e44e0188ae3802647ccc3191d3be6187879c9dff3bfc77c510b8bba1e3a746ce8d1b4944266a8805ea20f07043c6510583761e32881c1b90f1944062d1878ca1ff))) (q (q (ReplayFast.packedGroup 6 0x46c68d8878ca413361490452b786d611cc25a52b585d239526fdd1851bf61e32959c36d1f014ac63f690baa55f059c6a0529782d24a5a956c79f1e020a9c79e529da53a12ea955c7050e6a3dfc85d52a99e0242d2953c71925321e5a952c0ff030d356e0878d5aa547099469e52a195a607bc56a529f83ce1e12819d0330f194a7665d9152a3ef1c148fb529b84f643c294cc79f054e395294bc0851dd94a5609f878ca5271e7438286f923ef47dc8785291814e02bc6238c131a794a3e3598f6ca4eb1ce493a528d8f0a4a2e0f390989b33366425e51b3a366465a856c6210c3e42b264fd0ad193e3e028e0c7291ef132ae496840d1255329e6538cab1cd532963d08ca523814a1e943878ca5131e7481b82691dcd4a1e71890e2a4ff09a469e4ec58f3a3b143cf82e90e461c8493f51e9897a12d470b8e2323d21e2a942c70123ee4922941cf011fed4a066a8869f1d9949fe72a927d854e1e5a93dc36d212149e60f48794a4ef0a5c152907a9e670a9c79952758eda1b3a939c2f71b41431607f8167218949c6275881b09d949be31b86a30d9d49b613d8fcea4d70e1423f84e8a4630b3c91852698a3642a2933c6c9105e1b2a90bd217097949968588c9d2165341e3c383851d9642c468391b4a4c742a440e90d69e3f1e1c7f88e19029e39d270cc787070a0f04858521da43a38628abc593215145161649144a29b03ec8a6518f8f1a05d48c7524795ee2c246c891cf172e2bcc9238b0516262c4458f82191bb235045a591571e3d448657b8b09163a37646c88b4b224244cc6b88add1732359c6029063169241a48368a43163228c45828ddb15e227845738ae50c0245b290cc471243149863829020a48f2e5c923525f826e3e6a92ec1e9218d496e57387eb15c9496656981f515a9495e7f090d4a4ab01d40848e74a4a7071485b522ba4561e22928c4671f3d3c7e5769121160235c458d8f1ea49f24b4204892aa31b418c4f0918d20d149365188a42a49726a46af89a6a31b46345214dfb93b237ec4eb52498e0a408290ace7521e211dc90a5247a39e44ca922c8f9011e23ea86fc3d921bd352601a8d48a4872c4c3f78b10a3ab1a9422086c8a1cb439465291d49c431bf471052419c3a1b2291fc7a11a863ae43ae8f78a47b1e240828e74a4771e5c1c491a8a4732b4c2f58ad4a1e743cc3f48e4ea46f3b3483c92359c3a3b34367523396262c4410d82110f4548c61658d40a45f1e240808e74a3e300dc8f8522d904e42a2694cd291ec5450e8a1878c9a5334a4719522b8ae641cc7cf851924493ffe2b98ffea4531ac47b6522785f23bb2912c6f70dfa350a911c9a91b32269a910c2f91de5487e57381fb15c9469e3228641234e1e5290ec5730f15486e8f78f47215548662b990731c2e485e40684bea42b1c14903521385da45d2908cd6d069636da907cf4724054836903878aa4174734274920988563b22903c4bb103e12d281ccdf92071481620b92039dee1f1485252019a863ae437b8748a3ff12fc25a86fd1c2d47f625f8823097147ee69e91f982de37da6a5c6a51a9547de13d8794a3eb388c81584b50f2a3f743208742a3e70db4711879523e309ec05351ef852a0a8c69e51ed88f6119c6a151eb9a86119c8394d49846e3522815ce23005a40ac25a51e9a0f602ba8f3cb1304322c428f2d07b0159478e47c83db11f530fe61f8f46a3bb290c8ee51e1821635028ecc40b23b1477e7608c6f1a8146a63cb863b23513d260b48f489abf36646af915ea3bb41a48318d66a3b711fc3c251d99e5e10048ebcd571a7d47561ee8d3ea3a700dc72680a6a3a300f401f87a2a39f2e243538b8aa2fb11cc8be8dc698ef31dc84e51cd9b0a054427451cb897a34ac27751c9812234f28e2d1c52165471e3c38d8f00ea42c41c28784a38b137c87c51b19c6246c46a151c39c62149c87151c19c3a38ca8dfcd991b4546f67978ee29fa33f443d04fa387ba3e8c69e51bb80de3b228dccb13042e2c428dbc6b71ed946d61d883c31a7d46c63c68fe1236234fa8d9c7971afe469c3f48efaa36314b488051af86923c9a8d6c36d1e4e32ec25d4ca39a0e328a8d5cb8917160ab41578d3ca353178c84351a78f2e428c78c81e51afd46960b5816521f1468e0b581651cd5468624684baa33f41dc2da8f789aff022c0448d7f20f546761b4836520ed466e3c38d3f1fc20ec4787519980da40ac8535197815a1efc057519580ea04246d451938816100469f4e2d876a38b28c8c4bd100612da71bc785005a079c0238e36a31f04cc7cd518387ee460a8c6cddb146132968728ca521b5462e7de8fbea3130fec20287a4a30f2b4c0f48ad4a30b276409c89d6a3070ff43d2518183ce011c84c517f8f12146423390d8a2fb01d43c24f8789223e1a78fd06d17322d246024da39b463c7c3c6517b8f0e3d1c8524e2f9c5e0ee43c351798b4e3d543c681cb1b4145de26984d11a8545d60f290a09bd737ac3ca4cf59c3a33d28b9c787070a0edc85851718c721b128b7ce1d0d95365e3ca8385071a1e143cb80311b2d3bae77587a0a2db276481c89d6a2d730246288d3ca2d3028473a4e2b87720ef47158786a2cf289c7d08a28a2b32c4c58891590c321e928b2c5b10f41458e4d48117134d45863c28d8500923e042f887969f2f07dc7cb4e1d8d4238728afce431e21) (ReplayFast.packedGroup 6 0x61c60a8d3d206f40dc1349028a7231e743cf93911906114c226878726da01bc14b936f054a3bdc8f893790f2a00ac91d4c838f1e03a485c90b70a224b1c274863f192a0e341c487870f0a0a5c9b782a5020a3a8c0c38ef7182a06ac69e92a30f1a4c843ca8705025238343a38c4721321af422185e51906432c66892c0a72347349c893938f1e03a485c53919b0a3e927bac0371eea1e529c7c0651a794e366518e32a70f4e1c3c5538b9e020c7c67f8e6aa7134e2403d806520f6392c0544cff863e33fa9c4c0a7015e02147254f759c4600ac7ba8f80a70f0f747d550a398be428a9c2c78b20f64ca48cb8c0d1dd94e0e138807b054245d29c0c78d1c623f84880882d21f14dfe8ec81c5220d49f61c2927ca6fb108c7644ed78f3e0cfc76b537b80de3a8c3c3926b0f094de60578c47266139367988e4ca6ef00ac71184b4a6eb1e1c73292c2a2433ecc8904f1f8a223c7a8d3c63f234d482e9b7920a9b07360c4e852d59b06273a6bbcd7725a94dce0bc816521514dc624387850222120c3c4536f85561e7a9b6c0df0f0e113c074878ea5571cfc95552c5a58a1e8290dd21b0f0d4dae19e879ea4fb49f43c352758e6e49d28bcc5ab22f14da67f587889d4300ac7505343a6861e1a8edc06f23b5383e7078788a65b114499652bfa57e1e1a953c71b254d43168628788a29b45343c451c780de471a909c26f242540ae01b902a9fab3f543c451f386d647ca936d26d0f3945860209160a32b46543c451cd8a224732901d2030f0d48469088784a6cf315485a536586360ce29b1cfa11f354d8617c8d3ca6bf1d44878535d8f0a0e1c7c0535b8e8e20f43a05359863a42d29abc51f2151488683d9220a27f18fc7fc871d0e2a3ae4912913ea6ab2b9c3038ae4a0cf2c04581906715f94d4e13c879ca6a30a4414d907aa69f1e3c289877f22153a8671180371d421e529a6c1990f154d2e7dd90ee99df1e741a09332a127424c6779090a6931e141e0836d1d414d1e168827521e14d163c785130afa37b27d9d2591f661e5a9a1c447077242c29a0c44d0d321b1299fc787089242c299ecfc917354cee13a87949c3f289c8478a28a41f483c3c34c47814e311c0575155a2aa1e2a67dccfb1c3e43728edc7891b1e01b48ed90a6a0cf2bec92d90669feb361402484e8993b32747fa4d8b816a362a6f2cde720862d248368de524862c526fcc13f1bf14ce665c8d42a66f354469e4f719ee21e1a968c79d25a243c299ac787088e45ca999c79d04f243c2998cc0f1a794cbe4e389c9137e458c6de4cfba1b633ec86e532d9cca0ac47964c83a122320c864532b82c242e2994d07b1c9a02a2993c79f052e3a02992c7871d923bdc1528f46a647388c0545321a1e2311485d531f9822426a98ec2ed04d60a647c5c1f11f154c6e496892b249e3cbc3c64df9a2da4bf46fc53198f0a36e40078dbea5af23e404388fa9bab375496b531781ba03a485951c3a3861e3298ace23014d4c4e0fa8784a467479c91981191a8135c64ec84cd13ad410e5a59043180a35c2984d30915cd4c463c3844922e54c3e1dd8d3ea61b3a943d0530b896e206c25c51c3a386350a984c60115c936be3ca879703d236ba92bc787236a495a8c3c78908fe0f049808827214d496692c91870f094c1e0358d3c9ae32e646b85305889a430a981cfbb1f55408e0159022a6031e2423f83c12151459e5138a2922ce148c3c652ff8a32436297ec9d913ae4bee26681430f194be67ab90a3213e36147c085eb0f094bde17b90ba9ffb34a47fe8f62a5eb0b8c72a52f3a28634ac69690eca5e31e2c28b90dca5df3eec87652ed84ea3f3a660ccc1198613ba975c1c503c54ba69609270a5cf0a7417192b4a5cb0ba43cf52e39b1e11dc2a28e74a5c3169c3d052df8f1616943c652dd9b1e0ee46fb52dba47a1e1296cc5a70f413e4e16e8f929baf15146d44c039c6a42ca8cdce870f0e46d48cd8697216139de1798e769acb00b483d80b0a47300b47a652478f1211c46cf92bb9b1e40b41dc80a71c4612d295ed2bd2576491a899d2bb257a44ca890d2bd25764482822d2bd20894ae695c92391ac9411e95c9239208d374e95c92391ba5373e6e78c029d17373c7454d45a47235126e1d2391b853df691c8f7c9f8748e47e14d75a47235d26e8d2b91ba135de6bb8dd69b7748e46dd4dc1a57a370281dd2b9247240ea821d2bd20853f0695d8fc09b7b4ae46de4d71a57635c288fd2bd223d301695e8c049f934af47e44fc7a4724ae47e352d7a572267a96ad2b91341360e6c189baa5a7308c84d4e978f1215cc28b8e96a5a309f488a52cf85de1e72966cd8f078239d2965c7a10b56169c3c58e130f194b2639182e3258f14442774ed59daa3c0472352c59c3a34fc3b28e329c2b38543c5527b8f2a178c93d52c38f0e3f8487552b5a56a1e7a960c4c909861e9295fc043054e3b2293ecd85071249f47644dc5a0f602aa6bec78905d23d4291dd23b0f0936060f785e50f294a8e3ce8fcf04de4a8a847c171211e1e326e7cd831b9e26fc6c089a70fca26a26bbd2391aee251c4a28d7d1b89490e5929243164d4af65b592bd0f2a39ec5b652bd96d619ec5b652bb977a1c8c5dd4d839b064ae64ca8477132d48e643d92390f2a0dd443c523990f600e443c4d81937236026e2cdbb1b89461e8c392390f29)) (q (ReplayFast.packedGroup 6 0x4b9e973879ea73b1c7c277536f8f4238cc41e90ec9d6b3ad43cf4e659cca4dbc3c35097a12e2034864514f82da061a9c7c3d507a63ab29cbc33d1d513dc671a90b09ee736147b94c15871a3a6a96fc16d02ce4b7a7b2cf55030d406e02387969e6b32447874ccd999a1e927b9ce65019242c286dce652377381c14f90b0988b1c8c3908cb70f2d31ee8838c7b1dc54e4e9c9844d188945e67cd8c61220d31c62d5878b0f3a0bdc85e8c7122f132ee57e925b15f53116622879d0f1e0cf43cf52cf8e82348c3a25393988a4e4c3ce85490a8e15049678cbb0f3d4be67a18e6699771e1c3cb936d067a0a9c3c787a10efa114c03792031d92143c7fa8cbb0e4609cc8509383014e087410f87951c464be2622cc450f0e4e4c3cb92cf1af246ec622878726da42e428893930f2e151c7fa936d27261e5c62291bb0f1e4b3c86d93211ee61e1c9cc853b0f3e320c94c87f31cd63b248558f350176406a86dcc4523764db43ce90b90a22436c9c987970a8e14ec2a092cf1eca048c094878726da1e7485c85111af23fd40379203030e30547b893971d9240a413491ee9ee3480c3c380a7188e09cc8f78d3d1d92318479f8ff49ecb1e1c25a8f6500de480c8f98785272a3dc27b2c78706d61e1403e92bf0f3d46ee96793930f2e31142a3850f0f0e46ec6bc8ff4a1b71e7496792849af31c8c94c51bb8f0e4db43cf92990fe646ea907cff51d913dce3c38f7323de0a8c034920e988b1e7496792850f3a4b3c62290f104f61e543208d79089a1e843be853b0a821e3c75381c5273242ec7dd90db1f56321c3c58d470a22112c22085470e861d0439390771a3a41cc69590cb070213c2622c7051af211343c7879d1d4e07143c58d470a221e842a392cf0efa311468e8723254e3d946978eb920e6354c91893590f3d3d967b291e98d6e1d0a622d36d1af21e7422687a10efa1c143c78ea7038a1e2c6a3851108924e4c3cb85470a824b3c70687490f2a1c9c13d8fcf23fe40a48fb879f05263a026bcd36d1af2144422690b8a5274a4c3cf4d799af211343c752aba50a41ca6bcd2cf0a82151c9cc8d791a3a4a9c29d90e31cd634cc209844d08921c8c3c693930f2e1e84955877d0f3e395414982a1188a49b486587951cc219043948742988b4db43ce8c4523d209a49c74cb7996e1e7a953c723255135e69c987970a8e14ec2a092cf190611346bc529385c632de14e8e5499071e7c76a87f3255135e69b6879d0f3e4e64735841309d20b8c8658e5505260a842248c45250a09a413d84b51a7a1e541b68e2300ca35e29ccd36d0b964e467e890b6987b1e843ad86ab0e6243b29cacc5726ee4e5461e80a6a7371e74130903e9edf0dac6684f6184f642f2965c5f10f094e4e9b6879d0a92151c2a0879f27260cf43c787a108a62064226878700de4b2c7b08ec91ede42943c28513197609cc73191f322c132ee3c78da70b4e1e348978cbb0f154b2e3d0833d0f1e0c9415285130f1e369c96585ab0b4e3d543c5878d1dc632ee6cd8f46a7271e7c2a485470a76150496793931caa32ec9cd844d0f0e0a9c3909390a73739549b690b92196144439084e927220e3494c878699774b3c2a0853b0a8e15249c992a9216a395465d8c550f3a1e7c9b68c4504e609a413d8d3d0f2a019431d867b27361e3c85c90b70a223f4490b93990a22320c1c684f109d232dc6998d1d2525320e2888787190636148e68cb71a3a4a9c949d29323d14e6e96785410a76151c2a4879d27264aa472a90b518aa32ec622827b0f2a19ec13982691a7a01949b6844d0f0e4e6c8a7850b1a3a4a9c408921723d2349c65b539b8f2a18ec69e806526da142c9ccc701096a49ec7118d798f0a4a446bc4c45a6da43c481491f70e0a334265dc79f26da114c85c85111976311487887050f4244263be8d9299771e7c2248787054e1c849c84c45a6da114c85c85110f3a311485d87050fda382c3ca4c4588921e1c15284530f1e4db485b8fd118aa3eec6228d3d00d2320c0638cbb06d60f843c28fab033206348848015030d32ee6c287a10f1e42dc7e890b90a2212d425f8d27196e18fc0209153255632ec7fc4cb789e232dc72851f79c464c8c8fb8c09014d4c1e0419306a72f3eec382878f26da42dc7e890b90a220f8c1f68fab096a0634865812326f6061a668c4b51eeb144428990b8a3ef388c99180a718a240329c9c723259e4e4c31f91f70f1e03a4391879f0c7e47dc3ce8ebd0a224a14783877d0f4147de3ce88190a2641d48fb8740a7271c8c967879f0a92151c29d85412726088c9c8914f0f1e03a485c90b70a1647349638fd109d2322c64a838d07121e1c3c28297054a3a8c77b8f751a723344992878d098a130c91280e9096a12f4640939508861e9431a90810f414e569bb937899a34c843828d930efa1e827bac723239a142c64193210e0a364c3be87a099073bdc3c393251a7a02d4735514fa7264b3c3cf85470a761504229844d1f4a141c3c38d85071213bc9bd936d052e0a9477b878526f24ddc3828d1b25264c8471893250f194e4e2a39393229e11343c3936d2375453e3c780e9217214448a753939b0a4734274850f27254e463cf93910202432c229844d19061e1c6c2936d00de0a5c1528f752522061a865c78f01d24caa641c79f0f3a114c226878726da01bc14b82a51dee) (ReplayFast.packedGroup 6 0x1e326e7cd831d16373c8c289ee9b0735dc6c189b51c3e1e2c96a9259a2c626fa70fcd771b063e244da5167a2ce387c3c44fb39f661e5492c8f770f2d3a2e4f48e8a9b571a846d54d779aee4a864b8936d12dd493662d878922ce28e44f08ddf1466291c824903d1ad22b7c8998add1ace418c82f90691bba49327bbcf7725421e126f5cd571fc146068c087849f2f1e540f382c91f2e37ac7278233004e1e8a9a4c78508f24d2264bc78d0a2e3f847354e2f81c20a7c7174df39b7200446df53ef881e1e329f5ce411bbe31264f7918513c1496e57b8b0916162bec92d8af0a48f14443a153318abe156c9b752f5a5ea1e7a7c1c2e32531382e380850b08e2382a9d8ce0727614c4e2f59312a4271c8c16d84e907121e5a9a5c48509d1316e5a286451685314e62982b2a7d312f465c8f9ea13f42e40f185071fa2177a9a9d353213e4fa43c4847118b61e7c19f87a101ce4d2c7e890b703c6169c2d5812d023e04ac3c6878b0c82484c322863f1b2a1e5414f82b31d821e5c3c281e51f063cec9988e669f07363c1de8f82a6971e7c19f86b90d7e4d2c84f93e90f12316c3cf833f0d721afc36080e70a16177c85c812d0256364c32092130c8a1e5c14f8ec1248e38cc7dd8ee6a48f1e7c28592ad1daa08848ed92471d9131767dd8ee6a13f1e7c073850b27d21e242388c5b213e31746248f0921b2429c6c793eb27de029c1dc8df307d21e1c3c284bf053e4afc9e88d2719721e5c6c28e50a7d7363c25a935327d531263cf80e70a164fa43c4847118b6427c19f87a10d721afc36086bb189212d425e8c97190244ac95d829f1dae391c3918f0109de13a4645874920ee40a47dd8fe91c66459485b52bb897a12d464087890f0e4aec9f6512b84ee19043ca52bb8f0e1e7c95d90db216243ac72a8ed50e461d246608ccf1d5a32bc8954c498e0a33ba62ec79f01ce142c9f4878908e2316c84f86c10d76388c25a84bf0e0a31743c28e1918923c246774c499a4e43648ed8cb924fa13a46998d191a85317601686410f29316e62d86410f29316e31f86410f3e0cfc9f4878901ce316c2be90b698b7039c3cf833f0f2e0a7462d93d91e7a0b6c16f87231c8e3c2413b823b0566427c9f487890d821aec3ce82e7103a317427484ef189215cc2bf878b038a48e483d878d0f0a4c8c0568d89099638646c792251d8e42a425d82f90a46457c7594c499b0a1e7413b93a105a231246cb8d3d0f0e01847644c5d84ee039c159872318ba31647f6879721564274935929e98b71e7c19f827701ce4fa43c486b90d7e3c0462d83270afa42dc7f4902898b71e7c19f827701ce08ec3cb829d0566316c9f487890d721afc65b8c1b0afa42da60dcf011fa23fa47b18739103a1e7477382e70afa15cc2bf90b90f1641ec0548203239a3c6284fc79f067e4fa43c486b90d7e18fc3cb829d05c63cf484f86410f2a08ec60d509f81ce4fa43d0879f0c7e0cfc3cb9293213e0b8c14e8f3d204e19043ca50278f2e0b8c14e833f01ce09dc11d8ed10566409c3c2509f9e121e5c171829d067e1e2435f86c1216e078c84f851102be058c0a885df1e264f9432085ab1b1e38bc621879523661e2a813cc5b0c821e5413b8f01067e1e849f487890d721afc0738fd11fd23d8c694873b0e4e1e7481382e7185e33447b791f3264630246258d3c985f09dc9d04c1b867e1e5c14e80e704ee0acc60d909f8afa42da60dcc5b1e021e5c1718fe918363b9c2be85730afe42e43c5815f1e1602a401482031e32427c61791d0a7df09e43ce53ed8f3a09e492353eb87d2029a909c6c10d7638643c2802b1b294b9e16893de9d8b18ec3ca53e7a796061a6b7c51105a235ba9e4c2db1a813d9607f8d409ebb1c8c95453e98f3e4fa435f86b90f3a3d7413c82e922563c043ce93e91d560a7431f87969ebb4fa40738fd103c61e747ae80e727d21e847e88f6527924dc4288879d04f24f9c85b8df70b56169c3c5878d0f3e3b1431f879725ce0a742748e810c8249f43ca878524263592762c79f04f24fa49f386bb01ce1c8c76292b5196e3d7c14d879720f618949a180aca7933d5485b4f6581ce4f9c9f487a10f3a3f447ae8f65216d4cc683d933127914fa619f879ea7cf1b0435d91c6a7cb0b8c14e8f1aa6971cec9a58ee8a7c7144c2bb85dea7c3349469684baa7bf19043ca53dd9f761c1485d4e2d8f0e363c71651558f1641ec8aa4c7798ee3c629edc271054645d29dac78721624ed475f53d98a22143c85c538385e64e0a9ebc78900ea48f29eacaed20da2c1c58c52bb8a8614fc95d53d38e0a43c29e8c78700da3b22929d2530f1d3a5633d8e94a2d7029c8b580a8a79f1e7413d93a0a79b0c140cc80aca31b1e3453d8d7123194e8e3c3869927454f2e174879ca7930c7c77153c783d2427a9e2c00d1a814f0e1498f3ca78318fc36253bf863a3cf29dec1c521814eee6078ee2a77334e488053b784ee42129dac69b1fc134ce2748d3309e13f8e6c2927d071a1e147f19098a7674db40738deca763399414f9342a66331746259330a75f177c87f851103c54eb60e5878b0b7e1e829d5c27920454ea601580a6a74f03746f853a5878200ac3c2523b805600dc91d53a3871a42c291dd23b0f294e863ce82d11dcd462e3d08db31a9a462a6bdcd7b039d4cae995878ea73f30ec61a8e2326f1)))) (q (q (q (ReplayFast.packedGroup 6 0xcf43ce503b8a262f1c3c687a10b4e40ec3cf8be51f3a29ec4898d8f1566510c6d390fd128e15dc2be936d0f3a2f6c3c58a550f1228ec72f8f33067649147459371020204240858797164a462c5cb8dcd223226fc3c2913f239e111422a92a11ac247cc6888d17242235dc9118dfb1aea272c4d88d831b9227944e38dbd280a378482f8ddf27e237749f98a4b27f6291c82e8a432092415c834903d1ad6418c6b48c4b1ace47449fc8af72096410c5898b110c3240d4856927d287144a6894910ea0771e843c6850b2882363c3cf879d10020cf43c785a71b4e510c87e85770afa4db43c587891b364b8c6fb8f49211e40ec6c4920f28ab44fc3cb503b8f3e363c38f87210f2e39149018f0118c232749438d3d1a52355470e4ddb8e020db49034c2f9b063a249f88c2f1b76372c95089b1139a279472093f3149a244c7be8dc91b7a27244f08ddb27f6292482990571ad6312c82f8fcb148a415481e8d6923a2410c9fc8d6720c641a481d924514a539161538e44a51700b49455297a52e1e2a722ce450e46483a9ffc26923c932ae65593fea8a719cc8b754518cf23d62a27c31f1a79513673286c4a8971bd43a154499b964a82a23d0c9100a4252a22d1b9208537366e18dcc981330249f75129a2520f3aa21c41f21f9445e88b8dbca8831e7c3ce833d0f061e3a604cc0920b550fe77b829727513e8e47c88fb01223e8a681cd030f2d497e18e925ea87b4db406e90fea8771dbc3635439898a13caa1bcd2322723614992878ca86b3b2415182951dee50a48f251d3a32e02148e95433815a0c1c776543181ba1e3aa17c13f1a81410617c90409dfb1e74a148efd1e8d50b670e9266a41f0a9c907542b9eaa3e8486c542984d209cc7a353a9a75200ac13993789b5736ac3634fa391f223ec8f192d71f453e9e6e48fa6a84f1c8c72a4c099f9641927d3d05b1b7a3e9c8324dcd9b9637344a3924f1a8941b68368c08a84b37246de4c438a16310aa11c0311b2950860f88e62a6c74d8c3c6541fa1b2506625a84bf197248927f6c3b91b1e0ef43c2879f1fda1e5c153941900860374764541da5ce4f92754cea90f1d506e72288011e7950663c784530f1e1e0c9a24ea988a63aa2a0bd04f2801504e3c694132065475e82f8d671f964fe48328af320b6475a70fce311c3d47768ee93f8a82b0be41328ee6a82705dc69e53f78a224fdc96354119ace4fe4a07caf327dd50369fb84eea8174fec6ed8ddd13de461482f512196224482a04c763250d475e58593eea5ff350c70292fea7df358c58390671bcb2c7c6f24df39be61e126f2cd4f1bc94ffe49593ff27de475a9fbc81109e1378e6f193f6a5e33eac69692f0a80f07cc6a0540593c241ac4ec89d71b7a134c9115403a07a50066b491d0a2ef27648bb89d6a2571e5457d8fb122554ffe4968d8b125544ae582912aa7fb376c9fd518da07a418c6b48d6723a2463288bcd451b9137e64ec8df913ad4af66b393f89bab043c7b2518da7f2410a926d3ef12553e9e82f8fcaa53f385c67d53e58e0a1d02717c4ef0b064362621cfad08e21bf437b9138a5db4bb43ce51c18f424a1c3ad91c09fdb0ee46c78fed188603843cf829f1c5e3b246c287211dc9310e621878f0f061e3c79b88150a1e369a7f6cfed0efa1e82715cfbb1dd13fb67f68d851c561c847724d038d221b3c6818f669fdb0ee41df83af1fda1e82621cc430f393b962858ee49887310c9f280e1253e1e3a9f2cc4327ca361471587210f3e0cec7d34fb39f6649328b3d1672319419e7d99066a5434a846ea4c5b98b64af2890d16718b6448295cd16725423ecc95c5047a2ce4a848234dd3a542374a6e4d2a11b91370662d8dc09ac73ecc6b1503ba2ce4a8481d511f98b6447a7e3d2a11f8d35867d98d609f97459c7e54e8b9d16459c88b4fc5a2ce3a2c7e253fba2ce28c29fccfb315b94fde62d8b469b07360c4f44d779aee26da9facd8313d54fce8b38a32a7e3459c51a51d19f662b7a625cfb315c1302662d8b489edf316c5a54c2f9aee26d29f2d3e518860ee46c7879f053e3b24070878f0efe1e826f7cf0905d243629f2cc43102a4f9471587211bde1e7c19d863f1b0a4f6469153e5988620541dc8d8f0f3e0a7c6f78ec899cf2f1c8c54def81c21e3c2878dee9887310c3ce4fed8c7e363c7f68ce71cca4db476451b395ce18145724e4f960a2bb458f8e4e9887310c1df83af0f3e0cf48d993e50f4146ce9b68453216d310e94f878ea7cb1df46734f4184de3d02789c36706e211c496084eea5634ac481453ef925a456c9f74f4183d6398a673c63f19ce490267ac33b0f3d339e673867319e9348e3a287411a463d02813c7051b2534163648f2d1a0a34fa60dd2d91bfe1e3294fc453102a3aa2905c51124153fb670e924107ce1b3a62cc6790cfa3f3c3ca4d97a79638a2920c77d248143ce9b881052152205486c5149a2921e3a9eac7a10b661d7c9b7500d80ca4032899c48508da350a821cc5b15ee2bcc5858b1d1bb2353c8219133169232ec9ea4c7398e643ca9f6c1651b193c7638f8f1c9f5f0be46cd808d26da43ec79b8faea5772e5c8e78de4a2572bb4727cb011bcb316c6f24f77889a1e0c2ef4de59636379296ac78d01663b8a70fce61102213ba6c3cd870f1543ce87987949b9f38c42ff92c09d17360c7458dcf1ae2) (ReplayFast.packedGroup 6 0x1c1438086a321de1e547dd8f60992b18fc64a8f94a277387489d4d8d8f123d546c64e0f9c1e1e227b5c789021201f473a4c4b8a164ada6eccdd91edd35ae6b58c4a9bcb2c046f25243a3ce410a7f5c5751fd53f0e2bc8fc2a063392481852738f163d0c9398d409f8716ac2ef4cc58d4a1a8c3d28cc5198d48a69148f2298ff509482f4f7d9efa31fc7e1525da4ba3c6a9bcd3791895489e04692269b6336c43ce833d0f3d353e038907a9b6351043c7850f1b6136466c88d4f24862c72a22c797164e5112754cd85071242243cb51afa35e1e128f1d1e31a7e23e41ee88fa9b6336c43c785811d5136c66d8879d1ed63ff43d0847508ca11cc75c90310f0a1d243ca84ab04f637c48424e498c821bec3a04db19ed61e743d0878f1b6239249b690fd0b56169c3c5878d27da20043cf4e499b623ff427484ef0f3a3dac03787a10f1e39243c592e50f1a169c6c484cb21fa4894211879f241e50d66c987969c9339243c7520189de36242659200a5cb4b949f64db19ffa13a46d894350f1d36c63d091490f1636143ce8f6b00de1e3c6d893451e6e3d542118ec9286649dc3cf4f6b8f1e1e24a1a8f6aa06727849fe50319d723c5a64ac76f0d913dae3ce87a10f1e1e248a4878b1ffa326c7d284710afa36c46c284ef1ed63e7c6f68c8b197a108c64a879f0f1a1e242be8c9b08e23e7c7d085af0b623674784903120ea3fe4036806100e21e5431c878520661e9461b904106ca44a49944ffd9ffa1e3c2c08ea89c9315dc72451498f1e15c472453579c0a4d5a7fec7230f421e3c3cf8ffd00de1e7440087170e421c7c3cb82a7283645249b68e011bee3d5487e4e01a86a1e3a8a4cf01100201bc3d0878f229237dc8478f551b4e1e3c2bb878b27da1e3487e90e3250e131437b8d290d6e42028a4c06f0f421e3c64d91491c0214f429993a919fe31849c5920521f94ea615393a91e4e1e12700c78f054e1e8464d93971b4e380467f878508fe3c9a8a4c78f054e15f46d8934508e2452467f93931c02155c3c594190f093ff6391878f0f121e7438b87210f2e15f47fe544b8c82512a793c2a723e249f43ca84f10c824ea47938cbf1d7248829d4c04327514886a258d42a75301b49d480d49ffb1e7c153878f0f121e8464d93971b4e37c479b85ab0b4e1e2c3c6941b1c020c7c3c2847f1f3e50647fe807124423b1a7fed27d23e213c43ca8cbd0c8248948405419a8320db471191f30f2a01840389328a0673cdc69e8cff20653dae7b584ee9937326c3ce833d0f3d4236871908d1ff945de3c68a7b22ee418c8eb4c9b8f1e144c64d8fed0f121e3c3d085810f3a363c87d8df710021e7a904ce65241143eea20878f1eaa114c87d5379a0ae35aa9a7d371203d383e0808e0e99371e7464d833d0f3d3e9e6a28fa699371e3c64d878b0aee1e842d5934ea06340c47648ef7264a0a949bc8c291c4644a264dcc9b0f3a1e24a20903b27da20043cf50ffa1fa208487f4c9ba8821e3c64d94358afa141c9d34c9b8f1e1e84a208c9b0f1616ac6d8c78f0afa141c6d353ff98624ffa64dcd8f0f3a326c3d09441207636c4a1a87970f3e1e3c289913f08ce354c81888010afa456c6d38e13275a16aca1585a7147250cc7d7818720f64c940a3810b04e63e6c63890009b631e7464d878f0afa456c3d094412076363c28384711b4e384c2d5942b1b6250cc04684710a0e1e742be87a1288240ec6c7879f100240c49928d3d1b0a3b84a1b8d55054a09cc73184e909e21e143cb80a703ca1c7c1da91f31c8a44a43ca8e1d217a1c0477f8d2b0981456e3c787a1288240ec6c78f0922b632843c493ed1bee1e2c7aa8577287932868ad936d28824d128adcf090f1e1e84a20903b1b1e456c20f8c9b0f124fb46fb878b1eaa15dc87f4c9b883e51049a24db1810a05dca1951298e0a04bc80f5435809250d28adcceb1e121e3c3ce87a1288240ec6c7879f0a26456c3c491291b624fb466f8c9b19421d543ab8df725c61e2c89291271eaa15dc8868cfb1f5647cc2458fbb227e1e5c15392bf24063b240da94291b0a506c85e8c9f0e4638346908daea2b71e843ce879f0676473c5f28bdb28823e745e3918b0f1e144c5cb8d8f207640c48ad8dbb128e372c9508d771e122acc489853f0a92150c6d38a390b56169c745878b14aa29f492291191a8a35846e48dd1265e27344f393eb27ea37849f993f1149a291c82e904920ae40f46b58d691896474457b904b275a0a9c799920f24063b244f794371a3a50a459391e51cc64f6c10e879515f644829d6cab31d161e3c3d094410f3a1e7c2898da70b4e29f42d58a552232358481d915b1b76251c6e592a11aee244c3c592451a8a37246e889cd27ea4cbc4f38de127e24fac9f98a4d20ba415c6b58c4b148e412481e8d6923a22bdc82585af275a0cec9a28455195a473c5f28bdb1f3a2f1c8c58b971b1e1e5c592913f286e344468b9185244627846de8ddd27f6290c83490631ace4fe48219159091a364c38087951b9a38fc0534dbd928e456c4898d451b9236f48c2905f1f8e26fc908802b0082311c99254378c7e3d146c987210e521c1437e8c29286d3736818827104ce45ec1929412a25333ac8948db0a8870bc473a4ec59d2a09ec76286cea0771e7c81d878f067a1e72604cdc91ace36f49fc905f15e6302281dc79f2076)) (q (ReplayFast.packedGroup 6 0x1e5432094469f431e2c6a9851f0f1a3e8418e81c524e53bf62c1858f1efd3b163c18ec51dfa1c143cf8da71b62143c7834da79b4e143c77e879d06163c243828ec50e4637c4a0e857d23323eb49d3943d1bd9369e6f88da722921e2c2d587a0a2933bf476291490f1a1c14391879d0f3e37c42be8513268a38349d38f070e8211343ca8fa50c7e4ac46c2879705f2486a8a4c5a70f413bf63c18df10f423bf43c5851322913bf63ce879f1d8a3bf43d08db105c61e5c31f832b10020c8c19d94131be2369c3cf82e30f2e0b74170879d1e6e169c8c78d4105ee42f473d9429268244140a58f289dfb37c477e878b1b4e16ac3d04efda8261e743cf91311dfa3b146f8857d1b4e3cdc71e8ef9064e3b8c7d084711bdd3be63ce8ef904f61e542838ec50e4641d2a09c7830f1a37c471e8da78afa141c6d34e3d8b4e1e82898c79d04d244c2762c7831d89434629090d09d8b3b142878df10afa369a762c50f0f063b142d587a09d8b1e743cf8ec505ce200479b878b1c7a506c14b82a70f2e39e4a09826905f23b9c3828d929c7b1e2c3ce879f05ce3c2479b8df119fe41ec2be8e3d08e246649d38f27060a4792762cf370f3a1e7c6f88ec528821e842d391490f16326ca0d92d5052e0a9c1528d3d0f2e409c8204c9b9be23b14a20879d0f3e1e848a485a70f1a326c6d88f37064a33fc3c5879f1be215f42389345274e3cec22692271d8e45ec9928273214250f48b04ec59caa4a643cb87831cca1e743d08d931e8a1c143b78ec51df1449e38f8e48a24b457c6d14d4f814e353c054543d9c460fb40534ca19f764dba9becd8526f945ee763917a9c8b1dbc3a1545585c651527fdc4671ff54a960b992a49cc74e4c2ab54379e124f2c8535117a22e417a800c9e1284a272260dc2f7183531c603f8f409f373c249e58d9c9f871dfc7e152d58f1a05dc96a4faf9c3a3b34363542fa5f650ba9d6d37108f24a2a709c55d14a5420e13d9082a4ef49dc3cf52978f1641ec69e8ef3252e4362793cef31e4e3bb28cccdf11b1e01bc8cc514f81fe453a8adce791cce3cec3c64c7fa0d23a1452a8fcb1f1231fa928c51f24a1512e394944aa437486c03882a31d91486e90d8f4700c23bda81dc0fd021a3502614c5370ab612f287dcec7014d44ee3d0851f0a4244ea8ebcec723c9488638286450e8150666c2815509d13c9e0bd90d8a44f489c3c55205a7ca4cca8a0c47f2281386e70d878a9c2b4e1c70a8d3ea71700b46ca53a98a4a42a2a23d4470f2938062be847906da424aa19c7950e020124020879728661e129cac7851dee4e5476453299f421e32866c51721ad3b662c08ed8a1271c0480f4c6da1e231b4814527b8f2a1e5c2f1836d24f6424c86651299a76438aa19c63d24f54d1e9a3879ca6771c0499d91fc9b1b106c6c64de99bb61e12673cce71bd1462e8c58de89b6736cc6f44f9d982e426a6f4cde928823e72972c9e527e94a764d88d769be337c43be87a0a5fb27644eb92fd285d483e1b9857b241e11d42328e1720fe4c2a907d2071b1241fa6f8c50b0f1201bc6f85435a86a35026f8c79d1be2483c3f68795253a1c8c83a529d8f3a4a743c4879f05d24b9472a520f9be21e243cf879d05d239d46348c2125ca1c1494e902918da3504907943585b650d2907c78905d24a7472a52e58f3e37c438282a71b261e5a9b0c16926c137c694e87890f3e1e741748df121e14fb61b98701240d37c694e87890f3e1e741748d790a1609ec83a8794a6cb0b749b24e4f85b64d92a18d3d90a1e50c26bccd790e421e5a6cdcc611b3642aa7cccec91dee0a5c1528f98a06f40dc3ce51ef9cca39526cdcd8509d13ee67dc8788a3934a2c3cb52d791f223ec96b91c8a2a71c8c72a4f619cca0a9c7b34e0f98be427293ed27d27e74f64274529189d24e9c93e523b9cca0a5c152923b2521419e39184e89ac7358c8334dcf9b9e17e471853f1a56242ec70687949bc34e5483f8794a3fb1c148784d5f896a357c8fe4fc18b7a16ec80b51158f2a3eec9584e7b9cf6445261fcef7187e3b22885c27305da40a2945d28b0f0940d6784870521753dae5768b19160241b458a911f980a378c99ed33d223d4a7694e850f1ed61e2c81a94410aee442c2d587a09b8337047e0511fa23e3f026c1cd831bc14fd69fa8de09d13360c7444f6fa7ea3a226bbcd77139937466bb89ca9b9337246e84de79bce3dba6f0cde127e13a2674493f09bbf377c9f94e419c824fca6c6c7871b1642929d7d3af216d4e7e19f90b49fd73fac3c44ec584f23b12754c3851d515056a0a879ca4270b749094eb59d6a1e22716c3b31c5943fe87f878ea837506c3cf52b1a5621e72605cc0b273d4f4e78493d2a7b701c49ed5097a12e1e52641cf0919053d267a487889f6f39947db52a79e124a9a7b5d035253a51047b5879f0f3a20043d0844d1b1a43fa7b5d29d0a261e2403790351b62510464d879d0f3e200472f87a11ed6363470793710f0a43fc9b68455088a3d848f991529ec336c402487891ec201bc6cd8ec9052a0a8c8f791e506123d2290fc79515fa487c72750339486271c8194ffd8ce619dc69f4f61a53a141c81a94411c7940d63cf833d0f394a763c7879d067a1e7a6afc6fd1abd4fee25784b30e81496e584925b15f937766ee93faa2a71e5c89f915306860d1494e903520ee) (ReplayFast.packedGroup 6 0x329e66c8ca6a80b38243cf542ba1fe50aa7a3cf470f0d36be3588dae9b1b363c6c64c298ab230a261fcc3f0f0d3e667cc8786a437486c3cf544b8efa512a928d2510f113fee7fd87889c9f0a4c727539fa73e1e7a6fecdfd1be150f69b6943ca6fb4db49be54198e4650626bacf0925514ffe61b93fe9d8b3b143c7524d99b649326fdc79d04f640828cccdf108e2429c2748ff52332109c764521181ce40b286bc2792049432e22390caa45f37c43c393d7245e1e146c78385216144ce1c2913309d132d68538cb521ad38fe288879d210641d43ca524da49a45ec3c34dcd9b6a34f28acc50b08e241ca7f6c3b91fd94fe616482cd1bfd3fb67f68786a003412482a8a5514863e2480093fc9b7b36f475250ab80da35927a3d32500fe3a0c7a382972155359e03690829b7b19dc9204c7f8f1e443485c53bda77a1e3a819cdc9206631fa7a5c6391e9532b63cb82e31da1448625d880b097945168a2879c9e671e3c0e290070fc243028e8d0ff1cad4ee69dc8e6aa32b1e240b29194a777304c9dd4d6987821e22709ce1314a94be683d92f8a7d739941538e189ee31e1c1c68f70a65f1e1c75690b0a543399472a4dcb8f3e4f2c97a4daf8d421adc6834c9f9f1226fc7d352bf8e563e1a886c79f067a1e72921c797164e490a8b0d3cb147145ee4969193125546be3c2846d235d43fe87f857d0f11379657a8aed16123792820c1f1214301dc8505027960e2c1465d8aeca5ab1e1c34c863b071a402a62bc2931a7942f679692c2a6cf1a5c6354f25810a3c926d8c78721d61a5c72852f78eca39aa78bc76f1e2d4a063bf8e6505424a02918c79d24624bdc6a050c58f0e1a6431f8ebf1e5a1b2434f8e68a1ff1e7487f879f0f42510486890c50f0e113428790fd1eaa169c79b8db12356489c9b38785070a15f485e8d8f18ae3c3a9b3d0d100ea15f485e4c6b8cea3d6287fc5770f161e842be90fe98af3cdc03d900d19fe46f287fc7830f3a46ac81f90c50f0e1134868879f21fe3cdc2e185a71eaa42f48068cff1c8e315c77150ff8f0643143c3844d21a243faa13c2930671431676290d18ba6173c2e285d10afa1e242bb879d1cbe1e243ce91ab0f1637c43c390d11cca1a643cf8797067a382497a872305be3fc474a8785250a0bdc03a90c5286943463c4879d235643448e38e74a1a31e2c3c4879d23561e7c19e8e9505ee1e848e393710f121e748d5879f067a40fc7a48df10f0e3ee46fb8c210f1a434469e94271a8231ac9b392b4a84f1e7c18d90b5223f0b7488f50d18f3e1e748d587871aaa09cc8788c691a8243441ff8e1d2482499c31f879527061e5a868d3710f3e1e1c76591a30f0a4aa4084911ea07f1e74134903e9d2b1e7485d902925623a543ca4ff39cca3c04723537fa6fe1e329e4c2df27914ea670293a91e39329e3c68ca71fe6434271ec6c70d421e3475b8e691c793a5613c8e9506160c347ac8e0d1cca509a64dc2d10f2a1c8431e93e49e4f16342785281853a0a4c9338f5b250234f277cc3b3205a0f1c0739240a1a33f848684e3d994e3fcc1ff90d0a20b00ac0818130a67b1e349278d7125c941161c69086a4270a8469e541185263a3a728c7871a7e1a4c9614c09a11e3d4288bcdbb289237444f28e411362271c4f093fd1492412482a8a53148a3f2c9229116a5cb29ec6dd94491ba24b944f28e41149a26c44e389e127fa292482990571ad63f1482c8d611486415481e940115ee412c92d878b14aa49148b38d45181145468a88e031c3f387c6888e50a0c3416c8309410a68318fc9a0539b8f2e08d49cd530f875a4c3a97dd29525f5486e14e8eba9807300c3c3525fa4be1e329cdc797053a3b427d3cdc3289237444f28e41148e412481e94011362271c4f093fd148641a483192bd15e63a24525905d20ae35ac74590591ac22bdc825925b1b22487c9f7931b1f4d3cd67568f350f49300e7f08c029e6b3cd427954138e0a3e146678740a6c34cec80f50038efe1e8268ccd2709d213c46998d192005397e13c8e5f23564d842c085770afa1e2c3d0941320520cec3cf53618f3e4d848d5833b052240342bb939b0f154d869b0833b0f3d504e6fb8f55032202b49b680e721fd4d868d5936126e2504c0848785104203ec90d879f24263952a09d4130f3d39f68368e7d1bc641148e7933ca8531eec6fb5413a6c246ac19d9413285215f43c393711842486c72a911f85b630543cb521ba3564d8490d8d41223e15dc3c554298f0e4dc48d587bb0f0a0e1467a50bda1fa3d546fb54138afa37c290dcc692665397e3bf87a0a6c34d842be8e5ea6cb46ac7aa81869cbf46ac73a5361a6c20cec3cf5361a6c2397c287806f0f0e01d47f88784a6c346ac6224cf58a1e13a467a8c449cbf397c3cf514d80f641ea72fce5f0aee1e2a72fc57d2356397c7a8914d00f60cec88f91ab1ef64ccc9b0829126ca35046318e54a23f46ac17b8f7a9eaf084c7ab51ab85d21e7a6ebd3711b1e375a9c3d387015946f68de878ca5770d0407381e29bcf2c648368de725762c548d5911ea29305144f750398f0e336466e83ad25854bee97d9038a52b133494a4db1a1fa20a46f6525b95ee496a6d3c47122fa1e228ffc5130aee47fa94dc79d05a24a6a91fc7a11a1a344c68a877d247d49ce3d0877d0e523dfc9e787950c823de46928f22a88f))) (q (q (ReplayFast.packedGroup 6 0x14448aa926d1af21e543a0920b240a40bc36251559be21e2c8d58eb505ce0b947f691e5060a45526fecf010f3a1e0c0b08ccd03aa074c86885110b9611342298dfd0f0e1e546f891271ade51c41948def05ca3b247d091cd24e63c72a38c7871be214446bc9471206e47343a292cf264a34d48a14d6f889a1e1c3ce878302c233340ea81d321a214446c794371af235bc6cd93211d8d51363ce87830f3e058466681d503a64344288944d1eee177c3c384531be23a6c6c7806d286e1e1474f91410f2d3a6e3c390d11d361e14770943f27a13a6e6f8914125221e5c1538f3ea89b1e749ec87830f3e058466681d503a6434428885cb289a1e5474d91ab27221e2274dc79d0f3e3a7c72387971cca3a6c64d8e0721e239ec7ad53918b961e7466681d503a2074c8688f0923563ad4173901d1b1e3fb49c88e7b1d9a029c6ac81291cf602b494492d9277634f29c8d0d1199a46ac75a8fed1b1e3c2480e878303a64e4409580a6a72309e46d587a0a89b1e74a2691ab1d6a47c43c4544d8f3a0b4487893471c8e39eca2653d98f3e33340ea81d321a2144431f86410f2e1e543ce93d91bfa4e4474f943723e3363c7f691f09bfb1e743c18f770bbe1e1c22991f125363c248ed5391a1a244bc67f878b272250dc93653919b1e3fb48e953d98f3a1e248d5926c9d3f3a7c3cf4ccd999a1e72a37c6410f2933362388789235645f2887c27b221d333e6678ccc98871c0432087409cc748e43ca4d2f9a5e1d02a39ce2302563342a3bc5b30f41518ea3180dd1d8933f63628cfd0d8d518e6f8878b0ae637c43c5878d0a2e518ca3b94731fda398c62187951c1651bc3cf8ec50f3a37bc6bc93d909d24e446fe927d24121e1498194510efa1e82a39d47728de1e7c6f8878d28c61e743c585171bde35e49ec84e91b0a51cc26584c51bfa49f43c28ef7084e3fbc2ab4ef79dee37847644fefa8de1e7c6f8878d28ee3b14a31879d0f16145c6f78d7918861e546fe927d0f0a4f642749209272251cc26584c51cc63fbc671874f19d2350c95586f525e2515c9d586cd212243246598c931b9d3fbe6f8878b0f1a145ca3b94631f3e398ca37879f1d8a1e746f78d79188637f493e878527b213a490490371b0a4e44a3984cb098a3fbc6a192ab25e204140158187015e3e6491d83dd1daa325a7f7c7951a364ddc7f78e7b04f23d643be87a0988751bca3b879f1be21e34a31879d0f16145c6f78d79188637f493e90830f09310e3c694770f16518c3cf946f0f3a37c428b8def1d8a35e49c892b11f763eac1f2926d188531c61528c70a8ef1e2c3c694631be251dc7f68ec528de1e749c88dcb1e12145c7319285265633441f28373222a3eaaa3bc78b0f1a518ca378dcb28ee3c243ce8ec51be2145c6fe90370f3e4e447c187970c7e4a149dc8e2d19d6361c69b8d8526fa3bdc15282971a7a302c6078cd1232e51643c187951b17144c83a4d878f161e34762946f0f3e4e446e58f091f061e5c6f885170e461c5438e92a71caa361c73582a51f76362c81492b11dee39eca194e2d8f3a3c249428dfd0f2e18fc6f88e651f6e3fcc9048e2d1d9242943918e6b0082362c3c2827328ea3f3c93d4ceba8de1e7c6e58f091f061e743cb863f0f161e347629391277233ac81b94631be2145c76b8d371b0a3b2477b829f054a0a5c6c58d3d1cd635446058d0519a21e0ca2c4ed78f161e34762946f2722372c7848f830f2e18fc6f885170e461c5438e92a71dae385c6c38e6b21ba3eec65190291cf61b3269bcceb0f16421c7b38d211a6e385c67d8d091a1639aa69bcd3722514ee6675879f1be21e2c3c68517084e10a420d93b91cd63b549538f61210e3424690929ea8ef3c243ce8ec51be2145c6fe90371cc651dc9f187851be2145c6fe90830f2a4e447c187970c7e4a149958cd1204a435c73d8699261951de6f885171f3e37f43cf93e30f0a01040849476a7c737c428b8e631bfa4e44942947526574cac3c193e29bfb363c0378f9e9b97518c6f8878b0f1a145c86c878b0f1a518ca378dcb0f3e1e746f88517279637f4a3c90371d8a155c9c88c131d563c04735841b1b1a42946aa910b04e6394c7dd938698271e343cf93911be24f2c3cb863f0a2e399415282971a7a304c8ff83c1084e106c3c28e6b0212420c7ae81870f2a421c60b85e521cd47fe3cf8df127961e3428b8ef71f3202d46058187277239ac08092a923fe0534a324c139b0a01043c28c13030e040494294749827304c8cb87951af246a2a3ccdf128c61e2c3c6851728d151de7cc81869b9737c428b8dcb21b151d68f98cd0a8e735e49ec84eea8e3143c6bc84ee9f073e0c3cf4dcb8f3e0a9c6e54de19bc21e72731ce631f3d51be762879f067a1e72a36c51120e951ae9ef86cea8d315d4a33cfed0aad3fae7f68feaa8cb1e3c06e90b89bc3359c6f0546388e237c2981c02b00da1e2c6f88279275602c4814857507ae4c0aa30c9a71c8626a2a2fcd111a2e488a813caf3204d51766d28c471fce02baa2dce23005a42429c8c5a5272151660b08ebc9db70a9c76d54579ace443e3208794994f0ecc65351d18a1e4742885d10b0f39493666b924ca87311c46f850ad9b1e4c5271ec7a10f161e342d981cc9c23384471e523b854e48ea7d0c5191f414fc628893f09b3731546cd4cc5998a1e8297fd2ff0f11) (ReplayFast.packedGroup 6 0x1c843cb8723255a1c5c38f91bf1fa237c48a181c50ae61e2a741c33d0e421e5c39192ad1af20ba478487170e3e50c48df8fd11be23a0c97f87a10efa512c39487951efe3de413d93a11a4a457297fcfd12286071497f878a9d0711c46f84c4d8f0a4c9c94c82db0086079c3d08d4126b639746268d3d1d06003484d539b8f2e0b8c9cd4c478efa44fa6efcfed0afe3ad2624ce411892377a8f2c7391ed94ffe9ff91e51a7a39ec88782791aa238743674ec986d615fc25a53958afe37f2700c2e90f3d424e3c48f390f763ee28e8d1d10f1d43f687e90d10bbd3a4e19f8e389e9b377c6b889e0a43f487c69e527f867a1e72798c79d059237ea8fdd00d23f54f163c685170b6639aa6d5c9c91f1250926d2d36d013236943cf833d0f124db48df8787076639ec3d0877d1b5536963c484710f3e0cf473d8da50ae64f1478483051de6498a9e2c79f1c123a943d04da58f3e0cf4a1b8e091d4a1e826dac785008e40ec6da8da518ce4f12a39c52124c551d631d86991d4940be2748d1d1cc1430e288850f2185366697a8796a8ab1df4a2a516583ce36d296dcfed1be21e1c6c783b725b546fe06e8ccca4c7498c3c453418f064d0290cce7b215932562328d88a0c33a246dd94491a8a37246bb89e51c8229346e989c913c24ff4524905320ae35ac7e290591ac2417c7e58a4520aa40f4a008af72096496c8199061208f374c82f8fcb20ca411c7c48a54999b33340f14fe79cba426c6278fe6a7671e3c0b090bea74f4db49d393b30f0e1a6464a4f439e861e2c2d587a099c34cec3ce50ada576443c36252bb86824aec0738ccda7b242da8ddce652375334e31c8cd30e854ca629193289ae73c046b94c87a02e1e9425f8c8707e94f0e9838d3d254a350268cc4b51a3212fa892c5611e16449418d93c2a24b44943c55339896a12fc6939338a7b34f6466681d103a64344288879f215a1c7c38b8ce11e121e748d58def1d6a1e246fe941f1b1e47cc7118785014e420c1828795242e48648df4ce18f3a1e7c0ea90ad0e4642d48688c450a2235e43c38f77225e1e2c6709165089a1e0c390879722a60a4c1508e650e2e1c7c9ec8ccd03a2074c6cc878927d640bc3c29475250a51cc798927f1e9951d63c48fed06ce4cbc7a587a09b3343443c38f77089a471c897878b21a24a1483d8d9928ea3a4c8968784a15b4f6466681d503a6434428891cd0f0642b4849879d1c023ddc2ef878708a601bc9429475272938060ea8783215a1e748498ccd239a1e7c9ec81d321a2172c96c878d1c021e1c037928528e63b2480f8c4707e23b72700c1d50f0642b49f8879d21261e7c9ec8ccd03a643448178e01225e33fc3c582f9225a1e1480691f2a25b44bc3c582f705f21e848968cff260e37549b24e019d3e42d43cb815318294c962d887a099a7334c3644c47988e4c92849d0ad03aa1e7494281d50f0642b49f8879d0f1233348e6879f27b2074c8688511203e12f464090930f0a380495b879528e609ec6fd93231b2631443cb8e9f21f61e1c6309088a1f71e7c22693eb21f5424e3ce90930a224f648688ccd097a407c6408cd103aa1e0c85693f11f761e743c491cd0f3e07440e9928906e2451c2298fed0f2a4ebc7cf8cc90ab64b643c5878d05f23d1c3d085b11e6a31c4993827b21553cd63d093a30f2e320c79a8f4b0e5648a2944c51127b2434466684bd03aa42b43cf92891f3e310c036807700c61e1c2268f772746156c96c87970f161e3474f903f289d310e3ce878303a614448418c430f294a263ce878303a614446c7908318861e52849d0d1199a1e0c0ea81d3212609eca368794a15b1e0c66691cd27b207540e990d11e1242b48538dfd1b1e1e7494494751c7e1e12944c79d1e121c1438092890f2a465c84187851d3a1e1c7648c3f24ee518a856d1ab0f39334686881d303aa33349ec879f239a33443ce8279215a436c3ca83732226388c05394371d5240a286dd0d103a6075466693d90f3e473466885110f3a09e485684bd1902436c3c490931e1243c49588edf0f0a00cc9e890fb05360a449d8916aa1f7144472a815309d233043c18f77282645947564ea984f207540e98e270f064d4c7904edf8f3e47346688279215a144495b91f328e64c8c6288e2702a613a47f88edf1d521e1c7238c6198c243ea713cf5f1c4e45aa86dd0d103a6075466693d90f3e4734668879d04f242b428891ab21e24ac4a3982cd0592436c03780750f0e1e147f892b702a63d7c8fb50db999a47343cf81d503a614448f9943d014e1e141f493d121b63aac95a815318ea13a46a080ff1fc54f463c3829f27a1424e6fe90a71b1e51cc05350ada6764f4c8d58dfd215a3ad2668ccd121261e743ca936104f24f4c8d58dfd1d6a363c84187851d3a3c343c3502fa50a334276fc29d1c0e3b7a6fec7891fda429aa26ce65084a3cfc274543b8f0650ea9ecd3d90f061e7c66681d503a2074c868944d1bfa4ebc8978cff225a1e2c817878722aa363c7639437207d40be0ea81d10f06074c8688dfd275e44bc3c5912d0f3a333481791ab1bde3ad41728789205a3d0c1828da2a05f33340b08c150f2e07540e8878303a643446fe93af0a2240baa1dc723188a4a84362502fa25e1e2c936903f0f2a1e8494091530e821d14902902f287545563ce8161199a07540e881d321a2)) (q (ReplayFast.packedGroup 6 0x4e5c3ce5345a68a1e7271dc1e705be043c71d51cb8e0a472c7c253459af243fc22385130bbe4d14970878ca68b35e422390ff0a26177c9a28fed25763e6c9428471182a1e5c8ad83f106d61e147e88fa5213e026c74f912f0f421e2c7e18f3b1b3e44b4776515b9af23fb47cd84711fa243fc2238fad0982456c62c83f4a2b73fb487f87d90ac61e2c08b915a9f4b35e428893d91cad3f0e6bc8447268a4aec23890ff0a26177c2d785b11e123fb43ce833d1f8639948a98fa507060e0483a879524da37eca098c869f8750c46bc8447268a43fc28985df0b4e1e349ec8fc30f164bac23885af0b623fb49a183830702039ca288f4b0f2a4a6c6434da5871a35e27eac7891ea242d4954908f035a438a95dc50f2575434673d8f091f7640a295dcd79257643447bb52bb8b9a171c95d879ca15b0cfc0738ccca5774aec2e5912f0f1642b47ea4c658672509c9094fd58f1246ac19e8fd118da4b843c6816524be3f5295dc79d1fa24aec9708c650b963694856878b067a47c43cb84711fa23c1c9d3870521a24f647048cd320521e8499285af27f21e543208e4524cd4fe66bc878d067a33343cb870505a24fe425e84b5190241bc1e08ed11c6e3c046ba936321b141bea18932e9da335e47dd87a10f2e363c7f683b3078e0f0470e92410f0a03948158f6d0c8a011c0f380ab0e5e3b4487a819d20de0a846bf4c659b4a1e2c19e91f10f2e11c47e88f07274e1c148688c65060637bc6d18eeb0242449425e4da58b561e828f8d3a70e0a364a6cecd7928621a6431f900a9e0f4e9c38285130f063c1a9d3c79d1af250c49d38d9d21a247c42898f771fa21e0c19e8da523c24f6477390f125b23c248d582e505ce1e3474e87890f0a0f1c3d085ab0f160bdc60d84712856497c9bf903b218a406c0ab53a79af20cf486885131eee3f4466687830e460b8c3cb93a70f4136766d2833d21e23c248d58d9ca3e343448f8879c9b4b1e0c6d24d7d81ce33326d2d1e10f3a42b66bc90d10a26177c7e88e7b067a09e466693410f2e0b8c8568e65256a443c6d250ada1a2144c2ef8e7b1fa242b28f0c44d1af137aea188d791b1e40346f590d49fab3f548f08d7ca79b145c6fb51f19af24aec7e885131eed50768d581869fab3f543c45333a3564cca8dfc5e10e3a431a7ead1ab1fa946666bc8cdd19be39faa0fc5751bf947ce3be8eb6a3b750c44a24d79a8621e1aa1cc5ab0f414ab63c192ac9d8b00b405554318f3e1e74a188ec49b9f347c6e74d678f3a09ec8a25023838a333261ac33d186630d417392a29b1311ac6c44ddf8efa1e827c9cf9328a94a0e3be87489db71c049ad532783ce426a6f8c77d20614ab622994509c57363c7f680ac9f27354c7c950739a2e34443c590731c5637d2a18c33d0f4250c4956877d1be209ec83a87949be337c49938edb25063fb46ef8471286d377e76d92830afe37c276dcedb1a2e377c06e833d0f421df49569431204641d43ca8d670f0a50e499382e91e1235e48ed91f3283d3b6e6ef932705d23c2419e87a10efa4ab4a1880dd227e3fe43cb8edb283651546bc9198a047377c06e90230f0a0cf48df87a10efa50c4956941d1dce50e49938f091be235e4a1b8def23b647c49e692910f2a1e2ca2c86411c92146489e5283a64e0c9c1948f0128720ba4784833d237e1e843be92ad286203746f890750f2a359c3c292830e521c9c7108d851fea473427987972172311c8688cbd1bdd38867e88e21228607140d8878b230e3ca2941c33d0e924a0c7744e218efa41d43ca8d111c421bf47fc925d0f2d35e66bc80dd067a434485c9439264e0b9c8df87a10efa4ab4a188df10ae61e2c0e2878d2402054c79e82971db6475c9ad8705226135e65f2833d237e2f6c67380dd21a242e455a943912264c9c8b082e905ce0b9478487a10efa473c95694311be234446878d0d1c921e546b387851af226fc2b98ff9244a1e2c76d9353218e07148a2941b172e17cc3c6943502a632ac6b8946113de44cc4a392e49af303746f891f1274200dc6bc934d0151377e6f8857f1be23fb49938471286d4c9e956833d28621e849938e471db64d6c38290f0a64f4c9c6ef9439067a1e843be92ad286203746f890210e0a38349ad8d930f2a3b6c3cb85731ace395417193db0f161e1481f91d71fe2366a993cddf067a46fc3d0877d255a50c406e8df1204240a4382941d1c1a364c7d691f50f2a1e5c99193db033245ac99394629bbf0cf46ef8e831c8d377e19e92ad0f4250c476d935b0e0a43c2741cdf1067a46fc3d0877d0afe50c47808e831bbe4a643cb8d930e0a43c26efc33d0f421a94351877d255a50c46f88ddf204231b4382941d1c1a318c6c98f071f5a47d495b87950f2e3c4c9ed8c4d0f19377e19e90289d071e843be8fe9205135e66f88827287242a2956c33d0e421e5c1538f3f0e464ab46bc82e91e121c5c38f9431237e3f4406e8df11d06377c78e9143038a06c43c5920301aa146402193010f09377e3d0877d28961ca43ca8f7f1ef209ec9d084711bbe4c549f04e83867a46fc3d0877d1d061c843cb82a71e7e1c8c9568d7905d23c2438f94311fa203746f88d8f00da1e1423f92ff28961ca491f8d290f2a3dfc7bc878b04f64e8469293e1038a3c8c76183ef1c461e3493186b30d62353c89d8c5f278e41e297fce83067a) (ReplayFast.packedGroup 6 0x15242a3879f23fa3edc39184e90a22143c71c4eaba4ba3ca466493930a92151c75591fd0f3e3edc39184e90a22143c71c4eab9e5249747848eab04c240a2755c79f224a1e5c794925d1e124e4ca2c8cb70a9246ec75582db05be1c8c72287851b0a40d498e87950a1619043a0531d8f2e4c7413a823503ce0c6470782c9278549766648f2927261504a2c8ff50a924974875879f1f6e1c8c7328eab1e024e8c3cb8f090a7631ac35886410f2a4b3c7a98d350a8e0b6c16f8f0f1c8a1e146c287a1278a4dec3c5928b1ace3d9269accc91e524e4c2a094591fea152492e90eb0f3e3edc391854727461e5c784853b1cca3aac7808c6b0d6219043ca92cf1ea60b7c7878e450f0a4dec887914f05924e2a967cfe9256131ae9c9854924ba43ac2a0945927461e5c3cf8f291f6e0b6c16f87231cca3aac7808ce51992151c635850b1e1213bc3a08745259e34d468d93dd206a34ac6a18d531a821e8417b876f194931ae3638e7b27a6142c3a0525d9e52332492e912d0f3e3edc3918ee4a4bb4e4ca2c925d19c61b14322854927461e5c794879f1e123a7c70c878523fa3614635879503ce38ec8e3910f1e624a2c9e980ff0a163504a1a8c7921e9383e3cb82931c1d32be6408caea4bb3c242a493930a8251643cf93a30f2e3ca474f925d1cf631b4878902927a6320c70c878523fa361429d8547238e33b408782df1ab60b3c63387952132142c7d64ceda38e3fd43c291fd18363a748a7878d1f364b0c85e8ced25ce3fa47a984b519863e1c25e525da7261524794854128b2151c36293a30f2e320c78491fd18363a747ac910f0f2a4f4c8148fcf1f76142c25a8cc3097a32046578f78a29f0c748a78d409e534e4c2a093970f3d3fd63c7850f1bd933262a4939328b2332470c91fd224a1e5c27184e71c6e41d43ca4cc9a72615043cf8f09272e3662665c33d0f3932be3d0872b20ee32bc6588e329987322466984b5097a324c6408cae9f0f129c6408cd30f4a3e1c661849319961e2c87181651efe3682657ccaf19921e929c6d38d1f5538868c99106a27b1e0c3c7510b8f3a09a48858d3ca8b31df43d052918e46137c7db91fca1bf1e2c60d8e9d1d5a3e1c86f4f718f123d446fb814f0f763fc43c2522da45a429a830ce450f0935e68479428a89b51346bc51dba3b64182823d1db208d51d6a3a8d78993f35e48ed8c9e9b57476c6d55431a8623dc2819d1db2065406e1c28d78a26744cc6bc500fa01e35e2865d0cb1af136bea188daea65f50c49975001a3b64002862d4311ee148469088d78a327464c6bc4ef99df235e2987d30f1af1447e88f8d78a07350c481c5367a6ce35e26d8d4311b6138467088d78994f329c6bc4c03a862300a85ed431217946f68de8d78a22f476c88b4e51a862394299ed1db267a35e27d3cd7923b63e9a972d1db25c94dfe9bf8d78a2f745ec6bc52d5a8624b52a12d1db284937268ed8dc8a893476ca244c2fa3b630ba9a4d3491af13dde7bb8d78992f325c6bc53a3a8624e8a9d2d3a51af14ed6a1893b49ee73dcc6bc533fa8624cfa750cea11af14d769ae8d78a71f4e3c6bc5381a70235e29bad43126e9305660a8d78a65b4cb46bc5301a60235e2988d43126214b7696e8d78a30f461c6bc531ba63635e292bd43124ad466ea18919a9a8f351c6bc52cda59a35e274bce971af14b0ea1892c2a36346c46bc50b1a86242c28ead1d51af1493e9278d78a38b50c48e24d07a862341a932d43124c947668ec8d78a4d749ac6bc4f1fa8623c7a8c4d1891af146d68da8d78a2e750c48b95183a30635e295cd1db2571374e8ed8dd29f8f476c7e35071a0e235e27f8cff11af1402ea18900aa03340646bc4fe19fc235e2a15cd471af13cbe7978d789d9750c47654eb79d6e35e2753cea71af13afea188ebe9d5f50c47574eb19d6235e2756cead1af13a1ea188e869cff39fc6bc4e599cb235e2739d4311ce539c6a188e709cd339a46bc4e6da86239b260dc3831af13a761c08d78a1d750c48754e359c6a35e286ad43121a947862258d78a24b0e346bc4eeb8d2e35e26d1c6931af13b4634c8d78a0df0e1c6bc4e45870a35e29fcc4251af14c961e38d78a74f11046bc4f07902e35e28f8c4491af13d2e2268d78a8a310846bc5343888e35e2975c8131af1321e1d98d78a8270eb46bc4fc3876235e284fc3b71af13e961e08d78a2b7100c6bc4f9b87f235e2970c4131af1362e20c8d78a25b10746bc52ad882a35e299ac4071af14d3e1ff8d789e1f50c478750b3a86242ca8fed4312161514e6bc83bb075a514c9874d699af2040c0808d690f0930266048788a60b35e49b693049b3335e473286991b313866a188e189caf50c485850459af21e5c3909044a68b4aec85f51f3a3e635e29a0cd790e420e342745009a86240246bc53cda11e4f328e4cd791b0a0e348e44ddd9bba35c482f509986da388c84c51d19af247446bc93411cf643fc9a28789088e144c2ef8f371cae19e43ce879523563f3c8fe8ccd21fe0fc49a791689caf1e7419e879ea6831e746bc943126824d143c491ab0f3e43fc22385131cae177c19e8f37256a42d48568e65266a4ab43c28795225a4ac29a0cd79268a1e248d5879f21fe111c39185131cae177c95d833d1e6e3fc485687852682362c3cb87951d3e44b495853458f3e35e49a290ff088e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38d466b91370f1a29ec99a92cb1e9a415c86a8a471ad64bac824904b122640f49228d4528025094821906b23b9365e32091f2983b15cc60e5343a6da4d0c85c4c1d88e2307423885171d2a3f4473581b30f3e43f485c936d1c921e5c74f8f091b2d3076780879f21fa42e49b68e490f2e320c6cb8e9e9977145c65d93689d2b43f485f50bb8f3a0ba485d4ce19476332451c4fad8b2643aa8b6c4bf22da3eb2a34c51908d651a29e5c79f27961e84285879d06823114670935326b539e68b684be9d9311e47644cff84f21e72977c2790f3946ae9278dbb289249144898d451b9229ec6b88a3920c640cc4df91631c5e50943c289c91d2e29548b34e07853a381c3cb8d398e423b9265dccc90aad44466c78fed014d429e3c48471214e41c48884e8d8a22143c0eb4c0d982e3034746511ba84209e40738eee9fb32094275509fa13e3f646c78fed1b51412e825911b19762bd269dcfe11e1d514e8f894529a574ddc71192bb097d3e5e6c78075222f418478751e3a3c649143c54dc79b1e371c80c84e8a4f3053c6d45313a62649e2965d125180536066c092caa67329540ca8a52a2a344948a84ddda1fa1e3a75ad03d209e29f4834906b14854536053914d01513cde38287011e6d3c464d489a728c23c42724d1251da242ca65cc279015942563be87a09b9f1e548488dcf21294a167e88f78a43348643ce879f067a0ba49424def806600c425f5219a1fa1e3a8b6d16d0f3d4aee3cf916d8dfa45b2693cf0905d241c28b6d16d0f42349c95d878e9a4f1e84382879d1a4e129425192191e120ba46cf87891f4a37bc3c28cb90e023c743ca8ff904f64e2a90cc79d067a4a1295dc781257545b63d08d2722da1e7425489bf094a128c253870513de43f4744878f156a3f1419e9219224a2c9c7248f0905d23ad48b08def05ca41c480e87891b164c945258ddd2672492c489892d226e417488b8dbb20a24134a248d611ad626c44e389e127fa290c834904f28022bdc8258f9709de44e46958d3b1a7229f45899063257a2f948d59043172e09e48568e1d1dce3f4497751ab97b6339a7cbccb91e3939263ce90fd0f1e0cf494251f99a7a4c1c8fc5219894a128c25384a91a3143b63d08f79107643b2925cf89249530569b69022a4bb145c92e94689fd73fac3c45363a39e1e8289bd1370f4135a66c78fa51ad24602801d0030f3932763c68fe11a7e327486a524ba4961e2a6eeca550ac2294a835d06b1bb938be0158f4ea86f509482f511f80ea04149e58186a5f31e2c18e831f25f147463c4847f1f4a429a9cbc4f10b1a3c3a79bc79503ce00b411a82771d81448e89184d4a1fb1e743c1879f1feb3d2c801878908e24aec801878921fe3fd428790fd1e6e4e5c66680db01ca474439184e9224a1e5c16f84ef24d61e1488f8f09064e50dc6f78e2f27f24d8c3c68c1524324bec0a0813d1c923e5a88fd1d12576143c39184e9224a1e5c16f911f23561e2c801878924d61e1487e8f3721fe4e5c74f8cff284239e43c687a11d2a0be417b8f051a82354c0ba90311cce1e5460e91c89d2b143c74a4e798a1e39e487e51ab8a1e43f42d587a0982b1e341728def285e4d8a8e8d0030f1211c495d850f21fa3cdc8e890030f1243fc7fa9397182a1e5c8d58f9f21b237bc6c78fa50f0a5044897878b28423edc90c80ab27a64dda897c50f225e43f2a10c08d2841504667f9410a357143c87e91ab25b21e32a10d07b1e0a09cc1509420a3574aec60a87970a1e43f487f939723563894a1c912f283550e683d94390f1538961508e24a837400c3c490ff23a24aec28790fd1e6e30543cb93290b0e46aca0d87a1063a489c3c593971de6399c9408e5505ca50dc1828f431b1e357a940d1d120061e249f592810f0a1e547828c4184f63b12a0dd2270f164e5c85a941b1dc63c2417282e727d6310494b907b1a7a1e141828e671e4a357e0558e231abd46ae67f829328354aee87f92bb1e963fd2801c50f20061e7c7a590ff272d400e8018f4b0f0643f48d587a10b5e16c478b8705254218e497390ff22fa12f4a1d901f190239946cc8ead22a613a2a1dcf17200646ac3d087831e961e7c38292a121fe19043ca82cd0592364c3cb9383287643f42d5878b1eaa47448e38c211bee40ac6a080ab1c9e41ea950cf4b0f064a8487e4f17a87646ac87852a18e821d0c391876f25421b22a1dd0030f063d2c3d090fd235639ec13d910f0f2a1b1ca1d8f16a0071e7c80191ab22f9400e80187851eee3cdc856833b266609e472f91ab0a264cec9b091911db2388c1b6879519ea326c3cb913d26da50f49f2807b0e461c7438a8e171ebe389c9c2513d9cbe44f46f653e58a26172431f874099370cec9494cf59c8a33d2801cf771e6e42b419d933304f2397c8d580750a0e4d84a1e90031bd93dde2878e5f1eed4cce3c1850f23561e7c19d933319364b9c3cb93e50e4632da610d1ab184238643c280ff25be5072637cd850f2a029405080a31d82396c8e4909b18de31a46118d40999333243ce525d99921e72833cf0923fa36648338fb69d573c246418ff30f2e44948fe52f78f1a4cd497b4cc999923aac92e8f2927261504a2c8ff50a76151c13c93d3206a42b43cf50359c8a1e14751827901ce3f4481a850b26ed40d67dd80a7016206643ec8faa999349747948cc92726) (ReplayFast.packedGroup 6 0x420c3ce4e4d805a393491c508399be335c89b8d592236420c5cb93a722554dae7f68d8f0f421e7c72b8cdb19be38d46ac8cd705c61e749b58e2527fd4b2e68587a10eca3f443cf933519b6337c71a87892346449486a8d8f1bee0ba43ce4d0b8f3e342c87e878e9a17342c6be8d0b1d4e336c66f92cb2166363ca1852cb9a163a9c9658cdb19be38d470c8784a16742cc3ce8d591cae508462087951a163a9c96592d50efa1e82965c79d1ab2335c66d8cdf0f120ba4753903f201a3ee4965878c9a171e7c685833d0f39342e87e878ea16743f43c790b319961e7a859ce010f1a43f485992529c034cd470050b3a6da42cc68587a0a16743f43c7936d19b6337c66b92cb21653d9e666878e9e170664785506f99b6337c71a933520de3e9486a4d0b99b6337c71a8cd70c7e490272bce571a16336c66f8e351ecd42ce3c680e720454ef63c482e9212540ce4df9032a2c7271c4e489bf22c6509272bce57224a336c66f8e35277a1e2485990d525d63e943c2936d0e4218fc8228d590a161e843be935b1a06182473d8e62a77b449466d8cdf1c6a1e7c9de8dd721a94ef687e878f19ae336c66f908f02ca1e3496587a125ee4e6419e879c9baf44946eb93bd0f421c84285877d09e6131489f53bd8f3e43f46c793e71bae449466d8cdf1c6a1e349de936d21654ef689293bd0a22053c39084e89caf43f472b4e01a24a336c66f8e3519ae38049654e579cae1e243c79149224a336c66f8e351ab2335c07392530f1a4b2c6f590d524f24e6485c814f1b521e843b291a2a4f32c9489a8ab50f1e45243c480e724a629ec51d8e8b24f21e346b88e89149641646b0924d1b7651249228cdb19be335c96592eb122635146e48d7713ca3904523905320ae35ac825911d226e35648009389207a206c239940122a21e1492d8e2f276e2c744df879515f63764819930920c62bc495e8b051ed54e265929135156a1e3c8a4878901ce494c53d8a3b1d1649e43c68d711d12292c82c8d61249a36eca24924519b6337c66b92cb25d6244c6a28dc91aee27947208a4720a6415c6b5904b223a35649c491251c6a37ac89b9001207a500492d8b1d1bb2411c6dc879515fa474c8cb8277137e41ec8199063257a409c58c906d180a37045cd8fc91bc62c545808aed15ca080473b879e9b73178c3c7914901ce494c3c68cdb19be335c9658e350d824112823cb25226a2ad43c791490f12039c9298a7b147649e43c68d711d12292c9268dbb289249144898d451b9235dc4f28e41148e414c82b8d6b200240f4a00925b163a376474590591ac2412c88e8d592712335c8928cdb19be38d46f591370f0a38bc9db89bf0f2a2bec8199063257a409c58c906d180a37045cd8fc91bc62c546b18b0120b62bb48239309263236e470f8e4b0026430c056818b1b51395e8928cdb19be38d46ac90b321aa4db46c78fed1f4a1e14717847119fe029c711802d0f2a2bec87f878f156a4f2c8a48e5720461e34592913524f249346dd944926da35643c28e2f137e37447b78913248a35146e489c713ce39045268a39148e414c6b89001209a35ac819904f2802496c58e8dd91f8a41446b0904b1b22449474c8cdf19ae44dc53d91ab257a409c58c906d23c24e9c6028dc117363f246f18b151ac62c0482d8aed208e2b9c57293091b7e36e42fd86031c3e4ba428287251f620d346a14e579cae47743c650ff88e2143c87f916ca4f3336c66f8e35224a49e48608f4b2165430666d8cdf1c6a342c7b35279a4f227bc8ee878d1caf336c66f8e351cae342c7b3d1250e4218fc7b34e578f1e449466d8cdf1c6a4c5c929879f1e570cf43ce51dd8f1e47740e2878f266a47747e887a10eca43dc26d92f70a3e311a8eec78f19b6337c66b92cb26da33349b5879ca4f32c9493c90fd156a477452a8f2b134e43f43c78e5726da1e248928cdb19be38d4860879f05d21e72700d2eb21a943064f790c11b1e435499a878d1e72053c9de50c193de37dc73a8189029e43028eec789224a27bc66d8cdf1c6a356466b878f1cae4db48f891dd288238043c68deb1f22053c63f4f919b52064c63f879f015a14447c88ef11b2538063c489ef277a053c79c8e010f39395e3c489ef224a336c66f8e3519ae395c9658d8f0f1a05940e28e6d1b5205248835149867e1e7a8eec78f21723334929814f031e1e346d493351b1e435293cc789172e49e436186c11e961e3c390850b0e821c143cf8cef1e670ba43ce5279972e449466d8cdf1c6a335c72b92cb1b1e1e3487e878913de059493c8f329e573cac51d8789224a27bc66d8cdf1c6a47740b291491cae427c62451498f1227bc51d8f2b23ba05948928cdb19be38d466b936d189243f4975878f277a43540e29149266a3882795ccdb19be335c4df8f2b0f1a4b2c9b689ef21fa1e3c0b08c7e9e5727bc3c489bf1ab2336c66f8f2b1b1e43149b690cb232a40343c284731d424534134879ca19743f4865910d0f1d312651d924d1b76512494e89b1138e279c9fa8a4b1d1641748288d6123ba31245239049209a35ac825918513c21e240b29125226a336c66f8e3519ae44dc6ac8913248a3514a12940b1d6a290ca00906920864af48318a7d259637ac9b68da9029e43f463f51dda49a36eca24929d1362271c4f393f514963a2c82e90511ac2449489a8cdb19be)) (q (ReplayFast.packedGroup 6 0x4c647be8dc927be35dc4f38f4d22ce291c95e9049207a500482b8be519cd415e6708f0920ad35ae2b98cbaa0af476c57989ef1d12292c82e90571ad6496c7be8e8b20b2358482587a1239e1e749f7924320b641947e58dfb05a20b344df8f11286d3b4e3cb829d1da5328665092b0999b333492c5363a6c651127c5c2f31f154f162ca85211b61358e83d8d63187549be9c587849bcf4d2c801522da45a1e22934c7890efa50b471e926920474c9464390231f5d50262d9940898772c9c3cb8c33187646e46f353578f121c5c9ab8f1c992712f425a8c931902467a8b7d1991c3a45bc8688e32a14744943cb519b9e5a1b143648ce30d3e3aba92bd2571e0e466a64bc78d0b66325a9efcdc922c5352692c80e5007e058c6a451dba1fa2ad292cd0fd0f1d44de9928c87226d3f1e7e3925923b54396872878a9d7f3f8475f4e3d9d9a365a6bdcd8f1fda02ba6d6cdad1af638f29acd3590f3d329e66e8ca6a09b41346b5502ba056429a9c5d38b27bd3f667ec84f09c233b443cb535d8bda4d7283cceeb20f13e763c28d3d260e3e729d4cf230d8e3adc39487270ed64ea436387410ede14447de8e10a84f1e5ca1382932145430e24d84930f493f9e0f38fe6a8cf11c4a335061a11e163483050239e0e48d27dfd3530e85467e7cd915b0f42467c7584cc7a37a43aa648c33f21fa058471c534b9c8a1c7c9a550039c8a400a658ce33196232446634e359fda4cfa7d1d2451f461e2a866d0cd0f11400e730846d1c623c742764e019c024c3c8014e519c8a11cc2794e93a1fa3a4c3c752ef9c8a466a685ced12781400e89293b4a063512c78e90309b9b0a4c7b98dcca843022406d80a89a4f349c87e878e9a4f1e74693942126da400c68587971ab2335c66d8cdf0f424bbc0738da31ca21df43cf8e351b1e50b43c28fbf0f294bbe693942126da400c66b8cdb19be3fb472850ff8afe3e7aa16ccd719be368ca16507d854241eaa10cd27266a400c6ac8da31fea38d43c28e4d0f2a1e7ca10877d0f4150868018d27266a368c7fa879d1c6a1e146ac8d0b0f2e5084777826904e634f483e8f05015e00ac87f878f067a494c9778e7b19ae336c66f90230a12430c7e887a125ee4b143b2916f24de4f1428f93291f7643dc9d38eb309961364960907f1a9a126c297930aa0471c048018d27266a368c7fa879d1c6a1e146ac8d0b0f2e5084777826904e634f483e8f05015e00ac238920709761e748018d27266a368c7fa8e350f0a3564685879728423bbc13482731a7a41f478280af005643fc3c7833d25de39ec66b8cdf204633343d08fd10eca38748b7926f25ee38cc87b93a723c24ca47dd92c109363aca71acfa51c69477e15090409a4f349c3ce4c779cb631dc8ef4ff59fda47c48754d278f1a349c7fa8ddd1f793fd687e878e9a4f349ca208ddd0f1e3fd43cf4ddd867a1e7a693c78d1a4e1e7c18e8ddd27b2494c9b690032326368c70c878519ae337c3d08e1d1a161e5c6ac9421277a31043be926698834db48018da31c321e1468587971ab2335c66f879503ce4904322900f188240fc782500fa6da38647f68c6f267d4ef63cf8ddd27b21e34929936d2006464c6d18e190f0a356468587972842349c3d08cd719be0ca419393bd0f2a403c7f6933f202249029decddd27b21e34929936d2326368c66b8cdf0f4238743be9266a01f1e546208d8f2482403c8fe51939bba1e343cf81c5215939be0838e6e9a4f1e7c68587971bba1e3474f8d5905ce3c249ec925326da07148018cdf19ae11c46938d7d20f6368c70c87852326363c62087950c8249043d051938f1a335c66d90eb26e6464a801c79f0f3a1e2480190fd0f1e342c3cb8d59067a0ba49de878d266a1e843b29451211e46948d184c51fa24e642858e57238a1e147a08169256a34f27a0c0831be20a847a08794a8a34184732915328a14ad63ce8789277a1e3487e878f067a33349b68e570f0a01d43c490fd0f1e1e7419e82f905d24ad49588794a56b1e2487e878f0f3a0cf49de878d0f421d94666936d05d237dc84791c5266a4694262850b1be147163c693350e46471473292b4a3df47bc6a653bd8f3a1e2417490fd0f1e0cf49de90231f721e149b68d8f1c8a3ce468091fc9e731e2487e878f0f3a0cf41748f391f72408c9b69116a327464c77150618f1237dc7a88d8f0f76418486a54518f1237dc7a89371222e4db4a2893f29caf4cd46d18ecaa22f363c3dd9116a007400c3c78e570f3a0cf43cf513598fa34847e95003a0061e228d0ceb9233a468483b4e579cae1e7271ace451a99395e3c48e5705d21e7a72bcd0b0f2e35643cf82e31c4a3d2481f8d3c9f7f50846204fbda1fa071485f4d4da66a435265cc79d1e1632e26d9c1992051342e6858bc70f4236cc6a68fbd17b62f947df4d0b8f421df46858e57038a43f43c74e579cae43f43c74e578f1a4cd472b8cdb19be38d43d08765226a188c34f90d2a26b1e3499a8cdb19be38d489a912521a944d689291350f3e43f455a8a7b1a163f4466d8cd70f1a1e843b292cb192e29549268dbb28923fb448992451a8a37246bb916313ce4fd47a68a4d20ba415c6b593351cd614e451c8a47209240f4a00925b163a3a2c88c8d612096364429a8d8f20de1e1487b8e5719be38d4601931726d627bc27484c30992459c64c92bd15e6) (ReplayFast.packedGroup 6 0x3cae79592589ac309cc3ce4feb84f61e726e6c2a11b993dc62888f70a3f347e43c451fba3f61e22695c02b1a553ebea168faea4ab49543c44e299c521e22947d28f0f113af675e879c9f170a847c554678afe519a6b4d3a51ad1497692e8feaa39339148e4519999b246629cad3950f11352e9d38d4aa1ff43fc3c452bb903e4aea828d1db20a2358282cd1db20b235827e6d1db1f9a358288cd1db223235826e1cdc3289136ee6dd9448a09b476c8265379a3b64de2a0bd1db282d500e8ed94029d7b43f475e4d39a24a34e297dc7010c8242029cbcfa51c8a4c049a58f0f1fb24ca49cb92fb1cb2440a71ece3d0efa50b2767cd8f1fda02aaa03ce7b19fe1b3285ec64126ce42f2714c4710ae638a288dcf090a16325c3918721196e1e5a9f4c50b188a49649a9935aa5673914959539fa4b239143c291250f2e1e8467f93cb18da1e746c28c970e461c7c38b90d122b21e7c9cf8d5327d21e2c2bf911b18be0c6ca038ece992f33fc87887050f4249649a9935aa1ff3fb487f4cdb99b6335c6938c970f155026a048d42a50b4a1452a50d19d721e743cf877d21a2496419e827926a64f4c79150d18efa43443ca850b2061434675c879d21a209ec9afd25917b64c947758ce31aaa3354784879d0f3e0cf49588fbb172e1df48e78be526be4f4c7e782cd1e4626fc31f863908e2142c92587970e921c5c8ac878b19ce3dcc3c68ce1122647c499f8ff50afe3aac6494f73a1fa4964391879d0f3e0cf4784925326da3a7c72a86cb1c323dcc80490eb063e139c63d4ce1a3b6338499e89ef09ce4a9c8db90b0a1a3496475c877d1e121e743cf833d2562434470e8eff221e3994723510fa4b23ae43be8f090f3a1e7c19e92b121a2387477f910f27a63c8c31f8e9f0f2d45b6238916ca21f39ec70e910f0d9d434675c90d119521df47a24ca999524db474790d119b245ec3cb879f1d72354466e879d1e1241041498e810f1a148467793811b0a512c3ca827b03ce4f4c94190810e463c6a8bdd0fd19921e14722847f19de1e34929928f0f1533be6438cdf19ba336473850418f3a41049b6879d04d240a462891f11ddd410669e82a104e64102947ccd90ae64662868d2591d1e32a49b68e8ca50b066c5294e8fa4b21e7419e879e995349643ce8ca9067a1e7a654c79d0a1632a43be903104f61e52654cca91d723c2481493d30a163994840877d0d621d2477f87231d1d32a66548fbb0f3a3c24942902921a209e43ce910f1d494a1692c879d067a1e7a654cc8721d632a4664928521ff11c487f52858f3e4964643879d067a3aac7848eb90efa4a149478cef188a4d4c382874ca51f49645ed879d190e336466e92c30f1a337c73991250f2e0cf4755928f1d721df494291cf122643ac6548e190f0a45ec66486c51eb2443c9c592e70f2a11c44df82cd1f0a3e7c9258df90e46139c5f28e250ae64b94673528fa4b20cf475c877d1cf64f4c9478f22a50b49649428f52a6a3496407393511c5546368ed918ca69f4d3c8804e719ce23c1c69d4e339fb213a465e8f1c9e4f3c9c86a5443821e510a936c0ff02ce4f9a861c9a92186269a644d3a30f2e1e7c6448e651ee646ec14987f305424fac8758f7d18f6452c3c54c898f3e322478493a30f2e49b43919404a4db2f6c92c91db17ca339c7848cc91f3e1df46d18ce524da142c4df91e30f3a4ac47dd93a30f2e079c4f791cf19c23b946c28e4520ea13bc65e8ff90c8a1aec3588b971c663f442c18e13199a1e3453e802d1e6209ec63792fd18ee428448994611f4d322692c8f090f3a0cf48a993a30f2e43ac8fe8e191caa1e1416f82db03ce32245ed92591c321e148e7877d1e124ac47dd879d0ae61e2c17c82f71e2235046a9827b1f9e26fc2858ff920ea15fc2778913252a42844eb931b17ca339c9a992e5a3b61e2c9228a5513de33845cb92e51f4e35dc53e4c898efa1e7413d8c8918364bb478492b11f764f4c7e7850b09de12f425a8cc3190232c2976cf0925623eec3ce92ed04ea43c49e9850b1f0a12f465784b4a297452c94892590f3a0cf4784877d2296459466485731f3e146c28c8d6b0f1a4ac47dd8c351c3a35543a78e471d02309c6b94c35a4b21e7419e8f090efa452c8b28cc90ae63e7c28c8d6b0f1a4ac47dd8f691c663ae47e88d1b1ea630a47408c3525da3de28b2d0fd24b233243ce833d1e1215cc7cf851b0a32452c8a98d6b0f1a4e8c3cb877d25623eec6728e1d1d023da47198fe91d7242fc7a98d1b239a4d2c61492910f0a00c495180f922c94a4692c93a30f2e1e7419e8f091caa0b7c16d8f311a81452e92c879d067a3c246b5878d27461e5c73291bb05261fcc150903d1ef24d647988d409ef349643be8cc90f3a0cf478485731f3e14649588fbb184e3de48a5916e984f49643be90eb19921e7419e8f090ae63e7c9948d6b1fa23d4c6139291252a441c05e8f2f23b24a8c990874f2395309e9ce84ef0e2e49b49154c7ba4b21e7419e8d750f0a079c78492b11f760be417b81c50f4234f47978f530efa05dc6bb91bd220e31ec81e8d41285e354c0068c27183e4e746b990e90ae615946f7503da4b21e7419e82cd1bf535de3d0877d0b32162c8cd84ef0e723de27bed1db17b63c245cb91fd1c8a4e8c4f792b119c21e743c68a7b249e35c46b58dbb0f162954a2482f91a7a))) (q (q (ReplayFast.packedGroup 6 0x49043d04e358f123e946c78f2b1c6a11c485c9111239a054c0a78d6128ba0c7c85a52758f1215cc93a8c470f413a363c48fc319fe4be4746916d1c46429c7848c45192d38d63c491251da238d28edd1db1f8d32466489258a1fb43f47b35353a6a64962a10d42124b1307660e92589997332c92c4e8d9d1a49627decfbd24b1494e87e92529fff43f492953cba796496285fd0fd217d35f66be9258a68b4d1492c50ada15a496293fd27f24b1327e8ed8c9ea76743f49d9533da3b64cf27d3d1db1f4d4dfe9bf9258a7ef43f492952bda3b64af2617d1db185d45de8ed917699cf2f6c6734dffa6a649627d9d1db1f65462e5ed918aa7334e6492c4d479a8e49627e8cfd124b14ae68ed92b8a0b7476c82d5007a1fa401a7ebcfd724b13fde7fb92589fd33fa492c542ba8564962753cea724b138e687e8e38a37b057c92c547581ca496297cc0e724b149a60e29258a4cb43f485f50b9a1fa42e2724c16124b142de87e90b6a2130cfc92c4c15a24a30543c48f3321fa3ee46c7925326da3b448584e799cf212d260ad259182a1c147de851122121e8260ad0fd24a64db42389125182a3b4472493a31c3249943c287a121fa49646938e691aae4c94929936d1f7a07149348e592892476497c8ee7236e51d43ca802d1d9e41ec0c8831f237a070c2cc8dff27ed51d67669474a5f339ec7f594750f2949a66fd90f10f2a39eca3a4c1581ce49629dfd3c9277e350293ac51908d63e7a7e1c7a124b23f0c78a8feb0f2a358479586410efa49d47848f3328921e242388701182a39947838da324d2408c3c58f2126e6071497c8f3c982b496493a8f330f12142c7e18feb0f2a1c0478a877d0c8239ec7958ea50d9e305434f878b20461d0c8938ffea4eb49647e18f151fd61e5473d86411e56358464993371d4a50ac3809274a66f1df43208e651dd63c1c74093371f5d49d692c8fc31e2a3fac3ca85110efa449c6498d612062345c3208e7b1e56364c9ad87430f2e1c8c8a98e0905263a9493a91fb182a4e643c5851924393f0e7e1812d0f423cac8108f091e663f0c3c4847124223b9c2889347240a46dc3c55211a4b243f43c480e72422494c916878aa68f4964795902128923f0c0b092fd1e661e249a38f091a721e5c08f89a708e204ac72c91611dce27bc2888913172e48143c58a55248a31ec6e1931b136235148b189e127fa290c834901d09624fec322864127163b043c293131f4a39147c053fb97b649649a38f09096645847e1816113de512497e8e8914963a2c2888f33240a295482e9051023e269c489878b248a370c94e89e51c82291c824904d20963cac60a91cf0efa1e2469c8b270f2e4fec3a1908117ca1ca46a98ce71a820c748f38f3f231a399453e8ef926ad407692c8f2b1f8614440b090211e123ccc902878b182a07143be878908e204aca248e591b3e474480e90d9264a1e149948e1d1b2a4be4a2686c8a40b1e24902857322fe3f3e8408ff90e2e48927e1d2591e563ef43c58fc31f9e47548108f091e6615cc6cf51d5a1fa49647e78f2b1f7a3f0c88787a121724db43c591030f2a38f428d91d51e123ccc93151d59e563f3c8148fbb24b243f43d08f2b221e42e49b691030f2a38f43be8fbd0c821c1485f8fd125aa3c8c3cb872b0e5a47547909404a3ab1e2c28d91d521be49927e7d0fd24b23cac7de8fc3221e1e8485c936d0f123ccc7e787951c7a1e2479993d70f0a1e8480d91af25f53f0e87e92591e56443c3d0877d217e3f4485c936d0f163f0c6439325274a3e946918e3d1c3a3b3c3c287952742440ca118fbb0d92368c2b9849921c93f0e79587891e663f3c9eb87950f0a3f0c71e4d23a1fa496488787a10efa42fc7e890b926da321c9928fa51c7a38743c287952742440ca118fbb220a1b249b78e6527f23c042858f3f1a454d1e87e8f2b268e47c46858e7b1fd602943ca90b924a619043d085110f161df4752944b1cca51bc83a4d0b8f42342c3cb8ca90966342c3cb8f2b19521c148108f331e1212b46fe4d0ba68e1df48f88d0b07d64e8a6dec77d23e23adc6de8da31ff932a692c8ca9014602849a3877d1e564e34791872928261c9c3a085111ea63ef43c58c591e123ccc3c48e05283d316692c878b1fa21df48f88fcf205231643ca8fbb19fa3adc9b38cdd1d3e06b46fb85751c35504e9a3877d1e463cac391871f28263ae46a993a9204231b49ac8eab1a814ea692c91f11e563c2479987891fda4ea41f98cb4a71b3cac32286410f2a4a6c8818f091e664e2c76087890f0a4c4c7f6847f1c8a47441f78f80a8271e2ca0992059e56190490254138f161c7c3be91f11e461ca475c946f1cca36f436486c519b2504c295876d0ed61dbc9c64ca9a1fa49649a3877d23e23cac85c9253216e14443c58fd119523c8c3a087291e3a51bc7328dbd0d921b1466c94130a561db43b5938d87e64e348754ca99e561904902c7952536440c7848f332716461c3c2546f9e56454c78e8f091e6651a43c453478f421df49a38f091e6641c27dfcfbf24b14d1e795910f0a2231149a3946f2409443e87e8e38a46b335466e86410efa48d277fc2f50f3946de17b879c98f70be43ce500984de1e72649c2690f393aae167879c99c30c0c3ce4f73859a1e729e9c2c90f39440e168879c9f1b3e3492c4e5985ce1e72a24c2e50f39) (ReplayFast.packedGroup 6 0x30946c58ff31c0644943cb8d0f244a1d0432086b119421e52701cccb234e1c8c7f887851b7a1e2c612927109d2132c9b8847108ea380c7a88c09212635740b391a327924ab43cb91c11c01362e6c5933f1996469c3918dbd0f16309489287972882343e7f887851a1e344c9eb913926e211c46049093250d5106892879705be0b6c6de878b184a51049b884711c063d446ae92aea8831c8c66591250f2e362c8d38ff10f0a36f43c58c2509de519c84990612882483c97092b10f2a3dec85e520fa41e39aaa33ccc928ce16347fa544199961c8c7f88785184a5104a148f50a88344943cb8dbd0f16059c8db93c89b171c8c6de878b1a4e30946e38d8b27f24b7489291a30f2e3c0474f94412212514c3d0520f9e023a7a9ebcf011d3d49fe9cc85891e1d36f666591a70e4636f43cb850b1fe21e1493f8c2500ea45f492e84ef27ae39d4265920f01fe1e5479893c89b7b332c612850b22fa4d02665c7a1234e4f2c1718797199630946cc877d0c7e47c480c8dbd1e5a336475f51a7a34e419c3d0878d1f861c8c28590070f1615ec93a8cc9279611c48b6946728d23b9428d877d1ff2486431c8e911f833a747e091f106e20d9c80b938f0d4a352c8c4912d1ffa1b2a93ad067184a45f4803878b0af61e3460a87970fe6142c8338f2b1f8630949f68e790f2a0dac958878524ea4f246368eff20123a048fc50078f1a419c7958c250e46401c0b28f710f1a419c0b28f2b200e49a460a879705be0b6c2858c250e4611c463b92c71fe231ec8db87851a8250bc9369179260d419e79587a10f1a3f0c61287230f1215fc8338d390a1641c487f84711c1645b43cb8ee509de1e541b387f305b60b7c74e8cbd1daa43446878d0d1a361d3c8908cc118ca15848af92b1093e46dc250942f224531963d0878b0a36387499850678f1a0b8c60a8796a34f469c3c64c77a052029485b4dbd8c7e36f2612cf091e6641c28d3c2e3182a1e5a6bfc7050e0237ec3ca4d679e661e246438e3d0f2a3fac7d28785005a3b3c3be8e591e56349c6b38e691f2635fc3cb8ed10c7e3cb26bfd07b008e079c6bf82931df6469c7688f2ca3f73cac85f87890f42510c3ca8d5323f63c2472c8c25245a15cc63b917f0c8a3f3a8fdc7a10efa3cac85f878928861e546a98feb1f86142c60a87971bf6492481f91fb20ce363c29f91f51d9e319439187f3244245d463b4c65810a319418f907d1ca9419e8fd8f2b207e510c3ca8d67216e4db46a9850b182a1e5c8338d851c8a1e140f3802d1e32021404991c92136308c9e48d41063a319278ccfc30a16510c3ca8feb0f123cac95892491e3247ec81f8d671aa630543cb91330a624ca425e8e671c86457c9e49358a267510c3ca8f2b216e4db428590671c8a1e140168c150f2e3fac87f80ab1e0a0a4c7404f198f12481c2b9819f1c4612f476785611f3d47ee7958fc328861e547f5924925621e246a9850b184a481c916819f1c463b3a6a9cf2b28923dcc6fd4c2594aa3caca2187951ace49143d090ad0efa42dc2858c150f2e30946fd8d530c8a48848fd91cd8542454a6a9cf2b28861e547f592491ace1e843be90bf0a1630543cb8d53054207948a990a1239a1d243c28f190e4e1ca47c991329aa73cac81f907128861e546b390b726da42fc3c487a11fd630543cb8d5318ee498c9b9829327d641ec69e878500c63b129b9cf2b217e31dc9b9903f28861e547f592491ace1df42858c150f2e454c8e687491d72431c9898f191f264b24935942f0b221e148bc93bf805a37167828dc4984b295479594430f2a359c92290ad216e4db485f87891fd630543cb8e5923f6191463b9373184a4efc72c829327d641ec3c28eed19c24e2a612c7891e5642fc72c864518ee498c9b990b726da510c3ca8feb182a1e5c612907b0526301a612ceed1cce3384612938b0f0a391470c8f0f1dd616549bf4c078f123cac85f8e590c8a31dc9319373216e301c9b694430f2a142c60a907b063e3cfc8e6909d0f0a4e5c7288591231d42763228feb0f2e079c9c5909d19c235fc6158da098ef510c3ca8feb1e5630543cb8d8f1f4a1e140f3802d1d9e41ec18f82931e7e473494692d318ed354e97e92450f4242b48e78b970f121e5460a87971aa64f246a0925f1f4a1e140168ecf20f60a4c7ab51fba5fa349c3d091cf0efa2e5c3c48c150f2e3f3c6a993c91a820c7492f8e69265a3cf292fd45f1f8641c44898789147226fc9b992630a3e29f492f89ef1f4e2f946734fcf8a163f3aa21cf2b28863c24799878923f61e2c69392691afa494c9b686410f424bec3be8e3d2046149493151fba8863ccc3c48f090ae645fc97d87a0a8873f0c28592130f16510c3c48573242e122c97d87a0a4271c042858f2b182a1e5c9348d7d24a640fc9b686411d3e1e8418f935b1c7a454c6a89212a8873f0c380850b1e5630543cb8ddb0f0a190474f87a128864d6ca25871f0e2e47aa78ad2f91e2a029aa21c07528863cac18f914f18da358464991fa982b30543ca87210a1618f4380935b0f4130563908f2b182a3ccc3d0850b1c6b18fc9ad87051bf549d60b680ff1ea130563c48f2b182a1e2c2b992750a1645fc62387a0a4eb1c842858fc31e5630543c587890ae645b47118471224a13a493a8789264a3c247958c150f1615cc7468ed108e24a3c31f8e3526da)) (q (ReplayFast.packedGroup 6 0x142c7958e6127461e347e18d7f23e21e24929878b0af6309485b8fd1242a01d46258784a42b4e8c3c68fc324a61e2c2bd87891e5640a47dd8df7242a423c1f28faa984b4e8c3c691f10f123cac7308c25014245a46fb816d26b2422a929cf2b27461e347dc80a124a547c67958e6118da40a49d1878d1f8635fc8f88c251fda15fc76487851bea1e2c63d926924a647240508d391c16369c3cb91fb1e763824a248f8b229e331a730ce6123e23cac9d1878d1cf6324c6b08feb0f2a19043d093371d4937d66fa91c91d221e828e4cf2b27461e3485b80a124ca3f0c8f88d991fda382c0a78795239247f2748ce610efa4e8c3c68fc30afe3fb47958d7f23e2309469c8da722da1e5c748836707e238248b886cb0d4a4cba6face6127461e343d0877d1f8615fc9348f2b20523eec7e88df51afe3fb48f88c25188e1e5c7048cd32102369c8b690eb0c863a441b391fd23063f02730d3a30f1a42b4934878b0af63cac9e58e8c9fe3142c7f84e05a2ce4af29d1d1f1274538c641287170e3e3c747188e051cc2147c97090f8a11743c4636908aa7474e8c89287891fda46ec7958d79184a3952892d3cb274735e479593a31b0a44948f88c250f2e382481c8d5925b6142c72287852316131426584dd244a4b74875858d21fe519c80c91211a7a4c1c60b8df6a2434b6c8c58f2b1af230949d191250f2e38248f892dd21d6163487f85970b123e6c28584dd098a132c91291211b0a40e46ac8c1b1d3a30e495f910b20514afe7dd8c7b0f4243b495f878aa5bb4b6c8c584c5099648949d184dd1af23cac6c2912523e230943cb8e09207235642858e451b1e3fb496e878920c2406460b8d3d1aae4c3c693878b27da15ec903879507be4ac47dd94771f55356661287971c1247c46ac8ffd284d305e3c28169182e1e2c9f692070f2a388c99350199e5630941508e54a7474b6c8f88f2b1af2309474393a31fda4c3c3c48d5720324b74971918b098a132c28592251b8e4d048908e551e3a1e5c24b829305423e3c3c553a3a3e235e461293a3216238243cb52db9af24b6c92e8f2b23e24e8c3cb82a1184a395292ecd791e5647c461293a30f2e38248f890eb2316163487f91f1274642c48c584df09b21e5c92e9310a84f509c322930ca6234c443c28105231630946bc8eab2462519c7a852318f1605a4918525da3e23cac6bc8c2523164b6c9d187971c124c4485891c70f0a137492e923ca4633cac3c581672462393c69e92a326421e546ef8e0c9af33c247999070a81f416c95e940ea317142c8c58d790f2e449439084f29af335e47848f3320e135e66bc918b24ba1e2c6938fed26863cac2858c251caa42d49548cb71cca0a84149933f2622361489291f11fea1e1481c8ffd22e63f0c72484ef1bbe3d6436287950e7200c488181e7282a4ac47be8f7f1b9a16148795173a4ba1e2c69391f120723ff498887850afe45cc73c8f050f420dcc75287950c8a079c7f58d6521ea31e48075449a89240f43ca4eab9d5639ba8c5c4711af14cfe732933e9cfb1e8473e918aa2e73fb42bf8471197640fc3c54d799af24dc42859343029e13c48b98f2b0f123ccc72287850f7637dc0828d85281a1e5c7ea90b726da332c6128e55216a0a8462a90f71a7a05a43c5857b014639e47ce83731de943de79587891e661e842d9903f0f1535e67958fd5216e1e247999168a2e73cac7ea90b70f123ccc8b487891e664d0c795850b184a4dc40a784f11c8a1e143dd8df7036e42d27eac7891e663cac6128fd5036642d27ead1f11fa21e247998f2b184a3f54665c7891e664d0c7958c2526e2053c9638ccb1eba45cc8718d790f094d0e7958c2524ca4d0c7e890f70f123ccc64b9077199645cc3c287bb1bee4aa484790e2a0ef1e2461281af036637dc19c87bb1cca45cc3c24c97a1ee1e247998f2b24ca3f446128fd4a1ef43dc64b878aa1ef142c87b938d0f0a3fb479592651fa24d0c6128d271f7a1e8483b8d85224a1e5c23884ef234e1e54769934f0a423ff49ca92a91c124ac47528fbb0e7243b29cacf091e664e529a7cf2b269e438a644cf2b1a22345468b851f22864d3e6ba92a91e6642a28d3c50b21ee11c42778f2b24ca1e847de8fd12686469c9288e3d0a3e4d3a928d44b1e39469e7958e38a0ef142c87b847109e14e36722847f09e143de87b8f091e6641c287bcfed1e5649947e893430a1630943d09157192e1e2c7de90f71f36456c66590b118364e342bf916d06ce0dcc3ca92b11f7641dc876538d984a3cac9328fd126863fb43d09157192e1e2c7de8ccb194e349c9c64ccb9cca39529c6cfed1e564d0c85c90b1224a1e5c71c8ffd01463a94052938c992f11c492e51579e5635d49548f3d1e66399485884e522ae43aa79ecf011e7930967958c250e46142c64b850b19961e242bf91a71fda1c8c8f892510f2e0b8c16d82df1fe241c487f84710f0a1484277858f0f4238f46448794a4a3142c66587890afe469c7f69251188e1e82665c50b199630943918d8b1fa23cac74a8dbd22fa4b1a6dec723184a469c6658dbd0f16362c7959271192a132c91291251b0a3f4474a8ff10f0a380c3a0864527e31e5c391907527e21e548db8c7b1d3e079c9e48e0f260e49b2701c77d0f4149c69388dc724fd362e7958d8b0efa1e826c5cccb234e1c8c64a8dbd0f16) (ReplayFast.packedGroup 6 0x4d8c67351df9cb235848ef526b8a161e848b1926b0f0a1df43cf8fc30f1a36248878df10dfa1e543a091031fd6508a714cc2d1c514a6e784929aa21f458c6c48eb90e9212b49004c91a2c61e5c69c8c911c924db475e879ea21344248874c918f3e1e5c768863f1922369466e8cd524821e826d2cfc30f1a1e5c6d29163276a3a1c7344e8b9d1630466168a38a2c730b43c44dab9b56458c3c54c4f989e304462b51ad8f0a391428591ad25f5476e5f28ce6a7bf1adc3b587429b87370c6a293df13c2476c9fe8fcb14863a148329063281d487e92d8d9115e64d8c90f4fcd9d1644647e68d8314f930b66168f330f3d32ee23c8fa5197530b63d0850b0efa30b432087011a8e376c3c58f4918ea40fc65c8d611a7a42d43918740997332e43be8ddb0f16349c6168e47246a19043808d471e9231d481f902918aa42dc8068d3d1bee3ee46aa818d0f1a3f8475392a924ce1d0c3b791a2a16f30b438086410efa31d485a8c558e461d0285ad0b518aa395265ccc2d0e02376c3c5879f18ea4be48568cb91eea19043d0829126b61c8c72a4ddb8f3e351c6168c751bb6499428890b71cea4dc438087a11e47510c3c685b31e4542de63a8ddb24ca144485b8c2d217e01d404f878524c20db48be92069bb7376c3c28c75185a1e7c7e887a10e02351c03a8e7526e2142c791c77d0c82510c791912726b6512c3938f5d2385376e61690bf22fa142c6ed4d83a0a6292c6b88d829a8f1e7c6a38c2d27964d243cb8c7505c64aa461693cb0f0a11e47d2836d18ea391c85f92b31c3239142f385e927324e9c8f090af0a163b6c8b687010f1a14cc25d8d4d1ce2438c9438c3d191d351e9e5878508f23e94616836d18ea391c85f92b31c3239142f4936d273247846a390af21aa14446468d1909e249ac6998573197e1e2c83f8d4327ee12ec63e8d2d1eba4bcc84a8cc4a7971e7c9e58c2d0c821c0463a850b216a1c8c9ad87a0a63f4c7c05553cba2fa4f2c6168e470f4219043be908f1c7a4d9c7968c872586510c3c6508f985a1e848478f010a1645f432087011db64d6ca258e310f19423e9e58c2d0c8201d4084818718ea391c847878d035a1e849328ea70efa51b4273900aa11f30b403a8109030e423c78081b719b61e8265dc5731975336e9e5864118ea391c3be8cdb204642f49cc8d4721c61384a364c2d8f4231d43ca850b1bf61c148e7877d1b261e5c5938c2d18ea4ac48788785005a3fac03a80ab18a23c545cb8e3713de37ec7b98f3124aa42fc4df879f27064c6c6dd8dd11ede3f148a7878d14f635c488c89e51c82293482e937920962f9467391e71a8251846f992a5237230ba8f3d31b23ce393c69e907b26321e2c7c48c2ea29f31d43cf80751bf63dcc798914f1d3d30b663a87950efa4ac47dd8e47185a1e7c8da8fd1273249948568f1f1a0e471c8f286c89e3f391c63a877d185a4ac47dd86a11e5a3db439c91c79c8e471c78f4c2d98ea37ec382850b0efa364c3cb8f011d3d46d672290f118ea1e546fd87050a161df46c9879725623eec7f58e470f3e43b49b787270d3e1a848da8c2d210a4db48584c2da36a1e5463a92b11c8a142c8be8dfb0e0a3cc47f58e471d3e30b49b690b0985b31d487890b7217230b480991f7264630dc60c5013a36a391463a8e47217e12ec9038f81215e1e2c80993f70be6327260ccc1903320c7c6d64cb9a1e24be463a903f201a32e292ac79f14a6295463a8f3324aa1e54958819f250a42dc7eb936d21e23fac63a8f331afe391c85f917d240e388c8e380aaa4ab31d479987a114a6295485f850b24aa45f49098ddb0f1a1e149a085b300ea1e5c9e6877d28963a7c8938f01250d49567998a5314aa31d485f925500ea1e146ed937108f23d440c79339216e027c814525598ea3ccc6bf87a114a6349c52a8e47217e49549e58cc90ae648d47da86410efa39a43c2874302123f7480293e6a4ab295473a925526e237a276dd4430f3d4ace3c28473256531d6795879e9c8f1e8428590f10f3e39947998f2b1c8e395463a872322fa3fcc5f28913217e26fc76d87951aa637ec9588f310e0a3eec6a0935b19ce51843229353172e38d46cc86b1106e3c1c6d18eeb239e1e5c4f78fe926de478c9c19265258e4a544eb8f710f16294c2d992070f1a29f4711816d1f4e441c51d91d924d650643c28f9701fe4a32952cf331a7a40349524f718f3e3cac7998e651b3245f472a872324ca059c7b8926b28324fc43c24edb8e46190476d50f19cc21e7a85fd0bf1e661e7a85fc79f217e04048788fc31e564e8c74993b31a8e36643ca922f1c321e1401592d5181a1e5a96acddf25a930367958d99238e061c2858e9f25ea30348d88293221640a285fd17d0a1643c43cf8fc31e564e8c74990b9217e351c3ca93411fa21e5c74f8f01236242ec8148127013e39d46538e3d0f4146c67808fd11f764dbc3d090ed0d3e20ec350944b0e4e4d9c89391b0a1e31e7c0968e4922fa049409585111f863cac9d190f10f1a4b449908d7f0f2a35849a086410f2e3a7c7f88785223e303469e8c550f42454c9ad4ff18f2a19047f8836d2696400c9668e45288e1c8c84891ef0bfa179c92b53a39e564a6a639ce4521a941c6730879ea31b46346734fbd9e563ef2878cf2b1e6643c2730ce611e123ccc83853d38f2a4f4c6398ee69cc3)))) (q (q (q (ReplayFast.packedGroup 6 0x3af49b692f919761e7c79592f71f6e1e84a1692670d423aba97bc6410f421c043be8f2099773af497c936d0f4251cc71e4ebd9d7a39843cf4ebd9d7a4a6c69c850b0e0226fc9278dbb1ba2244c65d92451a8a37246d589e71e9a49946c192f714f64de46b889ef200240cca0b925b20c64af48138b1f1ede3924745904b1b222bdc7ed87a11fb239143c291cf25f6512c6888d1728be2f948ac942519ce295482f91771f962e5c8328cff20b6358c7774fd99d7a3a243d08fd9098a4bea75ecebd1e124bdc65d90b91e561e7a85cc50b1d12349c3d090fd21723f440a9934920461df48188c890f3d3af63cf8f2b0f3e3af428887a10e0232ec693946d19fe19049ad872321fa3f44a39877d28963b3469791ed1a8646fc68f879724360a74780945b20f234fc70e936f19ee425c30b8fdf1f51516e7d2911128b61e126a1d29b23da33fca3992f719761e846a193cf24c64c9488993511c3a12ec79e908ca8db1c0475e851128e61e8471e877d0c8251b4a2590231e0e34bc91b92631a3e4f3c6a153498f3e3cac87e8cff252640a43cb81991dde4d2297bccbb0f3e3cac7ff4cbb8f1635a465d946b0f0a3a2475192f71d12510c3cf52f78f163a249b493251c521e842d9946b1ad24bdc67d8e692576125c245875f281238547d58d211af6465c6798cf91c46433a7edcfdb1e561e7a7edc7a10efa4a6c7ed91ad0f2e4d2476886410f3e39646b092610f4239846198c3121420a6c8cd936d1d4e50ac7818eef0a2247d4785946b0f1542863cf91ad0f2e4d2476886411cb235848508e551b021c8c8519086a35b1e7c72c8d6124c2477c94d87851b2e3e948d687a09fb71e843cf8e591ac240a47dd92611aaa51cc7ed92c51e0e4fa43208eb6a7d34fa43d052c59aaa1e843cf8e591ac240a47dd94731fb63874930864127d21b3a7edc7a11d9a19c46938fdb258951b6a368ebc99bb337466f8eaea6d351ac9b44d2f9a5e1d0aa0cc78503ce50649e492d32519408e320877d20453e367c692f921f930466088fcc997732ec8b14d839822360a644cc8922c54e369c69162985b30b48fd4e8d985a3a32947cc2d251d4d469a89162a047408c8b14d399a72458a868d0d122c5329e6539162a6af30b49ab535fa6be458a8b7cc2d22dd45b68b69162a05730b48159162a5cb4b948b14d7b9af6458a767cecf22c5466e8cd9162a297452c8b153c5a78a458a9cfd39f22c548b6616922ca3a330b48e84e8b9d1641428f5d1eb22c544667459118a06730448195111a222458a703ce0722c5433661690cc9b3b36748b15199985a4662839d07322c5498e6169262993f304464f5159a2b2458a800cc1120014cf6608933c9f4f30447d34ffb985a3fea8f6d1ed22c54eb69d69162985330a48b15177982245da9a4d34922c53ece6168fb2a2cf30448b35369985a4da2980cc2d2601461e61691869d2f30b474b51f5a3ea458a915cc2d2455386670c9162a2ff30b48bf52b998224ae2832cc1120c93f767ee91629d473a8c8b14eaf9d5e458a73fcc2d1cfd39a67349162a6534ca48b14d698a2e458a9e7c51f22c5440e23391629b2f11e48b151098e9e458a870cc2d21c1436661690d89b3f30b46cf5325a64a458a643cc8722c53e967d29162a6eb14fc8b14fc39822290a932cc11148d39266088a4a9d1311c48b1526b8a36458aa35c57322c539ee73d8feb28d532468b1848108d6434294dc79f22c64a6c648926b1d12392485c936d24ca3f447e1878d26ea442417187a11b2e1e5488193cf1ad23fac8f98fbb22ae4e2c9b78daf0f09365e744926b1c9249943d091092536324485c936d1fa23f0c9ba8d96a537458c648926b1d12392485c936d24ca3f447e1878d26ea4a6c7668d27266a30743c5529ba2c630b49358e491d1242e43cf8c9105c63f0c3c6936d24ca3f443ca929b22064f3c6b492630a2e1e2c0cb87a1220a1df48ab878519e24bba9bad16319ba33643c68c87194e4dd47808ebb9d761e7a7e1cfc30f3d3a26795879ea8e7458c6168c8728e549ae8b18c9124d61c5c38f879f1f863cac74490ad053a3f4479f8f0122864d4c68a8fcf0f413a267458c1124d61e7c7e1878d1e5629ec4f78d711d12292c82c871f0e2e488c9278dbb253a27947208a4720a64de482589b11cc2244c3908723172e473485a8f091c521e2c52a924520923514a018dab1c0a4d8a8e6d16324d61e7c7e1878d1e5620948e68e291e124a6c3ca84711afe3c8c3d051cd9d1630448b18c2d0f16349c935879f1f8629ec4f7878d1ae23a24525871f0e2e488c9278dbb253a27947208a4720a64de44d88e611226324479591cd25ae35146d589e127fa290c82a940324b62e5c82c904b17ca1c8c23891371b8642a47cf8f09254e3edc94d84b1096640fc6ef87951a7a190485e8d51274e47849cc8ecd1b9e438a6e1d1630f3e3f0c3c6851f1b863c728e6c79f1cb247326e1ce8b1822458c68a879f1f8629544f7871f0e2e488c3c6924f1b7626c473089130f1649146a28dab22ce4af453d8d711d12292c94e89e51c82291c82993792092500c92d8f2b172e41648258be5104a1c843d08ce7239e1df492887291b861e5490f93cf26323bf49c65137a2c63044730878b248a349c52a8fc30f1a493c53d8913192244dc7d28e690f0a355c8ef8d3d2632370c673536397ca) (ReplayFast.packedGroup 6 0x1df475e879527aa3db47dd92b11e561e7a9ead3d51e561e7a9eacf7f27aa1e2c9b38d6923c630b478487a10efa3af43ca924f20e23cc4650903f12263fac7e88d451bf63abc7c6919b0c7e1cf43cf87971f26395414982a1277e1e8461693d5249e4d9c6b491e31d7a1e5483889131a8a37ec3be929b1e123dfc6508fd11f1a466c39e86430b6e4ac47dd8d7f0e563f743c28fa51d96456c8cf91a1233a44d2757cd6926ce30b49ea924f23c63af43ca9071122635146fd8eaf253636ec4df8dd11b9236ac4f38a551e9a49946088d832092413482587a10f163c247bf8ca10b6e3fac81f8d7f0e561ca47ee872d178e2bf44f78d391ae21e7c2858fa71c321e5c5939033205e29ec8b38785282e3a7460d8ead257a00b48ef925b218631f49aa90271b8a36446df8aed163e46e495c8b011bb22c645f28e7c9bf74a6c9278dbb137e37446e48dab13ce29547a692651822360c824904d20963af43ca8f091bf63dcc83889131afe1e843948fdd0f16473c7328ed10f2e2c9c3cf8be525ea339c4f78d710a163e9c819902f22ce505c9fc92bd273e316a7bfd3d50f164d9c3d08e1d0f3e3dfc3b78fa7194d3dfe75e8795185a3c243cf8f2b25623eec3d093671afe38743be8f7f1fa2491c9148cdca48f1adc9239304a7ab35a46168f090f421df49b38ebd0f2a51ac2d993d50d4239fc7ee8f7f25623cac3cf53d5a8d635a43d0877d26ce3da49ea8fdd1cfd35a66168f090f423af43ca8d270d3e1e2c2d9936f1f764ac4795879e985b1e843be936728e638746168d270f1635a4a358f691fba4362616cebd0f2a1e843cf8feb1e564d9ca398e1d0efa34fc9ea878b185a1bf49248ee910463eec9b78f6d1fa23f7439a8eb924024f3c87e8f8d268a498c9cc9475237a359a616d29b0a163a243d0879f185a493c6dd89bf1ba23984489936723c635146e48dab13ce51cc70e8d3f27aa29547a692651822360c824904d20961e2c6ab8f2b239e3af457e91db1b261e147d28e4526024f3c84086431bfe18e45cb8fa714f6500ca12906b1f8641a483192bd204e379457391b319ee4d5c9b7927f09e550963c28fa5249e3514a128dd31352269c6b68db7092632141a38eb121864e9c7874fa79d123e9a6c9c7a10efa142c6c987971d7a1e547308feb1e5645147c9802d23be011c0f38dc505263f9477d901518be3cfa616d29b249e36ec4df8dd10f421e7c730891326ce478c6a28dc91b56279ca398e1d1a7e4f5452a8f4d24ca30446c19049209a412c3c591cf1d7a2bf44f78d391ae23a242859033282e496c6c891db185a1d6c67b8de715ce1e145788b05163e30ec95e8fa722cd30ee75e8795005a2bf43d08aed1bca2c045cb8c3b25f23d3a616d1db0f424d9c94d94731c3a34fc9ea8a55249e36ec4df8dd10f3e398448991e31a8a37246d589e71e9a49948248d7113de40cca0b8d39164e1e5c2858e891822360c826904b0f163af43ca8d531fd63cac3be91cf26de3db47e88729185a379c8b38785257a00b462d92f91bfe381c11a8f4f1e433c846294c5b9d7a2bf43ca929b137e1e845cb8c5b28c24cf27dfd2f91eea3efa9b3d36719ae33543d0879f1dce3c246728ce30efa4d749b692f91ce64f046c2879721d60b8ca139170a1d73b9c672932526ba4db48758ebd0f2a41c497c87a11e124d9c95891cf1f762f94673929b0f3e354c884924b122635544df924f1ae23a24285936925c945c67738f0926ba4db48b88e891aaa3af43ca907126ce3fac66a932526d21e2c81f907b1a7a02ac03192ef0f0945c63d08ebd0f2a4d9c7738f0925621df46718ce526ba4db497c93c10f2e3eec99290eb22e2336475b8643233e335c66a8e731b0a37ec3828ce922124a6c711809d005a4eb43c28fd3068631f475c8ff71fad4d767848ebd0f2a41c47f59367256233a46aa932526ba45ac711802d0f0a365c7228f80a6bb3c2475e879520e24d9c7988feb25624d743cb87a1239e2f94673929b0f3e354c884924b12264c944df82931d024bd44f78e8926d2446c5cb933ca6bb1e7c9b390711aaa1e849ae8d3922d642d47ba8f92a6bb3af43ca93251c4600b43c28d9726b93b9e94d932524c635a43c593cf17ca1e7c75e879520e2244c4df87a1239e3bac6a98ce71dce27bc6b88e891f9e142c6ff8f27172e3a746d8939d24964cf47d3d269185936c631c8d6919aa4c9466c85910b1a29ec6d893a71f4d3b9e3d0932524c64f3c77387051f0a3f3c94d932524c64f3c3d08eb90e563f7475e879520e23fac9b38d690f1645146a98eeb239e493c6dd89bf1ba2244c9228d451b9236ac4f38a551e9a49946088d832092413482593291aaa335457e86450c8618fc6ff87390f2e2c9c5cb90c71a924c4c2f98785005a32b4a108e5b052641ec72680ab26da3c149e290eb18f607e453d8f9b22b6163475990c313b248cca128fb29f0b1c143d0877d26ce3e149b693991eea47a47b14f858f421df477593251f0a47f27d3c7a1239e3af4838878b248a29544898d55253626fc3218dff21863e9a7c2c50b09ce3e127d3cb971f4d3b9e75e87951fd64c9493193cf26ce3b9c7dd926f1a3f4d9c99287a126da4e647ba936f21da1adc35a8eb91ff2347c83c526f9d7a1e5499292631fd64f3c66a87a11f9e4bbc93753679e561e7a75ec7a10efa3af497c936d26ce)) (q (ReplayFast.packedGroup 5 0x1e14648877d1a4e1a7ca16878b1cf61e54a358d2b22de31b4614903b1d4646027bfd1111e121e7c94d850b1e5635fc648877d1cca3dfc66f8d270d3e1e2ca358f69240e12f474687271902385c920916f1a3a4e7432185bd199e322c2744f7fa2223dfc4f7879f1e123cac74f831f17ca39847328e190f0a477c7d1929b0a1635fc4898c910efa473c8a58c8726ea39a470e93771d1a355c91a8f2d1cf64f4c6ca8dc5172e1e547b9878b14a6339c97e8c9ea29744443cf8c911f4e510c3c5914b0f2939968888f091cca3b4478387970f3e3cac3d08c8325ea3edc39192f71d12142c7d384e90f2a1e2c9fc914a9eff3dfc53e51118f1a3dfe7bf91111aa63c247f987a11efe3af474b8eef25f2354c888936d19ba490431f8c830f2d3af63d08f7f1d2e3bbc97c8ebd0f2a354c3be936d19ca442467186cb0ed64d7a6a9cf7f1d2e3bbc9b68d53264a3bac7d692629aa74a6c3d08f7f0f3e398475e87951aa63a5c77792f9239e244c5f28765249e36ec4df8dd123c635146e48dab13ce3d349328d8328e627bc69c8d711c5240cc8008797164e1e2c52a9417209a30448258ce71f4e459c95e54738f423dfc3b294731a7e355c75d87970c7e4cb275dcf7f0f3e398474b91111e023af43ca8ebb1cca0a4c1508d3d1d961e1401681e7008e3c1498f4ecb9d2e3bbc9b68f7f1f4a3b2c2c99262a65b1e847bf8e971dde4be43be87651a7e4db4888932d248244fc7084e979d7a3fac3ca4eefa536444477787851d2e29543d0879f1cc21e2c7ff8a7b223226fc9278dbb1ba2244c9228d451b9236ac4f38f4d24ca360c9bc904b2092500c75e87951aa62f9467393cf239e45144f78d392236459c3cb8b27257b4af462d5145a79e444477787851d7a1e5474b878b228a1e847bf879f1eea3e4c6ba53cfa2223bbc3c28fa524c63dfc2c793cf0a164e329e7c7a11efe164c9e791110f3e3e947ba94551e7a399463951119e561e7a777cebd0f2a1e843cf8e61005a3bbc88890fd0f2e1df4866878b1c9a46e41498b9726a608d479b8f20a19b3dfca358c83219946e675e87950f3e3984777802d222243f43cb8b271226493c6dd929b137e37449228fff1c9a351453d91b9052637246d589e71e9a49946c19379227e27bc6b88f6f200246347248e8b209544fe7bf8f011d75463694d89bf249e36ec6e88dc91b56279c7a692651b064de43d091cf17ca27bc819918ca1fb1e847bf8763253643f47ba877d227e344488193cf2456498c3c58f091b654f563c2802d22213dfe7bf93d526da30b49b78fd1199a3cac3cf4c2d985a3c2475e87951f764ac4795879ea7ab3dfc6168f090f42) (ReplayFast.packedGroup 4 0x41d42888fbd09ca30543c550758efa139c83a4fdda2223ffc7ba878b0e8651ac7ee926a9f7f3c2488887010efa3cac8568fbf24d23f74916878a990f444494d87010c821df47958c87264a4fe471e8e1d280e38e485692f91f7e444c28892691fba48326bfc7951fd635fc97c8ffb1f4a4f527fdd1111e124a6c85692690f1651ac7958e390a221df497c87951fd63fec62384e50f2e438490d829d046a3c0415986a726623fa477484bc9aff44446bf8c871a4e51ac7d3878a982b51ac9354d7fa22235fc1718c150f2d35fe3ca8feb1b0a35fc6c78fa5264a4fe43c29241005a18fc7f28ecf0f2e0a841498fe69aff4444693946b1f4e1e2a693cf091b3d49ae7848c8724d64382784c50b22223c24693879f1e564a6c6bf91090f4243447d38d151a2e47ac3c54d27a222349c9b68f7f1cca1e7c7ff8c151d4e1e843c587971d1251ac641928f1d1a3874784877d1cf640a27bfcf2b0f3d40a67f490289a4f44443cf8d271e56320c60a87969a4f44446938797182a1e7a693c7a122221e7c6938fa70f15349e8888d270f3e3cac7848f7f25263a7c18e831f2536142c6bf8e651c321e148ef8c910efa51ac8cc8d2b22de39fc70e8c291aae39ec7518d3d204231b46da4d27a2221e7c7958f091efe4a4c74f831d2536142c6bf8e651c32))) (q (q (ReplayFast.packedGroup 3 0x43ba928d1111e123cac71c936d1ffe1e2ca358f7524a240ac3ca5251a2224a6c7958e3926da3ffc7ba939922061904928935aa2071e2ca35910320e538e68888e391f4e1e2a71cce390f2e0b8c76d87951fd647443c2804723be367e784878503ce00b4a358d9f22fe363c7678fcf21363f946278e5ca3a33c24a3591d09c733b6c3ca8e391afe1df46ce4e399e5638e428890ad1b2e440c3c28c47273542b68888f09253642b4934878b28d63f447958e390a221df46ff92f91fd641cc6238ff90f2e4e6c90d829d046a1e1478082b31f4a1a9c8708f6926621cd425e4edb9d123b6c8884d7fa22235fc6438fbf1c7a) (ReplayFast.packedGroup 2 0x43648c3879f0a1638cc6c28d9f0f414e669cc87a0a1b33c2486c53998f3e4e648888f0925363cac71c936d1ffe1e2ca358f7519fe3fac3ca877d1e0e190474487011fba39ec3a1921727be38743b6848b1a3d4e668888f2b1c724db47ff929b1eea4e6488192510e0a489462e872721da1df46988f950d6e)) (q (ReplayFast.packedGroup 1 0x1e7c7848fa70f153c2678487951fd61e7c94d850b1d1251ac8c3922d22da1e146c78e2323be4f4ca0c90d91a26343437b9158a1b33c249cc8e8928d6) (ReplayFast.packedGroup 0 0x1e7c9cc91111d12510a9ccd3991e563c2469c87969e573cac3cf4f09a222))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x1102000200000000100022000000000040010000000000001100000002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1102000200000000100022000000000040010000000000001100000002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x1102000200000000100022000000000040010000000000001100000002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 56, 60, 112, 126, 169, 173, 188, 225, 241, 248, 252] 0x1102000200000000100022000000000040010000000000001100000002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j4.mp hpred)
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
  · change Q7.OrbitH7.ext p d 63 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 62) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 62 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 112 ≠ false
    have hv : Q7.OrbitH7.ext p d 112 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 120 ≠ false
    have hv : Q7.OrbitH7.ext p d 120 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 124 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 59 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 61 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
