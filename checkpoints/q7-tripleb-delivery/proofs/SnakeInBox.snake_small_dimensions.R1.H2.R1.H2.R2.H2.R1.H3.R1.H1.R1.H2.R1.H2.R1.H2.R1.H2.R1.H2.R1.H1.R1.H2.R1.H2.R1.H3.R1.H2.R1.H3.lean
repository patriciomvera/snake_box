import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xc8589310)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x11620c05803)) (.fork (leaf 0x17627c4d81b) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xe615429843) (leaf 0xfe5f525e)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x148689510))) (.fork (.fork (leaf 0x102145) (leaf 0xe2dbe37a)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x17a2ec5a8b3)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x113e2043e)) (leaf 0x1be35c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d239464869)) (.fork (leaf 0xfa1ec3583b) (leaf 0x141852))) (.fork (.fork (leaf 0x10313d) (leaf 0x124898)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822844f89d) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x109e0c264)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1aa2d44e895) (leaf 0x149862))) (.fork (.fork (leaf 0xda14426845) (leaf 0xeedd63aa)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xb8569236)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0x121e3c272)) (leaf 0x3e86f0dc1b63484d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 22 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(prev h 14 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 28 4 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(bitC h 29 0 1 (by decide)),(pinD h 11 1 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 17 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 2 3 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(inc h 32 4 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xf21dc39867) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x122894)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x4207c0e81b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x150870))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1035ff3fc)) (leaf 0x1da3746688d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1a224447889) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xa212422809) (leaf 0xe7dc8250)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1ee3cc738e3)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x1378be)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ee3d479873)) (.fork (leaf 0x14622c41803) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x9611421803) (leaf 0xdd5b3364)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ea3545a895)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1578fe))) (.fork (.fork (leaf 0x10218428821) (leaf 0x10e615428)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x4e01c)) (.fork (leaf 0x1b22e44c889) (leaf 0x160eba296))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x12d8aa)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xc157b2f4)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x12964b276)) (leaf 0x1ba3344e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 23 6 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(prev h 12 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(prev h 26 7 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 34 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d239c71867)) (.fork (leaf 0x1e61ec39833) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x121812)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17a2844e895) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xb215422815) (leaf 0x130830)) (leaf 0x1da3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1288a0)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1b235c6a8d3)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x1368bc)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xf61ac2d83b) (leaf 0x142854))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xdb5af24a)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023c440871)) (.fork (leaf 0x14227448821) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0x10c611266)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x12c828)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xbd5732e4)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x125643484)) (leaf 0x1ba36c6a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 12 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(inc h 26 3 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(prev h 3 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(prev h 33 4 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1e23a473869)) (.fork (leaf 0x106a0b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x123896)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x15a29416825)) (.fork (leaf 0x17e27c4b81f) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x106605262)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16625449883) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xeb5cf252)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xb4561234)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x11de34270)) (leaf 0x1be36c6589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15226444809) (leaf 0x145683504))) (.fork (.fork (leaf 0xca15422843) (leaf 0xe05b924c)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1da394568a5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x2bb))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11161b268)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x73066)) (.fork (leaf 0x1b62744d88b) (leaf 0x1646c1298))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xfb5ef25c)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0xc4d82302)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x12d653278)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 1 2 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 31 3 (by decide))⟩,(up h 109 [111, 101, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 13 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 27 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 21 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 35 6 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1e61ec3b873) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xca58d240)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x12222408809)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xff5f73ec)) (leaf 0x1a23346584d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x19a2b44688b) (leaf 0x14968b514))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xe3dc037e)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1f63cc5d8b3)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x114e22442)) (leaf 0x3d86c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xf61cc3585b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xd95ab248)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xde19c27847)) (.fork (leaf 0x1822844f891) (leaf 0x1548f8))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x10ae0e264)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xf0dda256)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xba56d236)) (leaf 0x1de2fc5782f)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x13a844)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 28 6 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 11 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 18 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 2 7 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1f23a4738e5)) (.fork (leaf 0xee1cc33837) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xd1d9c336)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x13e26c0f81b)) (.fork (leaf 0x13e26c4b81f) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1318b2)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1a228448889) (leaf 0x14785e))) (.fork (.fork (leaf 0xd214424809) (leaf 0xe95cb252)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0xb255d2b8)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x11be3026e)) (leaf 0x1f23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f63dc798e3)) (.fork (leaf 0x18628c41803) (leaf 0x144681286))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xdf5b724c)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x2b3))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x110619268)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x5d03a)) (.fork (leaf 0x13e2744d81b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xf8dea25a)) (leaf 0x1ae31c61847))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xc357f23c)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x13c8c8)) (leaf 0x1be36c6b85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(prev h 9 5 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(prev h 0 5 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 27 4 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 20 6 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ce38c53867)) (.fork (leaf 0xea1cc32855) (leaf 0x13666527e))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0xce595242)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xba1540e815)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1025fd3f8)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea3945a875)) (.fork (leaf 0x15e27c4788b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xe6dc6250)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ee3cc6b8d3)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x117e2826c)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x2023c4768e9)) (.fork (leaf 0x104a07) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xdc5b1360)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1c629c51883) (leaf 0x1568fc))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x10d613424)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x5)) (.fork (leaf 0x1422644a889) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xf4de2258)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0xbf57723a)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x13b846)) (leaf 0x1c23746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(prev h 23 4 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 15 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 26 5 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 19 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1d239c54869)) (.fork (leaf 0x1021e42c839) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xd5da4246)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xf61ac1d82b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1528f4))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x1328b4)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1aa2744a893) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xed5d3254)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xb6565234)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x102169) (leaf 0x11fe38270)) (leaf 0x1f636c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x13623445883) (leaf 0x146685508))) (.fork (.fork (leaf 0xca15426845) (leaf 0x12781e)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1622bc568ab)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x13583a)) (leaf 0x1ee37c6c8d7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x2402803004003004)) (.fork (leaf 0x1b627c4d893) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xfc5f13e0)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xc6d8623e)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x12f65727a)) (leaf 0x1e639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 10 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 17 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 1 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(bitC h 51 0 0 (by decide)),(inc h 31 7 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 21 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(inc h 36 3 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xf61d439833) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x120890)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x14620c11803)) (.fork (leaf 0x1b62ec4d893) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xba15429845) (leaf 0xfedf63ea)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15a2744688b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xe35bf37c)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x17e2ec5b8b3)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x114621440)) (leaf 0x3d86f0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e23b4728cd)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13d673282))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xd85a9248)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0xda19426845)) (.fork (leaf 0x14227c4e821) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x10a60d264)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1aa2d44a815) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x12b8a6)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xb956b236)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0x122e3e272)) (leaf 0x3e86f0dc1b63486505a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(prev h 22 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 14 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 28 5 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 11 4 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 2 5 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(inc h 32 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xf21dc33837) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xd159b244)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1be2fc5089f) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x103e003fe)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1a224446889) (leaf 0x15069928c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x129822)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0xb155b2b4)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x11ae2e26e)) (leaf 0x1f23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ea3cc69873)) (.fork (leaf 0x14624c41803) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x12689c)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x1348b8)) (leaf 0x1aa34c62895)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x5a034)) (.fork (leaf 0x17627c4e89b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xf7de825a)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x11e88c)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x12a64d276)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(inc h 9 4 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 23 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(prev h 0 3 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 20 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 34 7 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ee39c71867)) (.fork (leaf 0xf21d439865) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x104139) (leaf 0xcd593242)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ba2744681d) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x101dfc260)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15e2444788b) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x101147) (leaf 0xe65c5250)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ea3cc6a8d3)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x11762726c)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e23bc738af)) (.fork (leaf 0x1f61ec3583b) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xdbdb035e)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2023f44087d)) (.fork (leaf 0x1c22844e821) (leaf 0x185703604))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x10ce12422)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xf3de0258)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x11d80a)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x126645274)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 23 3 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(prev h 12 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 26 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 19 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 33 6 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1f23a473869)) (.fork (leaf 0x1021e434859) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xd4da2246)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0xee19c1b827)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x107607262)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x148860))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x12a8a4)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xb5563234)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x11ee36270)) (leaf 0x1b634c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1922a444809) (leaf 0x145e84506))) (.fork (.fork (leaf 0xca13424845) (leaf 0xe0dba24c)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x17e2dc578a7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x2bf))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x111e1c268)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x2102202402803004)) (.fork (leaf 0x1762744d81b) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xfbdf025c)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x11f88e)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1021c436869) (leaf 0x13d84a)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 10 4 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 1 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 31 5 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 13 7 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 27 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 21 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ee3a4738e3)) (.fork (leaf 0xf61cc29833) (leaf 0x133e604be))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xcb58f240)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x15222414809)) (.fork (leaf 0x17a2744d895) (leaf 0x14e86c))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xffdf83ee)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1f23d4728d5)) (.fork (leaf 0x19a2744888d) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xe45c1380)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee39c6b8c7)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x115623444)) (leaf 0x3786c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1da3946686d)) (.fork (leaf 0x1f61ec3986b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x12581a)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xf61ac2d84b)) (.fork (leaf 0x14227c48821) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x133836)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xf1ddc256)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xbc5712e0)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x124e42274)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(prev h 22 6 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 14 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 28 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 3 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 33 3 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1408d0))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xd2d9e33a)) (leaf 0x1ea2f45a895))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x14227c1081f)) (.fork (leaf 0x17e27c4d81f) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x105e04262)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x340580a012223846010) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xea5cd252)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xb355f2bc)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x138840)) (leaf 0x1ba36c6589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1e638c69873)) (.fork (leaf 0x15224444809) (leaf 0x144e82502))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xdfdb824c)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x2b7))) (.fork (.fork (leaf 0xda19422825) (leaf 0x110e1a268)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x6a054)) (.fork (leaf 0x1b62744d893) (leaf 0x14c868))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12e82c)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xc3d802fe)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x12c651278)) (leaf 0x1be35c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 9 7 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 24 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(prev h 0 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 109 [110, 101, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 13 5 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 27 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 35 4 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xf21d432855) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xcf597242)) (leaf 0x1722d459895))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x102dfe3fa)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x14224447889) (leaf 0x14685c))) (.fork (.fork (leaf 0xb212423809) (leaf 0xe75c7250)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1d239c728e3)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x118e2a26c)) (leaf 0x1c23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x2023c4688b1)) (.fork (leaf 0x1021f43d86d) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xdcdb2362)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x10de14426)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x7)) (.fork (leaf 0x1b22644a889) (leaf 0x14b866))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xf5de4258)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0xc05792f0)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x10616d) (leaf 0x128649276)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(inc h 8 7 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 23 5 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 19 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(bitC h 53 0 2 (by decide)),(inc h 34 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f23a4728c9)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13be70280))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xd65a5348)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1622bc1882f)) (.fork (leaf 0x14227c4e899) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x10960b264)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1aa2744c895) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xee5d5254)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x11b806)) (leaf 0x17e2c45788f)) (.fork (.fork (leaf 0xf61b43584b) (leaf 0x1398c2)) (leaf 0x3e86e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x13623c45883) (leaf 0x1448d8))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xe25bd24e)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x17e2ec578ab)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0xd219c23827) (leaf 0x11361f26a)) (leaf 0x1ee3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1b627c4d88b) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xb615429843) (leaf 0xfcdf23e2)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xc758730c)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13065927a)) (leaf 0x1ea39462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 10 7 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 17 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 32 1 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(inc h 14 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(inc h 28 3 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 21 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 36 5 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xf61d439853) (leaf 0x13e84c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x120810)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x12620c09803)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xe615429813) (leaf 0xfedf625e)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x19a2444688b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x105145) (leaf 0xe35bf24e)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ea3cc5a8b3)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x11462126a)) (leaf 0x1ee37c6b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1d239454869)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1418d2))) (.fork (.fork (leaf 0x10813d) (leaf 0xd7da8248)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x20230440841)) (.fork (leaf 0x1c22844f89d) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x109e0c416)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1fa3ec798db)) (.fork (leaf 0x16a2744a815) (leaf 0x159eac292))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x12b826)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xb8d6a236)) (leaf 0x17e2bc5582f)) (.fork (.fork (leaf 0xf61bc3582b) (leaf 0x12263d272)) (leaf 0x3786e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 22 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(inc h 14 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 28 5 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(inc h 11 3 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 2 4 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩,⟨⟨(up h 53 [55, 61, 21] (by decide)),(inc h 32 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xf21dc39837) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xd0d9a244)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x14227c4d897) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x103e00260)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16224446889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xb212422809) (leaf 0xe7dc838e)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0xb0d5a2b2)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x11a62d26e)) (leaf 0x1f23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ea3cc71873)) (.fork (leaf 0x18622c41803) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x12681c)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x134838)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x4f01e)) (.fork (leaf 0x13e2744d893) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xf75e725a)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x11e80c)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x129e4c276)) (leaf 0x1c237c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(inc h 9 3 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 23 7 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 20 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 34 6 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1de39c71867)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x121892)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ba2844e895) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1308b0)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x19a2b44680d) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0xe5dc4250)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ba36c6a8d3)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x116e2626c)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1da3345686d)) (.fork (leaf 0x1f61ec3585b) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xdbdb024a)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x2023e440879)) (.fork (leaf 0x1822844e821) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x10815d) (leaf 0x10ce12266)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ae27c4b817) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x12c8a8)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xbdd742e6)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x125e44274)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 12 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 26 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 3 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 33 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1021e43a859) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xd45a1246)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0xde19c17827)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x106e06262)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1a625449883) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x12a824)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xb4d62234)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x11e635270)) (leaf 0x1be36c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19226444809) (leaf 0x145e84286))) (.fork (.fork (leaf 0x18a19422843) (leaf 0xe05b9370)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x2bd))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11161b434)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x79072)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xc214427811) (leaf 0xfb5ef3dc)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x11f80e)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x108a0f) (leaf 0x12de54278)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 10 3 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 1 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 31 4 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 27 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 21 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 35 7 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1e61dc39853) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xcad8e240)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1322240c809)) (.fork (leaf 0x1422744d895) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xffdf825e)) (leaf 0x1da334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x15a2744888d) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xe45c124e)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ba354668c5)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11562326a)) (leaf 0x3d86f0d81ae3484b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1da394668ad)) (.fork (leaf 0xf61cc3583b) (leaf 0x13e675282))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xd9dac248)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xde1ac2784b)) (.fork (leaf 0x1c22844f891) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x10ae0e41a)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x16e27c4b893) (leaf 0x14a864))) (.fork (.fork (leaf 0xa213c25847) (leaf 0xf15db256)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xbbd702de)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x13a8c4)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 22 6 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 28 7 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 11 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(inc h 18 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(prev h 3 3 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ee1dc39867) (leaf 0x140850))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xd259d338)) (leaf 0x1ea2f45a8a5))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1422741081d)) (.fork (leaf 0x13e26c4781f) (leaf 0x151872))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x105603262)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1a22c448889) (leaf 0x1478de))) (.fork (.fork (leaf 0xd216424809) (leaf 0xe9dcc252)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xb2d5e2ba)) (leaf 0x1da2c4568a5)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x11c63126e)) (leaf 0x1be3746d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ee3cc71873)) (.fork (leaf 0x13224444809) (leaf 0x144e82286))) (.fork (.fork (leaf 0xca12422843) (leaf 0xdf5b736c)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x2b5))) (.fork (.fork (leaf 0xd219422825) (leaf 0x110619430)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x6704e)) (.fork (leaf 0x1762744d893) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xf95eb25a)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xc357f2fc)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x12be50278)) (leaf 0x1fe37c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 9 6 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 24 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 0 6 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 30 7 (by decide))⟩,(up h 109 [110, 111, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 27 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 20 7 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 35 3 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ea1d439865) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0xced96242)) (leaf 0x1722d4598a5))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x13a2540e815)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x102dfe260)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ea3545a875)) (.fork (leaf 0x15e27c4780f) (leaf 0x14d693524))) (.fork (.fork (leaf 0xa212423809) (leaf 0xe6dc638a)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f63cc6d8d3)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x11862926c)) (leaf 0x1c23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x2023c4748b1)) (.fork (leaf 0x1021f43d875) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x10210418821) (leaf 0xdcdb224a)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1da3345688d)) (.fork (leaf 0x1c62ac51883) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x10de14266)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x85)) (.fork (leaf 0x1722644a889) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xf55e3258)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xee0e41b833) (leaf 0xbfd782ee)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x13b8c6)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(inc h 8 6 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 23 5 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 15 5 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 19 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 59] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1e23a472869)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xd5da4346)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1622b41882d)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x102159) (leaf 0x108e0a264)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xeddd4254)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xb6d66234)) (leaf 0x17e2c4578a7)) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0x139842)) (leaf 0x3e86f0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19623445883) (leaf 0x144858))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x12789e)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x17a2ec568ab)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0xde1a433827) (leaf 0x1358ba)) (leaf 0x1be3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x640a813024043084)) (.fork (leaf 0x17627c4d88b) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xfcdf225c)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xc758723e)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1021c434831) (leaf 0x12fe5827a)) (leaf 0x1e639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 10 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 17 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 21 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 56 [52, 64, 24] (by decide)),(inc h 36 4 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1721041c837) (leaf 0xc9d8c240)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x18620c21803)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xff5f725e)) (leaf 0x1da344668cb)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x19a2744688b) (leaf 0x14968b288))) (.fork (.fork (leaf 0xce12423843) (leaf 0xe3dc024e)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee3cc5b8b3)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x114e2226a)) (leaf 0x3d86f0d81ae3184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e23b4668ad)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13de74282))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xd8daa248)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xea1942a845)) (.fork (leaf 0x14227c4c821) (leaf 0x154878))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x10a60d418)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1ae27c4c897) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xf05d9256)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xb9d6c236)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x12363f272)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 28 6 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 11 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 18 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 2 6 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 32 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1e23a4738e5)) (.fork (leaf 0xfe1dc39867) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xd1d9c244)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x131832)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16228448889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1298a2)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xb1d5c2b6)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x11b62f26e)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ea3cc59873)) (.fork (leaf 0x18624c41803) (leaf 0x143856))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xdedb624c)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x10fe18268)) (leaf 0x1b23544a855)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x5b036)) (.fork (leaf 0x1b627c4e89b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xf85e925a)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xc2d7e23c)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x13c848)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 9 5 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(prev h 0 4 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 27 3 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 20 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ce38c63867)) (.fork (leaf 0xfa1d439865) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0xcdd94242)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1025fd260)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15e27c4888f) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x107147) (leaf 0xe65c5388)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1be36c6b8d3)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x11762744c)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1fe3bc738af)) (.fork (leaf 0x102a03) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xdc5b124a)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023fc4087f)) (.fork (leaf 0x1c629451883) (leaf 0x15687c))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x10d613266)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b22644b889) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xf45e1258)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x11d88a)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x126e46274)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 23 4 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(prev h 15 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 29 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 26 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 19 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 33 7 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1d239c64869)) (.fork (leaf 0x1021e434839) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xd55a3246)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xda1ac1682b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x152874))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x132834)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x16a2744a893) (leaf 0x1488e0))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xecdd2254)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xb5d64234)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x11f637270)) (leaf 0x1b632c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x11e23445883) (leaf 0x146685286))) (.fork (.fork (leaf 0xca15424845) (leaf 0xe0dba372)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1de39c578a7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x63e))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x111e1c436)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x610a212422843084)) (.fork (leaf 0x17627c4d893) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe214427811) (leaf 0xfbdf03de)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xc658523e)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x1021c436851) (leaf 0x13d8ca)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(inc h 10 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 17 3 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 1 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 31 6 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 13 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(finish h)⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 27 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 21 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d239c718c7)) (.fork (leaf 0x1e61ec39853) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xcbd9031e)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x19222424809)) (.fork (leaf 0x1ba2744d895) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1005f93f0)) (leaf 0x19a32c6284d)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1f23d4728b5)) (.fork (leaf 0x19a2b44888d) (leaf 0x14585a))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x128820)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1ba36c668cb)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x13683c)) (leaf 0x3d86f0d81ae34863056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1da3945686d)) (.fork (leaf 0x1f61ec3983b) (leaf 0x13f677282))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x12589a)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x20238440861)) (.fork (leaf 0x1422744c821) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1338b6)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xf25dd256)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xbcd722e2)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x125643274)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 22 7 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 18 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 3 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 33 4 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1d239c72869)) (.fork (leaf 0x1ee1dc33837) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x123816)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0xda19416825)) (.fork (leaf 0x1be2fc4f897) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x105e04406)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x13625449883) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xeadce252)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x11a804)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x1388c0)) (leaf 0x1ba36c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e638c59873)) (.fork (leaf 0x19224444809) (leaf 0x145683286))) (.fork (.fork (leaf 0xca13422843) (leaf 0xdfdb836e)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x17a2d4568a5)) (.fork (leaf 0x16a2b452825) (leaf 0x2b9))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x110e1a432)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x72064)) (.fork (leaf 0x1762744d88b) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xe214427849) (leaf 0xfadee25c)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xc4581300)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x12ce52278)) (leaf 0x1e639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 24 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 13 5 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 27 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 21 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 35 5 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ea1d432855) (leaf 0x13766727e))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x122814)) (leaf 0x1ea2d4598a5))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x13e25c0f817)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1035ff260)) (leaf 0x1ba3346288d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16224447889) (leaf 0x1468dc))) (.fork (.fork (leaf 0xd212423809) (leaf 0xe75c738c)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1ea3cc728e3)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x13783e)) (leaf 0x1f23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x12622c41803) (leaf 0x14267d284))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xdd5b324a)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x17a2d44e895)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15787e))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x10e615266)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x87)) (.fork (leaf 0x1b22844c889) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x12d82a)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0xc0d7a2f2)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x128e4a276)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 23 6 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 26 7 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 34 4 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1f23a472869)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13be704de))) (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x124818)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0xf61cc1d833)) (.fork (leaf 0x14227c4e891) (leaf 0x153876))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x10960b414)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x2023e4748b9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xee5d53a8)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xb7d68236)) (leaf 0x17e2c45782f)) (.fork (.fork (leaf 0xf61b43582b) (leaf 0x12163b272)) (leaf 0x3e86f0dc1b63284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f23d4798b5)) (.fork (leaf 0x15626c45883) (leaf 0x148689288))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xe2dbe24e)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1722dc5a8b3)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0xee19c23827) (leaf 0x113e2026a)) (leaf 0x1ee37c6b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xb615429813) (leaf 0x12f82e)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xc7d8830e)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xf61dc3a873) (leaf 0x130e5a27a)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 17 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 2 2 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(inc h 32 3 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(inc h 14 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 51 [59, 35, 19] (by decide)),(inc h 28 4 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 57 [58, 59, 61] (by decide)),(inc h 36 6 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a8279aceeb14913cce7758a469e633bac5224f2f9dd6290a796cef7144d3bc67788a169e573bc450a4ef39de62822773cef3140d3bf64fc8efd1dce27aa794cefd13cd3c9e46e82929e4b23741484f2391b209f2790c8dd02b53c7e46c81429e3b23740474f1b89fe23343424f198bae159c2da4f178a92152c47f4f159d8612ec3a584b49e2703f44714f1197b21bac5ed4f0f97763b1c5de4f0d956615bc55a4f0b8cae196432d865d1d7e1cdc39d88fe9e13239c127857b0c95368647180f91b4203fa783c07f00f53c1650f8a211dc7130c4724edd954a3b145534edf95862b14776c57d0afe239c0ac88f09dd32acc4988ab49dcb2b7c2cd8ae09dc32b447668ad29ddf13d406388e89e032a445478a631256299277dca7901d229ea781cf03151629e453d8ef51e063be47758a8b1df628e45248a5b1e063bac77b8a8b1df62a345388a7314c6299452b8a471e0228da77aca4d1252293a77dca7b14f228bc48f8a309e073c0c77d8eeb14963be451e8ef5145a3bc450e8eef1dc23b947748eed1dbe3b746ba8d7313593b7676e89ba9dbf3b7c4e44eed9dda274a774cee913c13b9677289f09dc33b845004eef9dde283a77dceeb1df23bdc7788ef314be29845268a4f149228e451d8a2f146228a450b8a091df63b9c77189e913d627944ec8e4113ad3bee4fc89f313ea03cc77d4f039dd63be477b8a7514ee298c5328eff14b6292451d8f01944e287c48d8a209dff29945318a4d124a293a77ecefd13aa3b044eb4efd9dc6276277dc52711c53bae51f8ecb14813be677b8ef514553bde77b8ef91dd63b9c77189fb13fa27d44f489eb13ca276471f89d69df33bcc5054ef79de2286277acef51de63bbc5064ef59de2286a779ca031d922812778ca111d86284a777cee11dd627fa770cee51dc227ba772cee91dca277a774ceed1dd22742776ceed1dde35cc6b889aa9ddf3b744dc4eed9dbe271a775cee11dce27b2770cee51dc22772772cee91dca273a774cee91dd635c46b789a89dd73b744db4ee99dbe2712773cee11dc6276a770cee51dc22732772cee51dce35bc6b689a69dcf3b744da4ee59dbe270a771cee113963b8c7728d6b1ad2268a772cedd13613b8e76f89be9dc33b847718d6d1ad62692771cedd13653b864e08edf91ba26f276ec8d9135d3b6e004895700153b66004895500153b5e004895300153b56004895100153b4e004894f00153b46004894300153b3e002890f000d3b36002890d000d3b2e002890b000d3b260028909000d3b1e000890700053b16000890500053b0e000890300053b06000890100053afe46f88db11f53af646e88d911f13aee46d88df11ed3ae646c88dd11e93ade46a800a9d6b22fc0054eb3917a002a758c8bb00153abe42e800a9d5b216c0054eab90b2002a754c6ff000d3a9e37e80069d4b1bec0034ea38df2001a750c6f7000d3a7e37a80069d3b1bcc0034e9b8de2001a74cc6ef000d3a5e37680069d2b1b240014e938d8e000a748c6c500053a3e36180029d1b1b040014e8b8d7e000a744c6bd00053a1e35d80029d0b1adc0054e838d6a002a740c591000d39fe2c780069cfb16340034e7b8b16001a73cc589000d39de2c380069ceb16140034e738b06001a738c581000d39be2ad80029cdb15640014e6b8aae000a734c4e1000d399e26f80069ccb13740034e6389b6001a730c4d9000d397e26b80069cbb12cc0014e5b8962000a72cc4af0005395e25580069cab12a40034e53894e001a728c4a5000d393e25180069c9b12840034e4b893e001a724c49d000d391e23f80029c8b11f40014e4388f6000a720c479000538fe23b80029c7b001c23a80049c77001c23980049c73001c23880049c6f001c23780049c6b001c23680049c67001c23580049c63000c23480009c5f000c23380009c5b000c23280009c57000c23180009c53000c23080009c4f000c22f80009c4b11740044e2388b60022710c4390011387e21b80089c3b10d40044e1b8866002270cc3fb0011385e1fc80089c2b0fdc0044e1387ea0022708c3610011383e1af80089c1b0d740044e0b85560012704c2a90009381e15380049c0b0a940024e0385460012700c2a1000937fe14f80049bfb0a740024dfb853600126fcc299000937de13280009beb098c0004df384c200026f8c25f000137be12d80089bdb09640044deb84ae00226f4c2550011379e12980089bcb05bc0024de382da00126f0c16b0009377e0b480049bbb059c0024ddb82ca00126ecc1630009375e0b080049bab057c0024dd3826a00026e8c1330001373e09880009b9b04bc0004dcb814a00126e4c0a30009371e05080049b8b027c0024dc3813a00126e0c09b000936fe04c80049b7b025c0024dbb812a00126dcc093000936de03c80009b6b01dc0004db380ea00026d8c071000936be03780049b5b01b40024dab80d600126d4c0690009369e03380049b4b01940024da380c600126d0c0610009367e02f80049b3b00c40004d9b805e00026ccc02d0001365e01580009b2b00a40004d93804e00026c8c0250001363e0028023000d36360028021000d362e002801f000d3626002801d000d361e002801b000d36160028019000d360e0008017000536060008015000535fe0008013000535f60008011000535ee000800f000535e6000800d0005) (ReplayFast.packedGroup 6 0x407a748c7a70f423afa80ec8e1203a114422a87d509ce3f9c74887c11cba3aea751c7ed206a238280fc8e90b2e13943538ff8a06b1f5481a4f099fba00e401a88e1006e369c6d5803b1d92365c6c88d931d82238c78488eb06b60d5c3aa87d5119e1f043e2901709da1c0c4748ebb1f9a407c80e88e7051e3a8c456878f09923a8475f4f0991c6040c47088eb06b60d5c3aa87d5119e1f0480b87c509da23a43818fcd1e12407475d506785b623aa816c7eb2059419658b8b2ca0c715042a1902aa0c30404471505f86aa23f282ec8e90b2e1a0a82dc77511d93a4674487030f853a267448e910e4d41663c789630f1940762eb85950abe16ca750cea120393a8e3aa88eb115a36ac6cb8d910f0a0a3c80f4f0991ce22b4478857b1e1223c445684c9099e3afc7c286e51d46207a784ce9b0f163fd47845057876223f282ac8231036414e74e8ebea0a3238c1268102a09f1674826c5630ab940b6359902ca097348476a8d22a09315cc75f4fcd91c609240814e5f9cbe3f32823c6e7103541166768cef106e20e475f504391c641061288102a07f040c471503d9d7e1b5c3ba503b8fce3e3a78dc8e3123a03f27f2cfb71fba36ac6c48d851b2e36446be8d791fc93ede7db84d311c540e66278c629e3b32d47698cb6a06f350c81b4fe59fca3c72810c8e3049a03f27ebc65311cd3f967f2809107e60a5a814cf8511e13fa647583ed05b53f7601a88e11d823f747f487ed09a603dc8148fd709a603dc3f6902120721a4435384e50b2e3c6c2288ff8a07340d44744fd791e6409e225844d11d213942cb8fc0a05314342889029204d3a5e74b8ea31fad40168028d4ca06f40146a5503588a2115427387550f81405680a88eca0673b5c47f50319052209c47f502f89ce146a7cec5950aee3e72816c8c711ad40ae452889d11fd3f5e41088f09d2b3a547eb4ea39d463a9c3924f1b8d22165c35390171e361d847ff4e9991c21a44272851a9d2f3a5c74c8724a043143c28990212053257429d502584f64092813c50d0a2214e2812c6e111dd39de2d88e770b5d408e478881d13422082810c50f0a2614e280fc8eb07ce0b727efc4e309693fa67ee803511c200ec3ea8fe91fcd3f7601a8ec11fba3f7c47988e10896112422688e90d22165c3ea87e909e619ec3e08e5b0ea63aec30088e4a03b3a94392501b8c0215727efcfdd11e600d401d8fec9ff722d47fd501987e605727eec0371b2a00d4470803b11c63edc6cb8ec91fba23ac1ab835b0faa1d5476088cf0f8a1f0438184ed0a1a3aec2ca90132032158447250198b5e40647ef4fdd806e365401a88e10076238c7db8d971d923b04475835706b61f5446787550f821f1427687031d7616547f08fdd0ac2239280cc8a91f1e3a6c7328ebea02f13cc46687c0a02b0c8c4a38324a027175c2af85b6a023165c34f85d90ba1403e2ec85dd11fd402e76a900aa01b33b41ca8ceea0170f241c683df07f9402669b841f1a71401e3d188fea00b351c76b8d48a0071c0c3b086cd0d9540061f388f09fff186430b8eba9ffb3e144384ffb8af619227f5c75d1fd53fe633e89890d053fde47387551f3e22b474d864f1ce63afa7face691d7d3fce30a86131d753f9e7f388e09fe33bb40f58fb29fdf13b428c4fed88963ea44744feb8eb63aea7f4c69711c93f9e28c89650a2d3f967dc8fbb1e4b3c947f1c6eb11e13f8634b88e49fbb238428b85af0b6e175c7ee8fdf91e20f9c7e34fdd91523e3c74d8e679cce3afa7edcfd90ac2159c75d8ebf0e061b343934fd98b5e25e42d64fb39f66239a7ebce6b1d753f561c281f107113f4e44f88a711fd3f461ba894706ed3f3e3c689990f0d3f367548ebe9f972d8c1038b649f93055c1f481ac9f5323843488fa89f8f214c1e34fc58dba220c4004f659eca23b27e1c6110d013f06353867c9f7f239c30888ab0c913ef63b08eba9f7723ac7dc894905b53ee616f88ea9f6f023426a88e69f6b23a4126822c9f6718447cf4fb1845a23a27d7c41311e53eb676b833508753eae36887269f5323843ea84f30a313e9e15882ad1d713e9604284c511d93e8e477837106f2377c1c88ebc9eeb01fc7ba888711d93e8624785db0b6d3a6e3c28e9b0f153e7e47388ad0c913e7676286090ac215727cdc15707013e6647986091f2f221c4394f9591ce052c1004f938bde17cc7bb4f918dce1e127c7c78d131a1e2a7c6c5951ee13e2e461888110a2234a7c4c88711160c7a7c3c8f310f2266c43a4f858ff21fec75d4f8391e618244c18ebb0ff221ea7c0c51d11c13dfe3f187e511fd3df621688b911cd3dde3c98f769ef71f3c3e488fe9ef323c445086e5106620727b2cf650ee23dde3cb8ebe9eeb02043184f7391ce10a404581f69ee315dc3fd855c9edf174c4bb85cc9edb10a4215864e9ed7041c0848ebc9ed3239c100893503f93d9e04588ad11cd3d96476876d1d421dc27b1c2ff05fa3ae27b0c30306023ae27afc35706b63d763a087c09eb70b941758ebc9eb3359c6bb4f0f9e1e2f1a7abcf0f17893d567878bc29ea73c3c5e04f519e1e2efa770cee115b93d3e7708ada9e9b3b8456c4f4b9dc22b5a7a4cee115a93b7e76f8ace9e8f3b7c5664f459dbe2b2a7a1cedf15913d0676f8ac69dbb3b745584f3f9dba2aba79ecedd15593cee76e8aaa9e733b745544f379e06)) (q (ReplayFast.packedGroup 6 0x444616b88eaa21f21e44794edb9db6235a886c87111e5442e34088e8a21318c447251078ffe23ba882c87b11e5440e43b88f2a20321cc47950ff81f6238a87ec0f911c543ee29c88e2a1f33b0c25a50f58a6e238a87bc68311d142ae33e88e89deb19e447450e1872e0e7447e4f3d9e7a438454c8a9b15222a3c7808ef521c22a647808a8f15222a6c2a288e314f629fc53490ab149a3bbc5274ef591c2043c4718a7914fe29a48558ef1949a140c52750e1a1c23bc453d8a791dea3bc453c90f721c243d48558a6b14a23cbc84a8f051e563b9c8538f2913c6244c4f250f79de229e487088e114ca29a487a90aa9deb298c5348ef5215543d652680b1149d43ce63d8e9118f943c6474867b12fa19fa877c8e90d22409a876c2b705763ae2875c0c3017e3ae274cc8e109223a62874c7bb131e1f027e4cb110bbe2c4a7e2cfc511dd36c66d88da51f91439e07f88e29ce33dbc73885db1d7d43964a683c6a14f429c4fb4ef19de22a0a804d0091a79438e8048d3aa1c33bc45424f059e0a288a84ad0951465437e47686dd0fbe1db286ecc2b05da30b286dcb630cbe2d9286cc8e50cb2159c31c50d798f61e6463e50d581161f9c47150d38faa41543de87051d75434683482b90f79433e7678ebca19b2e847758b9ea1972dc45b98b6316ca2d5c4a08b4ea193192447350c791c2036c49080d8a18b22bc45488f105160e22861c6a70cf1430627f8678a17f1a2c33d50bd87de23aa85dc157070d42e613c88eca16f239c0ff909b070e36f483950b582aa1a8c47350b3910221fc47f50b191de221c44588ed04f20dc2857cf7b0f8142b63ca879111fd3bf6477827507220dd279bc8ef04f210641b84efb91ce13447cf4eff89121c9a775c6ab11d2092c12788e70d62238a77cc3310f3223b277bc2dd11d53c0e47783cd06e13cce1c188f09e6b3b042404edd91ca22142b286309dbf1d2c3a38eba9dc330ac17d8c2c9dd31efc4c987baa15342a47748ee11dbe3cfc5608edd1e6a3ccc7818ef71df23bac5508a8f1546293477f8efb149e29345488a8f143e2884064850b11c13bee5138a3b1df6293c5268a91151e28bc51880e70a46238a77dca49146e291c52e8a711df62a1a799cf3314ae3cdc7808a6c9e6b3cdc7808f3514e22a247818aa29dd33b9457550a995fa2bec8548ee915d942a679f8abd1e8e3d3c779cee515d13cfe79f8ef31de22a248548f3514e53bce54f8ef1150629e453d8a9d152224b45474ef1a15229bc5368eff21573cc452950a99e623ccc52c4f319e6242a48558ef11de6429c77e50ab9e0a2892854d0951469429e85388e313ea126c4f950a793e640b44fa50a5975a3b445d750a397ce3b3c5f450a197ea41a45fb509f99561fa46545083a10623bc686884f1a1d420e68683d11a1d40268048d3920fe34da804c8ef201234e48418d36a01340244794f2d9aae3b646ac509d9abe3b6c6b04f359e66297479a90951df228e2799cf33213a3c14796509da12a28da782ca1f11ca28847828fa511c13c464758bdb17b23c4414788f0a13707dc473509991ca22142b68630a12f239c2bd86a30ca142565178fb71461424e5478a910aa2153c75f4fbf91ce15ec3518fbea1233b2c75e508f8c6e2392846cced075633ba845cced073633ba72bc5cd1ce2395c75f50898ed623b2738c5cb1ce21732843cb6316ca19ac472508591e621c44ca8878a107106c83f88eea103015c16b507f9132239283ec53f1d7d41ee44187ef10f541e628f88e0a0ef05540fb507591de0f3c1b8507387220e4c75e5071816602d475c506f91d60b7417089170fda238a836c7350e7e3afa835c8ed0dba1f343a488831fe541a615e88ea9fe71db44764ea1900223ba72fc78f1cbe1e1274bcced105e33ba74ac7c312da1f12824c41f04f61ff41b9502382823f42759c2bd078d3ac6477839302820dd272dc8ef072605041bb5013871224cc1c1502d80ba23aa815c1031d7e3b3c7b5501d96c608445b24fe78aa6155447f4fdd897214626c9c5f50be623fa7dec7631f79409e474859d0c2e19ea7f2c03511c23f9447990271fca23cc01a88e11e12238c6d38d911b263c4c7ee8102a04f112c813869111d13c26226844b11d213cc34885970d5619f26cbc7031d753f9601b8d91006a238401d8fe51b2e36ac7848039203e3b046c48ec9088e112c22884551f7623ac16d83ef1f7223c43758fe111c21f54273905511e23f9c28d85410a7a150c80e884710a240ac81688ff2026418c3b18e5b0e0e1c2c43b8eb11d66408c3809048a02723c47c29012a03b1f9c80e5013a0263aea82ac76120a9407647087d509ce3a247ec851b0a7a23c480f901d0f823afc3b18e951d2e15dc75d4e899d12415638187bca03f23a4348901ea0c713b43b187bca01334dc69c9009111223b27f2cd931b22369c784906111c603f448e8fe49e1300d44708f090fda40d401a8f0911c223a4348901ea0271654478857711c2146c809853d20c64152784cf091fba00d46d38d951b2e36446c98ec11d423f3422884550fd2112c47088e710a61f543aa88ad0f821f1447584ed0e063fcc4388f851cb93a866c98d911b4e00d44708fdd11c6040c47486910b2e1aac2798ff89cbb23c41f383c69d471a4433d4f09806a3c2475188e10fda1a4481a88e89d473c2401a88e11d46) (ReplayFast.packedGroup 6 0x488e01f81872279488627b90f8a43f0d3c3ef88eca43b1fd43fb8ebaa43709c4139921991da1f347f9521791d2165c345910a9f1723a42d185071de93b663e98ed90d323e2a90ac8e1228a24648a05213879a0abc1e3521182aa4642907c08322dd3ca66788f28a41b333c6704f0599863284782520b98fe3242904cc5718e1481e62b8c6aa40b30c462350a1a142306a901cc071835428e6038c20a14b4294851520196d22dfa8d8cb69170946e68d78b529ea32cf45a94f4d967a2d6279ccf3916593b967728b089ea72bc458450cd9dca2c0a8decaf1160547068df91c1190146fe8dd91bf18d946ee8dd91bd18b146ee78891bb18913c4678890cd18653c468508f11183942868508f531e9a3d445e850a1a14230227a9d1b71ea646e45cb51b7a36a46dc5c051b5a36646d45b551b3a35e46cc5aa51afa35e46c459f51af9e7246bc5974f399e823ce458c4f419dca3d045824f079d8635fc7b08f069dcb3d247728af2a3ff06144748189217d47f66bd8d791d82015c7d38032a03716843f98ec50aee159480d4fdf8eba12dc761860b099a3f7a827cec50fee185c8274ff19f6e3bac7f851fb8d323b643ed8851112a234a8fcc3f3028947de2188282a013116410a4f2d88ae0ee2841c45706753cc622b82809e8f3d1c79850959e8e29fc84a9083152d3d267a38f491e5a2a02825d04b201147168e29008a393412c8e451f5a38a47228f9cceb19f947c66748cfca3df33ac67d51ed99d233ea8f5ccc919b547a66648cd8a3cf326477351e598f232328f1cc771919478663c8c8aa3bf31dc64551dd989e31928edcc27187947666148c3ea3af3cec6094f0f97163c3a8eacb8d1e1d474e5b08b74a3a32d7c5ba51cf96c22dda79fcb35169142a68548b249e7b42a45914f3194fe3d227a3cf471e6229527a3ca5114d53d666a78f589e9f353c6a951cda39a2c32779d1cd161542a68e690a9161d3d2e7a58af4a39b47347798f4f1e8e3cf479f8abea39b3d2c57c51cb9e962bda7accd511eb140166a29004a01334d480451c99a664022871cd3121c5471e69790e2a097342c82551c59a12412a853cd07214d470e68290a69e53340c794509f9a023ca2773cca71dcd3cae6528f2a9e3b328c78e909f195d3c7678e8cbaa38331a48dfcc55237b31148ddcc2f219b3064788d0a118093cee5eb8f3a9e872f547a14f4597a63d12851cbcf1e9942867a890a121462f347888bdca147428c5f550a1a1422fe2787cb9d1e1d3d5e5cd8f569eab2e647aa50a5972a3d4a7a8d1b91ea242945c990cd174542968528bb0a3732df48dbcb67236b2d448d9cb3b23632cac8d7cb151e732c047a0cee515dd3d2654a90949dcb420c7728f491e822adc5498f389dcb3b94571508394fa3cb65288a669e5f2794797509d93c63cba7accf59213a3cb46ae509da13a35927accf5921063cb46ad5083a13a358a825d04b1a3e420c68a504ba09634a2853d0a71a3a420c68950a7a096349a794cf291a36420c6884f29a0963492773cee7213e32ca773cf1d197d3cae795909f19613cae78e8cbc9e0b3c1484f8cac9e0b3c7465c4f3b9e763c147888be49e0b428c5f94f3ba14230027a1cf431e763c445f14f3ba1462fc27a1d0a117fd3d167a28f431e222f827a1d0a317dd3d168508bfc9e9b3d347a28f1117bd3d168518bec9e9b42845fd4f0f9e1e3d348668baa9e9b42945dc4f579eae3d348668ba89e9b42945db4f559eaa3d348668ba69e9b42945da4f539ea63d348668ba49e9b42945d94f4b9e963d3479e8abb1e893d2e7728ae6a12b42547a58f431e762ae284acee515c93cbe79790951e0a3cac7738f29214d46b668b90bd1a3146ae3fb85650c12449a8d4c7ed11c60d6c475502b89a2238c7db84c92055469e762818102a204da860c8e90d4e430285cc88511de222c44390b906f14696762813b026d468e76180a9011601ea858c88521614136762904ca04723bc1c99022a0f741ec4794fdd91c213ac7ee50039d8e400a8d0c8a911e222b44578f9b11cd467e15788eaa33b23cc44287f510e53dc67628f709f1b3b147c6519b87c63b541cb82ef07f93c5628286031e2946664718dad1b46040a8cbc7bd12d61f128cac8e50c72258431b4f1b9e3641827e8cfd111dd3e763fd8f9c9ff33fe447451939d96029a8c8c38111e1463e32888e6a31b1934473518b8c6a23928c4c63311c9461e31c88e4a30b193c47351838c96239a8c0ced10d7145fe18f88eca2fb3b1c365517b9daa217a8bcc80311dd45de41288f0a2eb207c47851739dae23028b8cecf0e0145be06f88e0a2db1464470516b8a2e23828b4c51b11c1459e33f88e8a2cb19ec47451638ee623b28b0c76f11d93c867768f20a2bf3b1c133515d8ee223b28adcec9095945661b888eea2af3b1409b5155863a23b28a9c32111d9454619188eca29f0c9c476514d9da60d8a8a5cecd0b254526761807aa28f0364470514581c623828a1c0db11c1450606e88e0a27f0384470513d9d8200ca89dc37911dd44e61b788eea26f0dd4477513586e623ba899c37711dd44c61c488f0a25f0e1c478512d870a23c2895ced507f944a67648072a24f3b142ae512583f6239a891c1fd11cd44860fc88e6a23f3b4412e511d83fe239a88dc2d911d5446640288eea22f201c47751159db2234a889c2e111d5))) (q (q (ReplayFast.packedGroup 6 0x3c3479791b517093d0e9578f42a3af4abc8eb4ef39e1a3bca7a5cf0d1e953b967978f0d1dc9473678691cca3773cbc9578f0d237631aa850cf2f1e1a4abc85051b99e1a3cbc8dc51b39e1a3cbc8d951bf9e5e4abc78691be9e233cbc78692af1e22311a9b6cf2f1e1a43328dbcf0d1e5e46da9b5cf2f1e1a46d45bf4f399e1a3cbc79c4f419e1a3cbc7a04f499e1a3cbc7a44f479e1a3cbc7a351af9e1a3cbc8d78b589e7f3cf479f51f5a35a47d2825d1ad209547268d691c8a14f46b485351c3a35a470a8f5ccc123d547a666091e89e574ac47954ee7a562326c7735369998233129b3ccc1198d4d9627584ef1d75409636f902511d94d8e4708109008245129b0c15522ad4d7e4778ebd20e609dc89a535d82fe060c75c50c3a18623a29adc8f126b3055c88e535791da3aec9a686d11fe54d5649c83c6a6a7432c59b8b40a6a319a43328ebea69f44fc488916ea2c345844c5915ca69b1d3c3a88ebaa697238c05790e6a69316dc4b885b0a5db1f449764fa59f4a23929a3c8f30c2222b488653458c22239a9a1c4c90f114d0647388ab0af6463a99fca910a8a2a3a99ec45108aa1f0299dd21d256a3aea99cc485266f1a5c2d7533599da4c14677533399da33bc41d883f1efd4cc67978f0d1e823f24832532f91d208cc0bd8fb0a65b0b9c17488fca6571c14994c7cd0f794c9e1ea8175078d4c962fe860511ce074c991c2471f614c8660b88eb187230ec98fd0dd183e300c605531d99824ac466688ef182e23ac6068c1f1876313462f8c73190e32547958cc719aa47cc6688cc51e3a324c6418c6f18b6312c98dcc35186e43746019202a3e746b467392d723e647248e19315a00a471c81b9314a633460c4bf90c8a62f17fc47250a9905e0e9447853138d16239295ac8ef11061b547504f3d9e1a3cf495a8aff213a4c4c85452b59de642a284ed2cb15d93c3678688e49e5f3cbc249909ca55f4abc95a88eca563327c64e92b10fc2238298acd551eb14c4e7a591cca62313e426590f8a61f36ec6dc916ea61b13f424c924e9f7741b47dd530b87ce4642984c23725a64422983c04d1fca44f2982c84310823afa981c349069a23f2980c7d7068a465a97fca91021e2a3a97ec8e107260e448398f6b1fca485297dc05911d54be647786d90e5e3a9c8834e418da63a8272cce591c823aea97bc0bb01721ef297ac4f909fa3aea954d2a911d94aee3e692ba9cab395447352f380ae4bc601e913ca1eb15842d750fba1f6392487a52819d3a4a02977c95f22d14bb62608ff2a5d73f94025913ca5d3213497252e7909615b47ec52e587a223ba8c5c27125c53a7e3948e9f0e4d39e68848e79231549f6472869724f94b8e145915ea54f4a9c39752e185e23af296fc5d70ace3c644ad85b6a5bb0f2447e52db8bae3afa96cc8ad09a21e1296bccf719f2403466e8ce2a5ab338c6795095829a44ba780c8e50d2a195c8ca518991ca46244b7918a9e8f3d1c7809094a5a715b447252d1a13a124c79752cf9816307a966cced108633ba6d3d16f1b4e450a965cb11036a2c4a734ce6911cd4b264788f33129244ba963c797098e1e2a962ccd119c54b0e47686df11b209fa960cb110bd62c4a95fcb3916814af608488e29ce7461473990c89ccb416c7328ff2a5771b7c72852b9839a073c75c51938112464a95bc5611d754ad65e4902517954ace454842f11e14ac664e921f193d4abe5e486df179539a6264878b1cd24612946c38f25194ab611a823111f94aae45684d11df639cc8c2529b8cae4a6a954c6d70e5e3a9482d52a792b61cb2952c56b105a441a951c4bb1d754a865488a8f024604a475e529fa24e3aea73dce7b211d4a76471824d21f94a6e32e88fea53331cc643529780fa452272bcc871929393671b8e331c9a395a94ac28d22bd393e2d78e4f0b694a4e4b785b0a52333546728cf6a51f3be475e528d871a23f2945c65b1d7d49ee93d88f0a51316542cc8ebaa50f2d045ab52858e52262c3955283897643e2940cea90f19399e47184d10f163a6c73390faa4ff12fc3bb527d8ace442293dc38d07ca44ba72ac65b09924612932c8e1091a1ca49328e5512be41e293cc4b721f13cd62418f34a4ef239c2b88659231d49d67408e75231d49ce36e8e518e4e3944397503d91da3d947bb84bf207949c647686dd112e3fca937c4cd21f149b647087dd09222384260869722d949ae4768ebf1eee12fc8b1526991ce15ec26888b52191499e348925ea0ff226c83f88eca4cb395472891689cc74424731908ea1bf23b444b90dea0bb1a2c82e52639d76495479a52618d16497e2cb8684a4631064918525d825a04ac47e525b8b4a05ec77a52599dea25ec8b35257890e3cd292ac5a30b423aea929c1791d7149462cf859d1d75493e2448f34a49b054c8ab524b91da12ec44b9248a09b1674826524991da1b7490c50318f961f4c81852478fe21fcc75d52458da645f2921c8ed097e462c734915ca4830614345859b21ed48fe83f8419220548f66d48dad227d48ee0e691a6a47320ac4168ebe9d4706142cd8ea2a46f22148805235810a3b8e77188e0a4673bac1239166a46341fc8805223856602dc911522f91e222ac473522d83ae075475c522b84e2457a914c15122ad489e0d781b31d79404e80988f0a0ff41fc20f88eea44b239c0a5820b2249) (ReplayFast.packedGroup 6 0x1d547628597278a4e7c90b91c51f821424283850511ce3bac47088e3272e3aec908909b1d7a3dac7db8ec925be3a443c691a9278e23aa734d157277e4e74734923511c63b248ac830d276e385408493c50a12141c282913f1d76367c2cb939f242e4b7c4738de71d224f2478d53cb8fea4eea9d8c6e727614dce474937322161844892c8e7223a247489253c9a3521e3a9e3c0511e2542fe02d88e2a72f380c6fe8e0b272e44ec8c8888527193cb64749373242d4e8647488e50c0a4e848ab87551e59383e9e1906911ca1d544748e0f11d242fc9e24e0f9c2a4edc474860522ae48d49d091591cd20c349e28509257a4d3a85fc6050a0e3b142828ebb0eaa373409d88ef110a48749c688f123224ddc8f34e1589e61f543de53c391d24f0c70a868b11c9385647288e91c2a442c77590bf0a0e3b142828ebb09fe238c27985090eaa0f1c6e881791b9e4e7c9b9909b1c423edc7078ebb0eaa221490e938d11e246449bb870323cd383e8ac9133061a380c6f28ebd25be3b246d38e911bd6383c7e78f8f27614f0e30288e4a4231b9c374921111e14eee38192449bcf1b9c37488f1216a46426d5c8e100860d2c89f53b18dd2464285fc8e91c2a239430290be9c2b166c1e34e0fa35223ac02890671c1e0bdc47e53c591d2181434590f0a1b34eb4224844b11d2234421e8443080e1024208840f077e0ef41dd90d922ae3b1447487551e5a4f14279850909fe141c28288e111c63aec70a88e91d8a455c3aa8f2d11ca23a49e085050a0e3aec27f88e30ade4ec44748e071d7a36ac6f39398a7634ec4477884f110a390270ac8e50c0a38549dd8eba9c2b23bc1b68367276244bc9dc8e071c2a1c0c4548f85271a3af47b583351f1236943c4937127854f1647493c111ca1a2c87853c39f6e41829ddc7550e06479c9dd8e1d27714ec63aa836d06ce44bc38188a91f0a21f47c4937111d6419c9d8906ea78318144724f2d8272377c47288ef225e181444293a69c2b383c70a88fc9e4b23a47758251276b4d1492c50d991ca23a430293a11cd2373491a88ef0792436489a93b50eaa360c7628f2521d23cb474a53bf91d24ef62cb8fc0a76301449d853bb8e06479c9dd8e1327714eee47e8e0f0dd241ba9dcc6e70dd244c2720c8ef1d76487472053b791d21a2c30288e11f5213cc3ea84b722ca415492853b58fae1f348bf4f2d8a0e14146cb50d98eaa23a434586051b9a3b1481290d911d218149cf50d991ce4d8447890f10a0e1414841cebb1f0a1b9c381917ca73f4e7c4744e699b9a3af47018e0b246a44d29d0c8e9028e4e7c473539989e6142495e9144a73708e49b1522f9b9a469c0a9922ea46b3734776888511d218143aa939d10fa1fbc47890b502aa3e7c47384cf1f1648729d6c44b11d2234420893ad246a4e6c9899398a46b4eb41dd83bd077e112422588e911a2101c204841111d24c4c188923525d24e6c472909911de0f249d08e691b9a15bc1b39109230e44bc432886310c2420c47290d90cca44747759216a1073b247488ec9210623a432d8ebf0dca400c3c4863d099e3cb2841d2171dd6447484d93511f6e4eba734d09911d244d473488e50ace461c73e90829cd31d547648e91273a455c6c18ec511d23c9487485070a0a3aec3c786e70dc623c475f90b526c239a29d0d0992742426447788e5027215bc75e91091bfa381c432906ea743455c89a8e0b27414ece92a8ef4a75301448885399879e23bc91a8ec511d223949cc888521e24e442838505243a4ea443e53b19bfa3af29cad39511c94ebe37287889e5b494488550838b2e16d2792c8eb1c3a36246c38ec923521f9c47180512222419c1be8f2505e623c414a90831e5a0ce41db88391d214e866ec8ebca0df23ac77b911320de245c87493a389fe238a9d6c311246a112c474840727364eb422588e911a2101c2048411262623a49cd8311246a42644779159027e4424432886127464af487853a386224e8c91a909922b223bc09f91871b9a239476493a0a75b4c4c84c88ef22b244ec09c937e9f5323842488fa8a7571a8c7c553a982f24e7645688a927394e9e3f793a5915221f295ec4f309fe4af447053a191d243c428493a0a74723a42cb8fc111c6014447553a191d2165c7e088e9242e3bac9b9903f1e264d447db91a91d35379e4748deb1bce44749cfc6a3242d4e76478936111cd4e66472813d02764e629cdc60511c94e66884888511dd4e5e6fe8e0b22761fbc89853958c0a42629c9c8e921e21a344724dbb9e2636ec87e53918a0e3ef29c7c0b10a06238a9c6c8a91fd621f29c5c8e321ce3c6c044805120e53a963978e511d4a3afa7f0cfe1213149be27c926ea71323cc959875522054e1e7b5839d27054c5e98b81d311cd37068a18dc122814e165888b13038a072c75e507d8a7a41f29c1c10b021a23f29c0c14922ad4dfe7058ebca6fb0f34477856d109e16ba9bdc6a724c14de622a844b22013ff647988ab1ff94dde14788eaa6eb3d1c7a492ff14f14dce77586a322394dc63eb91a9067a1f127e0c4ff1f814dbe885896d21ed479e90e9244a38b23a427988cd21e1433627290f6a5a33c3457f92d114ca43347e49064a35b46b48e252b1a562479a782ccc125623c12794d1ad1e51427e8d6909e9e3b4ac478e51cb9e1a472a852d2af21493d169578f44a36b)) (q (ReplayFast.packedGroup 6 0x23a2a08d18512ea4632a07d07f11c950364788393029e4b22a05c8e30492439aa04c4ed096e17ec9f9534fa69e2382a03d28d0242049c83954059c0e3af2a01c8e7169a436ca00cb5716d94cde2489336a6eb23845329374a523470c9b39290a7ff1f144b387baa5db221c97653fda03a3f2c47e51939ed6464a9fdd1911bfe44ba9fcc8ef0ad23a827fdcffb11cd4fde47384cf0c2a3e7a9fac7530eae3aea9f9c757099e43e29f8c30127df09b415692e2a7db06346bc82b5007e41c29f5c8e9119a3aec7ff85051de94fa6085810d21c23daa9f3c4ff27c54b761e592dca1972dcc8658b4d16ad4f963e687492656415475d53e38eaa1f9c874507b915241ea9f0d1a90eaa43a2994c749265141c675c907122794f7e1d088fca7bb23843ea849122d13f067e088e8a0af33b4677908d20ad3f8e5b1935116c94dde9bb8fe2a74b3e149d253db838e072447e53d9815202ac75c5235872a0ecc4788ebd106e48d29ebd36719a94f56347884922294f4e96488ea9ba341543de87051ffd39a61aa914ca76b05549644fb387da484a9d6c8f107d246429e7c8f107d244ba9c9c3a3105e23c2801c44b11d22344801939320063b1422588e911a24f3c20784110812101c22588e911a24eb48018fb327694f3e47787f527a24f3a9c9c8e911c213cc4379392a7a3141c2828ebaa79f4f1447253bf91da09dc80453b590de21ac4368449089610f422184070812104447288e911a24ed428293c4a76b23a446893a10d163b1475d8f851d1e23c49da939f242e4efc77590b50f564edc84d53b5a2ca166c9da5001a1fa248487f53b79f6e1e12926c18124994e1e3eb87cd22a14e86474850727414efe47488d10d164efc4718ec521e24e7c90b85090a0e239c7758ebb1f0a487474988f11d2a4d848d483bf22660e4c1c69387271623aa7d9c86f10d621b44318ec511d237347d985070a0a4edc75d8f85243a3a3c477813b027e4004472868b279e4f443b388e51b9a39a49cf8eeb1ba2426a9e8c7cd20b6165c96f8fa11eed4f3e804836b259223aa7d9d3c511c94f1e0de928c9ba33edc3c4500191ca04fc34591089bcf0f9c9095003889623a480185071d8a141475d840f0812101c9d693b7272210444758de720021c0c8be5001a0021b9c37186e91dda37346e888f1278e4e749b083e7216a239c9dc8fb30c223814264918f1d7a3b2475f865911c9379e207840908924eb422588e91d8a400c9c885070a0a3aec20393b711d613cc47084112012379c9e78e8d20021b9c7768dd111e24d8485a8fb30f021f3474a53cf881e101c22588e9275a3b1480193910a0e141475d93b70e0645f29e6c611279322b443e4de79d8a3aec4758dcd20021c0c8be5001a7621b9c80053b78a0e3b142828ebb09e6238481286d12011400e22588e911a24f14472500991da453c48c91529f873b4c47f53a19c56389c9d088e89fd3016c7f451758fae1ef29c6d38d11dd45de478917712ee45d29d6c44b11d223449d693c511c93b8e0288f1a9f4b3e947715211a60a3b2475e53aba75623a29d0c68b24a24592829c605110e21f29c6d17912e2445a6cfc611115621f29dad15711d24d8485a93b4a75b4eb4476844b11d2141c2828d9f1f0a23444728ec511d21814443938c9c4301448304d9f9b3e112c47485070a0a4eb44688407081210444788e21077e414c85a88e50c0a485a829cec51d7644bc8ab836711de48748294e2191e223a42838ec50a0a3aec47687491c42487444190531b9a37440aa88e70c224e7443e4e2191e223a4476874911ca18144438e21216a485a710c8e911ca23bc47888ed225e41cc7648e21027e4e848ca88e90a0e3b142828ebb11da485c9cf8f2d1dd6239c3cc9351213648443678fc29c4323a42838ec50a0a3aec47691590dbe485c9cf8eeb11ce1e6484d92111f85414e47686d50e921e649d890d90f5a45f27e1d05b1f6e1eac3c64d9f88964eb447485071d8a141475d88ed0da21f3438187490f3223ac82d83e710c6367a9e0c8872211367e6f488f0a46b3b2475f53c791e205248ab8ddf1e654f0e7db8fbea1b323b436a888320b54eb622588e911a210f4203840908224eb486c93c307864f1c47485071d8a141475d9391246a37343818d9f0e064e5c8f34d9fa2b244cc812837b11e23e146f4523591d2141c76285051d761c0c9c89157246a23a42838ec50a0a3aec38184ff0a1213cc9c892bd1b3e23a476293910a0e141475d87032782361c76484f311c23f0c7628ebb11ca04ec09e823d0c0a23bc90e86d323ce2214731908f22f23a048294fc3a7423f0c11f8e2111ca0904302939f2012485c1098eeb26a2426c3d08fb70dc61e2443590029f8723a427f88e30b2e4e849b94d9fa732369c6cf93710b2e4e8478d8f1311ce3bac7e15235a46a23946ee86051e5948d675e8e031bfa382c799913b0dce479a9e3c44b11d223449e288e49bd31b9c8be53978dce400447553c191d24f049cb93711bd23cb4472539791d213fc47184f30a12369c3498deb0b2e4dca6f4d2bd09fe14246f58de92732367c7894e69a42e2392707c88510f94f0e86c93ad0892112c47488d1087a110c203840908224f0c1e28e0ea7431a2c4724dab89e6142495e8daa9c1f383c9e188e50eaa4e848348ec511d218143458e6927423734474868b0c0a) (ReplayFast.packedGroup 6 0x516e47284c128b5539e4708041242953962ba91aaa7931d549e454e3879e0f1aa70c1570715537e47087dd092245b27cbc8f30e923e5aa6ec8e300b64a72a6dc8f3119a53663aa910ca57f2dc486590db257d535e7649072a7274e4c8548ebca6a34d4447254d596de2cdc7a85211a1524842a13ce4f284e16d282ec5f911d21a8c9cf896d20b9532e3f394caa9a71ab42bd8654a9a34bd49f154cf9dda4fdaa4fcced19de20e4a4f4ee1985630b477092e0a99b220c9d34dd19ba2185c9e854cba5ea3aec38287c2a99316dc4ad85b4a98f15bc47254b79ee252dc89354c591ca12ec3059108a98717642ee8f7ea9832334302937aa4234e4c90854bf91e24c2c1f38dd9226152f64778f03079a52ee6ef913aa97323347ff93a6a92f23a43089496a6174c2c47854b791e23bb49854d9f919a367aa5ac8f102ae4eb29f3c8cd27cd52ce77693aca9633b347ad4ef7811250ca889c8eb2226245c77b54af8d0e1a7c88554ad8c12182c75d54ab985641b461654a98ace19642eb914aa94f23ac1f8805b222152962ba9126a94723c41f88f9aa39b2e44a3b8b8ea3d747ac8e694a1160d47368e68b1ea9432c44589893d15fd527e676923519dd527690e929ea93723bc2b686dd220e26747504e539ca63afaa4cc5470a9a3afa8bac34522e9525e47486a30b4a3bd2a4ac28722bd3e6e47884291f35524e3828f34a5e705f49795491a7b23c1aa47c60711c9523627b84fb1d75522e25c90f8a8b7239444386970c12516aa44c6d11dbe45f2a43d0d71905401e3cd9006a90b175c2b485b4a05b126c81688e2a39f1d9475051d3a3a6473c5b18b6516b62d3c4a08b4ca90723bc4428ea09cc31f343a487c6a2d345a4730916c9e8b3fe4855941311e54d9e4799101130e4412991c8e9030a4c8a858d47522c943d6615873d18594bc69788ec1227a3aec24990f4a887510c477507f910e221483f90b1217223bc6ef836b22aa37249bf50b7a16e23c2958d2b126cd3b9e7739366a3d33b9c8f44f559eaa3d12779cef3163d47ae8e68b20a6cf4d9c8f54f3ba6ce335a7a1cf43255e3cec60a54819e863042a3fcf43181d3cae64b8f2aa8fb4e3c27488e2a8f722e421788e6a8f34e3c28188e2a8ef1a6c4725475a71e14044714dd1931237428c9cd8d232551ce470810927b244fa8f3ce2f23cd4cee99d88eea487490c472526f8e8212ec93754618e925182a2bc7dd28ad4dbe9b788e8a71310a49c4537d87aa4df2792c24d1e4951c64798605233948be6e9922ea19b23a435390cca6b722b447388a925664d6a986c59926194b4e119823725a616d26c8c0f51b2203c490a52f381564bcaa37c233046e4b4c2d752aba556239aa36d05d11d1488630184bb244142ee478842921753c1e6bc8f06a7bf0adc97153cb8ec24f2a845cced19de422c9ef5235876a48d28b0d16111d9496692c88e8a8d718042b0859d224d3d4e8e58f52a8d313f49f154358fa2139c3e0520fa41e2382a2fc45522053a1e471808921cd50fe2fd943ea6334c64473503b91524412a18d431207551964668e14a86346a46e58dbf08a2112c22a88f30e821f9c4719431044a249c056938f11ca519447088872206182c30490d2a86323cc6df8dc92816239c47288ad286151564439102a0770c3c19b8dc51b9240ec47294550e821144225821f08aa23cc8b78f5d27fe221c26087d109ce13c4276877711c63a1c1248ebb11ce184ca3354558e8251544728dcb1b7e517c2288dc91b7e515447288e71b963da4478833711d63e3c89188b72869519e4569102a88b1814880545f8896115447994652863221c2fe9102a86b112c22a88f3286a221c26691051f0a1fec27e93e4a077515419b8dcb1b7e372481d844b0436085c479874128ca1e2c47594310a521f3499e5465915a22a4a32503ba8aa0cdc6e58dbf11c640ec228945ea077112c10b88f30e8240eca2294659ed223c2a2fd4551b9636fca2f5463889623caa30c8cd20a5517e3a088e3099a1344a2f87030e0a3aec22a88e50896085c4798f991ed240a2a2fc7cd0e8211548cb545789825172a2ad45528ae239aa2ec6dd112e1ddaa2dc5612211516627986a30c22499aa2bc741262e24fc22a88f3115a440c44388e4a8ab0c3c6e28dbf1b92114410c822508aa45bc7ae84e7286a23aaa29c8a911e1514647284c10d2e4262a27c8a91f0d513664a8f2aa897016489e543591c650d406280ad271e3d74470544991de0f5c1c6913aa88f48ac75c54458e8a22b43c55115912a4452a21d135227615bc1e885aea88317f49e45147a27e248c8a3543da87a238aa1fc4bb27e550f602a90509ebb1f447ae4eef817a030475c538fa71e3bbc470506191c6439c48a9060a8774ac48f454399d2e23c2a1bd41d283e23f2a12d42521ae23b2a1ad40b122e3f32a19c8e32863439c48b903e9b9f373c75c4f23a04a3c8a78ecc8326d34da46498f1ca85f0224473542d8d225082a15c83b19dd50a6089854511c54086471805b20414b6e2ed92daa5f746a497d87e72041509e73f8ebea84b31ec19b8c7ca84736346c58a91151e4a8408988e1267e238aa10d0ab130a459272bcc731cae3caaa0fcc2b283630b2a0ecc2d18560bd4475541b85f223aa905d20b1e09506647485970d46442aa0bc7131805505670a8d978e0a365aa09c44f11a2)))) (q (q (q (ReplayFast.packedGroup 6 0x56bca2155bfab7e23a2861d0c311d155aeab588eca17f23ac8d487e7217e419aa60c4ff29814f861ab93e0a327362c8c951e79c56479aaebd477047d47f605591fcaa7354e447652578e0a495a82ed05d11d1413630687f30af24132793d3771e4d3c7ea638f1ea14b010408481b3009e44a2adbd5b721494a466399290abab0eb41d78f6a9cbf33b4677880d1072397aab3c8e32706559c47e55d391c64e0c9a555d191ce183c26795cf8d463fea771c8e302123b8a79ac4951e6957367758f12ab97014408c8f12ab93321c6338c72a2bf0a148af55c79ed63c4aae2c08b21f94dae9b590a4ab870ebc1d68ebcab07560c67650ff906233baa14c8e3285243faae0c6a30bf21a1288ed09b1b7a4472aa8c8b12aa156fe35185f91de956f65b691b09c37386ca474f5598ce31ba8dad1b51ea956ee27684f11d75552e5b18b65210e552a9d7c8b525163ddc9d755b9a0ca3d32adbcb3726d556d647388b509a21ab42bd9318aa8730dcaa155b39dd6442aad8c10d11de547c7d14e1bab562db2711ce231c3623f29c2cf5b0591541e8328ecf2a0e4e1281bca9102322a3aa4cca91151e526495050e3a00a438c7a790371eb156be477913b125e44d2914c171245155be547811b2add56b67668ee0ab57436c5a75201a4024292848cced19de41141da83b3212156a62978f14a3e72d8c5b2820b23e555960b89564ab4f094487e55a59f6e3c52960cb4f16da53549608fe2a19f2d8c5b28fe3041e082c86755a396c62d94107820b1eb55686a2693d72a4d4576314862b22b9567e79d8ce4a40355fc90052c1a582419291ac8392469567660f9590ab370494a035599970e3d5a9c9cced272633baacbcb1b2a7d56560bb91a4ab2709247d85591986a550aac7c8f3110e182c88054999d9a5262ac2cb6d2b0956368de9064ab1746a41a08e94ab131f348cb55878926011c3935585983e2e0c7aa8c0aab0755b46775581a0ca2d0aabfd0651ea155f66158c2d21ea1ce447f557ba1c640daabccc0d183d55de61a954318b54c6e98d9542aaeb2e0c7aa5573a0ca2d0c5ab557191e652b47cb556f823a23f28dbd1b7214955b61d983b51d7955ae36e88831cc954c6676953119dd55a62eb85690b65559e1228f12aacb075491451fd807e47f2a49c4952925558e34588e4aac3225444888fea443133491050c38d4e430c4c090aaa143428478892052abf4374601555da86e556e9019204aab31b446f455578f2e4582800d00111c55116479888728894aa69548ebeaaab3dac78d555396c654845b255518d523b6aa0cc8e90c225062aa7d4c70b6d55362ba9126aa6b44ec89b940f2a69552e33188feaa9323a499f94f6a6871e5c9a15547914223faaa2d31703a245928e0caff26da4702a9cc4c12a7147cea908ebca99b1d14a6651c19f92419298dcc1711d6303460f931a9e1b17942f58ebe9e5f4acc2149104a55f1f9c3e34f0596c62db28e6c14b22393d967f28f64a38f471c81b551f882a105c47e4ef189ce1f9c3e154358e821f9ca1a5525aa4a3bc4a8f91cd1e0a4abc7978f0d23823242a93d52723e54c76a93952526394b46778951f25a14cc6a8f8ef126614816a929204a36b3bc4a8f91b4a3bb54948ee5039aa4a40e2772cef11dc946eea928ef12a3e47348dd50a19de2547c85051b99de2547c8dc51b39de2547c8d951bfaa4a547c77891cd237d4db6778936ca36f3bc4a8f91b6a6d73bc4a8f936a9e733bc4a8f8f389e833bc47a04f479de23d1a832d51f20c946bea8f8ef1235d3cfea8f8f3e9e7b547c79e8b3516954016a939004a06f549c81b5543aa4a312aaa0d51f166554fea8f8b30aa7b5494626553b81124482a9cc7dd24e13d96024913c9cf339e47b2528b8cb24a2a87fc08921fd54de09d9156aa6b531c8845533828e455a788d51f2a4a3bc460b8f10a62b549c8e49314aa634e4c7659304a36346c47aa552f91e62214a2254059b9236bca02552daa522392a95c6dd29f954a6479874928a9549ea9388f11a7e22dc6a055279a7e51ec6a0552598821d64621552396ba432a7f4cfe911d548c620c88f3281e48c44d091029cf73a0473d55218cbe083c4735229827648a2a8fcb27262e2ca2a8ec8e7169e2d6c9a9551b9b5a3af2a78cc8329e14a466439290aa334f5c67255179ef6416aa86c34b2a19545647782791e05494e0be9252aa274804852550f91de09e4a875511a98616daa87c4192275543602182c8aa174a84a84cb6304162d92a83c20f166e2d945a09400aa0b0924056932eaa07262422a88e8a71f3bc44718a7b25fe3d029bac789132e1e1a8becebb27ea45f27a4cef11e924dd2778ca4d149e3bc49c788e2a91f2d0c5ab94d4a62f4c5ca4788e8aa0351fc611508991da1f742609088a523513494854ffa7063c6a99fc6010c063aea7a4cf491e8e4cfc53d54fd91da1f3482d530d8e0a4c32934c8e70d5a49a2a7dc8ef1d7a09dc7d154f991c20424a73525789e2495aa7bc8e90d1a43c2a7ac8e90c0a43c2a79cf5516da2e0aa78d36919a153aea75910ca9df0e4447752eda5da23b28a7c13b22b137168bf8dc5229d46960aa91a49eab47347aa50a5a39a42927abd1cd1ead47568e691d49e1f473478750a1a39a4282788d1cd1e2153b645685fd22193fce47688871fe553ae4c19104a9d3238c056810f21cd) (ReplayFast.packedGroup 6 0x16c4728e850f9a59c421e8443204a0fb475a83ed08921d04468911511c62394b38844b0d1617e4858936f22ca3bac282941b11a21d0488a88e300b63a1481285670ac2365cae3906d1c023df4b24541bace64eba75ac8e704a23ad498b86010c06365cae3872f0f7a3fa4a3c941b1c02108c10491cc9d6b23442248741222a238c47291fb1d0a1f3421e844b08861a2c81290b126de45942828eb50ac2365cae3872f1d2a3fa43f187e50e7a506c34f90329d6b2394345844b26de3ad41f683c7079e16fc2da567788921d0447295df0f2e234488a88e30f9a112c345936f22ca1414b3b85670ac2365cae39647254d59de2df85b69daf23442248741222a238c47291fb1d0a1f3421e844b08861a2c2fc8f0121624dbc8b285610d3a14146cb95c7254e3a547f48f7f1dae506a75ac8d108921d0488a88e304a2016c4728e850f9a112c81283ed02ea59d4aef87971d6a18043018d972b8e1ef475294791d9a380275ac7970f9a239434591650a0a58142b385611d6958168ca85b51c9e5812b3ac30904e20c6cb099644ace705d4a715649916a592ab38c8ef204a59c442596489e031d04472868b0bf23c049b791950d4a18fc32e863d215a3dfc3c5564991ca23bc2b688970e821a2c1f691071d42267499396491c9e3ddc75685f911ce42ec98287cd24fd59c647288ef112e11243a0844b11a240941f6884b293623c482c8175078e067488a88e300b659c482e88e4ace3239c1288157035944563f384ff21d1416647288ef112e212ca4d856d220e1d043e6927f0d16592472785af284e3ddc24492f91d5a529e381933ea75f393c9d752d591e2337c80692d4a75f1d0447285f92c1e46548858e3d0f2618f431f93750f164ebc9bb91a9294e23c2742c8e109823ea2836c7cd0e821cbc74a91a9217e59749a1906c9d6b365c75255dda07a3ddcaee4ead8e8216d47568e4f11ca225c731908f284e4c1475a8e851d3a42ec47390590fca3dfc7bd88c5222959160c39644acdf4ba41e3566d8d162392b35c5f1215959a6471938311fa0914a19556787320e7cab3566791ce0944b2c541b91c6016ca0d82f52acd576e47182cf2bb63d6ab32c10d2299481667f91c2a09b41342828d972409598e0a693ceacc305340d6565f9b2616c28c1d183231a2614473542ba85633b2902c741209a5822798cf3105295786af09204acbb4ddc888565b93261d2c76f8d971dfd596647384292caf055c84d54e1885253829acc8e708524d62b2ac68b267e4592a00cb41280255d2b29cf531f92565ab28cf851bd1571e3e68d972b1538064718e012b8d55564718e012aa9593e9bb87849c0337e470082e29def238c0838ef6ac97592c478564d9bf2380488d564b829a0e4c96455c58c2248749e450e39bf238048894f29a0963ca487150ffa1fe33b2875c8e3030e060475c90eb2b8959264778e391c7a15a4a139106ac8f41b47f4564583023ae2911c059244547de1ed91f707b9590e302868b2c79583659b8b412c1a2392b20d10313424402b1fc8e3020e3a1ab1ed16512d2442a858c22b216158ee346963989e64592ab7cb6d1ead570e5488a8f0232508cae1956eac6f4954adf562d9e9258b2b1ac8f3119a54a29c7c8e114ca4e3a844c991211158ce61c953cac63544c86d88e4ac5f23948dc90db2a2558b67a995969da355f47689436ac57112c3a488f2ac171b743934f059e0a238435194772c1658a64b6910aac4f3b8476594aaac4b13443c54f599eee17a48564edb8fca22cc3578edaa00b40147ac4d9f9f0a367a782c8e90d1a13cc78255fdabfa23a2b11d4252415588646693a50a0a1f02b0fc8cd115251843de87fb0ff24f428d2c1d52349587647386a30bf25802ab7d56f152156ae44b9556a36346c4ad591b4ac373d5c8ea5557897e555ab0ccc831e55585ea408c22ac2b321479555adab5a52aaaf7c7cd119a57bab09c1d72345580647385710cb2580293fc79724fd4a7e92a929e9faf258c7eb4fe795223f9c5475611897a1e5c3bb560f8bf24a2c8ca560d9e9a386ab05d47704663c12b04c5070a0a4f4492386d51bd1581e2fc928b0c75581673e8f76ac0723a4302868d23893c1647485f90d4643da9e4c8cd11064f22960d2c11e0958067eb896324ed500ea019574abff17842f188feabfb3d1c7a48a7b14ca433634690ccabf73d1c8de55f998725502afbcc67240d57d67768f9ea4bb2a4492e8a8eabe720d48b955f199a6338c67c91c3209640147ac957b213e33cc67a900d19964832af7d4cd1ba21c0c37391e6abc7300caf155ed89725052af5d2552185437e8a29141242a3e9486f54e58a0a4f4492a94e4abd3014489455e798ea321aaf2cc75190e51349eb8ce519ee470c82590051eb255ec84f8cf319c633449b48c8318ce31baaf1d0a32a86578660b9202aa775484a9d88e6ab63041c08581092b61577e3e694fd2bbb25848b155db81124002a6ad02d1e25541e0aa91249ee7239c1288f72a5832d3c47392c12a0e53528eecced242233ba7a1cb111e1a2c4a8a5c56b229552466bf8d81292152263818e3129114fb66be8d7b27d947568ea8f429e1f3c3c7a151d7a3aa475a7a7cf0f23ad40168028f4eaa7b54f48ee55d9aa7a3182aa0d53d18bd3bce7799540a3d747acaa04f5797123d5aa9fcb1d2a7d52e63aa94b8a887)) (q (ReplayFast.packedGroup 6 0x526c3e68d97220e596c85d927324fe4c1282cc8ef11ca225c2b6868b07da398c82c942707da4c9aa13ce4f1cfa3afc36d9107133a509a82cc8e50d1623bc44b90eb11c6016c46883ed0dba526c478844b2216511482c542791ca225c73194271d523ab2a22ceeb02ea0f1c0ce81ad0d46055c4734fbb91de212c47788e5112e15b436e8ea0a1d723bc47288970ada1a2c46890eb298a3eeca22859f0b3a49449a69470a88b23944688fbb21d623bc345874528e251143fb948d112e15b4a62921d0c0a3ba49954fbb91ca1a2c47788970ada43aca628fbb0b3e1674425933a9f77239487588d10896590a875c8d1257611244794e67a43a3ffc8805095a072477aab3c8f12ace425287dd0fb1ccd49060ba9275a44e06b27ebd2f31d713a067408fd724e94aee3a091149ca31a2c2b685b4a87f1f3447287e3287e23942fc868b24a21b44728872725761cba73fc741111a1e54a955611a0d21f3474a501faca6407c7a45429902e3372aaac5db0b653a66443903ca20b1b74441960b1d4a122490e93f89ca73a7c729565f8f2a597a9a1c8b5268538961448ebc9cfb23942b385b51cfa4652b38d67111e6389415c874920d21f3474a91a9119a465c47193290a0a141ca3a8e1511c2409488288e50c0a221c751946711e2239c9c4815704a23b8c77b9073279d4416479874911de488c441921d22fa1dfc8824fc5909615b47e2522191e618144668f96a93723bc425949aa03f407c5324ea391e6181476bc8872c8142164549084a44723bc42585630fee3f12712c5971c49519e479861128cd59d64788157279d3896712967524463b5c470967111e63a8c30288e49d4713cc7518fb2aceb3894b3888ef11e61d141f6967511c93ba6228963ca44759c446688f29daf59c447987451dae22a4911945511c9488e46688f29daf3b5c91188e32ce223cc46688f11c4a1d141f68f5d11ca18144439455271246846f8967511de592c7b58ee911c6016c1f694792086022cb2292129dd347fc7d9567591e62334a2286050d1651c42b687f7264e4f448ff8685078e4ba4b3a5223ace223cc4668e2507da488c4a288e511e64d54b215223a4461f9cb3888f3119a13fc7748e250e8a0fb447788e50d164884a229643243a4d54721937ca447389476b967111e61d141f692231d32238caaa805b04a20d5c1609001011623344729455234250a41e34e99ace223cc74c88e508a2590a74cd671119a23caaaac8e304a2016c478815707da02bc1ab90012aaa0b8c0458df12c8a3ae40d68de31bb64f3c0f291a69fbb0e841cd88fcacbf1e447bb848f2cbd3896712967111e61d1446888a928aa2392712ce2511c21f7434884911fba2344b3888f30e8a40941f688f11d32238c02d8e012c2239fc812967111e63894470869107da3b5c74c88e300b61d143ee8e0104a212447ee88d108a213cc920902721d6365cb3787269cff505427986170d0a59cc751966f0b7e16c2b08c4910fba1d144778883109658443928e7f1f7538068d48357202d39fe73f88ee9d3323843ee869109223f744688745222a3a642728451204e3d142928e619b2e3982712c8d12ce223cc3a28e25115251544724e259c4a238c02d8e0111a23b5cb3888f30e8a0fb44788f5d02ae23943458605110e42c488193892342592c9648df11ed60d948fb9042a8ab23cc3029454a3ef59741e34e2591a259c44798745222a114427f87e71cc21c14381965511c94b0e0db88fc9e633cc4961565d81165912935c17529c538064688ed72ce223cc3a2902507da23bc42587cd1dfe3804471805b04a249ac30b965ca4d74094477884b0f9a3bfc83d88f102ae0fb47ae88f311061d14881938924d6468496483c7035a37c47128e13033a47dab2ec6191ffe571c90e965d277547de8fb8f229c031f34b3888d111e61d1427f87e7267a3984381965511c941ee479874520f539fe2b491071cfe16e27aece051bf23d72836cf2f27613bfe3828efea4d723cc3a288832202440c90e91a11d8650a66f896449ebb23c40ab912c9f2b3edc77594329daf59c447988e7115a1844b1a88e4a96356cc87e4ff98d2213947fc52bb8b4e4654b078733253559c62cb967105720abc3e690690e823a543f388e300b646a41f692bb11ca3a146f9868b2962094480090d521da5914ab281d502a2506c8d354b191ca239c225905ca83706b48b1d4c71f03177ca6452bb8f9a2394345902511de225c2b6884b29364be488392bb2c1e239c85d93051d6b1d0493f52419be24442b14c1852c524902a66c605299959c62cb844b0892239481283ed2ce23ad413c826f04ea3e048b185f90c02180ca0d88e511a21a2c7e0541b91ce238c128826f0e82506ca5851638e82112c46888e50d1642c49b7963d22ca3bac28291631dae52c47ca91950ac2506a8b1c44b11ca41744734f818e82234434588e109821f44279963b286a3e048b18f451eba45b42fc88e30f263bac8d490bf0916239c02d942924d550fe282943ea96359147d95429a85252c2a0dc8e300b6022cae39000aceb16fc2da4f9591c6022c0eb94331ed6082c7ca4ed7a0ba239275ad67108921d0446888e5204a0fb43e68e85222a238c02d8eb5108e256cb3781751dae239c12896752cee18043018d972b8e3a5488890011be24354b224eb591a211243a0911511c6) (ReplayFast.packedGroup 6 0x1ef4a3a8e852c2246a48cb90bb20ba239a7b6cf6d2c954be694d87331e154a162fc868b0f9a4a9c36886d727a21584b079195091e4a6c4239284a4e723949d782b7055e0ae43e6906911a21d043de94751d0a58448d491972176239c2fc88e300b623c434583ed11de15b444b86dd109649cc88392f9254e581c25f8ebf1d9a39d482c95cd1d014e3647891a909fe238c02d85070a0a1f34477922311061b74425921d24e64f449c693f9254e4f2c7538ebf26ee3b2c88d92e1029a42a4896504da75e0ae4b0891a909fe238c02d84f311c241a4826960911ce3b1412890ed21aa400282cc1071ed64b84144911aa17723c4471805b07da055c78d8ee304a242ec21493fb020e400482c8ebca55f10a47d753afa75e23cc47288d1255e1d1475152afa55e23c49d788f311ca18143458fbb11a20fb49369283275e239446888f3255e18149bd528391c6016c79293e120023edc3a29455250651ecb258db7015a02bc81393e49b6f238c4788dbb1e2604247b58f19a0e60a2489852afa55e13cc470516b91c21f74248916aa55f51d447888e50d164ebc4798fbb11a20fb495788e702ae1d14a2a92b32342592c9fd93cf26ee0a2c27f88e300b609447b58ef71e36410c839924123523edc0458ec91f9e59147bb966f0b2e3c62957d3af11e6239444388d1255e519a82cc08b2c8a52c2b2ec8f311065972a6fc4b929bd4abe9d7874511e5597690e9100a10b23cc7c29084a75f4ebc74288e4a75f3eec9d7965d255e239446896710bf2239c47182510c06180402d83ed0886365c3a087cd08921ef43e2947523523c6c6fd810b021a052ca5881ad217606e46ed96092a3e44d26fdc8e31e2637ec7b552e185f64b8273bce771d7d47fe3e68d97232d4abe9d788d1255d59763e693af11a24abc471805b11ca17e4300860311ce365c128874108921ef43e2947527a246a487e8ec72cb958f67db9432a55f1f3427f88e50c02180c6cb8741255d4ebe46893af11a258f447188e50d1647fca3a80ad21e147fe2cb91ff11ca1a2cb1e88e300b641647dd88d12ce20fb46db83ed23fe3eecb3787cd1f361d34472868b089258f4471805b11a246a487487c50a0a59cc3818d9725e23b142b08f611c9e16bc78c870d2bb936de94e95b301da36dc7b59669281e106474153af91c21a4427993af0b3e167476f84492bd94ebe22591649b6f016c1f68dfaa3ff3e6c20188e511a247fc28287cd1f361d3422483ed2c7a166c34596291dd6238c02d8187030236dc8d487c51b2e15847b0817520b259c49d7960525d244ec7048dff22254ebe47288d123fe14143e68f9b0e9a11241f6963d0b361a2cb148eeb11c6016c0c381811b6e46a43e28d970ac23d840ba90592ce24ebc7b5960525d252ea9d7c8e511a247fc28287cd1f361d3422483ed2c7a166c34596291dd6238c02d8187030236dc8d487c51b2e15847b08175030a50cc7db93af12b61c443859676ac0b58142d7870d2bbd3c064718f6b1d7a021ca194f9b91ca1a2cb1e88e311a23e6ca3a80ad21e13e6e472868b2c7a238c02d90591f762344b3883ed1f363c047cd88e511a21f34345963d11c6016c82c8fbb2ce20fb40ba859b2b66042c08687412b523fa46fd940f08323dac766903d08861054a8f92dd1c2e44dca638fa0ab5337ecad48f6a9e03165c94e95b31e0203b4a0784191d053c06471805b07da4a74ad980ed2cd237ec7b54e83acde1f3434587411bf63dac76694b1207a123c2ed85b1079e050489b5669a96244d46ed8dd503593e6e3e688e50d161124b1e88e31f7623441f691a90e823d7c3e285050e06365c225967324a215848858f9b1f7611248d4963d11c61d0422588d111ca1a2c3e68f5f0a0a1f14381925122163bac6cb8561232a0d641aa91fb00b659c4b348fbb089246a4b1e88e30e82112c46888e50d161f347af85050f8a1c0c928910b1b2e15848ca8e8307da59cc8fd96711f6e4ebc4238f0111ce022cb2292e3252a23c43c2878d116242b2b34d03f2cd2042ca07951f22123b547d28f0107fe10149129149288a3daab34cfbb08962344472868b22163bacb1e88e300b64164b38903f2b523dac1df913b074e0eb421e96689f3759bc2df85b4a75f1d04b0293af0f1a3e3c47393771f3556a61df94bba97645626fdcdfb1fd152c66f18dd903595296a5287fb22614a7694e94b0ac7b2344224844b11ca1a2c9d0963d0b3a3b7cad455b391c6016c81095b31e25419e8338dfb9bf64442a4dc289071551168af9644a0b3165c82c55a98f9a13fc8cb925921d256a46cb55ed91c257b47d4505987da2394345844b26de15b47dd884b2ce616fc2da51cf9d364a2ab1cc6912c7137de9bb91109b6f43f48888db71bee5912875c0ab22793eee47788e50d1615b444b8fbb11e6531491087f524a223bc4728fbb11e6181446883ed21d64ba41e391ff24421fd43fb93d0a1d723bc4728fbb11e618143459395112e15b4a6290eb11c6016c46883ed239e1fbc90e88f120b251142df85b4a0b3141c34251cfa39e44027ddc59711de212c7dd90eb11c623bc472856d0d160fb482c93170bf2180430188e72936112c9ac83ed264d4d662da9359248e141c2df8f44a6b3239c128805b07da23c485d8f9b26b2055cb2c828b051236f46f28f732c8a3af40e081aca93723bc44b856d0dba))) (q (q (ReplayFast.packedGroup 6 0x36cc9ed88e709fe238c27988e10a0a51e428386052c3e5714478915928925314a6395b11d924d8c0288f1328ee3bacb078793275d4f6e476900922fe0d24a4b95af22b2382c70e8ddf1d7a01049b1805127b608e447e8e171ed644a2a4bc885243a21f2781c8ef02763c0a88fc6050d1642626e4cf6729213f767b39148a98b23bc1e78fa2ace3400c75c5059881e101c225941311ca41644748d831b0223ac87692e311e24f1428396709c1b0fb4b3953a7910a4e9a9e4c6210ca953d67708203286d59c63028ec727a214143fd96709be74024b0188e0a0b3112c47488e50c0a41644768ec7081e101c2048411089210f42219413204a37c46f9826904e223bc44294f511ca4164476827111de09a46f98df108963b1c204844928264f2447554f5a9ea362c706850709e651e427f93d10a0a45e447088e30fee15947b5934f061a0d243aa93a7279a23c479988e7298a3f72706c8eb110a23a430288ed1c1a0c341998dcb1b9236fc1958755222a4e9c87488e311e246a487883e728ee1a348989113222245bc8638e1701ea23f4891911f292e066c1e34e0d91d62214474860522a24e1c9f188e30eaa4e9c3de88f126161c141f396031dda44c488988e11c1a385c76e919327ee239aa7ac8eb04e223bc44282691be637c447486051d8e53d444286050a0e4f4428287f70aca52e49858eed253d53d6a7a88eb27c24e9c47894bf07ce4ea475e54f591c61f9c874876320dd464e8c98205041a23f276ec6051d7648742b2929ea74f1d549d354cda5d20f1a8b3c8e90d0e1a748b353c991d24f247d2888511d218143aa93a711e252fc1f3960311c2020c75e8051299a3b749e853c991c613fc9f1506fa0de23a276ec68b1db953369f09110a0df4954860505991ca4164837826f11de112ca0994cd0fee23a476393d12789533682c906f04de23bca09844b11d25334812874904da18144418df11d8e1024208887d2792229c44f94f508961a2c47454f591ce23a430288ef11061d24a7a850709fe4f44282917911c615942d0929f1d423ccc8858eed1d563bac34f909b1ef602246e856218d3e1aa48565517a15a545a6e8ce65242145e6477850727a2141490e856522f157be47883e722613cce7998eed253d41be22588e908921d2482c8df31be2102421e84432826445447588e320de11243a4844b11d2504c7639059204a57bc47782710e921f346e8962111ca22a43e6874920a6587c7f987fb0f623db2b10d0e90a0e588444388e4a0df23c498594bf07ce41bc89895cd11d623c41f38df31be2141c282901902ea528c47395c51ce940666f988eb07ce438c27988e11ed63b1c9e894791dda1f343a490251b06168480c93d12356239280cc8ef04e22394aef8ff30f323e949a78e0d06a24a341a9823920324d8c79094c51d7957366f888e911d623c43a4930b1dda3b1c3e68dd10f824cacae683e71be63b1c47494e30b4a595447255cd91de573483a92a311c9573647788830e9254ac3bc887d243a458c4724e75a9c623baa62c20523254a8e3a4932b0f9a3744a2e84bb25464f9492a921d224d41d644187790ef61d9c43e90f92439416682c88a908921d247638407089623a4a0995ef11ca41d44439053298e1fec9e893e50d1653127b6c4bb27c9416620788f127be23aab38d01b2176531c83a50bb8aee4a7a9fbc6a327ed39ee7318e7b1d7d581e4728897298a4872957d2af11e53c2e466941311e54be697c87311e154afe5a0951d16ba4afa6dccdb91b7e454a6e1cdcb1b86454a9c6c8e1255a4852994c44b28bd3a967a491cb160e565c5a191af1c3623929a1cfa522dd4a7667b9315a3864c52a1fc59725bd49c6248884b0b71468e0eb91a311ca3e9403f9270a32b3e9403f9160a547159495151b1a36646c29b5cb4f26d5569e471808b2b4d4a164718a7b25fe4db27dcc3e91f8d4c564689314a23723ac88d894b1f71458e476874b249544ae17b912aac4b1f9cb12504d9f6e14c487e53458c224432ad9c8e300b656cc78d93449e4b238c02d8f2527c23c4a890c8f31152536a6ebcdd71bc24482b08c8e320e64a340278245022a3c4a9d7c8e7115a3e7c3c48eed26ee46429a4c48f269149ce47288d124e64ebc47987491d454ebe93993af05722394742868b0f9a0adc83488d107da1d0488a96110f7a238c8d4904d00b623bc8b193af05720abc4688741222a238c02d87cd20d21ef4a3a96110fca1f8c8d4927311ca47ec742868b0bf222d494292f9232a159c2b0943f27a24a74ad986d10dce3edc08793430f123a9442385ab265242b28b1c8e704a2400486a90ed2c8a55940a881d50b2e06b48b19156a6531a748c05273a75e0ae415788e51d0a41a446883ed11e249cc99487490c0a221ca3a84ff2c22238c8d4938d00b6581c9d782b7055e0ae4468906924e64ca4a3a88e51d0a1d24b0891a909fe42ec47388e300b60fb49c685070a0a181447891fb0d1659c4ae287e30fca4a1497c9195298e50fcad992bd020e4164839964b080244d2b03d52928f6592c6db825128ce239aa1fc7e50b5250fa939c8f324e623949d782b7055e0ae43e6906911a21d043de94751d0a58448d491972176239c2fc88e300b623c48fd83ed0fc61f9494292f92c0e19bca6e90211f6e3db482c560791ca4ebc15b82b90f9a41a446888f30e82) (ReplayFast.packedGroup 6 0x411caa65061a8f222b4308805b20c23edc6df8ebd1d923c4c78d8ff11dd643247398e9126ea4ebc9d8857927a14b8e3de850527a24ec48be4d839d7259149834d819ed6112ca0990031d7a3ae47f28049228a3c6ca3b8d80a9df23a42cb8dd51bba4dcc34588e4a6df23a427990ef2c721864869509b8fce3e42893c44b11d2449c30288e4a24f449c22588e911d6426c34588e4a137112c4748597282611248608e2b1c5e38c484d88e10eaa10249b790b128323bac4738ef70f9a365cae386d129123a54771937721061dfc47894bf10fa0f9c75e888329de4ee26c0d41911cd4f4e7d293c1a782239284dc8e90d224712893c44b2826449c474859722ca1a2c47251279d4241642048411089623a421e84f328f213fc28293d111c2238c9288ec5224e3bb4472868b110e51849b78dc90c863bac75c88e7224a426c6ee8089211e3c7c10391f91152090c47895d724464bf49e94ea19d42360413888ef110a23926c0cd811b0623ac876840f25c63a84763844b282623c443388e90b2e3dc49e893c511c95536474954d27561a8c9f54ea19d421d54207844b11d2504c7cf887d115223c49ef88eaa8a7360c6c090ed25c6514a7cfc60511c93a8681282711d4235fe42588eea89309c48ac5059a0b223927eec8e91fba4302871d0e32012381c6fe9112a49715b4a415059a0b223aaadfc083269d416622588e90c0a416420784110892504cadf924b11c651244768d7f1dda3e7c82c807f0106587a7cfcf9f1fae400cb38939d1dd625f477b868b21614e764748605242d59c682e88e69aff504c22588e90c0a35fca3c868b21e135fe20494130892112c474860520b2110c21e8411081e56fc3aa924b11c651244768d7f24a63f5ca9b88ef274e4c2c9bb88f107ce400c04181071d8a580c9a787d727964f44b3890d1078d420e3aa90829f3f5244b098fb711ce1a8c7cf4d7fac0623a43028d7f1d8602a494b807f1b925244b098fb711ce3efc9d588f12592525c477907300820424a7394730472437e1a4928ca893504c224844b2892492c47187552c0656fc81288e90c0a416420784090822221c86f88f107ce4e7428394790a0a4644224844b11d24e74a09841120b25124adf924b21be23c447190250c0a103c85a8eed11d251e444387552292584c7d2807f2431452647388ad0d464c647db949122923e9490c50b59fae42d490b5191a25e46449bb9075252e1f3493f921120e63b2473c8317243257747d296132c3939e60208ec91afe51cc3458fa500fe39e2908c8ef279648448bc5075a4a63f5c76295371d764f2c477539da826112c9e250df91d222a4a3087fb0ff24f449e2524ba7ce23a2b0fd0031faf43b47eb55bf8896580c470532787da0abc99352ed91da1d249765449a89256fc3e688ecab7f1124a2487d711d641642078407089623a4a09960311c21f348bf8dc500fe400c8768eb90eaa4bcc88a88e2a8931d54224941328921f04adf87e711c556fea24844928261f04225960311c21f9c22595bf11d65124b0f905901524f6492990031d8a221422494130f821ef422588e90c0a103c203840908221c146cb924b274e437c456939d0f06373478a8dc32249437e86f86dd097641d43bb50df91e2400c20784070812104422588e92012370c19b90df099e541c47355bfac06504c475944921a24bccb0f844b11d2181482c840f2ce24e9c47883e71fba56fc77a88e71dd63bdc80191a31d71437e478937526ee4c2c7768155216a3e7ab38c44b11d21814a0990f128ee112486892f30f7a416420787032ce224dc22588e90c0a4164208941312fa49547618eb92006041c86f93a7034a23c48ab9361299d59c6adf8ef511ce3bac8d18ef72ce13f762d283c6ac3f1124a0994490f82587ca09844b089223aca2487bd21a223bcb0188e1080e0f3c8ac94c7229e1f0482c840f08223f74208840f20b2101c47783cf229e4f6447592f31d724a5c76195af22b2377c22588e90c0a10f422194131ece43546d988e70fca1f8c8b38e9310fa518485988ed201245fc76a83491c16387475e939b11f93f7697993d91d7223a430291490d163dd2b0fc7e711c53a4e4748e932c6d4a5e0439296a893112c47484f311c213fc47188eb28924bcc82c961f1d72400ca3c86052826485c77586a31fb94f6e47783cf229d3f7677b88e6ac3f112c47484ff11c613cc470850528f2141c302840f0822504cb0f8885292e37247ee8fa52491587e20388ef079e4564a63844b11d213cc47094790c0a103c208961f27b61ec422588e909fe238c7db8f6701161e144738e8d27a215d43518f9ea7b745243458f74ac3f23bc1e7844b11d211244758605081e101c2048411087a110ca098e952b16587c7db90d527b6239c1f395cf11e1587ead788ef079e45646ef84ff11c613cc470947929224a5c476961f11e253149f48e20a893112c474844909fe238c27988e128f223ac20784070822504c83483bd1d2a562ca24844b11d21124834958b11d60aec1e083bd09fe238c282850720b2103c2038409087a110ca0993db1d72400c6dc808911ce57148a75449a892141428386051d8a4f448a791e70efe525aa24d0ed2922452494b88ed1f4a221cb0f924911e2531495e8e20a29f453c47753db9f6e3a5427f88e309e6238428294790a0e18140438f6721aa)) (q (ReplayFast.packedGroup 6 0x3ea447286051d3a411c2b080832006447c03f9313298e101c475913d2a2a300c2258b7920b22bb47a591eb11d211247d28fa9166e2d14a09875511ca181474e8a7b1e8e594c95f959928fe3cf48e98f4f182e308c8ec8083200601fc47590ed223e333447793a11db2411c2b092ff2626103c2038409191e10f422191a927c2245c1aa84f328f214149e88c6714ca365cae38ec72662562c6298eb92c1a1f2c81c95752642550463991e528763f4c76388eb11ca1814041807f2c8a0fb497590eb21c6033475e964b274a22a47c886251f6e410c84b4fd395fe3f24a0c921711ce2d3c34f95b72636316c6378c89289a4f5c7e9844b11d21814a099059242e1aa434f859708921f2c2b0856727423b64647887f2166403c42385b119fe123c38f90f3210623c466f900d23da57927e9c87d274a3f4c4788cdf1daa43d480691ed19ca4ff467f91bf2a4a4f4caf8513da1da23bc474860527423e947d4859728324f1485888e70a0a4f447718ec71d72015c78d80cd227a0efc899915920e6409484188f0a7a732149b45515a08e531c20395150ada2392823cea111c6112c47494130b2e59b47e04ea19bba1d5482c840f080e1024208844b11d21124a098ea111c2411c7d29313010601fc80188e5223e181447790bd27423a749e9918710c2165c7d09217278a4b7c282929f1d7223a49e285050c0a485c775941911ce165c85893a111d63fd447493c50a0a506447385970c0a4e84105940d26e63e748418dd920913fd67fa9483077635fa73dc8e90b2e485c2df94c8a26b44d4804917f1c3a0d2447e544991de0efca2496449d3b23a427f90e90a6a4962a4ed1a911d643b41f6805b1bf5411e75088e120b2112ca098e0f11ce411c474859711ca181434594c1242e42c47758ef711d5411e82388e5109623a42cb86050d16485c9e2888527423e842da85050b76527436993cb10123a7473d5047a08e23bc75088e1081e504c225840720b2377470788e72c26448c4748597087a110c80188e50c0a1a2c90b93c5274242c4354869f0a0a4a7c75c92fd11de239c974954d0b6a4d7c2ee820b0412080c84792dd1da642ca97ed13320e64bf46f59472a08f448c75088e10eaa103c2038411089623a4224941311e2411c4748dcb270e50bc7188e2f1c561c0c8419559204a370aa17d42f0a0e1c143de5047a08e5244b0993c2a08f504c224844b080e103c3aa8ddd1d42238447788f1208e23a47638271285e141c99587051e59411e89190031d72411c7608de5285e44d47188e2f204a420a823d00311e2112c7508ddd28263ae4760942f1152400c75c88e127b21d5420394130e06411c47888ef1b1209dc89a956d0dce45da823cebd1ed63f9489f9301208d4a7e47785971d8e09c494f91590b764ba42da547391de238475c8fe52a9a51cc86f91329b03362480188e10eaa504c763870327b23ae46c08fe526e251ca707d05d11c93cb68ba917ea85f23a42cb8fff1f1a4f44b2a88e4a247112c47485971d4223846ee8755081e101c204841128262394891942f0c0a4e8434594c120ba4f147db90b11e5a239c2828eed2c264a7c76387031c1e3a84470840f08963774208840711ca4174473961328261024a17900311d218149d08f2d1dda4f14282929f1d8e3ae4381912328d6165c34590b129821d5443088a911e2053c89388f110961b4c9e58e4110124ddc9cb83951faa23c2893d35f1b1204247f291271b01383e707946110fa23bcb2888e1081e584c8018755080e504c0a7935f22a23624823565191e259447c89025209246a48048dd91c163602823d3711b01449e9b8913eaa9b3f9402483bf077a43aa9adc8e704a24d6a85ecfa526264422707c6051c1d3a8622588e91d4218144724ea1889623a434891c49bbb112c47488e50c0a1a2c6ee91c511c1377622588e911ca1a2c30291c51bba3a8485e900327b25534a09844b080e103c82c8755224e411c6ea88e911ca1a2c30285972832485c96f8fa111ce3bac7ba844b11d24164a0988e5278a1414345941911ce165c6ee8ea1217a400c9ec8dd51e3e47e4121954d0812101c2078755224e411c302843d1232584c75c88eb21da015c8718ebd1ed636047f293712732365caeb94b71bda49127bad1511f4a3dd4884918710c2520a7facebd1ed601247898ff5207d520e47590ed21c63af47b58ee328663fd68d48fb70f163a6c7fa5151ac2645448bf8eb91c063af47f29472a48b0b3c89450bda826112422587551bba411c47488e50d16181485e9521230e505447085972832485c85888e71dd63bdc47550bd889623942048411282650baa0ac8e909e643bc25b94149e67094477b542f91d21a2ca0c942f22455536a09844b208e2394474954d09e651e44708f3311d623a430290bd11ce3bdc77592169e67112c474954d09e62384282947907760f041e18ddd1baa504c47286052742449c7508755081e101c2048411200635fc75e8f651d72524404588e7217a23aa891c8e90d161814a0c92171dd6448a6bfc6051afe40246fe8e0b22764e9c7998703272e49126bfd02504ee35fca41554d889623a4472868b0c0a504c878504791d253044724ddd91ca112c47494c111c537562048dd50896239420894131bba23a43028f2ca97b23bc13c94bca17b22b44748611217a0f9c47885970af6) (q (ReplayFast.packedGroup 6 0x4d7402c81ac9d3b4d549d2c8d111d153be14494a2a07b31d48f2943b23da47d480291c7238633dc67293d7289a42c67aa8c88a5cb213c97250c1a3520d5c3aa93fea0b33f24acb558d95fe2bb47e4958ca07f40fc7898fb7235222b43aa8784aa4b1e743d288fea76b23c421493b4a99738ac7138e29299537a63698de8a6231854988520ba61a3e7475d4f8791e617f44558f86a23f112ca0988e9223e238c27f93c511c9447e22588e9223e181447251bba376482ca929321a1ae314a88fd11f11de4c8422588e920b2165ca0990c111d658e447088e50d1642c47838eeb20ba239c77b93c50a0a4e843aa840f080e102496f903d29de3e149d28f9d1d3a221c841902522a553be88f8ccd11de112c474905929de165ca098449218223acb1c88e111ca1a2c8588f071dd641744738ef720062d3c59b8c6714ca2bfc3aa840708122de4647843d088623c4a0683e71e3236240848ee300a2432ca1991a9059e4ddc145808b276e3ae44358fe51d423a7490a9129298e37b4a394f199e3223c281ec8ed110e1f349d2903d11e2503476483e71e333c6475e511fa642112c4749059282623949e2850527421a2c2cb8755081e101c442856d223e48748238fa51f424b7c9c3903ca643112c474941311ca4f1428293a10eaa4c846fe88850ada487482388ed0f3254aa6fed377282610242038dfd089623a482c8597218223acb1c88e10d1642c47838eeb20ba239c77b88ef1f9e23bc22588e90b2e504c86088eb2c72238434590b11e0e3bac82e88e71dee400c9e2850527421d542078407087a110c7c293a51f3a221c9e888ed1d8e3a8474e94c72c263ae48418d9700ae40948248f8922b238749b88e1329fd3f3ea068ebd1ed63b24771943323523edc7e7943f1d214c86a0984490812101c4728dfd089623a482c94ef0b2e4304475963911c21a2c8588f071dd641744738ef720064f142828b4f27422cdc6338a6515fe1d542078b79191e10f4221932128261024472844b11d2165c47593c50a0a4e843aa856d243a411ca5b88ed27a21e643e690d8a64323bc66690cb1f0a4e947ce888727a223b47638ea11d3a531cb0990ed1d72420c6cb8057204a3e248ac937107764442865caed1f9229ec97f9331220a305c7a591eb160e565c5a38b4316ba432cacc948118464c84adb931b2bb23cf48e991d523b254f463991e5287623ac77b88f119be52fc1f3900d23da3b8475e8f6b22623b247719433071a0d5404593fd21da42848898c5d1eb631bc6018c8925be46eca2690f3190a482c9eb936919a6483467292d725aa429a6fec8eb1bfa380c7058e0721de44ec9d395eea1df0ef41dd91129e5323bc75e82751f45429e8538f289e0f23a430292169c37386c47251059d4a55d2a77c44b11d253bc476927311d555ae47687cd11de220c425952b2ad644129e0c68b278153be3aa844b0892504ca778ec31e0e43bca098f07089623a4a77840f00fe584c47386110d464962877c8e121de434a783c8e5089623a4a77840f089213cc470807f2c26239c308841128f23c1c7db8dc9252e13fc2838ec30eaa101c204843d0886504c3458ed9292e4f34a09844b11d2141c20894ef09e623846e4840f00fe584c47386110eaa3b0ca4b88ef28f23c1c7db929709fe102421e8443298e37744318f8511e20fa4745810d01da03ac07795671b6e23aa745c5071f0a23c41f494c711ce18443458e8b211d4f369e6850711ce1844a4b88ef1f6e3e14a3091a90f0a535c9bb94b3231951862838f8511e20fa44738611292e23bc7db84f311c213fca3c946111e2043407581092ace4d7aa30ce8b230a46347758eed1e264fec0279662a79b411c9e694610ac2189443f8d971d7646148c6866d0d3a3bb47c891a90f563dfc76a88eb07da56cc971810b204a44d27c8cf910f0a4ddc9d64e8b8a0e3e14308949711de3b6434584ff28f2535c8d487ab0f621f9447592f92b66166c92892131d164a9aa6bc8f10f0a3a6c9bb928b29ae404aa77c755089623a4224941329de400ca0a8107217a141ca3c84ff0a0a48bc4728ec50892112c474850527a213fc2839003282610442038755282a041c6c68d8b0302103c20486050d164934a638ddd1b9a218c3fc921d279e4eb447888ef06ce0fa41b583c7211e5484475912524e60b4c8308df2a49b112c47485050a0e1d5420891a7249a239c4788f851b3e18bc823522f91ca1814345922f298e37744319108a45f112c474860503021d5420891a7249a455c47388f11dda48bc7c28d9f208e18948c7918d1dd63edca1988eaa17b4f1447254ef880e102422588e9282653bc7d293131d3a3ea4431886f010642f484c88e5298e15849d0944911de23a42cb90f1216214149e88f851d8e23ac478964b1d7243b49af8fe5289553bea77844b1c1d53be225840711d60fb4a09905900b6102420888e729de59b447594130892112c3aa88e90b2e4dbc47093e728f23ccc2838251080e103c1f6913d21da438c02d8409293a3dac75e8d811ffe4f446c1922b26ee37c4a2993b6a45752d49158f8d0ac623bab36d3c511c9505647488e11f52505447254ef91ce0944474859729de052cb3688e526e6181473d8de10ada51240d6513d889644f4474566391e23af48399662a27b49cc47553b7a76e40fa74ed4130892112c3aa88e91f4a) (ReplayFast.packedGroup 6 0x2d3c5ab5371a3524dc49ff934ea3b3476460b8c22aa4307840f390fca37b3d248de53cfa04a45626e6c3d5078d4b069609574a49b2c1cacb5117a22e23ba917cf471e9229ec85ec4e714c94ef69de88e8a4bf1a8c92f502f910a4e249d388f0a0fb238483e902ea0b723b43a0905aa6331ab42689318a82b2d6c5b854a98ae252a2809cb111626179c2f688fea07740ec4794e9b89a21f9c74d51199d7e4a2c2648654a2bf09a48af4f5d9d76365c7ae5117a22e25cc88c51358f7e265c3de566b8ada16e273bcb3723615496a928c7c9f571f747d55265909615b499b538182724e02744c1bd11f94556476841d06664552729cf85207545a63ea84910d164f747d49169096e394c3818e891d3e499433a8e769ca71f54248868b214e49442b385610b62365c72951b5966e3f248da4f939f2659aaa99c1392a654b8e4259106ab671a2c97353e9a7d20e641cf93829f2315b4853535f829e44ba8c6d5131beb554c6fa529d99ca47bc94e4e5d8fde3972a6cc8f3225e51eca6c54b3a04654b4a6bcd8d2b7d51866c68d8f11d60abc7ad828907ce444a847d069078e0f9c475543d89224b9a6fad0db1fc6239c76495091d79493e7138d97249d57d62ed84950b9d3c0624b85db1edd3e2639d85e91f11546e6f1951aa137134445a909aa9b71d5481d55d5abaa4e0a95ed0f31d924a3a9d6c507275958ae4778277072254d29d6c44b11e64eb447388ad2c5623c495e867128ea19bc33b817b09fe13cc3aa94db11c62384a3388ef0466503c86c83cf2b3636340839215007a23ac1f383c70442089c15b8f01286654dc7db95f4a75b4eb44754db79b6e23ca94bd21d2a5d4eb627984ff11c2112c47988e30eaa1414a3a82491dee58ac95e86710cee4eb490e952f11c94eb647883e711de436478c959b281e4e22b15d62b089623ca7aed3f51bd158ae338844b0a0a141ca73cf8522414af6279947511c208cc95e94e6acbb23cc3a2965c9b6f4874442910e9be30d14adf552da046566a6eed40f0832519aab3d56711ce19c433b844b11e63774456952c9bbb112c47988ed0eaa37744788df11b6e0f3c811821d28ea13cc27f88e329f22384225956711ce19dc935906928ce503cacd8d8d020e56fc9b8902111d53a2ea3d923e9b6f141c282844b11e619dc90e88e51b6e54ba6f8cdf11b6f112c3aa88f29be323bcab388e70cee112c8a95567844e377447882470ce251d433b817b089623cc27f84f311c62384ab38df111de0f3c6db86770ce2377427988e11be223bc47288f102f6091c27f88e32ace3a2c225815707d251d4b1594551eba51ecb3193ad24d6041c94b80891bea50f4a9b4db791da408c3aa88e111e20fa47ae8ebd1e6623aa6f8c44b0ce219dc472850511e6141c90e8885221d3a2e6ee88f1089623cc3af824707d219c433b817b09fe13cc47188e12ace3d7427988e109fe238c10e8ddd11e23a2c47783cf02ae0fa40bd8df109e6238427f94751e6623aa6f8d22720e63af496a9131028206ac89b8fd1008e37c2ab3c1b3009e04240208db122513a2e22588f30ebe19dc2828507243a54bc4724ddd88963772a9bd5371d713776338850511e6141c7c29120a79b23cc3a4965c9df309dc77c9154a55f23cc20c92ae9b9323848b7913f092651baaf7c8f108525032925d24b11dd40ee454903b13064432793d3692bef57dc642524f8b3e493a798d4790ce23ec26f8cdf11e623c9a703c7bb27fe1f14a3c87d72b7d566e4778ebd20e6566a853d2510b5d4b56128805b03594ace21492b2a1b323bc1e79022ab7f23847b595bf1d793d766c688f102ae3d749fd842927124acca0794c4a197432c39754b783aa075c876547ba8f622dc4784de589221a442904ea58ad2210c40452499f4a4922779cef3162247ac7a58aed12762c4aa8bd51711d9529630994a4a5674acc47951b1a362239285dce292175576e16895daabbb57744764f059e0a23a28dad1b51e733ce4752512591e2239c0a791251bca4b22882cf3922094e5698993949e673ccc4714de98fe237a2935c3e924d5590eb2188e8ac7358e44744ff99ff223a2b1dd63b11d1433686688e8a54b4a944775557aaae23b2ad5d5ab11d9554642b9550aab31d0caac536183aa4d82887c8f3221e26648805411a822239a77acef511d1584e1819612a52f02a494b53118ec64c42826ceeb209939fe73f88ec9bef46a46fb5421a84223a2979c2bb25e552267159488a51f4a3c63d503ba07623ca748c76324f148ce2499142a74709449d19232a78315849e055dfabbe23b2732cecd2046396c75f940f1cc953fe470810700fa4d3aa57d4af11d1384e1e693549c3b3cac6418c8521ae314c9034f8990aa45ea8bfd40f22fd41263f7903aa68b4d144795655acaa23a27e7cecd21e554ae3488fc0a5674acc9c48dfd933e4432b20d64111e54e1e454878ea08f23a49289654a26323c48988935225951ce2fb85b0ab3709dcad7528f98fa5094947504f8ac6413c2dd85b4a6ff0c44189913aa0130dac0a08369201237149bf5407a80e566c08f90729bdb158499b4ea1832e06548a14fe591de4a347e8520f820e483a865c9590e5553bea7788f09deb42ac4c08ef4a2a7454c47954db91e6536c3aa899f28cd400e47988cd0eaa454ea33899f268d584e03f9612a72b3e949ca535d9d72)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x238c045805b1ed602a48204fab9b2e3eac75d5307831a4c1a778c7d51de1384e1f382af1c2552867e49580a30746142e29182a9b323c46f990731d7a053caf794d90c0a2392707c7ef1c1d54feac1811120ad38267058e089e933d24acb953f294246f2854d0a91c3555d659b88e529e655d486d8b4f2afd57c62fc939ea8e7123ca394e1ba6d24af4641507fab2e42747a3503b9fd640ea93cd2271d7a06eca64560d85164c2ab0dc8f107ce44c280fcf47203e29eab33c8e7245a599aa41c05b0b954b466cb95c6a48f37349f892529eb31e54aff8f58a0ef075483b54b791e652dc9574f9190963e42b32ce772a3938268708e092cc9420647590ed21023ae2832c7f10fe61fbc97688e927a223cc47290652826165c77a50658fde23cca0988e50fe21fcc97688e927a225f48328e272ca941963f792ed11d223943f887f327a24194923558d9d825952976c44b11e541964259064a2e745cc3d1879f1d7d41962d1868b249e12242de966aa91f23a42d190c2a87b1a5ca1e522fa37a55fa7c8c4891f21522e276948aa5fb0fa49204de796ae55ba993cb7915da41747e48f4b249a55327a3cf472b2e54fca5095faaca735fca245089a11223b2b16caed1f9258b28eccfc92b01422636e8897211254e28c7cf3f231d55367a68e7723a65474aa64ee59afe3b92aa0cc3b2a81576661d95d8aa7b30eca9e5481a9024762891d481184951fea3f91d8abcb51fc6124f5796de3d5aabacb6f2ae93bce7798b44a1773bcc5a34f3d9de63cf28f5d1eb168939de8f58b469e9b47ac79e5331a6623d327a8d3311ea13d4e9988b429e933d247a951cb9e92472a7a3cf471ea53e8e1578fa2a2d345a44704f399e7239dab14c1892c51394e72988f2a9cf539c4794ef99df223b28d8cf39236138c671890baa8b32334a2c50598b2e1a7c3448684a783185c9e055638282558a7dacfb511d14e060c59380a0934124479520fa41e23829eac89327a93cc698b8f30a49f38a492754dba9b623ca8a3d14711c153aea7588f2a5df4bbc47053519c6a4d42821cb791e92472c8f5904320b257942fc939ea30f4fd488a4f0f8b2e4b6cb354de98e061d4c6f455e5abca3c3a7c8c68b1f213e1e3f78f86abfb2c1c7e495969fa73f4cb018fd311d218142cb95fd239647ac5bc8a65230e3f4c46688e8a30f590c9cf9043230e4164787518fa3a6463a787cf0f224656627e9cfd314f23d1c47188eb29822dec8e5965323d64c9ca2495e5168e3c3cacc8b37257d594e5bd91cb23d62bb4b2995e5168e3c3cacc8b37257d3f4e8cf8fd31bce4bf4917932711d548be91785070a0a3e1490e88f111de0fa41e69354a45f4bf42288455127248bc8e591eb15da594caf28fd329821a2c30285971bce09342258fc924c2497c2df8b4f224653248ea856d1eae23bca4783cd20ca4bb49c74fd39bce4bf42288455127248bc8e591eb16f63f4c7879599239647ac59b8b45257e594c576932711d5379e97e845108aa24e491791cb15fe3bcc6f38aff1de61144225893908aa4bf497f8221298229ec7a391cb28925794ac683d525da4b44a41961b298229ec7a391cb289258326f3cb7b1fa63c3cacc9449168e2cdc95f522f9e8e3d249178a7b14ca23ac98687d520aa52b46f3876324f214cc8744de79f0a48744788de711dd4bb6a608605015a13cc3ea945911ce1d5489a92ed0e0a423c7db88f124f23e12976c4f30c0a3854874870f211e23ac8d492ed11e2360ca19834b2c82034483f558d95fe3bcc7a391cb289257947e48aed2b1a520c5a191d51eae523c70d8b4f2be246ba97ed2fd110a1d54225893908aa02b49bc93672a5e4c5c4738b4f16f609249978fb1166e2bb4a3b8f4b287a47ac5328fd3168a3d247878b5b2ca64d4cacc554dab323c3a97ec44b11de0f3446788eb055e536c47883e726a9463e8c78f0ea2472d1ca8e4d7f9e8e472aa41cb471686548aa0ac8e7169a436ca0a4dd9820e020c0724ff589a222d4a69529f919a4e4634585f924be3e749c888cd0c2222ac9e8911f0ff244328c3cf3d23a62cdc5a255f1a8b229928dfd1eb2bcb3cf45a391d2a087238c53d92ff1dc93f4e79e91d3166e2d12b18d1b32c61571e3ea84f322695456470921f22dd4dae9748deca76f3c4c8d493b6ac6358c49b54e7b91c6016cad35487a412521aa9bd25302aa54da9b9d2532a6d3e364718ebd1ed6012478d53c1a7822392a29d11f11a23a8a8c0c695230148ae47180ad04923bda6c1c8e3015a3b8a7ffc7e71d29360696d85970d164b7c75f848f1f4216c4a6392e922b1527624980470b5d438e26887e70f0943de885896d21ed57de62992092bed480e15f826b29294c6698c88e69f9b238c0568f6b1f99550eaa18c1724053bee47386ad0aea3bea83cc8f10516528aab1d4c72ac616daa16c8e909e650b2910c8f324422684b1a52efa5de41e2853ce2b1c4e212c24490a6a27b11548024fa391de09e41e694bb1f463d6ca8653519c7a4d429b7c8f30e8a5152b36cc1711d647648ed955f28fd4a769eb929ca0ef239c21490769c1f3834477515b892e456a7dac1731f69512e0cc92d4a8932bfc7e4924ca31f4afcacc50638faa418a6cfca911e8147068e08f50a2fb1b9c8be4fcf9f9e4a3a968ca7b11c6238497f92d0aa4b549463d4df391e20a241c89130a0c3) (ReplayFast.packedGroup 6 0x1c5438c9116a7ab23149ea555394ca58ba6f8cd8d1b16361447080af1be136565488551151d4bbe2a892eea6d3386caad535196ca4d445b1542d9b1e36347704e1b9c6638d4a554e3b9c7638f4a5555279b0a361c77050a3a20651ec9fd53d58fa64f528c1c8e70bf2132432d9182ab434e0c9db4fff8e823ffa93ad11d24e956e6adc9574a3cb550c62d507f960e41fa8abc8470b6144e620e9138a8970544a259156a0cf584c7eb4d7d8c0a23ca795cb4f1e554b2e6bf96652a564b2c5768f531af942c630288cd274d563633391729e1354ac86d956eaa575604a9555479d6e551a6cecc532bf1432e812827921953666ac895d89d3323b43a28e98a2cb51d41159164ac97592c78c4f579b363d4c5ab552b969e2d5ca958f56a63b585caa055e398f60cd463e4d9b9f9255d284fcb4f213d3b4e6058ed29f1b3f24ac04e8998f631f47e78335065a3a22795d5811e554c56ac095b8ac23238c83981172c213b4e8918ed2a13f2cdc943909e9afb2d3c5ab8f571f9254ae59b957ea13f3f24aba52718ada49c2abdd57b19fe427a840c7d7068a1f126d1cda31b5a3c6ab2bc8e704a2595aa50caff2ca64db4a50506191ca2cdc2fe8b4120c147560c68b7902fa061c5768f4b289239dcb28959915fe3cf48e991d50b364204a959127290235f44778ccd1f9223a4633931508323e34629903911ca4174a1f946b11ce2d3c4718a7b223e34b467f8b370892323c6cd84f311c229949e192ff181a448caf194bd257a477ca1d931cabc733344778c032bc5366e6be817d031a061c472905d11ce420488f8449191e2cdc67f8d2d0b3651ac53d88e3169e2de45768f4b289239dcb28959915fe3cf48e991d52a56449ca408f8d18a640e46338ccd1f92366c6cc8d9d1e1256343ea875311c229949e190e925fe30348d491231e3623ac60b931b0212550462d83c318e642c483391e523d247cc85095a0abc7578c8518c5b2bb231d48588c6f23ca47a4a2695a127ae3c44a9395091c3633427c6cd7d2102063447487cd08923e342798f0911c93e360c68f8d031a50b482e88e4a85b06340be818715da3d2ca24859b15fe4204a95912711d235f4a16844925764f0c98d8c6721ae323c6668d2d11de2de473b96512b323cf48e991d52902305cb0b8c0d26a6477ca1d8cff183e57646398c87289a4f5ca938cd126d2320c6378c5d11c6238497f8a6514f623ac21e8443262a3f246ca8d9d169e239459b90a116c64074aa994f527093e36473905d11c94e16aad8c03069609e49c24f09831a166c89a87032b1950b688f8d7ca62b063498a8ccd11da435c6338c51031a2de40be818715da3d2ca248e772ca2566457f8f3d23a647542cd8ec111d235f4840966d2072477c60b88eb2a56449cb0b954118e6321c8f487410f9a3f246cd8d991b3a50b488f8d7ca85b34b422483c3191e4aec67f931d11c64f0c34884f3285a3c2470a8f5f169e1c0c78d8dbb20ce55247c68b392a12480298ac8e720ba2392826c6d1210554ae47491bd2bf62994a958a7aa103063446888e8a70b23bc20c83cd297a4e12b28d51d257e417459c5541abf24c7caa051279f925604b1c510b90aa1742b1ccfc916f2239482e8b4f1e572d5caba4fd5a98e53226bcd5091dc135ee213842111f935f60be8aed1e96061ca248e771f9206345bc88e915fe366c6cc8d9d1afa35ec7608d790b3623cc4668fd51f8250644718a7b11ce5474aa695991e5658e4885916511c229949e18eeb25fe4414a408c0d22464d4c4758c1726363bdc60f95d9224e1d5447883e72ca21ecc1ab9367210241348338ebd26ee1e14a3d9315031a23a447988cd030e166c7ea8fc111c63cac8858d9b1b3223ac7608d9d02fa2bfc5bc941911ce2d3cb1c916527862bb47a594491cee5474acc954d14f63f2453288e125fe4414a408c0d22464d4c98d8c17183e5764893965106ae23c41f38eeb1dee419c9b38ebd2a12319c63991e519be1414695921d279a36dc9c994d918a62ce46658c5b214233fca435315a81a23bab28cc6711e61d545768fc90a0a2334b288c8f11e2319c63991e519be23cc4708aed14f63f2453288e325fe441498d88cd1a564c5482788f2a62b23bc666900d287647b498a8c5318b633fc81e56519d765944a3888e4aca3323c4788c7323ca337c4798a7b14ca238c47092ff220a4c6c4668d2b11de3334806943b23da4c546298c5b19fe40f298ac8f1201a323c66f90d7190e51349eb8ce519ee33fc98a504f9096413a94ed47b28194d2613c82c8a90b212ca4292db26923afa795c18d11e623a430288e4a90f4824a438c891e5647a494e53dd91e20f9c6f94f8d91c63e3475e811927b93f560c688e90d162392ad0cccd11de521c904936919123344ad0512791d223cc46694e70a0a4592a35c8e909fe430a74cce9911d9437e88f9640a52f4a5c4795177a82a2ce495f556d84564082af2cc0b2bc9520e81694829e5b07bc0fa90fca787238447192ff14ca29ec5bc8fc915da2394adb9491a0ba2d3a971d2e311dd370e27393e2a87f1a2ca1f51a79af648b48d3542f9f9256da6e5c84b1c8157de60690a2a90f521cafb5237a46e23caa4ac8e912723ec27b1ceb91ec652526f5cced107e33ba770cee111d54d4e9a9953ca07b337c81e4ed3aa824d4e60b8c1ea6cf238c1ab8ee2a083)) (q (ReplayFast.packedGroup 6 0x23c48068cdf199a51cc8ef943b23da47d480291c7238633dca8c944d253257e460b9500a05740acab691a91fed51ce9478fcf029a51cc0d654e1a0ba239a9ded11f1ca5574e478844502ae0fa4b3a964f084a574a85cc3cd2171474663391d0a3df47bc8024e099c1223cc34588d108964ef2704c8e311d6016c704868b29c209444689629011248ac8459001235243a43ab875324a2411c2e38f44ac5358a47f888ef11da1a2c47988e311d65384b0988d104a2016c1f68f791c12106483c86010c06365ca3187590602165cab293990bbe4b540a581512bae3d8487693d90f961f4c87592eb2cde36fc2498ebd2aa23f647678277201e186c30f8d81288622843d195f2a8c741e43018601262e58a47f888ef11da1a2c47988e311d65384b0988d11ef2106422194631f5e10f4a3d84230b2e3b0476393d1208e171c8554ec19fe223bcab285970c061804471825100b60fb43458ec102a2506c8d34ec191c643b475c93d92cde0f1c76092f107924fd437395a0a0f358a47f888ef11da1a2c47988e311d65384b0988d107da112c2cb90f1242e16fcab294c9298e15849e88ec7234e43b483c8eb8a7330c04b0983ed2992531c8d38f6121da41e6b3790eb092616c2b14c59b0d1605d47f888ed11de23cc47194e12c2659141388419077e4564a6394c91d8e061446896290c02180c9e885c1208d58a62df9628a9c3239c479844b20b958deb1b92d72386429ca709004ac733d4cb1c539f9afe59942fc939ea13b427492652c3a14e40127bcc5971ef13a267448ec925853de647888e311e63fc447788ed0d163de497688eb20f24e6482e85df1e164bf447180891e6602acb3352fda732016c83c88f107d2055c21493fb04a2592c97e8da9299243aca6391a71ec13c2e479961320f25914478842904a24abc78594b7262e5514916916521163d94b254f798d16239c2fc88f308961a8c87b4ee59e8e42747724e09889223ca870c8ed01060cdc80a4f93acbe159c7c994c8a5234a448e354e1a09649d68f893d7201a33728bdccd12c6d4b0e63d8c7d251e0cd419692c29cfb15843128e7ca3a3478c637943b23a247b4a2691f52a32401467b91efa386471a906d20d19e93cee79d91eea7af4f5c8f75637a7ae339aa49cc751911478e63991e2a3a331cc6444f4d9e9a474279ecf3d23a13cfe79f91d0a3a73d348e955a59e7a474a8facd2b23e9472669591c8a38f34ac8e34f5f9a5a47d2995cd2d2391429e69691c6a22b3e9487c4e31919a23ca851d641214545f68be8eba9e1f1a2c7874f598f223d6281dd03b11e5441e88388ee9f1b3d1c7c652718d2e49c2748c4ed1d213e467138f90a087410c4744e2d9c5a38c28d7cf53235d43de87b88e8a60f0aec983548b8e96522ab06d60d11e141de83b88e6abe357c447453319ea64cc2927c507249d4c7698e88ea9ea73d247a94d939f9e123c4778c7b18fa50947e7928f0f3a41cc71a8d930b62558c897d2e91fa1593eb27912e9eaf29ec5768f4714ca4e3c7ab4e7d9fd6519a866d0cd14c93c4e8d48f12ac9723c41f8964aab2f53e4a594d9398f631f487987a51b253b967729596a3c340e48f0534987b24d227f8cff1089223cc3028453110a443c3fa87f708a24f449e252b38eaa233495951078db621048834e4f9c9e398c73e8ebeac9f51ecb279130aba73edcae94ff19fe242c480d8de911e64f4422588d1291e3fc446888eb222a37a480d93d111c6094402d90a70e821f349958f5f2b4a3aea853d0a71fe2406c6f490b111e64f4488a88d111d6238ca498ff111a223ac471805b222a09446f4901b27a2429c85888f3089658dc1f6817502ae10a496a8443087a06c48bd93170c0649d46cb8289226a53843eb90e106aa38228bdc44b27a21a2c8785493889623b4b0995652926180c34590f0a92737a480d93d127aa495475d8d971dea524c89a869f0b7e171c35485c50b921f2c81892630e421c6c38f917b11fe551c4478f79254a563475f548fa91e461aad2d5a5200155961f6956521da59cab1bc5f90d4622d42bd963721e24fcc26793c8a22b3fc46f4901b27a242c447988e72ba21a8c92a844b11a23bd27f8c8d11fe213fc9f3911511e61d4c3ab844b2bd53fc685388eb1fe2528c7f888e304a223ac02d90a711a223c40ab83e911e618144428755221e428c8ce87f725fa4f4404493e12001528e47883e902ae05d447192d5035e094402d92f3294653bc83c92fd208248b40448fd72002512c16983c69fe3239c801844b20b9411e9279046a4bb49741cc92a0abaf0fb489a87c528ea46a473d90ed1b7d422e27f94751ded45567ad932d010645527ffc7cd1ffd3f0ea158deb1f86422a6dfd1a91bf5429e345856d214e234447585972992177c2df8dbf0d1615b4853901b1bd24cfcaeb4dbf9b7e165c93988ed1fe24e6447193e725da51aa7f8c8e7089641726dfc8f323f218142829260abaf4f44930539991e241e40ab83ed2c26591496a50eb80b6061c15d90eaa3f323cc3028db69e3f4b941e34f7594ca58c26eac4cf0f09454670d8fce9bcf239c5a690db1bcd4bbe470848d25dd54e647687492a7140f60e69228a09f013c97e5337a5d20f3c99b4e8b91e223bca7d8e8b1e314976950839f24b9521e1ca8808a9b33cf48e98b371de54f367a08f2aa70b4e3c27994f6a9eb) (ReplayFast.packedGroup 6 0x4a46a0188f1201a337c67f8c0308a2323c60b9290a557572c47388e1281223cc2fe87552556574c9d2907ca557572c47388e12b820f3c474817b19fe51f481a92ab16f6300c5a68a632396436c7a68f4f11e622b42fe875511e2337c8068451211e323c9d291830882111ca9491ef21824ffca07888111da314c60b8ccd0fca1f8c74583cf1cb60f9c47388e9049a016c7da94dd204236ec1178fb72b365844a088ec91b12413c0d981171b5e44acad7865f25164a6c97c911b11fa4094865937706fe3eb475591709d173aec73b94152b3251fc81c91d12806319cb0a51d194c63aec8e8507d91e638a47295035a06a2382955d5cb11e6239c45685fd0eaa23843ea88e30d2e12449558e9b20f940d63f3903511e540ae9e594aca3a32cdc5a0529198ce58566298c0b1da6307cb0a929123a151ceaad8f26ab8323a4ae588f311c223bc44287d50eaa57043fa93a508a238a490e94ad09da3a44a2f8de78f064cf2ae0d5cb11c223bc474961d91e61d544428451274a4de471494eb0c12182ca568d9727961dfc9ff4f8791e622147c353219e3a4c8479355cba826572a955c8e70d5a4aaaadccfc92b7139f670d90f2a30b239c264865b2821439682694aca56f1b4495b8fa09f5712447d590e51bd9559e5ab92c0ab97238422488e5089623a427994f70c02180c96851ef910a1d54a0494411c52487298dc69709223fbaae1cf5528993fbe47084b71fdd53c6a1c8cca9e4f48247934f559eaa524ab0acc6723c54da6b0c93692c29413e6c2904ea44f23bc1eb9159226638141d48ebc9b1f362c6c79226ac9b23bc8398ebd2c9a56bab12c755115a589277dcefb11cd526e839949b1d79569e27393a527c54546a939150ab3b302c62d96272b394e9622a93a4a0a333b4677908d2b060ec408a90509ddf238c02d82b721da3bbcad3563791e6504c6668cff089258dc64794f0a38747ac8e952d7999a472c8f58ebb257e56648c78b4116ae53cca409039182e4c748f1943b11de4a64a26951923e24b5c8fa8cd1200a3c748e38c6f2386316c67b95c3263539c68168e709f470bac7d152d7a3e24b5c8f74e2787ce538a714ce291c4e13c4869515789e2455aae9c7b909e2574a743ce872b963af2743c8e302263a1a8abc4ed1f094396248859921c9537e47084ed29bd403e807915711fd3bee3098efaa0a3045c47e522f95fe48ba7d1c0452691570e676908d2a26570c8e0522f95da3f24917526789e623349334d9382224a32ae9c4ed1ff943962ca8faaa0834f5c8f88e9719bd50e68069438a6d34da47e75645899e504275dd1cb2891460e47985fd2c7146764798761233953b6479875529d958e64798755115a517a9c2c8f3115a4e129cfd0bb2a394e163a29102a4fb130493e519985d65432ad0d1c722794906a269299240331ec63e83310f423f24900533191c629ec97f9330a52350ec62d91ed2b2247d4a938e1b200a3f3c9484dd5915a37528f7d1f523dd48066fa9200a2cb1d04aee509da13a3d22afed5fd2cc9426e3a9909aa77320241ca93b8a7471224a374f81a5ea43a2914c74111fe42b44519624a1f306e4956524fa89a4c7494c52619c12112c47453bd86aa4082789c0d71e264ffa94fc329065e23f28aac8ed04f20d2c8aa54e198f631f4196833525594da69b492069c13382493988eaac6f3334b1b88ee9fe3191432387849f273e4c42390aca6df23cc44f936ea6cf238c0579366a9af362ca6b56619b1636346f88e06a44f489cb308ebc9c133824a6088e31c1218143aa88cd0d1623b47f888ef1db223aca7088a9253e4ef4115926111c61d544668ec32c2639ec729850727c14986228844b044e4ca4890887f0ff61fe49e893e121d253747db859724c2530c2e3924f1ca643e431794c91c1a48a487653bd8c0a23349d093bd27894a7e70494e1253e239a91dd23b02a2531c7c092d4a77b1d5446685052779538647188eb07da3fc44778e090c0a1d54466868b11e253849d181570b2e459492081850882111c96a95a11dc606f48cc91a906aa3edc946964ea48329ec7f888ef1c12181447583ed29c237cc478815711c6016c466868b2746165c8b28ef724822bb47a38c67201a337c76c92ff0eaa314c4768ccd16f243c487b963b270a2994821939f2c725664a40903923063fc4477868b11c618141f6805b11e2165c46693a322ca3bdc6f9815724824e8487b90f10a0a3aecb22904107260efc2df8fd51fa1460e96f86a9223e33fc9098c031da6478c8c18ef711e20fb4471936706ae439421f87b320e60f24ae95183991e50ec8f691f5200a471c8e18cf72a32513494c91831b25568677b8df311e2238c02d964b20e63af4a3d8425226206e49bb95a0a307361c95e4ebb9d8e3aec2b085bf2991538647188eb00b6382430288cd0d16239c45694e1045609348c18fa3020e36ec8288f2523523edc28386732ace19bc8c28ff71f42447c73e4fa391c623ac02d8e0911ce22b41f694e1030a460c1268ff111de08ac86d8a7b1afe2d347a6875511da23346ee88f10c0a4bfc3458c531f4656b460184510896319c67f85972c3a516435195c114ca559c7728aed1cee3d4ca0a8de723ae51fc81c947311c60934473805b205551ce8399472a0573b246c38109205551cea3992e51d163f440a68ddb035951ce6478c0311de))) (q (q (ReplayFast.packedGroup 6 0x50cc6e38f689c532cdc8e0556791e6221c2fe9384a94352849b69566ac3b23a447893472c3a384c475561d91ca238447788e9287a23ac9a382af11e623841ea817b1cba587284cc8f3295a42629b2c1cf2645426634b88f31b6e12dc84c540b91e622b42fe947c9dcb3b9475d4e85855e0f540bd8e5d26f13fbe470869709221f547f75347a68e23aa7f6c8f3119a46729a3c8e511c24d1c26084911fda4d1c4728e8511e64e949a388e5110e2384a05869726ca4c5c4748223270a1d144739641039a073c47884511c52537c7d590ed07ce3f1aa05d34711ca502c47084c11f51502e9a3936511d2502c0e888f30e8a07340e790ed11ca221c98b9353268e4d94474940b03a223cc3a288e5110e4c5c47094572b961154a2f8e291b6e1df4a45535391de0f3c22a964126a5502e474844b11ce23a49a388e526ca4c5c47988872c714d1e4729365262e23849a3940b11d2124422494131fda58ec25b859d25a1502e9a3893f26c94d1e47288e111e6580c9a3940b11e61d546f388e10faa323c62988e526ca4c5c6018a63239607340e78b3721da47ac8e1903515da124434b8f491fde4afc8eb93a50446089c6e18e2920fa2dec53d8c171b6e23c466f8c672b3233341f3900d1f8e51fc7e4936b1fb23a7c81c8cff226a159c84996151f1a4f3281ad365268e07340e790ed281623cc3aa8de711c21f546478c5311ca4c5c9d282250882111c1138dc311c6319c81a93a729b641f467f91571c1e5024748933d2ba64f845a78fb70ef6337463e88e911c6092453d8b7b14c6439c6d08b3725de433c96b503582f607340e790ed11e20f9ca715347a81623cc3aa88e511c2239ca0493472816239447088e7281223cc3aa8de7206a51649d2907d25214d1e47484f3119a1a349a392d11cde508281ac8e5206a23844739409274a4aaa81acc532816379c0bd83cf11ca40d453d88e3169a298c8e588e721b63d3447988ad0eaa238464788ed26ca4c5c60188f119be0f9c8068eb328ca2dec8c18cff1e9e333486c93a5247e430460b8b3723d65054acc947f2072319cb0a940316824744772805b284640dcb26516da81e566a6f3c8e128161f5447988e526ca4c5c47788852c061d549d2961d28be467471487f71b6e56ec6f38e90a89f23cc3f7944ea307239447988e12c0622148c188e6a81723cc47288e12816580c1139364a817114447455cb88a223a2a3ec8f328fa44326fec8f30eaa22b49d28dfd2c714d96475936511ca572c479940b119a2384279916d0c0a53dc477868d0faa1d5486895d311e241f42488feea1a323848b6940b2b9623cc3ea8755202e1f9427988cd21a238a4472860529ee45a481d92e926a723c41f39354a2db2384a0584f32b9623cc46688e50c0a1144a7b536591c2502cae5936511ca23cc4428605119a1f543aa8e29252e405c88187831d214d96470940b2b96239427988f3119a181422894f69fd7544c59b922ea07723cc30288e10d1a12442cb8f9d20763fac3fc8f852c824d9425b888110fe41648b687d9201d5706793917aa6373f3c94c540ba8162392a3ec99f2205502e47595cb11c21f54474869709223fbca0593a528f9502ea05931b11c21a5c3ea84911fde572c479875511d223c41f3936b274a5702a3ec8f30eaa114483e55c18faa11443de531b91c21f5498d95cb2b8223a447093a5255723cc3aa845120f95706a0588e10faa570447495d311e1502e9d295cb11c213c4276940b19fe2dec6018a63239658b473b91d31e9e50f46668fc911e61a5c57692ab11d2139c471824928fa1d54ae08e5311e2337c9ee900d07ce319c9b590c11f1a5994acc947f26a6238c47488f1088e0f9c9ee824900b6055c0c290211b7611040d68def1b5a42dc75e8425270206e447e8eef1c223fa29a9caff237a3cac605912326a637b46478c172c2a13047d5916b25d23a1c9aa9381072643b4b0d808b05aa43f26f6c45111d13e3647088e909da23cc27887551ca623c41f3936b201a139ca3e8f8d11e20f9c9ee88e30492016c0ab8185035a3cb486090690e06365c7e392891bd93e3657f88f3115a17f4a948c5316f6300c53191cb2c5a39dc8e98f4f11c2139c53d8aed237a3e34a91959928fe40e43aa910310fe319c27684f11ca6337c67f943d199a3f2476c84910d2e1f544748451191e4ffc60b87e52c2a44145488a8f1b2a3f9c2a788471fb54dae83487031b2e4d54944936a9e5b3cb46dd8da32cc5502e95588e911c2139c471824909da13c4a3e95cb11e61d54ae093a51ca623c4aca817b079e5254220844707ce423c11790c126aa43b4045940b21fa368416a961b1b2641ca955c8eb11ce572c47988ad0bfa2384a0487d5255647bc34b84911db245b482a8f9d1b2e4e9447987552206394c3e3887f0c5e1664a885055a556239c47087d50d2e12448b695cb11e6570445685fd11d250243aa88f107ce11449d287d511e6440c82a90d10c5e4a2499b9354a3df572cae092ab11e6239c47094090eaa1f5447495d311e247bc22888e8a3df4e9483e55d3879e05ec228908f274a44d2955d5cb11e6239c2fe88e128121d5495595d3274a41f2955d2ab2b9657049d2929191c223a447988e70bfa22b45bd8c03169a298c8e590db1e9a3d3cb168e77282a5664a3f943d199a54a462990392522298cb168b371681) (ReplayFast.packedGroup 6 0x2b497f8df3182e578c442875529e63d5c6fa87e727c614a427c86d92502487440455e39da640e4af1875511e21f9c9f1852909f24bd4b27921d0da6521aaf1ca7b1ea2578ca89901d2a1247cc7b581bf1b060d549c64e2f9c8238bc3059109205e3964b3a93e327d23c928ced325292a4de48ce902f21461fdcb3a960d27d252c495c930725f63af487492f52455578e9068f5518de5134773919f1e3a4c84af1955cac97498447985fd1bf93f864758451191e300c02d88f107d2337c8d08c53015a09340c2926111e638245bd88ef199a11048068fe1088e055c59b8c6725aa592c70488eb1fc211540c288f107d2055c96a88ef18ce2cdc223900d088233342288c8f18063f2466f91a118a602b4126926111e62dec119823115da37dc7a58e77257e463cacc947f182e54048e293151cf62bb4a3b85df11e20fa46f9926111e61d5402d94ed1e5a1d543f392d927c613e47478d8725e93cb69c78f2d01ae50247898355286640fc6cb928d03ea4ddc7358e6f294939ee5a7928729e62d8c5b293512a1219a4a5592bd1cf5592ea4a81cd039e43b4706935515da37dc1e48f4b1cee4afc8c78e892b3251fc84a943b2b42513494c8ed3182e5404afc8c2b283a549c9fe94f3250e2d3c0f381e92c964c2c08382cf0209361e9448e6b29913f8659b926111e223ac47788e711e617f47f08e091b0e319c86d900d199a114466f91a118a62dec60b8f3e9b0f115422888f30eaa016c1f480ad049a06146c3967320d242948b68d8d0106041c70393710fce4082852c0ad02124294a7c82cd1b86408279fcc03169a3cfc7a78c8f11e62bb46fb8f4b1cee45dc943959929e651fc8e24fe191ce436c5a688f111de40346668451191e300c66f91a118a649844798e0916f608cc5768b371e963cfc8f58f4f282a5664a3f8c671bee4a1ca798c17238b540498e92cf20723ea4a1d95271c364714ad04df795da58b47a38a652b4e29eab37d5f9182e54028b6cdfd2c7243648b65585a07250ecad0944d253231ec63e95e30f42382ca1b8df52b0a3ea273dd095200357e4a1d92d1a5324b4270fc8f30bfa37f28e7c8ad0c82473a8d0c0ad049a061493088f30e92221c8d08e1f1f3a114422a96410bfa182c99288e728ee23ac1f6805b1152394c2cc87cd1db21c148ff92df0f8a46a43f290011cf63edc91d90ed2cde37dcb2f9374a4770fb40c2923a9c3f49844798749015a09340c28e1f08a211542238441286a559c473945b11d6016c77b8fe10c164c946cb8f129fc323c4473815707d24b5426088f3110e1d247f0938921464b2447794512a3638641c7938b037a417aa28c8f111ce055c44384c128a24624477953b2cc5387e47883e924c223cc4438749015a09340c2845108aa111c220956711ce055c70f945f262e182430588eb00b64b543e691ff1b2e371c3e291a91b063c6c9f4967522621094144938303723af270fc8f124c21154ab388e702ae0fa44798749049a0614a3d88eb25aa387c98b86090c164d6c88e8de111d623c40ab845508a20fa43e691ff1b2e1f148d48d8327f63af270fc18511e2239c0ab83e925aa016ca3d8441088e115493088f3110e02b412690a32cea4fa4a588e191c3e48546d48ebd0106483ca1883492325387e0c288e702ae0fa496a8e19049a016ca58844708824fa4a3d80ad043208c49ad911d1c3e3af498188fd1b6248f41aa83152299468693088f3110e02b412681851c1208cc997932511e61d2422a964111e20fa499496392342239c0e681cf11d63fbe1458fd6a5db4bb422588f308aa239422888e10eaa3fbc83e51198d4244627d4d53d287655dcae195a09f8f51fc7e4952a9f570abc1f38dcca49f4b0492755a1aa324f5cad052378c1648daa6fcf1d233d4ce68bd92e4a5a347b48fa944d25a244f2972cf3b2b4357648e495a0a6834b44802529ba5361a849a0519fab3e47c48fa9005238e4d1eaec920529e24b12968d4f7238d524e6379493289a3b9c78e8f3b2b3e4b0aa7bd5192bb153c6a788cccab4b55d4ad254139de65692b0ed0bb2b4955d684e90baa0ff41fc85d540196c6500298ad3152ae9363e94c8f5521ae363a70ed5911eaa31bc70e55518fca5542a23cb3723853e9e7d38f61288d3e46a9191df259e5074a0f93fd29e5463681c8ed31f923caa906d5f723c93d0e80987a91e85588ea4f9623241942a6a8c91f11ebe401485395d9240a33bc96690a9258950b6a168e3b23194b0eaec932b2585363e6299576acc34a2c75f85710ca954f6633953ca13b472c84e8ebaa0ff594c6bf907ea09733e4825520599f248128e4ccf723914cae67b932aabb333dc90251e399a6338a891cc0d22453d7e67f8f5ea3eb33fc8fa51ad99fe46b2b19d63323c554f6a9e91e2a07340e48f151dfac66477aa91d53d23bd3d4e7a99522ab035604a915543aa865762adcd54318b95646ac88c5ca2ff221c8bf50a1a14223aa8ecd1d92b713c4e0658f129b0b3614b304d879b0e363a965cee52595535e6c294d6ab2b0734aca4e918c163a42715ce2b1f21476677291d8a5db4bb488f961ca5db2384b0e92ed11d213cca09844911ca53dc300860325a1471698d944cac3b2394475961d11e61814470868d238a08a49d29347233e23c470983e711de37341e38fed25ca165c2b693392131371e47188e70112)) (q (ReplayFast.packedGroup 6 0x8cc81e926b26ca43b447550e391de438c0c28fb311d5438ea6888f111de0fa4ada88e30fce498447987552386055c268964f07220e4c950838d115a29e46bf8aed1e8e46fc7048b7b18063d3c73b900d199a323c66f95a718ce438c5328455088e4ddc7e48f411ea6559c9f194b52b32314ca3c81e928fe4c8ca708b37212a4c54a1d8ed325a14d960599364a387239c93088f3115a56d4471875521c61154a7693e31d1e3bec97a540b91e61d54a0555898e925622a68d5b511c6498422884551ca546864798ed70c1647fa729c8f327c613f4479875527c613e47295049a89a31bca81cf1d25c9513e93088f3110a1d54a27950320913f8696795a11b32363ca2650d39e3a4804aad5063a9e64712a27d44f11e54b968cf917b19ba40349724ed791e61d2476b55bbab76418c86955b5ab6a23aaa27c885289d56d670495b5166e498447987551fc222a47ce91a118a602b4126818516f60fb402d845529b61fbc3fc845111de111c2208fb31806534453d8d7f23d6470c7a78ee5169e4c947728b4f24c23f844798f9d2b6a22a43aa845529b611440c287ef11de3ecc60b8c031c122dec59b87f929a229ec6bf91c31e9e47ac056824d1dee11042238c6707da468462992ff28ee08cc11882191bee4afcacc947f1ed2035cadd8f249ed33d5c7b4841d247e182c7c19289091248eca6e808b21da4d541e492dd27064ef2a6ec18511e61fbc4778fb3180611446478ccd07da02b412694dd28660d54828938325ba47149aa8cdd059a402c7f285df2a9d3da6118818511e61fbc4778fb3180611446478ccd18ce1d544548c531ed24cc40458fb7015a093477b88ef00b60fb40c29375276e042406a80d3019e3be475e95332cd243b413890709ed302b41268ef7030a23bc7d98c0308a2323c66683ed29ba50cc1aa810920a2471466e81571ed2595c96a8de1084a54fa992d325292a48fc0e681cf21da38349aa8df707924afc943959928fe375ca79950927fa0d546fd4dd791e61fbc47783ed039a073c87693550792305c0c28fb3180611446478ccd18ce016c45480ad049a375c0f281d929363edc07793832baa44447d693770f11526e99893b69baf02b41268ef7030a3ecc6018451191e0fb4a19810920a24e0c8e28cdd02ae109496a8dd729354cc640b880f19ba33bc8e2553fa5ba53ea772d2611fc223cc7ce95b511521d5422a94db08a206143f788ef1f66305c6018e0916f62cdc3fc94d114f635fc8e18f4f23d602b41268ef7191e11042238ccd18ce016c1f691a118a64bfc2fe923f2812299477292611fc223cc45487552b6a1154a6d8451030a1fbc4778fb3281229942fe923f1f3a305c6018e0916f62cdc3fc94d114f635fc8e18f4f23d602b41268ef7191e11042238ccd18ce0fb48d08c53046608c45768df7257e5664a3f953f1f6e07d40ef81f325aa4cc402d80ad049a205c9ba93b7021a04249f4949b1f5a43e2998ccdd271e4cc46cd91c520ae560c1aa8d82aa7f06149308fe111e61d54ada845529b61fbc4778fb3180638245bd8b371f3a1fe422894d114f635fc8e18f4f23d608cc6fb92bf2b3251fc57682310af6305c6478441088e333463383ed2342314c056824d29ba50cc8d493e1021254fc06b8a65271e4cc46cd91c519ba204c0ab881725aa37547f885df1f0a4a2472285d49dcb3b94a4a92bf039a073ca9081e703ba07a4acc90ed23520d54a19947f1c1a4d54085905115da0f2496e938f266257546cd8fad238a50a49c3540991e61d54a04907cab6b23ac6338fe12b6a29ec6bf926111e622a447385fd230a3e1c66688ef21b62d343aa91a118a602b412681851c122dec1f6805b08a21154a6d9641247e22047d98447182e45b45a68a7b1afe3d340c28fb318063d3c2288c8f00b6110447988a9015a093411982311bee2cdc73b9177250e5664a79947f1da64b3c81c943b20422cdc1198aed08824bfc083905101ae56b453295771b1e3d44a2695132ab64ce2810d021276e0d5440b905719ba3cfa8b6d495166e47aca0a959922da3edc6da8ffb282216fc2e186af25f2188c31294c9079e383475990a521da374c8a781ad204a09dc95392790faa4c3a8b6c447030a3ecc6018451191e110453d80ad049a4bfc47994dd28664f84083810920a2455cad68a651afe3d347a791db2a0257e481c943b1dca4a1ca7992cf238a55dc6c78cdd289a45b49eb8aed23ea3d4489e9513238e556cae0530f8fae4c3aae0d5c12bb14ce67939338a7474a249d14fbd91e622142b6930d10963ef491b8e409faf02b499781cd1fad3ff622a88f3115617f47fe93292622132c31394d2a44f489caea4fe1830a3f8447883e924c223cc056875511d63ecc47788851c3e239c22a82af26aa3734228815725aa0d2ca1e82c7058642fcb2592e728ee4c946ec9215205e428ca8d9674ac971c8c38987c49fc34984479875511d6016c47883e9015a09340c28e0908a23f84442964b11ce111c0ab8455088246740c288eb11e20fa47f0964b11ce055c96a85df088211542238b4f1096498447988850ada1144056947704664b4c97385990b2a38bc6018e0916f62cdc1198aed1e96470c7a791eb287a29947a492bf2b3251fc943947725ce124c11888eb088211540c288f107d2055c96a8c67088e4984479888508a2323c66f91a118a6) (ReplayFast.packedGroup 6 0x1d5422a88852aa65104afb9543251654f47d9845521b629ec93b94f3180657dca1e8a6511c64bfc7e48aed11e2403466f8c8f15fe305caad8c672b7238746378d8f1dce4c848f6959f2bb246b4802957b19e6478c59b91baac8b239c96385fd115a1d54477888526514a2e3fa88e70bfa22b48c28e1b1c7652ac94596452ad138e66c7955b289a56e4a8c8c6f2bb24c8471c4f818fce3e0271acebb15fe4db471a52c7889623ca880c8ef110a1fdc304875522014a7653d965315fe4a1471a545ba89a59864778ccd201a568271acfc92ae538e696291ad19e655ec8025347a68e429aaa9cb4d11ce2bfc576943d2aa538f671e8e391c6a1ab4b3055c3abee4834a9e95c2aad3212c90e9289091255a2752c84b27961b4c9bb8ea52c3555ae8b1956a9d3722b474d5555891e55528dfc7cd09761dda75ac8970f9a1b7475a51a199be23ac60b922b259e3b846338d99234148a66338c03191e441496795232b42513494c8d992a8630ac61690f52b6e1ce49148b4ea4fb46f493e8a64ab87570cad055fd91e2403466f8c6718062dec7d98aff1e965124afe95992a0246fc7a7947f1f92435c3a08c8f0fce516ca559627253a4b1aa2dd1df2b42513494c8d99259e3cac8de8a6528b63bc2a16cd99285a550aa65cf9d0e821f34a6590e51f3a1d043e694cb24de413490550e58c1643929e9cccd11de4f4c9629205209644f4abd962319e53fae75d8feb2ca53bc67788fdf1b2d3f36abb942d2419423647180ad245633b4677908d2b060ecc1d883b500a2360c7e6835506b2079c95694949feb17f43568ff50fce3c048e74feb94ca3bc453d5277aca62bfc5768fc92bf655ca73bc8e70bfa46143568e7724ee52aa73bc8e718062bfc86d8b4d1e7a3d3c5768f4b1f92493473b91772b3251fc6298c8f1da657947d48ef12bee29947f54fb388a223ac7d988ef289e498447996751f66534447688ef08aa0abc8358fa522c654e43a481851f8a488c7dc87f5243a39749f291ff1cb2391c16282c711c651bc863544fa89e23c27d9c8eb2cea06147d951a1a3be4a64b1cd44d2b4350ecad05675acea23c4a2788eb180638245bd963924c21154a6888ed2cea23c447987491dae18248d08a7b1afe511c7a788e7048e1f343058d9725ee2cdc8f59317265e2bb47a3951d2b3251fc3e291a92c7e33344778cdd191e221c6288d8318ce305cac190d72aae4254a8095ad200159d6a68967522c623b436e963911ce055c1f487cd24c223cc3a4888708aa212c77f921d2ae241b4a445675966e498447994d111da221c3a4963911ce23bc22a88eb2aae435c6338c17199a1f346018c8f048e2d3c62881851c122dec76c9675262e18243058d9727ca47fc97b8f3111c629ec799932f25fe016c6bf95ad15da37dc78991eb271e5534a8e8a651eae4b2c7e38ed3259e425494c9048aceb5344476963911ce23bc22a88eb18ce305c2208447199a055c1f4926111e61d24123888718a206147048b7b26523b5c9c488a7113e337cb3a838f1da24b5486b900d1806323c4799589286a41a4532926b239658b48f5954d2a3a476cacc90952a02400296ac8e325aa02b44719407281a4e2c7998355278e3c62824d577287641228e1ced70c124682ab5c8ed0e92488c6cb956aac73498447985fd29a223b44439638a9a31144a6850e398de4c848cf4e4191e622149f184fd09f236dc3048e40a9a35344478926111e61d5487188852386055c1f495b511c61154a3493e309f236dc90e94ad1e5e4ec49e550e3a38623bc871903d1c1208cc9b294d111e249ac87688eaa1c723bc0c290e31f6623aa871c8eb18ce438c5a795b514f22bb47a38e0924c223cc47191c3166e4a1c5bd8d7f1cee5474acc954d180651fc3aa94d111e223bc8068ccd191e337c9ee95a708aa29949f184f9182e4c8c30491ff18a6471484f94f32a163d02991d323182e56d4471926111e638248e188ef08aa4f8c27c9479030a5344478875528d2569c532844718ce2dec8718a791afe2bb47a38e772a3a5664aa68c0328fe1f9c8068ccd048e323c66f807f039e4d94118927b28f650dca758609295a47fc7478c530f0a47142918d9f213d49ee478815707d249ecb3a90b7071e014c981923ca647300c7048b7b21c656d453c8d7f15da3d1c73b951d2b32305ca80926111e6238c8e188ef08aa4f8ca3c95a714ca111ca6893dd18ce2d3c59b92872a9a51fc478900d088233340ab8247191e0fa466f9323180638245bd90e32b6a29e46bf8aed1e8e39dca8e9599182e5404477926111e6238cad38a652386111ca6893dd18ce2d3c59b92872a9a51fc478900d088233340ab8247191e0fa466f8231043250dc93d9675216e538492e95271f223d04a1d909f1fc14c8e99181cd21da4d541e4935d28f6076ca948b6318a6418a9aed60d2cea4ae49ae925d260e3a247a08f5123e63e4484f951328764b3cad095431cad48f691e81aca86f300c7048b7b21c656d453c8d7f15da3d1c73b951d2b32305ca80926111e6238c8e188ef08aa4f8cad38a65088e319c5a78b37250e5534a3f87e70eaa5344478900d088233340ab8c8f07d2337ca3d84252a5250dc629966f238a561484f964f1e82148c548566f94f235fc5768f471cee5474acc966ea1c7438c93088f30bfa37f2871d1c329a223c470488ef21c6)))) (q (q (q (ReplayFast.packedGroup 6 0x300c76b8c53241a323c96394db0fde333483f92bf2b323b4caf2961d1e9e51fcafb953d287623bc7aa944d25ca3c9c4548755220621fc76c82490af64234ae18cdd1026204476d94a92c5e386c71d91192af958be60b955aa2ef3ecc9638fb108aa112ca6d87ef1ca6238c454875511ce17f48818aff16f64bfc6018a7b2ca658747a7907f22ee5664a3f90db169a50245328e3529e65794ab38c531da658bc0bd8b3711de0f3c942887f110246146668c8f1f924114056823329f21d543f788ef11ce17f4918952d1026423c6c291451db6211c94d504599ba55fca8995f72b8654f4822943b1c3657849e9562f91ce5024532956718a6436c5a694db0fde33344778e5314f6300c6478aed1f9258bcafb920d2a7a3d54a1d944d25ca3c9c59b8f10a537239c2fe87e325363dfa9e9cccd11de48347aa944d2a3249d490493d318ce481a8a2c083020e4514a8a81a9034e4f3cac34f19a81a3c627d8d2c71f621154478939302f62decb2293e328f23cbc1e7908f2b12314c3aa9301232e56548068c031f662bfc6e18a652b4a3d3c2208447223e3aec8e584f909fa1f9c1198c8f11d6305c9ee8c671c4e0aec15b90ed257201fc99795151b4e0924a0391f314f2586c9bb82cb25b230ac5a7966523b656649c5902b1b6d4e2e66f88f1199a43648e292a11c6a53ca7cbd4f91c0d3cbe9638455223e4f8c27e88f11e5e23ba7d8d39302f608ccb2288f1258e115447180ad04923ec42238441039e07347cb83cf211e23ac4718249015a08cc478922b1fde586ca03907327164304a7c4f97ac8a238c963875508aa4e4c119824902f602b47d89317089623bc817947d11d608cc471824902f602b47d881cf0882111c47883e71fae4314b0693e903c650ca9c9cfb3180611549638b7b2c8a2bfc5768f4b1f9249349c98dc314ca46f485d95812b3258747a7947f089623c49868f2f11de403466693e309f2337c3aa8c8f182e319c7cb85fd0c123cac8ff8e6c9f2f591422a92c711e24e4c7d9930d08963cbc47788eb18ce4f7460b8c0316f62bfc5768f4b1f9249346e18a65237a42ecac095992c3a3d3ca3f900d199a337c3aa8c8f1f2e29e474d8f9714f22dec7d98fc915fe2bb47a5924d21764b1c22a93931b8629948de95812b32300c60b95012c8a23c4986844b1e5e23bc47593dd2c3a3d3ca3f900d199a4f8c27c8ed919be1d544439529270a435c8ff9389114e57f42ca940d25be4a8434a92289d37314c8e28f2b220a3a6ca4c4e6d98a647127cbd64508aa4b1c47893931f664c342258f2f11de23ac6338c1718062dec57f8aed1e963f249268dc314ca46f485d95812b3258747a7947f201a33349f184f919be1d54647852d0a562cdc98a91c518a6221c9c28f9723fe57f473685950bae174a797d3e309f21d54442856d109648746db8e411e5e52b49e586d3272e4ee29c9cc0316f63ecc57f8aed1e963f24926961d1e9e42ecb228cdf11e24b1c6478a7b2bf62cdcac093152b325794a3f844b27264034a2d939311e25914471844b18062dec7d98aff15da3d2c7e4924d2c3a3d3c85d8a7b2bf65604acc947f166e4c54af28249015a4bfc963875508aa323c442943d10962994b1895f72a8654f4871902f1e5e4c5c30587f5292a4e8c90e50e399be23ac60b922b281a319c7708d8f2ab65134adc8ee721c5516e6668c1723424b3c2fe8c67169e4714abf8c53285a435ca9e929928b54686478900d1806579466f92c708aa323c4758c1718ce4714629888721ae4e24a0691a0a7275914471844b18062dec7d98aff15da3d2c7e4924d2c3a3d3c85d8a7b2bf65604acc947f166e4c54af292ff08aa23bca05943d169e2994abf963108aa23bc60195f72a8654f46658cdf191e23ac60b922b2726314c75a95ad23ba556cad08c671c394e4eafb95432a7a50ec7e695c31eaa4e4ca26952728e6467a77dc83d29855916963875508aa239cb228efb0fce3e0422594ed1d1e4b62b22cfb3258e1d54478964528820f3c22a88e70bfa05ec8478feb115a48fc5bd8c0311c602b4225940b21b24c6447388eb182e3cf432c96011f2a504279ecaff217645dcacc950111ce559c629940b21b62d3479e8f4f28fe461466f88f1191e52ac95e95f923c25984a268c6725314c6608481072a5951064789645201a4b1c47385fd1f6622b48c2875508aa436c5a68cdf16f62bfc5768fc91e964934a2093e31b863bec3f38f8126321ab498684f914ca365c8408eed292e47fc8de8ccd2ae653cc4758e7711ce13443f388f10eaa0f9c96c96251fee4ddc9d88ec9225a102c8709072a883300c5bd8fb315fe239c86d8b4d1e7a3d3c5768f4b1f92493485d91772b3251fc4789645201a115466f8c8f14f649dca79944116f65914aa988e3015a110422a92c70eaa239c45685fd247e23c447583e71c723b3432c960128223bac7db94330212043408581071e3253ec1e48d7a9c7359144788c671806239c86d8b7b1f662d3453d927729e6305c9679553199a2bfc5768f4b1f92493485d91772b325794afd8f3d1e9e51fc8068455258e22b42fe918519be323ca558d991b1e54f4a26943b27ae38e4a898b372afd5106a059567199a314c60b8c672389554e7d98aff15da3d2c7e4924d217645dcacc8c0311ce436c5a68a7b24ee53ccaf288e325fe3cf47a7947f258e) (ReplayFast.packedGroup 6 0x1f3436e95552bb9540605695012aae17f42258ed6aa03239c22582491dae4cbe98b932ea5c71b6497153ed80ae4fb2af4c4bf0f2e4582a84d50923e63dacaf44d9b969e2bfc57692772bf6366aab5c1092bd3010c17595e8a2cb45944765557889623ca963d2c72aae55aca8095570c0a4b1c4768749110e1f3422a956711d64aec91590df20d2112c751945511e251ec1f38f1926aa3b241e7943f1d31437e95d922b0e921f3474a90df235223c46c183e727123c62ab3d2c711da1154473844b2acd555e22588f2aa032dec9638c5111da11546018c8f1f662bfc86b874111d6305ca80844b11e6394c76b956720f6221c4718a7b262e182c4738b4f29b223bc666955725fe02b46bf965320fa48ac1248f4f2b5a5994532932f166e476cacc8aed1eae48bc9678ed31f9a50bc8f095e72ab650eca2692092a05540622a92c711da112cab388e711e623c447587410f9a0f9ca80823302f657e41e794e3211e0aec15b958925ee4ae4a4a55f9a58e55ac479550198062dec7d98aff08aa4b1c476844b2ace53647a788f3110e337c4788c1711d6435c6288c8f15da3f247a5944918ce5994acc950128fe4254afc93512cc223cc476956711ce221c3e691630dba212c77f8db7243a3a94a565661acc2513494c8ed31e5653cc830927cabf323b43a088f3110e555c86b87cd18a2323c74c94ab091e57e494c944d2cc2458c425960b1b2e1654949549591c60924a4a5293891e176c9499554aad755ac4774fb1abf64c52963d2c71f6218142258fb31caa421c85888ef079e11543aa9641281e44843fd87f927a243a447593e7235222a4ae88d83245654b466e958318ce088443f88812aa21f8c8098c172442314c6668aff14f6594cb0e8d7f11c64bfc6018c8f27224164b328f7f2afa475c42391db22ae23bc63d8c7d251e3f3c3d381411f1248d47e85157a12a5684a2692992bf25404a95936d14ca455c70a55d191ce574484b86a324aa188c3425087a58e3ec4302844b08aa1d5472a964110fe22047d9955122421fec3fc93d121d21f8c8098c1711d646a49108c53216233344778aff27ce29ecb29961d1afe238c97f8c03191e2bb4a1f85970d164e4482c95fb11ce2d3cb32952b2afa403c6c191d728fe5404afc848f0922421c63390f314ca2cdc8da9095253246dca1d944d2ab648347f14e559caa08cc478844b258e3ec49f388e30c0a08ac3aa8455275a05ec47583e722a60f3c84795c722ea53e4a6b8ddd11ce4f7478c8ebd256643628a9c455258e1d5472a8fb1275a43a4119844b27ce238c11588ef088e18143aa947d113e454c47388f1110a4e249ea88eb0b2e1a2c4259395298649c4b358493091248cc90a9297069a4fa4761961b259205547f74ddda816377486c959a9cab23ac22a92c71f62112c72a88ef0c0a516476c868b0b2e23c49f388e30eaa0f9c91591af0faa13cc93384911c02405c82c86a91b061f8c8078f1910fe4e228d7ca6518063ecc57f92c71f624f9c53d96532c3a2bb4afd907f1f9256048eb88e325fe46bc784947f28b211542258e5511de33343028f392341558e477859721e64af424785db2ac616c41c9912e9cab3b6434585970c0a1d547f6952f28fa15b43fb889f29924f44a6190e8a8b3300c7d98aff258e3ec49f38a7b2ca6587457695fb20fe3f24ac091d7287e337c478844b11c64bfc3028455191e239c5a690db0d4622b4a05956728b249dc72a88ef199a314c532956f295640348dc947f2b7a57947698fa9182e4b3a843d087219e123c8074fb191d63ec422584551ca6238c056917704923eccadd932f262e3b5c62992c70eaa536c3f788ef246207340e78447079e05ec6018b7b15fe29ecb29961d1e9e41fc59b92bf2b3251fc2208ccd1152323c9158fd721da4edc63382711c4e4d5460b95af19ba0f848e295d52866079c0ec8b4f280156ee4758b7b1f662bfc7d884550896394c53d907f2ca6238c8bb8b37257e56646018aed2bf63f2498a95e52c3a3d3ca3f8249015a4bfc96394db0fde333447787f911521d54647922b2b7617f430594ad169e4a2483e957f182e29949679631285a54f4ae18fb315fe41fcb2992bf2b322bb4afd8fc9262a57945a7957f182e4b3ca16961d1e9e51fca9e943b25fe58c440988192bea38ecadc8f55289a4b949908c6718dd570e66e93b72b865684629944d21ae579cadc955b1c3638eaaddd1771f6211542258e5324562dec7d98aff14f641fcb2988e3166e4afcacc8c0315da57ec7e493152bca58747a7947f04924bfc96394db0fde33344778c8f1dae314c76995bb182e4b3ca9e943b1e4e3ecc7e48aed08aa3ec42258e5311c62cdc97f8a7b16f62bfca048f751db53c9e5a7957f1f9a3d54a2692e51e4e455c5329631214235e4aad55bb98063ecc7d884550896394c53d965311c645dc59b8aff15da57ec5bd8fc9262a41fc95f95991dae314c76995e52c3a3d3ca3f92ff258e536c3f78ccd11de1fe43fd8755191e56ec53296312bee4834a9e8f55287651349728f271db62d3c78893512a124af478e8c6718dd3f8e79392e4a76f238c6779583101e014408493b69c7758c4850955b1c763f8a8abc7fb1b2e263c47186970922455c74884b70a424f847db94e89db73ecc7d884550896394c53d965311c645dc59b8aff15da57ec5bd8fc9262a)) (q (ReplayFast.packedGroup 6 0x54bcaab8dcd11da4b1c47582af1c8208aca9795570c0a23341e68441274e4d541f59159046605ec7ad5159a58e0f34aab8e41119a1814a9788eb274e23b413c875524624564a6382af26aa0fac1f094bb227655448cc8441045653042cb868b11c648ac12495d51d7a50cca1f8ed91f4253247678fb71d7e17742ec8e63200e42cc3f18f8e9b9b42c4477552faa5e4b1c0bd88f111d60f9c1578dccaa5f112caab8e412982238c345859711e2181446692c72a5e221c3a4945528f623ac70982af07ce23bc9aa8fed0ada4ba4a728e5111ce177c915956b2592441c727552faaae3904a6088e3015a1a2c2cb88f10c0a233496388ed069654bc83488eb1c260f9c47793951fda5394473922b088e40bc9aa92e907a64df47288e430bbe4264ab5925f1b9154be96388ed0696555c72094c111c61a2c2cb88f10c0a23344758e13055e0f9c47793951fda15b4a7288e724561d5481784472a5e4d543fb92e907a64df49e88e51293a44d42ef85152ad6451c92fd3e9259153963458605119a539492f4e4188963902964c8f12592586c0a78e249c834b1c4758e4129b63e1c4778e132b020abc1e6827923323eccaab85fd21b6376486e8aff15da3d2c7e4924d21762dec7e98c8f182e476ca0a92c711d64374aab8fd31f663904a6d8f8711de384c60b91db1bb23e7471e92ff19ba333457f8aed1e963f2492690bb16f6323c1248b37257e56647fa8a7b211a57ec98a96172c7255e4b188a65274a5022a0acb4d282a49a4acc8a7b213657ec93b94f3227a55e4a898b372afd44f6633875519ba3e1c66688ef115617f4b1c8d992b0654f46c7942528765134a8c927523ea44f48e39205258a3c74637957718a6221c9944ff58eaa3fd42cc8ffca137436c93b94f3182e585a71ed5570eaa22ac2fe88e30d5a1f9c2688e3d21364bd487d54dba58e23aca6d88ef1c263374ac082af079a09e48cc8ccd16f63ecc57f8dd915da3d2c7e4924d273e566447390dd2aae3f4c6478e5314f648ac6cd95832902568c963958111d6239ca6d88ef16f637647208ccd2b6e394c7d98aff15da3f2453d8d9b055e0f3413c9199166e2d3cafd957f08824d541f083eb203a544c60b9578ab4758e460b9616a03b0d2c80e8fcb2b4647cc9fe9383253e39a2729cb7b2b0237644758e4129b623bc6668b372aae1d549638e1319ba0abc1e6827923323ecc57f8aed1e963f24926939f2b322d3c7ce90dd1fa6323c76c8e531de2532c98688c714ca314c8418f1718ce46f460b966d1e56585caa096392c6655e492095a0ab6f555c3aa92c71c26337415783cd04f246647d98aff15da3d2c7e4924d273e56645a78f9d21ba3f4c64788e314f2366ca408ed91ca63bc4a65930d118e29946298c67182e585caa0963321063c5cad095b7289a38dc98d55b798ce58ccad09639289a55e494c95b718f631f419894989e2f33b467790ff212220d478b85db091e456a841c7e70eaa1c5c384871d210613e43e154db9c82555c3f793a529b5390696388eb11e2384c4778e412aae17f46fe563998ce36646c7953d2c71390696395571fa62dec7d98aff1bb22bb47a58fc9249a4e7cacc8e4114f6366ca4088e7259a2cdc47593ed015a4bfc49c93a511e2384c66588ef07ce337c15790dd2b02323c9aa8f1f18ce305cb0b943d058629948779631051655e495c8d9928ee54f4973943b09123ea4b038c529c8324e49d292c711d623c470988ef0ada0f9c1578f1f1c814b3647592c711c624e49d288f11c2623bc2b683e7055e3c7c7204fa99b1e55dc7d48ced19de4b34637944d074a4af4a6f5607a8ee23bc2b69607249623bc44292b50ed252b498452b9a572564a6ecd3a51bb202b4a3c88e327c6555a6ecc8eb258e560411983d5274a555c88f8dd902f654042238441055e3d6c72e93491c2644029a4c8eb258e555cac082af02f60f541199501088e11047ad93a5223e4d22880d55722023ef29a4d2c72aae05ec1ea82af1cba536c4784f5b808e0d2c4778f5b2692362c0419155023e03926ecd2c711d60abc22084472aae447c9d2817b07aa011c11995810696238c6ec8f5b110a3974a0588e72a0a4c5c8874f5b91de09e49a48f5b028206ac0e18de322724cb2a80c17b258e0f54aab88870e92540447582af1cba112caee88e7274a4de4ac78f99262e54148ff88e2aa03555c3a492c711de54044758e13089623c49d291c2aa0323bc471950111d5560696388eb2b02555c83d932f11e2384c476930d2446372a997d58111da532caab507b91d623bcaab88ed258e384c47894cb2b01559e3fb8f98ab0323b496388eb11c602b4aab8749110e5604ab3824920f64cbc7e295570b3216546e5c56d11da221c8b18dcaa65f4cbc7424fc591da1d248b195551f8a1fd4ab4507b8896560447692c711d6384c47893a520f5559e47695570e92221c47385fd115a4ca2ac0cfb31f9223b486b92c711d62bfc53d907f2ca6238caab8749110e31445bd8fd311de3334709950111e2337457695fb2b025664ab3922b166e4c54a40844b2bd2319c84a8c8f15fe57ec7e49653262a41fcac0959911da435c62895a1289a4a6460b931cabd323b4af4949eaacf23b4963955711d623bc70988e711e222a43a488870bfa4ca2aeec749110e17f47425501a58e384c47893a52a0155562b688ed1096) (ReplayFast.packedGroup 6 0x1a8c3538a7b2ca62bfc4be88eb0892571c532928516f253f46f4901b27a254dc5a7929d25824e7cacc8d7f2a9a59b460b843d25e642c4b0984430d521a7c629941f263a52dc81c8cdd166e54bcae38a6511d2382497f91c1191e2de46f4901b27a254dc60b965f289a3a5c8588ee723da3d7c80290a72bb2567c89a952f16f223a4858941d27aa487c3e59031264144d689a87052ca9507e629952f16f223a470486a315fe1a9c53d9653273e56646bf954d12fa53f4475966d18ce305c22495c714ca4a146f4901b27a254dc5a7929d25824c7481c961327aa42c474b8c8f0d521a7c665943b283e02248208cdd166e491c60190d3185630b470d90f52afa3b84ad687392a8e223c4148ecd2b1941066658c6723da41047af9557200a429caec9519289a4a6459b9200a83f23ac2248c8f18a654bc5bc88e91c121a8c57f86a714f6594c9cf95991afe55344be94fd2cda319c60b95c714ca4a146f4901b27a254dc5a7929d25824c7481c8ccb2876584c354869f1dd6507c6658c6725e654bc47493d521623a5c2248c8f169e40c49278cdd20ee41947b08eb929ea4fbc9ef8c2d1806409496791171b1e55dc422944d18de549479d541fa26a1c14b2a50e98f9a1d0436e8897226a43a46cb8f150ef646faa0ed41d283e549c70d90dd27fa3f3c6019513259e4792990d52f16f24c84aab95772a264b3caa58c031daa0abc7d1901ca6433a5c637949326425494900955b108a3e246018fcf055e3e8aa5bd4b706023d8492991a4acbf4a647aa9557166e4802923c3e7055e491a869d2cf1b1e55dca268c6f27ae3d7c80290a72bb245ec8699320a49f332c6338e972a5e2de48f690411ebe555c80290a72bb25464a269299166e4802a9bc8e91c565952a7ed3a529fa33342248c8f2a6e23b486b8c5111d623bc633952f16f223a470486a315fe1a9c53d9653273e56646bf954d2cda4254a1d8c172bde2d3c4be95c714ca4a1494e911f1c82493cb2f5537a74a584c47594fd11de319caf78ccd089223c4a9788e91c1225f4ae3911f2cbe4bcca5b8301081a54dc7b0565f991e2de447486a315fe1a9c53d9653273e56646bf954d287e366c9e192bd2c4e520489191df28763904a2692991b32305cabc54fdaa5e23a49ea8449191e23c447583e70852337c5bc8e090d462bfc3538a7b2ca64e7cacc8d7f2a9a1aa434f8eeb18ce305cb3694fd2a5e2de44748e090d462bfc3538a7b2ca64e7cacc8d7f2a9a59b460b8c6727aa112464788eb11e210a45a786a90d3e25f477592ff2c26447cb2f92f3087a2cdc94393a50886571c532928523824b048c68c5321ae1f343a08eb51f221d04a158deb2666477484590ae9f233e44183830b1ec23b149da907727d23edc6db8f151b2e44d27c8d52f16f223a470486a315fe1a9c53d9653273e56644be93a52b8e299494292c12c2e4f5464788f107ce337c34f8eeb27de300c9678f91285a4a64a268ee71cce41a48f68f5f200a429caec95191996538c8c59252a31b23c422193a5166e319c5a7918d263a0c047b0903924a63eac8d28c031f95597e88f952f16f223a470486a315fe1a9c53d9653273e56646bf954d2cda305c63393d50892323c47888eb07ce337c354897d287e56cc9328d9b2786212c3458493091e585cabc90f32a46550462987cd0e823ad4b2f94ab266a36646c7944d1dce47b47af9005214e5764a8c959f19963c74af78c6f2b2251749ee8f6b2ab63e94601941706960f34157913f1d3a51d489a54fd91da314473f908921ae1f343a086dd112e3ad4abe8a65212a53f4a8b92850f261e447a1942b108a3cac98e9299289a3b9c88f8dcd1806399c3898f0e9ccf4e9466f91351d2a562ca3a908b26663b8c8f68f191ebe332c73355c791d2571cb1d8705294d5506abc95412aae39f4637944d1e3a4d1a8c6c8f1166e319c5a793ef180646347698fcb296f4abca5b918b24593f2e6338cdf11e2332ca1d9041241a544c9008fcb25323f0c9c853efa7de494c7d54f0591d217e47825643aa5e3c1cb219530ac6f23a44798605119a4e84b1b94e69c6723a44798605119a4e8494b96378a0a4f126e6ced31b99579e94c8c6f2bce58da71bce371c66238c0838ef71e363bac7384dcda59e4a64abb944d18de3732a78d44d1c814d0693a93409c8323c466f900d1c81579eb0c8c6718dd373678e8dcca3fb47b4b0c91fca3cb4794af350a9a89a3cee78e8f3aabcf579ca268ee7215253c4a494f3ba2f63ceaaa8c8cb2aa13736773959f1e773cec9a05391a89a39068f691fdaa324d067af9340a68f3b9cacf91f11ebe4d1c80251d5a3aa47f2733d519268357648539005a74a4012a84d2ff2a5e23a47048b791c4e2cdc0c791c12a12544aa98ceeb1ded42a694c944d2a3242a48f88c6f1ebe55dc80295271c36429ca9895d89daf23a44668ed69b6f51d4279934e9daf23a4302911f1dad4b0e63793a529263a5cb1b504198ce332c4778f5518de5134854d0a92a3233b482092c2a6d323a42cb9643278a319c3029603274214149e193691dce47b46db91f5199a4d027f6c8e90c0a3fb444293c5274214143da8e66aaaf55e4906955f2aed4d7e478839326bd4aa694992a8a9934b6ca64552f88a254ba73ed2991cfa363aa97d52f2aae390446693912aae39046e6952f0e92514a6e6c8e71c82))) (q (q (ReplayFast.packedGroup 6 0x31443a0955511de33347208449274a54bc4748e0920ba2de42cb868b21ee18043018d971ffe29ec6cd90d715fe2bb47a58fc9249a4e7cacc93270f9a59b484a87411d2a46a43028ef5215251d49e890912ab139062cb943f11da1d04aaa8ccd11de435c6288aff15da3d2c7e4924d273e56642248c8f1ffe305cb368a7b212a366ca1d931d2532513472055efa9fa54bc47485970d1643dc30095ef0ea63d12af7d3a52bde54bc4748e090b2e53f434590f70c06180477a85071eba333457f932716f241745768f4b1f9249349cf959911d61124ae392ff169e3f047ab94812786448c9e89475287e554487993170c0a4994647961318ce365c8078c530f9a47ec36895591d2a305c8d487e32af2557c848932b19ba47544098811102a206495385d1202239347578f59298655848b9861d0eed403ea9788e91c12165ca7e868b21ee180c3008ef50a0e3d746668aff264e2de482e8aed1e963f24926939f2b3223ac22495c725fe2d3c7e08f5729024f0ca1f955121e61814647961318ce403c84a8cdd287647546018ed3241a579a7a2d3d11e89560eabc955ea1233b8c67790912b06202c71b50f3a1e64a4c7d085db0c363dbc7249180abdf54bc4748e0915fe165ca7e868b21ee4c5c30286010c0623ac224926518ce41745a7943f25fe2de44788cdf2bde4f7480692af257a589c7b593a51e8a3f04ae394751eae54bc4748e0915fe4c9c5bc905d15da3d2c7e4924d273e5664a4085972b8e1a2c7e093c32246477c647954118a60c1c1858c17227e55e4249955f2b6633349955541991e50fc60b9540a4cb319c6cb8b7920ba2bb47a58fc9249a4e7cacc88e90d16165c993943f11de56cc9328e2b091e29947ae93f521e646f44788cdf224e10a4a409125274a589c7e093c32246477c87488ef0b2e212c728856d27aa1a2c3e68eb5112e3a54a428efb25c543a66298c8f18ce305caa054fd98ce4e94a9788e91c1253f447590e911da416c4778ed70892447c64790d716f21a8c57f86a714f6594c9cf9599182e31444be95c714ca4a1497f8b4f253a4b0498e9299289a33346bf954d2cda4254a1d91fb21fe4f5c7af9005214e5764a8c917b19ba3c746379557259e300c15788ef169e5184a8452cf98a21a9c53d86a3169e4b3c7e68b3723813b5e9d290e911da435c628952f11d2382435186a714f635fc5bc96532a9a2bfc9cf95991b36520484a94fd1dae416c4778ccd11d625f471f8cdd201a11248544e3fa1d223b48fd90d718a254bc4748e090d461a9c53d8d7f16f2594caa68aff273e56646cd9481212a53f476b905b11de23ac4be8e3f21d223b43a0952f11d23824354869f0d1625f48fd8f932bbe1b4486b8c510d461a9c53d8d7f16f2594caa68aff273e56646cd9481212a53f476b905b199a23bc4758eeb06ae02bc9b38ef72b0647f43e6952f11d213cc26095491bca495c08794d49c7f323cae390ff182e4f0c98e9557292542a686b8c8f2b8e50ec60b93c3263a555c85451fda78647f460b9556a3fb31bc8fe92991eef305c98e51fda3d247f282dd0e911da1d043e694fd2a5e23a470486a90d3e25f480d8de927aa39fc8b18eb50dba225c9e88f5d1b2e416ca8b8f350f263d647bb8855108a15cc2e78e3f1e1d43a663393a51dd654bc47486a711d6584c874955b25e64fc447783cf0832011c1a582af04f252f41648f032bb63e9a9f8cc0308924fc460b88ef29fa25f497f95c7223e2994a5b96212a5e2de44748e090d462bfc3538a7b2ca64e7cacc9285169e4a749609617259e50b459b91c0ac4333746478ccd21ae54bc5bc88e91c121a8c57f86a714f6594c9cf9599182e25f4ae38a65250a2d3c94e92c12c2e35fcaa6966d11de4cac8fd90ffa1fe54bc47486a90d3e1a9c77596211efd556e9d288eb0892323c8748ccd27e2435ca978b7911d238243518aff0d4e29ecb29939f2b32305c6cd96171afe5534b36931f287653f43458ed71f922bb44779613169e1aa434f897d1dd64bfcae391fb14ca4f0c7c995791efe557c94c932b289a33749eb91d51ebe300c80290a72bb245ec78e8c6f2b72556c70d8b371c75557e6cc955f2a853dfe3a08ced19de43fc1d98835076a3dfc7b590af1f1e51d4b1e53f1a74a23ac62993f125e643a447796132586337488f94b6a58754bc5bc88e91c121a8c57f86a714f6594c9cf959918a625f447584492b8e299494293f1169e4a7496090e925e63cdc6018ed31afe5534a4088ef199a323ca7e911f284a4254a1d9299289a546496192751ebe401485395d919da33bc41c83b5182e567279bc8ef079e10641a582af04f23cdca878fa3229e3d84804542591de33342248c8f2a5e2de463d8c7d284a1e9ca4f8c17263a40e4a1d91ed1ebe401485395d92a3251347aa9557166e48029f8d0e911d6584c9d28449191e3334a9788e91c121a8c3538a7b1afe2de4b29954d15fe4e7cacc8d9b290225f434f86a9287e1a2c9499095287623bcae3911f2786403c66e900d23aa300c769920d21534a6463790a8a3ab0f9c47791d5079a3cdc9f88dcf2425403e8919095182e5502949cc7b18fa43cc3ce87a52526123c428900ea1d34e94874531fa3be4c7ca91532ba5325134a8c95d9214e401499591ed287654f498f9632a1d354bc47494fd203637a49e8844921d2319ca9788e91c12) (ReplayFast.packedGroup 6 0xf9cb0188cd079e4f74a068f191fba3dacadf94ff2c7e45bc4768eb91dd63e943e68f151d8a3e2c9ab506f91de51c43fb93d120de44548b1934f1be2497a7dfc8e71f7e400ca3388f1281e165c782c8ef079e3c149d2506f91e6233488787f727a21d54881906f1b2e4ecc9318eeb205a3bdc92f8f1aa43723cc3aa960328f623c49d280af243623ccb01947b11e21d54475960d07ce4f7c0a790c51c0a4fa4adf924922dd486e477920311d623c49ef940d24363dac9a154b3a74a450c020833f08a253f405788e5281e23ccb018885110e23bc47683cf296658dc4785143ab2e114421f8445067e53f44798755274a02bc46688e52c06450ca7e88f308a22394acb93a5119a442434590f109fe4d9c47551099f4a23cc22888e52c0610fc1a18445067e1d549d280af119a3704a3b90f10f5e141428394e7252e23c447783cf221243628a1d143269e51dc08490f10a0a141ca73929711e223bc1e79109020e0424479875524be23aa884d40f110e52cc47650d991de0f3c4798755221e43648848e6b26ae58acadf4dc191e6580c3aa88cd1b8245049df888524be23aa9dfc8f32c0645046e08fa50eaa23349138ebd277e503c92f88eaa77f23bc1e78fa5277e514c44388f129664864a6253bf91de23b49df8e0b26fd489e47783cf02824364a0792272265436647783cf2c8223c486c8eb12433409490c525fac82440c478947b24bd565ea7e88f30c0a2392782c8f3115a184405788e525da580cb1a8f0511da0d14acb54fda74a51b447250cd857223aa976c8e52a5e4bb2ae3c75511e53fe64798611115a1d24466947c9f6338247954f479e8e2bfc7e48fb0a76723a443487f5276557ee8de95fb14ca3fe453d53a59e562392704d52f1c1223a2795cf2b25da23a2795cf2b0892112c47093a50b2e571a795d2ed11e6580c4704d9b95da3d2ca2488e90b2e3f2457f8b791b363cac53d90cd237951b6a36952f20ba239aa36d52f11d251b430094fd11c613fc9d28449291d51b6a9788e929fa238c35384ff28d953f6a9788e90b2e4e94a9788e929fa584c77a85070e064cfc90b5613aa5e23a4b0988ed0f9a11243a08e952352554466e92bb2b8e299482192ff1c122bfc53d936d2ca653f477a850728ea41fcad588ef264e23ac88f8c17191e333486b8c5116f2319c90b85f9267e2d3c9cf9559253a5664960966d263a425494c943b289a54648489340aaa354bc47494fd1dea141c2828e0920fe584c47695512b161c0c3d88d97267e15dc87b94af0d1e42b4a9794fd21ee23a4b09907f11da1d043e6915d1c5a205c40a878eab1754bc47494fd264e584cad588ef20fe23ac22488ed0f9a1d0495d8ef528ea141c22183e7079e562ca41933f242d42b68568f592215520e77188ef11da1d043e6952f11d23824aac86d11032204caef94830b9617443cb87931e36392c7868e650216041c0868ebd2c9a466ca8f507fa74a54bc474961311da112460b8c8f2b5623bc6338ccd21ae31447048aff16f24aecae38a7b14ca594c83f92852086447cb2891272b32520498e9095253253c2ad5cc672a5e23a42cb961311da1d0436e95df0f2256ac8b18e7f2a5e23a49ea87cd29fa38248449551203637a47ae8d9727a23cd48b292390ae657fc2e8914b10aa198447f5089a74a584c47690d718a254bc4748e090e8256ac36e95df11d6112457f908914ca55d475d8b79166e463c95f95992cda425460b8c8f19be1e4c97f92bb14f64a148ec931d2532513477391f128724f746fa94912aae323c86b911f292547c66658c8f21ae4a64a26951923e21e4c88f8f5f200a429c78795d8a9232de4a89949123813c3e4258f0f091e4cd2b09d52f11d2165cb0954f1a87653c2b09d3a52c264c9c47592f3089253f4a9788e92b8e3bd4a3594750a0a141cac3911f1eba23bc20c94b723523b8c8349317267e3b1c833925326e64f6ca9982772b7e3af41828ef703da3eba834d52f29fa485aa5bd52f11d24c9c47592f32c2653f477a9587223e382428285071eba23bca5b8cdd08322bfca3584492b8e299494290431d7629ec6478c6725fe2de460b9069262e17e4300933f169e4e7c9fa8d971d8e1b9c71a95991d2a36148339253258259b43e693db2a66314c79b902504ee3b8498e8c0322fa381c81c94251d92397c6e65069aa5e53f490b5587a64e23ac979961311e252dc47588f107ce10a4a9788e929fa3bd4283850528ea51ac22495c7264e10f4477958711e20f9c214961325e610f4a7e952f11d241a43818d97267e3b1422190f720ce3fbc7b0947722be4f7cb0d94bf222653e470b5587ab0e46a43d58ee3088643b476293b502aa05e49b093d127d24c2c90a8f1b03420b541e3558791d623c41f384292a5e23a4a7e8ef50a0e51d4a3584492b8e584c993843d0886561c98b85f90c024cfc89293f51d8e419c92993b502aa4d849f493fb1f2e381c0cf81a1032a014477183c7059a44a2ac3d52f29fa485aa5bd11f296d43b647883e70852584c979843d20ce43b47f78f6122be4f7cb0d94bf1c2e444a90ac8f107ce10a4b09843d1d8e1b4c8339253276a05549f4930b242a3c6cac382d52999385e70b95bf1d7a24641a4830d23253d7680d8f5ca64f54bc4748e090b2e53f434590f70c02180c6cb860520ba2bfc993943f16f2319c47595ef11da)) (q (ReplayFast.packedGroup 6 0x571aafdd46d2bf538c6a368e309afb51b46be4d8f98ce363a939d2731d75363e6c79151253155e660b9578a8db51b4472501f86aa3f92a50cb4f29413f267e4901eab93435cae451df98ce477a9e1caff27853d3ea978b791e9e3f4c6015315aa5e23a498a86a91e0d5286a978b791f622bfca50544da89a4ac480651dfa3be58cc86b8d9ca01b333447788f119be40348f694f7238d4b7e96f9292ac6f54bca3696369c6751b4a978e329b3754bc7d88d9aa487490ca369220ac6b51b46be9634ac0751b4a97960311e5471e8e38f4723e94c7e98f88eaa95f54bca574f07aa5e3c1c47954c1a8da530447953c5aa5e4f144795583ab0623aa82ed52f20b9490e9218f2a9fa73cac7e988f2a38f471c802552faa5e3caaa09cb3711ca3ec457f94129de72cdc4728fb115fe3bca8e3cf47238d407e80f88f2a74322b447951b18eaa23ca9f3d3e711e557ee3a488f2a62b23244794f47a8da239280fd01f15fe2de44748f47262a29ec35395faa8db51b479552eda5da46c492188e4a5db4bb44745243a8da35f28d8d1b111ca51b447992430f6a23943dc946d29fa4bb49d088e90a0a4a5c477900d166e382485e95f115da13cc27f938f1e9651248f596511f9254ac57f93c3224654a460195f72a86474c5bc8f4f28fe1ebc3db91b111e63c1c75b8ed92a7a2d3c4738ccd14ca50fc34596372ac6337cadc88e325fe29ec7048aff180623ac788936727ba47caadcd5b918ce39f48f491ed18de5864a8c91c9200a57648e35243915223c276cd2ed11ca23a42cb94af274223cc76c943f0d1623b444392432552211c9b78e99256e545aa94d1b12a5223cc81288a911e140968d8952911e622b447387b50f721ebca7e88e525da4e8447484ff0a0a4a5c34585971e0e23bca578eb7079a40947678ea31f4a54d41c993c101063af49b388eaa78323b444393c126ad3a8e75191b128f654a447988ad11ce239497688e90f6a1ee49d08505252e23bc2cb94af1e0e3adc81283cd1b5652ec91895de9b574bb44748ea31b5653f4a9488f311ca1ed43dc93a10a0a4a5c7678597236222b447394791d7a590c4754ecf91de0f3497688e90b2e23943458ecf1dfa0e44a6390b91cc65322751c7b511ca1ee4a9494fd25da4e844748505252e23bc1e688f30b2e1a2c27984ff236222b4473947b0f5e23b44438ea32486577c89f8ecf1dfa4b6c7ea513f91c60d1c3dc94791ed644fc0218ebd2c8623aaaefd40d11d54096a7e85970d1623cc76c87b5204a09e4aef8f9311d954a6a3688e4a36311248d888e92a52239c3dc88f3262650628d8d52f11c954a6a9491b128da23928d8c4ff0a0e14148d8961d05661ed43dc947911e6440c886947d1f0a503c47788f1079a238c47688ef04f252ec89d83911ed60d1c1a183411b8a3c6c7948da52a1954a697688e8a3631ee48d8952911c946c6a3688e4ac3b58747d888e4ac3b587447550bd9f922bfc57690bd16f613fc27988e314f6299497f91b0ac3b4bb4b0e50bd9f922bb47a5944915fe3d1c98a8a7b217a46f2b0ed4fd15da3d2ca248aff2c3a42ec7e487b90f6a3efca3e88ef221a23cc60188e916f2594427f85050a0e13cc7a7959911c629ec7c28a65278651fc97f88f119be441489195f72a8640344728b3720ba51548d988e718a63f349b3953d1eaa319c6378c1726d13efea3688e4a9fb53f497688e8a9fb53f447988cd1f7e238c27f88e525da165c86154fda74a51b44724fbfa74a3efc479946d11c93efe7df94fd119a3fb480a934511de220c36e88e50c0a58d4a38956727a21df43c191bf1cc14d167f68fbf268a514c472534591e24d148668e2711d54d1647283c3268a3fe47f6888711e22334302938926be11442cd946b202a58d4b0193a51dea10fc1a08445067e0f3c1a180af1f7e53f47db90cd21e21df487388f1079e4fa47b59131240637e49299137232a06440c990c6a1cf439c9a78eeb1f4a465492d8df122c13bd62cd9345087e0d042228451202a3fb446693a5015e3efca7e8fb711ca51aca38956727a23bd47758da1269658fc92f4ff99fda3efca2988e4a68b114480a8fed119a3efc47386a30c2222b49a28ff92756440ca0790850b36496c782850520514216466845111ce405430893ab1fda53f486684cf210a23c471388eaa02b4e94a3688e49fdb11241a18fed29fa133c7df8611119a22b4a3e9103281e11449d594e711e2165c7824feda5da23944668fed11da4e948668445119a0d1447388e525da18141a090f1202a01fcb0180af29fa3edc47783cf20e623349d283450c0a43c421f8445015e033c0668dc0a0e74f146f8c8ef1f4a37c427f85050a0e439c78d94e711e2408c839959b2b7e3f4418c962b02763d8ca3b8d90a1e34e9434590f109fe4d9c4755015a74a02bc476834525da2394b01934f021a042c6f888e71f7e10fc92f88ef079e4054a968605119a5904890917f0ff21fec70193d11d7a43c43169226aa5b23c4811952d1fca50147118ea12015497e30288cd110a497c4754fbfa74a1d54479946d11c953f6a7e88f31f7e18144724fbf9f7e238c35384ff29fa23cc46692ed24b13efea7e88f3119a1d547df843f06820d0c222833f08a253f44798755274a02bc46690cd2b2e450c2498911007a0104a599641221e440ca3d88e52c06486c475906f11e2) (q (ReplayFast.packedGroup 4 0x2392a09c8e9282638c49e288e4a827504c4778e312362141c282929711c9504e47294132bf63ec457f952f11d6490c6be96352c064bb45bc947b2742299447394d924e655d4a068f4f2a3a5664a1f93a5282623ac92196352742239c86b952f16f23ec457f960314ca55d4939951d2b32319ca3d940d11e20f9c6f992a129b23d3c5a792ed1afa38c4a7e93e72cda305c53d94a12c2e4c7c6cd94750a0e1414b2e944d2b923ddcac18c51204647cc71495129b3738c49e2543fa87e366ca608e332c4e52049e191232af2477c6cc8d8ea82738c447294132789408e9d288e3079e23c481193dd1ed60104a7c80511dc608e411d835906aa3f949468195248a586aa09d3a511da23946be8c53166e504c7a7952f16f23bcc7d88aff2c06299484e92bf2b32319cae383cf0a0a38c428391f929ce23c4811947529fa4f9c47188eb20ba3c1c4738eeb27ba422c75e94f91dc608e40d1823b06b2407aae3d5c725da3ec46be952f1c622bb42cb946d0d163f24b1b8e33295e4b7ca4090951eee4a64a2652eda74a38c464792ed2789363e6c7944c9f633ec4472546da8da4c527a7d46d1e9d3f26a368fc8a74351b49d051f9a8da47e294bd46d252d46c6a3691b0a9cf51b4a73565da8da5972783d46d1e0d4f9ea3693e6a78b51b49e255c7a8da) (ReplayFast.packedGroup 0 0x14132a5e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400088060000000a0000000000008000804004000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400088060000000a0000000000008000804004000000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleBLeaf.s0 := TripleBLeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400088060000000a0000000000008000804004000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 86, 98, 107, 123, 173, 175, 205, 206, 215, 219, 234] 0x400088060000000a0000000000008000804004000000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 49 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
