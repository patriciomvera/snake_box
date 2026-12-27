import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1021fc3b85f) (leaf 0x13b846))) (.fork (.fork (leaf 0x10210418821) (leaf 0x11d88a)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x5702e)) (.fork (leaf 0x17e2844f88f) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xf4de2258)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xdc5b124a)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2023f44087d)) (.fork (leaf 0x1d22a452889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x10ce12422)) (leaf 0x1f23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1d239c64869)) (.fork (leaf 0x19a2744680d) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xcdd94242)) (leaf 0x1141bf))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1c22844e821) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x101dfc260)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ea3545a875)) (.fork (leaf 0x1b62744d81b) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xe6dc6250)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1ee3cc6b8d3)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x117e2826c)) (leaf 0x116a2b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 19 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 12 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 8 4 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 23 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 15 5 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 29 5 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x11e23445883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xc658523e)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x14620c11803)) (.fork (leaf 0x1822844f89d) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xfbdf03de)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x2023c4748b1)) (.fork (leaf 0x1b22644b889) (leaf 0x146685508))) (.fork (.fork (leaf 0xb215422815) (leaf 0x12781e)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ea3945a8a5)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1021c437831) (leaf 0x111e1c436)) (leaf 0x1fa3746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1a224446889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xd55a3246)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x107607262)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1422744a81d) (leaf 0x1488e0))) (.fork (.fork (leaf 0xd619431843) (leaf 0xed5d3254)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0x10613d) (leaf 0xb5d64234)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x11fe38270)) (leaf 0x1e639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(prev h 27 7 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 24 7 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 17 4 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 2 (by decide)),(inc h 1 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 31 7 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ce38c638a7)) (.fork (leaf 0x18624c41803) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xca12422843) (leaf 0xc2d7e23c)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2102202402803004)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xf8dea25a)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1de3ac738cf)) (.fork (leaf 0x16e27c4b893) (leaf 0x143856))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xdf5b724c)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ea3545a895)) (.fork (leaf 0x1d62b45588b) (leaf 0x63e))) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x1348b8)) (leaf 0x3786e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1f63bc768eb)) (.fork (leaf 0x10d18f) (leaf 0x13866927e))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xd1d9c244)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xde19c17827)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x103e003fe)) (leaf 0x1ee3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x17a2844e89b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xe95cb252)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xb1d5c2b6)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x11be3026e)) (leaf 0x1e63ac728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 20 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 13 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(finish h)⟩⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 9 5 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 23 7 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 16 3 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(prev h 0 4 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 30 6 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1d239c728a9)) (.fork (leaf 0x19a2444688b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x107147) (leaf 0xc9d8c240)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x14227c48821) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xfedf63ea)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13e2744d893) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xe3dc037e)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1de39c678c7)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x114e22442)) (leaf 0x1be36c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e23b4758e5)) (.fork (leaf 0x13625c49883) (leaf 0x13de74282))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xd8daa248)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xa213c2684b)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x15687c))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x109e0c416)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x2023e478881)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xf0dda256)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xb9d6c236)) (leaf 0x17e2dc59837)) (.fork (.fork (leaf 0xfe1ec3983b) (leaf 0x13a844)) (leaf 0x1ea3a472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 14 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(prev h 28 6 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 11 5 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 25 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 18 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 2 6 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 114 [116, 122, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d239c718c7)) (.fork (leaf 0x12622c41803) (leaf 0x12964b276))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xc0d7a2f2)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x6d05a)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14b866))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12d8aa)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1e23bc758e7)) (.fork (leaf 0x16e2644b893) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xdd5b324a)) (leaf 0x38c398670c818e30843046))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1da3345688d)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x2b9))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x10de14426)) (leaf 0x1f637c6e8db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x1f23a4728a9)) (.fork (leaf 0x19e27c4888f) (leaf 0x13766727e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x122814)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x14227c1081f)) (.fork (leaf 0x1c629451883) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x102dfe3fa)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1468dc))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe7dc8250)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee3cc738e3)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x1378be)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 12 7 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 26 6 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(prev h 23 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 15 7 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x15623c45883) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xc7d8830e)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x15222414809)) (.fork (leaf 0x1c22844f899) (leaf 0x14d86a))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12f82e)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1f63d479873)) (.fork (leaf 0x1722844c889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe2dbe37a)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ba354668c5)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x113e2043e)) (leaf 0x1ba3344e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d638c5586b)) (.fork (leaf 0x340580a012223846010) (leaf 0x13be704de))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x124818)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xba15426845)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x108e0a264)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x10ea1b)) (.fork (leaf 0x1ba2744a88d) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xeedd63aa)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xb7d68236)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0x10c177) (leaf 0x121e3c272)) (leaf 0x1ea3b4748e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 14 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(prev h 28 4 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 25 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 17 7 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 2 2 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(bitC h 58 0 5 (by decide)),(inc h 32 4 (by decide))⟩,(up h 114 [116, 118, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1de39c638a7)) (.fork (leaf 0x19224444809) (leaf 0x12d653278))) (.fork (.fork (leaf 0x18a15422843) (leaf 0xc4581300)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14c868))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0xfadee25c)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ae27c4b817) (leaf 0x145683504))) (.fork (.fork (leaf 0xe615429813) (leaf 0xe05b924c)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x14227c4e89b)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x110e1a268)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1f63b47586b)) (.fork (leaf 0x16224447889) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x123816)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x105e04262)) (leaf 0x1ee3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1ba2744d895) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xeb5cf252)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x11a804)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x11de34270)) (leaf 0x1d639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(prev h 5 6 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(inc h 21 3 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 13 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(inc h 27 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 24 4 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 16 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 31 3 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e23a473869)) (.fork (leaf 0x15a2744888d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xd216424809) (leaf 0xcbd9031e)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x13a2540e815)) (.fork (leaf 0x1822844e891) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xffdf83ee)) (leaf 0x1ea3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x13e2744d81b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1288a0)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1da3ac668cb)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1368bc)) (leaf 0x1be36c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1da3ac728cd)) (.fork (leaf 0x16a2744a893) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x12589a)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xea1cc32863)) (.fork (leaf 0x1722a453889) (leaf 0x15787e))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x10ae0e41a)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x12c828)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xbcd722e2)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x102a03) (leaf 0x125643484)) (leaf 0x1ca31452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 22 6 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 25 7 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 3 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(prev h 33 4 (by decide))⟩,(up h 114 [98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x2022043f879) (leaf 0x128649276))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xbfd782ee)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x6704e)) (.fork (leaf 0x17e2844f81f) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf5de4258)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1da394668ad)) (.fork (leaf 0x16a2744a815) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xdcdb224a)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1d22c454889) (leaf 0x2b5))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x10d613424)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13e2444788b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xced96242)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x15629451883) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x1025fd3f8)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14d693524))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xe75c7250)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1da3ac728e3)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x118e2a26c)) (leaf 0x2023846c8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 19 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 12 6 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 8 6 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(prev h 23 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 15 6 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 29 7 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x15623445883) (leaf 0x13065927a))) (.fork (.fork (leaf 0xce12423843) (leaf 0xc758723e)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x12222408809)) (.fork (leaf 0x14227c4e821) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xfcdf225c)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1722644a889) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe25bd24e)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1722dc5a8b3)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xf61d439853) (leaf 0x11361f26a)) (leaf 0x1c23746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1a228448889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xde14427847) (leaf 0xd5da4346)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ca2d452825) (leaf 0x1548f8))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x132834)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1422744681d) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xe619431843) (leaf 0xee5d5254)) (leaf 0x1de33c6384f))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xb6d66234)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0x108177) (leaf 0x1398c2)) (leaf 0x1ea39471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 57 [58, 61, 41] (by decide)),(inc h 28 3 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 25 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 17 6 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 1 7 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(bitC h 58 0 3 (by decide)),(pinD h 32 1 (by decide))⟩,(up h 114 [113, 122, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ce38c53867)) (.fork (leaf 0x13224444809) (leaf 0x12c651278))) (.fork (.fork (leaf 0xca13422843) (leaf 0xc357f2fc)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2402803004003004)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x12e82c)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xdfdb824c)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1be35c4f897)) (leaf 0x17a2b45582d)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x110619268)) (leaf 0x1c23746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1da3ac7186b)) (.fork (leaf 0x12223c46889) (leaf 0x140850))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xd259d338)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x620bc1682b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1528f4))) (.fork (.fork (leaf 0x102169) (leaf 0x1318b2)) (leaf 0x1be3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x2023e47a8e9)) (.fork (leaf 0x13a26c4a88d) (leaf 0x1478de))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xea5cd252)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xb2d5e2ba)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x138840)) (leaf 0x1d6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 13 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 27 4 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(prev h 9 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(bitC h 51 0 0 (by decide)),(pinD h 24 1 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 16 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 0 6 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x19a2744688b) (leaf 0x133e604be))) (.fork (.fork (leaf 0xd212423809) (leaf 0xcad8e240)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xde13c1780f)) (.fork (leaf 0x1c22844e899) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xff5f73ec)) (leaf 0x1ea3746a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x17627c4e89b) (leaf 0x14585a))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xe45c1380)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1a233c668cb)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x115623444)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1e23b4758ad)) (.fork (leaf 0x13a2644a893) (leaf 0x13e675282))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xd9dac248)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xea1cc2a853)) (.fork (leaf 0x15229c52889) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x10a60d418)) (leaf 0x1c23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xf1ddc256)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xbbd702de)) (leaf 0x17e2dc53837)) (.fork (.fork (leaf 0x1f61ec3983b) (leaf 0x124e42274)) (leaf 0x1d239462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 7 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 22 5 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 14 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 28 7 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(prev h 25 6 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 18 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨⟨(up h 61 [57, 29, 125] (by decide)),(inc h 33 3 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1de3a4738c7)) (.fork (leaf 0x18622c41803) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x11e80c)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x73066)) (.fork (leaf 0x17e27c4b81f) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf7de825a)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1ae27c4c897) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x12681c)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x17a2d44e895)) (.fork (leaf 0x1d62b4558a3) (leaf 0x2bd))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x10e615428)) (leaf 0x1f637c6d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1d239464869)) (.fork (leaf 0x19e27c4780f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xd0d9a244)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x15a29416825)) (.fork (leaf 0x1662ac51883) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x1035ff3fc)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1422744d895) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x129822)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xb0d5a2b2)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x11ae2e26e)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(filled h 50 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 20 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(prev h 26 7 (by decide))⟩,(up h 109 [111, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 9 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 23 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 30 4 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1f23a4738e5)) (.fork (leaf 0x13a2444688b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x120810)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822844f891) (leaf 0x168eca592))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xfe5f525e)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1b22e44c889) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe35bf37c)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ea3946a8c5)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x114621440)) (leaf 0x1c237c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f63ac5586b)) (.fork (leaf 0x16625449883) (leaf 0x1418d2))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xd7da8248)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0xea1942a845)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x10960b414)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1498e2))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x12b8a6)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xb8d6a236)) (leaf 0x17e2dc598a7)) (.fork (.fork (leaf 0x1021e43b859) (leaf 0x122e3e272)) (leaf 0x1da3a472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 14 5 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(prev h 28 5 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 25 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 2 4 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨⟨(up h 60 [59, 64, 44] (by decide)),(inc h 32 6 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x19226444809) (leaf 0x13d84a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x11f80e)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x11620c05803)) (.fork (leaf 0x14227c4e899) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xce18c23827) (leaf 0xfb5ef3dc)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x2023c4778b1)) (.fork (leaf 0x13225c4a889) (leaf 0x145e84506))) (.fork (.fork (leaf 0xb215429815) (leaf 0xe0dba24c)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1f636c5d89b)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x108a0f) (leaf 0x11161b434)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f63bc7586b)) (.fork (leaf 0x14224446889) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xd45a1246)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1622b41882d)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x106605262)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fe3ec758db)) (.fork (leaf 0x17a2844e895) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xce19431823) (leaf 0x12a8a4)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xb4d62234)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x11ee36270)) (leaf 0x1d639c71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(prev h 21 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 13 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(prev h 27 6 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 24 5 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 1 3 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 31 5 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x19a2b44888d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x121892)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x4207c0e81b)) (.fork (leaf 0x14227448821) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x130830)) (leaf 0x1ea3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b62744d88b) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xe65c5250)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1b235c6a8d3)) (leaf 0x10e1b1)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11762726c)) (leaf 0x1be35c6785f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x16a2744c895) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xdbdb024a)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x2023c440871)) (.fork (leaf 0x1622a452889) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x10c611266)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x4f01e)) (.fork (leaf 0x14227c4d897) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xf3de0258)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0xbdd742e6)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x126645274)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 15 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 29 4 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 12 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 19 3 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(prev h 3 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 33 6 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xbf57723a)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x5a034)) (.fork (leaf 0x14227c4781f) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf55e3258)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xdc5b1360)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722c454889) (leaf 0x2b3))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x10d613266)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d239c54869)) (.fork (leaf 0x19a2b44680d) (leaf 0x13666527e))) (.fork (.fork (leaf 0xd613425843) (leaf 0xce595242)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x14e29451883) (leaf 0x150870))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x1025fd260)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1b627c4d893) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xe6dc638a)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1d239c728e3)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x11862926c)) (leaf 0x2023846e8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 19 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 8 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 23 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 15 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 29 6 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x13623445883) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xc6d8623e)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x18620c21803)) (.fork (leaf 0x1c22844f89d) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xfc5f13e0)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x2023c4688b1)) (.fork (leaf 0x1422644a889) (leaf 0x144858))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12789e)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ee39c5b8a7)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xee1d439833) (leaf 0x1358ba)) (leaf 0x1c23746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1f63ac718cb)) (.fork (leaf 0x16228448889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xd5da4246)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0xf61cc1d833)) (.fork (leaf 0x16a2b452825) (leaf 0x154878))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x10760740c)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f63cc7587b)) (.fork (leaf 0x17a2844e88d) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xd619431823) (leaf 0xeddd4254)) (leaf 0x1de3446784f))) (.fork (.fork (.fork (leaf 0x10a13d) (leaf 0xb6565234)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x106a0b) (leaf 0x139842)) (leaf 0x1e63ac71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 21 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 57 [58, 59, 25] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 24 7 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 17 5 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 4 (by decide)),(inc h 1 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(pinD h 32 0 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ce38c63867)) (.fork (leaf 0x18628c41803) (leaf 0x12be50278))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xc357f23c)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x610a212422843084)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xee1a433827) (leaf 0xf95eb25a)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xdf5b736c)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x17e2dc4f897)) (leaf 0x1622b45582d)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x10fe18268)) (leaf 0x1c23746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1f63b4758e3)) (.fork (leaf 0x11318f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xd1d9c336)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xee19c1b827)) (.fork (leaf 0x16a2a4528a3) (leaf 0x152874))) (.fork (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x131832)) (leaf 0x1b235c69897)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1422744d81d) (leaf 0x14785e))) (.fork (.fork (leaf 0x10aa13) (leaf 0xe9dcc252)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xb255d2b8)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x11c63126e)) (leaf 0x1d6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(inc h 20 7 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 27 3 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(prev h 9 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 16 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(prev h 0 5 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 30 7 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1d239c72869)) (.fork (leaf 0x15a2744688b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xca58d240)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1822844e899) (leaf 0x14e86c))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xff5f725e)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x13e2744d88b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xe45c124e)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ee39c6b8c7)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x11562326a)) (leaf 0x1fe37c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xd95ab248)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1a233c2884f)) (.fork (leaf 0x1161a7) (leaf 0x1568fc))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x10a60d264)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x2023c470881)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xf15db256)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0xba56d236)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x13a8c4)) (leaf 0x1d2394628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 14 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 28 7 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 25 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 18 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 95] (by decide)),(inc h 2 7 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d239c718a7)) (.fork (leaf 0x14622c41803) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xc157b2f4)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x72064)) (.fork (leaf 0x17e27c4d81f) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf75e725a)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1e23bc758cf)) (.fork (leaf 0x16e27c4c897) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xc214427811) (leaf 0xdd5b3364)) (leaf 0x1151c7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1762b4558a3) (leaf 0x2bb))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x10e615266)) (leaf 0x1f63746d8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1f23a472869)) (.fork (leaf 0x19e27c4788b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x122894)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xda19416825)) (.fork (leaf 0x15629c51883) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x1035ff260)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xe7dc838e)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f63cc758e3)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x11a62d26e)) (leaf 0x1d639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 12 7 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 26 7 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 23 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 15 7 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 30 3 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13e84c))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xc8589310)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x19222424809)) (.fork (leaf 0x14227c4c821) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12f8ae)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1b22844c889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe35bf24e)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1da394668c5)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xee1cc29833) (leaf 0x11462126a)) (leaf 0x1c237c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f63ac6586b)) (.fork (leaf 0x12e25449883) (leaf 0x141852))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x124898)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0xda19426845)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15587a))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x10960b264)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x2023f47d8bd)) (.fork (leaf 0x13a2544681d) (leaf 0x149862))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x12b826)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xb8569236)) (leaf 0x1ee2e45b8a7)) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x12263d272)) (leaf 0x1da3a4728a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 14 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 57 [59, 41, 25] (by decide)),(inc h 28 5 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 25 4 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 2 3 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(inc h 32 5 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1de39c63867)) (.fork (leaf 0x15226444809) (leaf 0x12de54278))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xc4d82302)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xfb5ef25c)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x114a27)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x145e84286))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xe05b9370)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ba36c4e89b)) (leaf 0x17a2b44682d)) (.fork (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x11161b268)) (leaf 0x1fa3746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1a224447889) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x123896)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0xde1ac1782b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x153876))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x105e04406)) (leaf 0x1be35c63897)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1fa3ec758db)) (.fork (leaf 0x13a26c4681d) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xce19431843) (leaf 0x12a824)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xb4561234)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x11e635270)) (leaf 0x1d639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 5 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 21 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(prev h 13 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 27 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 24 4 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(inc h 1 2 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 31 4 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x19a2744888d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x121812)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x13e25c0f817)) (.fork (leaf 0x1c22844e891) (leaf 0x14f86e))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x1005f93f0)) (leaf 0x1b235462855)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1b62744d893) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xe5dc4250)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1f63ac6d8cb)) (leaf 0x3603c0600b115c2a048030)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x116e2626c)) (leaf 0x1be35c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1aa2d44a893) (leaf 0x142854))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xdb5af24a)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xee1cc33863)) (.fork (leaf 0x1d22a453889) (leaf 0x1578fe))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x133836)) (leaf 0x1f23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x87)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x12c8a8)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0xbd5732e4)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x1021f43a86d) (leaf 0x125e44274)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 22 7 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 15 3 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 29 3 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(prev h 3 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 62 [64, 58, 54] (by decide)),(inc h 33 5 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x2022043f871) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xa611421803) (leaf 0xc05792f0)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x6a054)) (.fork (leaf 0x1be2844f81f) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x12d82a)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1da3945686d)) (.fork (leaf 0x13e2644b893) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xdcdb2362)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1d22e454889) (leaf 0x2b7))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x10de14266)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e23a472869)) (.fork (leaf 0x19e2444788b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xcf597242)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1422741081d)) (.fork (leaf 0x16629451883) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x102dfe260)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14685c))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xe75c738c)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1de3ac738e3)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x13783e)) (leaf 0x202384688a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 4 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 12 6 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 8 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 23 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 15 6 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x13623c45883) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xc758730c)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1322240c809)) (.fork (leaf 0x1822844f899) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xfcdf23e2)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ee3d479873)) (.fork (leaf 0x1b22644a889) (leaf 0x148689288))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe2dbe24e)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ee3cc5b8b3)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x113e2026a)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1a22c448889) (leaf 0x13be70280))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xd65a5348)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x20230440841)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x1328b4)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xe619431823) (leaf 0xee5d53a8)) (leaf 0x1de33c4784f))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x11b806)) (leaf 0x17e2e45b897)) (.fork (.fork (leaf 0x10a177) (leaf 0x12163b272)) (leaf 0x1ca38c62865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(prev h 21 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(inc h 28 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 17 6 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨⟨(bitC h 58 0 4 (by decide)),(inc h 32 3 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ee3bc73867)) (.fork (leaf 0x15224444809) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xca15422843) (leaf 0xc3d802fe)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x640a813024043084)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xd219c23827) (leaf 0x12e8ac)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1de3ac6786f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x145683286))) (.fork (.fork (leaf 0xe615429843) (leaf 0xdfdb836e)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee35c5b897)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x110619430)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1f63b4758ab)) (.fork (leaf 0x14224447889) (leaf 0x1408d0))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xd2d9e33a)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x107169) (leaf 0x105603262)) (leaf 0x1ee37c6c8d7)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17a2744d895) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xeadce252)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xb355f2bc)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x1388c0)) (leaf 0x1e63ac738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 13 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(prev h 27 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 9 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(bitC h 51 0 3 (by decide)),(inc h 24 3 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 16 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(prev h 0 7 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x19a2b44688b) (leaf 0x13466127c))) (.fork (.fork (leaf 0xb214424809) (leaf 0xcb58f240)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xba1540e815)) (.fork (leaf 0x1422744c821) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xffdf825e)) (leaf 0x1ea354698c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1458da))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x128820)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ba36c668cb)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13683c)) (leaf 0x1be36c6b85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x16a2644a893) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x12581a)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x20238440861)) (.fork (leaf 0x1622a453889) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x10ae0e264)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x85)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14a864))) (.fork (.fork (leaf 0xd219431845) (leaf 0xf25dd256)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xbc5712e0)) (leaf 0x1ee2dc53897)) (.fork (.fork (leaf 0x1f61ec3583b) (leaf 0x125643274)) (leaf 0x1ea39462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 22 6 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 25 7 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 18 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨⟨(up h 61 [53, 29, 125] (by decide)),(inc h 33 4 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d239c638a7)) (.fork (leaf 0x14624c41803) (leaf 0x13c848))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x11e88c)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x79072)) (.fork (leaf 0x17e27c4781f) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xf85e925a)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xdedb624c)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ba3544e895)) (.fork (leaf 0x1d62ec568ab) (leaf 0x2bf))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x134838)) (leaf 0x1f636c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1d239454869)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xd159b244)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x7e0dc17827)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x103e00260)) (leaf 0x1b235c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1422744d88d) (leaf 0x15069928c))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1298a2)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xb155b2b4)) (leaf 0x1e62dc59833)) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0x11b62f26e)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(filled h 56 (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 20 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 13 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 9 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 23 7 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [91, 121, 25] (by decide))⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(inc h 30 5 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1d239c728c9)) (.fork (leaf 0x15a2444688b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x120890)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xda1341680d)) (.fork (leaf 0x1c22844f891) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xfedf625e)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe3dc024e)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1be35c678c7)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x114e2226a)) (leaf 0x1c237c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1a625449883) (leaf 0x13d673282))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xd85a9248)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0xde19c27847)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x109e0c264)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x2023fc778bf)) (.fork (leaf 0x1ba2744681d) (leaf 0x159eac292))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xf05d9256)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xb956b236)) (leaf 0x1ee2fc5b8b3)) (.fork (.fork (leaf 0xfa1ec3983b) (leaf 0x12363f272)) (leaf 0x1ea3a4728c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 14 6 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(inc h 28 6 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 25 5 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 18 3 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 2 5 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨⟨(up h 61 [62, 57, 29] (by decide)),(inc h 32 7 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1922a444809) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xca15426845) (leaf 0x11f88e)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x12620c09803)) (.fork (leaf 0x14227c4e891) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xfbdf025c)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x2023c4748d1)) (.fork (leaf 0x1422644b889) (leaf 0x146685286))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xe0dba372)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x17a2d4568a5)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x10a16f) (leaf 0x111e1c268)) (leaf 0x1ba36c6685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1de3ac658ab)) (.fork (leaf 0x16224446889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xd4da2246)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x106e06262)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f63cc758db)) (.fork (leaf 0x1ba2844e895) (leaf 0x148860))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xecdd2254)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0xb5563234)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x1ee1dc39867) (leaf 0x11f637270)) (leaf 0x1e639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(prev h 13 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(bitC h 54 0 4 (by decide)),(inc h 27 7 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 24 6 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 17 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(inc h 1 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 59 [57, 51, 123] (by decide)),(inc h 31 6 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f23a473869)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13f84e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xcd593242)) (leaf 0x37c3f8600bf1742b84f03e))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1822844e821) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x1308b0)) (leaf 0x1ea35462855)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ea3945a875)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xe65c5388)) (leaf 0x1d633c6584b))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1be36c6b8d3)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11762744c)) (leaf 0x1be35c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1aa2744c895) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xdbdb035e)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x2023e440879)) (.fork (leaf 0x1722a452889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x10ce12266)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x5602c)) (.fork (leaf 0x14227c4b88f) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xf45e1258)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x1021041e831) (leaf 0x11d80a)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1021fc3b86f) (leaf 0x126e46274)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 8 3 (by decide))⟩,(low h 95 [96, 93, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 15 4 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 29 4 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 12 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 19 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 64] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 63 [64, 59, 55] (by decide)),(inc h 33 7 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b5a7aacedf15a93d4e76f8ad29ea33b7c5684f4f9e0a2b227a6ceed14e53d2e7768a709e933bb45374f479dda29b27a2cef914a13bce7798a409e873bcc51f4ef59dea28ca774cef514613bfe5118eff1dd228527a0ceff14213cfe47d86889e7b23ec2b84f3b91f6113a79cc8f9045d3cde47a810a9e6b23e40454f3391f20222798c8f9010d3cbe47a807a9e5b23d40244f2b921a231c794c68310393c9e296852f12353c964858667105e2002791c05b12013c8606f88fc9e3f30043438c029e3b2f8c7648be49e372b6c2b18adc9e33181c304860b0c1a3b0478bc7110e2a246a78ac18312013c4e47c8eef02413c460f789009e1f2244480805d12093c3603b80729e1723fc2d289850b453c2644888269e0f29245258ee5890a240a76fcacd1d8e2b3a770caeb15da3bbe480811f0ade2432775cadb129a2b72773cb0716123b8e0a989009de32be47678afa9e072ae455b894715193bf655080d115453c167828ab315422a8c77b8f051df63bb45598efd14c629cc5428f051dda3be45598efd156a2a6454d8a8d150229c47818a609def29dc4a28a789dfb2a8c5508a591276296a782cf051dfa3bb453a8efb14ce3bdc52b8ef3148e3bc47718ee71dd63bbc7708edf1b1e36344eb4edf9dbe2792770cee113e53bbe77789fc9dd73bac5054ee79dce286a771cee314553bc67788a389dfb3bb477d8ef91de63bd45448a8b14ee29e45398a6314ca296452d8a53148228cc77e8ee91dca284c50a8a0f140638945004efd9446287450f80d31df93c167768efb1df22a7454f8a8d1e022a145398a651e072944524893914953c065468a77128229e277fceff13fe3b0c5004eff9dca280a77ec50911f93bb65348ecd14d53bee77c8ef714a93be677c8efb1dda3ba47728a25144e287c5098a15141e280c7118a009df73bd451a4ef99de6290a77bcef71dea3bc451b4ef79de6291277aca2d1d9628ba779ca3b1d8a28f2778cee31dda28a2771cee71dc62862773ceeb1dce2822775ceef1dd627ea777ceef1de236346c589d49de33b7c4f14eef9dc227c2776cee31dd2285a771cee71dc6281a773ceeb1dce27e2775ceeb1dda362c6c489d29ddb3b7c4f04eeb9dc227ba774cee31dca2812771cee71dc627da773cee71dd236246c389d09dd33b7c4ef4ee79dc227b2772cee313ea3b947738d851b062732773cedf13b53b9677089e89dc73b8c7728d871b0a273a772cedf13b93b8e4f58ee191f2279a76fc8f513b13b76004898300153b6e004898100153b66004897f00153b5e004897d00153b56004897700153b4e004896700153b46002892b000d3b3e0028929000d3b360028927000d3b2e0028925000d3b26000892300053b1e000892100053b16000891f00053b0e000891d00053b0647d88f7122d3afe47c88f512293af647b88fb12253aee47a88f912213ae600588f300113ade00588f100113ad6477800a9d6723b40054eb191d6002a757c8d500153ab6451800a9d5722840054ea9913e002a753c89d00153a963e3800a9d471f140054ea18f86002a74fc69f000d3a7634e80069d371a6c0034e998d32001a74bc697000d3a5634a80069d271a4c0034e918d22001a747c68f000d3a3634680069d1719540014e898ca6000a743c65100053a1632780029d0719340014e818c96000a73fc647001539f6322800a9cf7190c0054e798b0e001a73bc585000d39d62c180069ce716040034e718afe001a737c57d000d39b62bd80069cd715e40034e698aee001a733c575000d39962a680029cc7152c0014e618a92000a72fc547000539762a280029cb7150c0014e59895a001a72bc4ab000d395625480069ca7129c0034e51894a001a727c4a3000d393625080069c97127c0034e49893a001a723c4710005391623780029c8711b40014e4188d6000a71fc467000d38f623280069c77118c0034e3988c2001a71bc45f000d38d622e80069c67116c0034e3188b2001a717c457000d38b622a80069c5710a40014e29884e000a713c4250005389621180029c4710840014e21800e107c0024e1f800e10740024e1d800e106c0024e1b800e10640024e19800e105c0024e17800e10540024e158006104c0004e13800610440004e118006103c0004e0f800610340004e0d8006102c0004e0b800610240004e098012101c0054e07801210140054e0588020022701c3ff001138061fd80089bff0fb40044dfd87d600226fdc3a1001137e616a80089bef08e40024df5846e00126f9c235000937c611980049bdf082c0004ded841200026f5c207000137a610280009bcf08040044de583fe00226f1c1fd0011378609b80049bbf04d40024ddd826600126edc1310009376609780049baf04b40024dd5825600126e9c1290009374608080009b9f03fc0004dcd813e00126e5c09d0009372604d80049b8f02640024dc5812e00126e1c0950009370604980049b7f01c40004dbd80da00126ddc06b000936e603480049b6f019c0024db580ca00126d9c063000936c601680009b5f00ac0004dad805200026d5c027000136a60028025000d369e0028023000d36960028021000d368e002801f000d3686002801d000d367e002801b000d367600080170005366e00080150005366600080130005365e000801100053656000800f0005364e000800d0005) (ReplayFast.packedGroup 6 0x7cc47e84990f76242425b84f51c9e23fc43f8fff0d4e3cd47fe90251f8a180c7218ebd1d061e42824cecb1b5a00c401b80350066407c6d58daf1b6a240447f887f1f92413c8248f20a09f23fc43f8fd90d4e1b5c37b862320563b047278909097e13d279acf950dae1a9448450499b5a36ac6d78db71e7200c401988ff2092243c7f384991d9600dc6da8035203e24047e48fd91b42367c6ca8d931fd63e6c0e28eef12a206d44818f1308fa049400c8909011a12dc3528f3509ea3f142828602a09b25d41de504b85be0eda7e2c6d70dee3f947e24e85921a19fc7428e609fa70f7c1de4ff7921a233c341881f0ebe408480d4fc991fe405c7f081ef11f9412647190489e5740847fe8e60a0933b0c7658dad1b5636bc01880371b6e36d4019901f1202412424c88ff1e5607cc7f08fc9120207cc24c88e112023fac7cd8951121a3e747778f39038a173c48188c908f211f42fe8f970c123fdc40e4fc99f922412795cdad1b5636c46d78db71b7236d480f89012092126479587bb120a3efc7e0827b0732243434387d7119220747778feb01ae3cca7fbc6791d813cae6d6901f1b5636d482484991e563ccc01988ff006a3b0c7658dad1b5636bc01b8db71b6a407c480904909323cac7fb8fd29e7324040f58feb036e0712799d01f1b7236c46d58da31b3e365c6c98f331e7202341ce82309fa736c46dc8dab1d963b0c7e981eb1fb53cae6d68dab1b5e36dc6da901f2092126406b8fc91e562412824c90111fa07bc06f4fdb9fb6411e3958908a08b40d481c8e609ff33fe46b450439ff2359a805d00b120d4106416882b123540fe25b84f4a07b1abc36a503b87960efa730c82312193a2e7458e60a0733a6474e86d2a06f188c25a84f4a06b3a3474786d2a06306d48188902a05723fc311902aa05308848145033921a1f5c464856b103940c63048602a05f11e4481502d89ae137428b502b8b1e39ba814c66f121539be47f85a11cde167a810d02111fd403e486881f1392208a80fd01f201e00cc47f8035006200dc7658ec30f7e21fc7f78fe7121212dc35784f50daa1b5c3c88e4f1d063a547228ebd204a3b02813c56b0c1217ea812c8ff0b1a15442cf501b9ca6406a7f6ce751ce216727e4c9011b6e36bc6d58dad1fd63e6c1c98f31036e23840e24ff790fe24043538f2b03d607cc7fb8e5911963eac7ff86d70dc23f243ae8fcb0ace3fb27d5c4d909be145a80dd01b1d813ff67fe88fe9fef3fdc2e58faaa003231c8005023896211ca810ce771ce6167280fd00f006623fc0188037202d4076482838b04f940563ce8908a02f3fbc7f38fdea01f403c48788fd01aa126c6db8daf1b5636b44808feb1f3625447989017202a3fc280dcfcb1d361b4a80cc4751c8a3b0433b8764a02f239c484501591ca2422809c8c512353cc66d08d9f1b2a364c7988f13011a40461ce8124a01f237c484500d918e3e7c7488e531d81402e154896d05553f2e7298fcaa0133b047ca86a30cb21b62803c90107163e6a795c9011fd63e6c7778951112e3caa802cd19067a346a801cd5307a63552800c6830eb93ffe36a89b50da53ede3bf891a9ff3358c76c8d649fb7232c7ed87631d223fe27e9c03311fe00c401b8daf1b5a3f4c6d68dab1b5e00c401b8db5006623fc4718fe09fa7243c7e98fb71211396672c88fc9fef3fb44658ff69ffb399c734859c9fa73e8448486351fa53fb63998fec9ff71bec44186d69cb314444cc85129ff33fe47d585ff1cd639647604ff98b9a172c75e4ff78bf21d742e685cb1feb19f475e4ff3897613ca795c90d0fae3caa7f8c1a903893fbe3ce89089f7b3af42c58e5b0b3d3f867ec8fe10c463ef27f6c7311d793fae0c689009fd3180c4d385fa9fcf18ac4814fe59caa39c47604fe38df21bec48d4fe183923c8431a8fdf89e626642784f399f7e3f0479c8fdd8d0e24327edcfa30eba243433e8fc09fb31e744844fd78c56240a7eace571d813f4e3ce84b709e539867308ebc9fa3395c7ca8ec11d2e1b4a7e7c67d0dd13f36183896d06113f2e74b8ec09f931d944e0875e9f8f241437589b50dd13ede3118fb69f8b23fc2ce86d71cea3e527c4cf89120d3f0e4868f971e553f064828fbf12de09ea7dfc27f12093ef67db89089f771a8c7dcc65f0da93ede3ce84bf09e53ed624d8f309f6723fc21f887f0b3d3ec6120823d1d753ebe4828ec11f2a19dc3784fad92160c0c1858ddd06723afa7c2c2451f093a463ae8e910ec53eae46585f89f5304741944fa78b5616c47c34fa59d8e15542c6854e9f471a043ae4fa1839e258c0e44f9f8eca26cc3b14f9d91323e6e0c389009f33184c2d986489f2f1f7c3f08ebc9f2b1bf437b8ec09f270fcc0d8815703893e4648286bf11221ba27c7c43d0dfa1b627c6c3dd07693e2e3d587b312353e1e3b68f869f133de43a38f878ee23b027c2c2431d753e0e1ee83df0bfd3e0607380e91d7d3dfe46088b107793df638e87211d793dee37789049ef3241c3a18e970e8d3dde1e785d89eeb0a6414b8eba9ee70a0c1428ebe9ee336046c84f1d9e3a2fba7b7cf1d17d93db678e8bea9ed73c745f44f699e3a2f9a778cef116093d9e7788b029ecb3bc45804f639de22bfa7b0cef115f93b867708af69ebf3b8457a4f5d9dc22bca7adcee115e13d667708aee9dbf3b7c56c4f579dbe)) (q (ReplayFast.packedGroup 6 0x23f428a8e4b0a21375e4868dd71bc20cba721c743120d40963fe890a9fdb14e429d891aa09f20c4416882b105e3b042998535123541be68c88331a353f06484899d0f2141160838fcc9b6f07bc6dcc13d1f413f661d483a503893f9e19989510659405e29f8541123540d62da85b11235419e2d985b91235407e6ea8ebe9b5b36b447389089b6b1aac75e50039aa6355480188b3120d36ae3c1877d1d8136be4a781889b6320d441d891a9b5b36b46d88daf006200dc01a803311fe36ac6da901f20ce414481a890f202e3f9c43f8fd91b7236dc7658ec3120241147e0906120de07cc8278ffd1fda409482e8e431ffe243c7dd8661120e242c24b82d9079617ec8188fd2a08b24046d68db1006200dc01a803311fe36ac6da901f20ce414480b8fe710fe36e47658ec3121a411448689011b5a36bc0188037006a00cc47f8dab1b6a407c8339051206a405c7f3887f1fb236dc7658ec30f7641bc7fe8fed204222647ce8189129e3fda810c8ff10fe3f9c80b906f1ffa3f647f687bb12023fdc47f890f10fe3f9c80b906f1ffa3f647ff90211d0a39bc70e87bb20ba162c75e8e41203141164828fbf04f60e6434390451e5640943ec8ebd08f2240a822c90d1fb241144d1856d1fb63f6480d890d1d121f6441390391d8239243b04fdb9d7a11d476089090d5e1b5c74a86d4a08b24347ec890308fa11e47609045205b1f6c3ec8ebc9c873af47218e410c0541be7ec906f12113f8635686d49faf09ec482503396862d6281ac03311fe21fc48090671b7236c46d59035206636dc0198daf1b6a36b46d58031006e407c7618db11b7200d483390351fae41447f0849720593f8601b80351b5a36c401890671b6e00cc6d78db51b56407c7618db9206a3f5c82888ff1fc218f47ed5033920a3efc7e0827b073224343439032a05b240447f902d1ffa3fb47cb8fe903e64182816c6230c6a07240f7863d20593e5e48688c90ad63fb481085fd0b9a3e5a7ebc90120a223fc7eb90531ffa4084486900f11fe3f5c82990211ffa3f647ef8fff1d0a411c72090251d79411e82990471219403e4828fbf04f60e64343900ea08f411c3dd9000a06b36b46d58db5203e419c8288db1006200d401988ff1b7236dc01b8ecb1b5e40d480686230c6a072431e8fda9fdf122c2ff502d89ba135c81690719316146a7edcdad1b5636d480f906720a236e47658db11d86125c7ed87b5121140367ec8fdf203640348238497119624343b187bb1f8140d67ec8fd720a63f7c486900da036231c823900d132a392481a8766a01b231c80687610f761a1c7df505181c623f2833cdad1b5e00c401990671b6200d480f8db91b6a36dc01b8ecb1b563b0c828907111fe243c43f8fe71fda3ff44808fef205623fc487887f1fce39bc7f68ffd12023fbc3de8fff1e62405c24b8ff720c218f430185fb1cca390c1ef8ebd1f761984483890b05b20f2c0da83bca057241481590251e62405c24b9073119e234c4869061072618f40c4827d2062180c18e83b51c860ef475e89750d5a3ee44835035a06a3b02835c74b120d40ee16c903a9d0b24344488e84a0e717ec2fe81f3036a07127fbc497121a3fdc4678f9d0c7a17ea838c8ff1fce3fbc838901711fe21fc80d87bf1202125c83988ff10fe1efc83590611d1618f406c9037096e2422839c90520e6406c47f88cf1f3e1d7c72290351d0e3af4760856d1caa16342fe8e5f0b3d41ce486839304fa08b43b28e451d123af42c6859f0aaa240a838cf31120141be35284b70dae13d428e8f949d133a0c74486d4a0db1d9c4cb8764a0d7243446787bd0d063f443af848f1f2a1a9c36b4fd1a0363f4427850698cb23a0c760848f0eb9419e46f8908a0cb1a0475e4e559caa39442785063869a2462830c9011fd625447cd4f97921a23247cb905f904226c4412505b9fc61b5a745cf950d4e1b5a7f6cfed11fd3cc647e81ef01c93f0e2ab854ea06f39247278516a05f350c76b8d44a02b257c0e35051a03e00cc47f8035006236d46db80371d9636bc6d58dad1d8624048289015205e240482888ff1d9640dc4809053121a07ac7f58f9d1dde240c23c8fc2a06f21fc7f79037023a07ac7f55037920207ac486890f11fe3f5c3df8feb1f363fc47ce8eef04e640dc7278f311d1540be482902f1202414c48688e103d63fac7cd81c51dde0e6448181ab08f21f5c7d28ebd118e416a817c90f10fe3fbc81750159b5a00c401988ff12023f5c6d58db5203e414401b90151fbd40be82e890111fe40dc72781eb12023fac7cd8eef023a0e64486902b1d8241143ec87db205e3af282ec1eb1fe1416e340881c9f7b0b7c1df50199ffe23fc7458ffd20363b0480c86591f793cc63418f309d1740ac4868fff11fe406c7608f9f2032411432c8e8b1d7a162c2cf50598d4a1e4282bcd191a36415642088431d81414e480811d03d63faa828c8fd1f8b07dc0724f3189fe3f1a79cc0e511f93cce3da8f9ea09331e46464fc999be3b5467050439abe410a80fd01f11ce242280fc901203e36d46d58dad1f923cd424c904903de3cca824cdad1b5636d480f890120923cd424c8daf1b6e3ce46d88db91f923f047988fea9e6b23f40f780dea09323944844fc99b5a00c401a901f1fb200cc47f89011b6a36dc01b8daf1b563b2c7618fc9209e3ce47f3904903de) (q (ReplayFast.packedGroup 6 0x3b14050808500e53ef648783cb1f79413e7618e8a9f873b1c7e1504592160cec8224fed905620b47f6904ea33f3b2410a82db04194676763814b0232040a7d5cfab11f9466e43a888910dd40e6859863e9def3a6474e8ef7207136ee47e8dbb1b6603928ccc1c712b2072a8cbc9030bc226442ef51959d9e0cec0898191020e04e28c9c90f077e258c1dc4fcd9f9a242a8c8c3bd121d463e1da890ea31b0efc487518b865224328c4c5dd1205461e2ed8902a30b178448151838b4e23fa8c0c2a5120d45fe76486569daf3b5c452517d8ffe242a8bdc81f121945e6413890ca2ef208448651759db2235a8b9ced10d4145c640e890ca2df2094486516d8dd2241276dcedb07f945ae76684aea2d31d2448351678e8a241a79eceef1e794596764820ca2c71d1c48351619d9611a28afced50f9145763798904a2b71bc448251598dda24128abc303121545567638102a2a70a8c4835151854e241a8a7c2a9120d45361568906a2970aac48351499d9e16228a3cec500e54516761802ea287062448051418f22242289fced1047544f6185890aa2770c044855139860e242a89bc305121544d6184890aa2670cac486513186662432897c331121944b6197890ca2570614480512982f223fa893c17311fd4496765806ea24705d447f512182ee23fa88fcec70a9d44767698202a23709e448251199002242a88bc803121544562d188fea227167447f51118b4a23fa887c59f11fd4436402890aa2170a04482510984ee2412883c8ad121d44162ec8902a2071fec485510181ba23f287fc0db11f943f61db890ea1f7145c47e50f99d8a11ca87bc51b11f943d628888fca1e7146447e50f18a2623f2877c51511f93b7676e8402a1db0cfc1a189189def26dc36c50af921622147ed9024a1bf011c22188fe9eab3d5486f8ac11e062adc55c8ac30a4a23f45518aa7152242bc53b80b314f13bce53b8a79098e242286fd0df1de62a8c5508ef71de62a8486f90ed215e2a4c53d8f47212e3c1c7a18ee9215a3d04506892d141d3bde5468a911dee42ba876ca77014e29e2875cca31b563292874c17111fd439e12382491d7543961718ebaa1c7038447e50ada15a2882779cef31555400e8018d58a1c3400c6ab50df9de62ab2783cf071499425e84b8a5ca1bb240c24090db9206182c2ee50d99a76224c69e50d798aa0a1c62b50d5971e183c5c850d3920618242ad85e0a1a3328c3b98ca4a19f1ed447e50cd9da23afa865cbc921662f1a864cb9b171e25945c850c798aa1bfc62b50c5871a241444c83891219373e08e83309ba337446e78f149fef3fdc22688fca10b3e548428ec0a187062c48050c18ede1dac48d4f8d9f1a243a85fc90b043e42f61e58302a1770e2c09f8362a1731acc85bc4370da942d62c685911d7942ce0fa863d11f942c60ea81c69dff07540e38f4f836606c475d4efd9c6a38f43694f0185721dcc4834eed84fa241277dc90b05be0dac1814ef9865a2432782cec308553d2e35388790db93d3648185e11342177276fc5590bb13b862b586090bf93bc639287231d793bae62a829118ad42ae8558eeb1de23b847ab8ae91dbe3d347a58f051df23bec7768ac9156e2b2c53b8f011dfa29e455c84cd14953bf65288a651dfa29e453b8ab9156e296452d80cf09fa23f277eca7314c229c45438a991dfa2aba7a5cf4b15023d3c7818a949e9b3d3c7818f4d15322ac47828aca9dd73b9c58950ab964e2c948558b151dd62c5a855cf5715ca3d7c7b38ef59dce2c427abcf571dea3bcc55890ab1e9a2a6a77acac71de62aac5508aa3158a2ae44a48ab69de742ac54b8a951e0242be7a48a7ca1573d247a58a829e933d2485590af1de63bd48568efea15f3c1c52750aba12e297a856d0ad215623f450e844d143d42b64828901143e018450e50ab943a3fdc50f50a997aa3b4c5eb50a7981e3b4460850a5921230743628c1ea147242466a87b719a5428669988811a69400e8018d551fb6354a801c90b200635548298d52a007400c4874f459ae23b6c6b94f1f9af23b746bd4f4d9e962a1c7a690971df6298a7a5cf4b1e3e3c1c7a24f1fa12e298284fd09f1806300478f822d1219427e4828c010d0a300a84ec5610bb1426e089819103154266480819500a63e6a84bca590936296a84acab7157214f429b8ec0a127313c6318c6518aa315c6248973187d4246358879d086a1b526eac901030637540c3508f887e1e747ff508d9d82422e7668ebea1131e7421f86ab0da9421e4858e931d1a1fea842c6650db9420e36b86dd087a3a347605081a0a6229c1df507f8c1618247ca507d920a1ba437984491c8a3b04381891aa0f7241437986ed1d2611247604e458e02391283cc88b10ea21ba83bc47d0bc541d62ef89029cbf15842ef4e559082209a743cd190696346a722c7071d8140de43d886e9d1712cc219842aa0e71f043454e658d4e21e4437502b8d722422806cd190682346a800c90b100226b440150478e82241a807c5d71205414e1e68fdb12153fa61dd890e9f2f23fc0a3837102e539263e987d51d793a262d088fea0371c9c4844fdb917e240a6f0c8fd0a2a378480cc51f1d81390634187669d0b1adc35e8ebc9fef017c4804f9d86720cec75f5021815202ac75d4fd385ea0bcc75d50318e1e1c647604fbb920e1d1c4d687489bc3) (ReplayFast.packedGroup 6 0x1a0c448915ca5573c0475f52a99a760e5469e52a7a372428c7fc90e11ece410c7b852a5866a2462951ce331c7a43c2950c1d51b6d4a7e33e86610fa645fa94ec60b1d814a6e305916aa53307c448c529791fe21fc2b08661216a445294acb6f17054a4e2db9112a523444c88a81db1dc63e82947c43d251b21fc945c6d713521b62944c47b21f14a1e74f8764a50b23f424b87631d223f5487d52838c1617fa7a5cf951d82199c7a5528189021d3293fc60b091e17fa93ecec91e9d49ee7c38ec10cee1d9a93cc43b0dae491471e898d09f149de23c90f8a4eb4094739910ca4e707144ab81caa4e310f436b926f9c7e3a22936c4311e0949ae73c8e6d0c0149a647f855b0c12465a933c87924cb19ac931c6d51c721b72930c43b0a3e13e292fcf871d8219948b4525d921621e43e5923ea4b723f428e848d21f549661b690baa4af241c33588bd1c85495621f88850da9494e24990f8a4a30dfc1b1524f8f4e10fc926c4830c5613ca924d24906ca0f0c48c524b83a6079c7d05249921619ac2b090aea48f3b0474e8e9522053f6e4608fdb120d491671e8e3909e939468828e5120e9490e28e924188fa13da91fc90b243a48b291ec7950f424102862d0c5071645b291dc56b0c0148e647f9127129644a291bc4351e0948d632e867122fd417e82f890ca46710dc78252318fc6243c17887dd12194826483847b117a241c3359208a45f3b047ca867922b948b6485910d222e199c2af8ec0a457445c74c9024a4531e4c3cd9040a44f157c8c352258f9a1f3c75e52238cc245fa910c48b0c16487e30189a30bfd4876417921b90623b026d7c9011b5e3e6a872c2e121c940ee81d890ea433041c8905217842e459290ac11722a9484e17782ed1d7548460c881951d7d483e1e583c09fcf3f9c4864fdb9fb60f4c485512391fe010c0ca9122a41b00ec0aa9144a41719f48bf5209920e1e5c721520799f63432783ccef19963c1a902cca71971480e6408c98a403320464951ff98b631c28fed0a5188947ee6178c44a14f30bc6254f6b9ed6429a854d0a9214d47e65ca8ba6a3532e545d651afa15a2dfa8d8cb6b16fd3da65b58b849ea33d445ac4ee79dce2cd27b2cb1b166946d67738b2ea36f2c6c59751b3a36646dc64a51b3a36646d464151b3a19646cc63950cba13e432c62e509fa14a427c62350a5a14a3dac7b28f6917f142968528c309ed746b47b591b1177d46b68d691af175146b68d591ad172d46ae85691ab170142b685691a916d942b67a890ad16b53d467ac8f5116893d667738f5916613c367628d991eea3c32773cf611dce2c728fbcd951b263b0c02c8fb1005d3e663128ed31f31423614a87050e120a4c84650238e6611e476285c90926408a8fac89b08a547ce47485bca3e307ec04851ef85a6023a8f6c2d300fd47ae169804aa0070e741ab4f45873a043a850c3e302193d261fc83549ebf3d7c7a450979ebe2a9c84b90a1157d3d867af8f611e8a2aa2817d02f200546ee81791baa37346e48dd51e99a2e349a8f3cd151a4d479668b8d24a3c7345469251e199ea341a8efccf51a0947766618ee8a3b7328465951d9993e32ca8ebcca11961475664f8cb0a3a731e464751d198a2319a8e7cc5318cd47366298c68a3973d4c61d4f1d97663c728e4cbb51e39471e5c68b9ea38b2e2c5cf51c3971a2e828e0cb6116ed3d5e5b18b78a15742ac5a84f55a1562d3a7a4caa71ec13d7e7af8f4914fd3d7e53d8a929ee335ac7b84f679ad635ba8dfd1bf16713bd68df8b36a15746fc8558b3a9ec73d8c58f51bfa37e3bd47b38f5f1eaa3d5c57351bf9ec62c8a8decf6316413dc66b68f709ff335847fc50039aa2400a8ddcd4f200543866a690e0a05f34c481751b99a5e40ba7a0cd2d1e81428e6958f409dd333447744f43999e3d0a7e4cccd1f92428c66c4fc99f9233928dbcc7f236b31bc8d9cc592197310c84fd0a518593d4e5ff8f529eb72ff47ad4f5d97f63d72853cbf71ec942967b490a5214e2fd484f8c04a14f429c60950a5a14a308278ecbc51e393dbe5e18f6e9edb2f047b650a9977a3daa7b4d1b11ed242a45dd90cb179542a68548bd8a3632e948d7cb93235b2df48d5cb6923532d5c856cb411ea32cb47accee716313d8655e90969dcf42847738f611eb22b7c55d8f509dcf3b9c58550a1954a3d1653d8a8e9e8f283c7a34f1f941a3d1a7b8cf711e3e3d146bb4f1f9e3e35fa7b8cf7121423d146ba50a19e3e35f2817d02f1a82428469c502fa05e35227a0cf411a7e428469b4f41a05e351a774cee921463372774cfc919d13d0e7a190a319b53d0e7e48ce69e0f3c1c8518cd69e0f3f246714f539ea63c1c84f8c0c9e0f429c60d4f53a14a30a27adcf5b1ea6427c6054f53a14e30627add0a5184d3d767ae8f5b213e30227add0a7182d3d768528c249ecb3d947ae909f180d3d768538c149ecb42946114f1d9e3a3d948658bd29ecb42a45f04f6f9ede3d948658bd09ecb42a45ef4f6d9eda3d948658bce9ecb42a45ee4f6b9ed63d948658bcc9ecb42a45ed4f639ec63d947aa8ae31eb93d8e7738b0ea12f425c7b18f5b1ea62b8284bcee716193d1e7a390971e0e3d0c7748f412159469e2b28902a34b1efc47e82d10f7a2412745d0b51d0a3af42258e8aa0d33a048344e55921a19e472a51a39d8e0b740828102a343)))) (q (q (ReplayFast.packedGroup 6 0x3fde0308ff712094ca6342822d1209378e22592329bcb37946f18f9aa1b3240408981912285459e21d84d5099e4a6c76053aba0524eac8bf5367920e4d9c8b351e9a3d2436499451e99216436468991e9278e4a9a954d2a91656240447f8b1726123d8c5998b46a5d3436497451dda1b24a9a9d4d3a923b93c7e78f93a91e0d3f269d48fc8a37b4aa48de50a9a5c642a27a3d2a925c63d1c8528c4a9ebb4b8c7ae4f5ba5c63d6a8e5d2e323953bd69548ef4a7d74aa47b14ee79e8e4aa477351bfa55246fa84fd2a925c63d1c84f4f6b9e8e4b8c9548f6aa3fb3d1c95492e323f946be9548f47235d46ae9548f47235546ce7a392e3255246ca865cf4725524b8c8658c70a36b3d1c95491b4a35b4aa47a391ac9ea34aa47a38f509eb34aa47a38f589ec34aa47a38f609ebf4aa47a38f5ea15b4aa47a390ad170947067aa91c09eaf3d547ab51b9a1b246e2817d0d9205d46ee86c91ba9e8343647a050a3a1b2428a8f0cf1f23c1477e78f91de9e874ea47a14ee9a752331477453e99e3e33c29f3cf1f19e540a63369029120d4f960a5814f1d754f8e0ab81591d754f86438887712354f7e30b86151d814f7648185bf27b7182c7a653d9921a3b0490e86791cc14f5e8b389a922c54f561c381191e294f4e895895b1fd5423662a908d18ad4da63cc9368a7a3123c3b053cf9572149455b53cd82a24f2e0f581cca7931dc47258762a78f3484691906f1a16343a9e2c6691d814f0e47f8433278318ac88753bf9a324e5468d53bd83da02940e553bb9e8e4aa45958f50a77311142178f04a76f24040f5811d21854ed6620890518c631949d9d0d718924ec66158c32a75f317c63090d7185647ea9d6c5fb134a17e29d5c6a30d523af2855c5c712053aae305848b0bf93a9e7538eab22dd4e9e353886ea5cf20cc1a4890c9eab4aa47aa92e716523c6c9d390aaa5cf3bd48554f1ba6122c5278fcceb246233b2954cadb25522b6c56e8f1f1e36240a78fc10911fd4aa648591a715b9436686c890d255224027a3cf4708823c7a971d2e325ce241a9d4ccc90f52331a9d3cf63237d497e92f8906a74b130c24890f8a74702940f792eca74310dc85c8e950dad4e7e0a3939d870a0d8a9cdc1db25b244129ccc0511b5a45129cbcc4118914e56427884d1d814e4e16182c9123148660c89218a54302949505339a67245ba9c8c05700b623f43dc8904a71f23f49c6c4c3098a3af29c5ce9b1d1e1d7a9c4ce970ec14e1e75e902d0ada3e929c2c0c1017a46029c1ce971d1a1d9a9c0c8cb11a646329bfc8ff1d7a42d42aa92b6a6fb00e48a250f19c6238ec878537b8f3e45029bcc555221d38967128e2321e94dde87d8e2f21e94a1e7499286a6eb242c760922d0cce3a7436e5373921e232c96d53718a3e10ec930936f931a13d2941c48b25054db6290852312354dae483866d26d3120c7215367931e41aa9b2d359131a489a6f0c8fd1d8211246f0536391fa147424590faa6c336b40279144a6bf242c4818e191c3a157c9168e7920e94d761c38362a6b718ac21f8fdea44f240c3049226a6b3240c304855f20e94d5e34188289d5324344448ea922f14d5631386311fc54d4e47f843f10fe42d47375351842e4d229a7c6d71d2a1b529a6c90100b624041c9811d029e3c529a5c6330c56072409e88fe9ce344147389188a69308a48b2534790f2242a9a2c90b043221e4812534391fa112499d5341807a451299fcdf7057e3afa99ece3d1c7213c299dc8fd092e396299cce9322e14cde8f58126a66b14a4293891aa66707bc47e52b99f2a4ae476053319f2a3b0433386dca65f0a2475f4e4d87ba0f02961c75d25861d9c7268ec0a65b232c995c4970eb94ca668991e9254e4c9e6908d23200a342468753258cb645fa991cd0f1a394c8659e81a1167d4c7e0c09238a63b0ddc98c531b9206182c2408f02a6330f4476d5317a54a3f9a84bcc85192e32a2781c903230e267c8c44fef9f2a41fc7f74f5f9ebe3c0c84b531585fa44ba989cea912354c4603c9210a5b3075496c8902a61f30cc624530d967a16bc59f530b9a32213c68d5309967a066459f530791fe3afc908803f24714ab695689049df3243477c896f225d49be21e926f251d4c1647f855b0b5e4442981c771091a1d8a980ccfd1a1d4bfe5b38b6ea5fb07bc0e452dda16a4b7297dc5ff1cd617e297cd06b1ca6390a97bc39512013c263418f08a5eb06940d38ebaa5e707a40e45159920a45644d78f7aa5e311248ac52ef8aaa3af2976c1d5027a072296bc9030c124b5a975cc7d19094ba64868d0b200a478c6888d21254d4b9e5f8902917e54b967ce912ca5c72fc43368bf2a54b0cdc95252e18ece39343ae52df83b2074c48c52dd8aa2447a96dc9cb220d4b3630392cca477182491d52d98ac223fa758c1d511fe076c72f89029cfb39f4758891aa5af240c0ed81d520ea156c47f52d595722adc07c80fd1d7d4b4e7399074a59f4b3c47e52d19c923992967c1ef21fd4b36306891aa597326c65652c9995a32fa963c1ef02a20712962c22b22c94a4671a8e2d21e14ace47f92b325214b0e48286770ece3a6c8ae52c1a4f63e1c3b152bf83da3fc295ec9051f2a3b0495dc67722b949ee4cb848f24f54ae633386d8a56f443c71b9110a56b21d443e891aa567267c74452b19a024abe6888d20a55b) (ReplayFast.packedGroup 6 0x52eca1054f1962e3d9447f8b4716924c2459491b6a02b40540e454ef9ce23b02a76c65f1de245fa820d0b303d617fa7dbc7771f6d43de47e849721ee3fb482087af21dd43de47e86370a4243daa75cf0f1e294d9e3349366a9d33e1c760867b0ecd413e707904ea4ab198492a54a79c9e529aa73c8fd0f764cea827d0b5209d3d4e0e389430399470e45a9174a38f471c8e18b8f17222e1c4b28b7aa3c3524c1e591929ebb242c45790249c9f13d472784f2a77b06a49de4eafa04a3abc88c53e791fa2a847798f5ea493315438b8c56a6f338f471990f2a6fb4df447f8ec3228a3af486f93789c0338049245269a4d2240aa4dd49b121d4ea69d493e69dd33ba49f351df9dd2477a7b6cf6d1eb93bd677a8b4aa37f46fc5a653e7a7ce4782971d3e71a053f267e48ca719793d6e7ad92e31ea630f2a72cf5b18714fa67ad8c369f933f249f44f4399823d0aa71c3991201538605984b911f9537e05984c711f94e3e3198902a827504c05681c903de4e3a923c903121623fc2b088871ca2444483a8e3f1cea491a917d22f1209529670c94a4a967366ca5954638cea518a929c71b08f6494aa5ec7a729795266a4c89029e533ca448652a786e24a9a90cd21911fd4b660ea81db25b244429eac14d27a953760ea81db25b2443a9b2d3651205536e16d9350a69718849a554d98426086410b93470db94d1610b9344a53f1ab494f520d848a48326e7c90d07ba373a786cd931e194d261239348a70f38549c3543585da50d27eec72d24a5403668c8d1b201a3f72a00c35128014f5e9eb8906a7a74f4c48054d78b8611dc24490f8a0a70fd482988a91fd153568558ee30c360712797cee51e5d3d968de8f64a9a742cc31c8fa0a1c723f404190e2a9a341047f6862709ed533e36186c11d795336a4988df121d414647e905112864402a65c87f269d532633588790da9531e3d88908a98b0ddc1b98918a987243c7e990fca97b120ca5e54c188761b6aa5fcfd322c952f633588bd0e993f0648491411f8213040e4534985d64d22a33cc8b28ce3402a5dccbf1e8552e691887d721f95296a52890aa96f053ca5ac05b228952ce9099348a96339cc8bd54af92160dd419a913ca6e74dcc48754ad90fe10fc36a54aba42e3aeaa54c1ef12014dce38f88b10b8a4dcaa53d34f1d81529690e855f22f9528e47f8433278d52862ac911ea93f2434417867b22ed4b6e96d890ea63b242c98e8919254a0dcc89e548d919e5234486549da16649caa4dd0fd228e524aa4cc5530c124612a4bd137227a469c440910ea92b4e1c75e549385ca0b9c75d500f9206403c8825491920618bc2b0900f2735513647f890b289a4f1c2c88e48a91f5134485548d91a6232c8c982d9121d522e480805d07323e6c0d1819d12314e1e7088e0d0b824e1aa44c0af01623aeaa43c8fd21c624c48285485a752477aa41d06f12195206a2f8f1f12313d667ac8f5120664c24594546ba8d643444834ff79fee2402a3fc8fd21c624cc79c547d995251ee9f48cbb1f9151e64238d1aa8ef2cf48338b3ea8eb2cf40d18b3ea8e703c429288fca8e323f402e8f34a8df13dc4c284f8a8db39dc760546b99460afc652546995722adc07893cf11f9519e9f392c999364b247a15465a00a415c4864f1f98aa3c7c62b5463a44a19748bf54619c663b02a2fcc5718aa0a34a2ed0c71209516e62a897318ad3c7e37f828f120948169028f1ea8b324641c181971f3536d63588db4a8af0174480541f92020544a0f52bb920a1ec495d4f91920a1a0c7c8545591fe44a449791209fb73f6c4815453921a0cec08a8ef8a4ef170c24a9276a8a3130453c8f5f15462a849e780a5151a3d82794c8911e5150de25d84790b8650daa27c143028a3aeaa26c56110f64092807c9a5201d512e47f843f0c6a443a6facdf51d7d5126651933f1949511e5bd90d517062e629e0c8ff087e4f02958d0a327ce4ac2a22cd212145510e84993b4a137426c48054418f7223f2a1fc31321854da69b489069be7462c6f9912ea87b240c31590d2a8774ddc97d9284a8731ca43968ebca86f1cb424a90f8a86b0a5c109823d269150ce07580ed21da3e02864cb9d21922dec5c15431839a24fc0e2542fa43a45baa16c62b20c550ae0589144a853084c12e54279d7640848a2542588663c127eec3451231418e3ce843f09e93a1e68c8d1b1d0e418a9efcb8f27be2e42893c8ff03aa449a994d3291fb9469e8d3856311fd500619e834f121a3afc4209400a84732b46908cbf1a223d0ca10d3e71a01507e1c58f14a83b25a48a7541b88fe3b02a0cc90d070e462aa0bc90d070e44baa0ac34710662432a09c4cb09923af2a08c907043a501aa07d0ff127a4402a06c49b0eb9502e3cf8797229d50263d8875ca80f241c8a6893722a1501676a891aa8074e547658ebea8033b2c76053ff8d0245fa9fec05327a54fee7708ec0a7f324048a189312185488e3559222a7ef21e49ba4e418f6239029fac79f0f2e46029f9d0b30c014fc60fb8f149b873c846e190fea34f04248d3890aa7df24148638c5ea7db1b749318f06a14b19ac43c86dd24ce3c1e74d8ec0a4a7130c929525186ca494280cc51d203143be47e90ef132643ca7b1c0eb01da24626fbcdf71d7d4a9e47f836b12161584443910ea78f23fc2b0887b221d412e48783cb2095)) (q (ReplayFast.packedGroup 6 0x45ea93dd27b12114f463b893d0abef42cca18527ba4f62402afad5f5120549ee1ad835906be0d841ae94e326ba0e2c482890d0d0649eaafac8bd2be71584807552192063af448085c10ab254846db55f1897e12dc95f88fcabcb268caf255ef8f724502af6ce3509ed3b7e45e8edeabbb577448655eb891e4872af4c663241556b624195acabcf1e9c33586d4a75f31044828c3518924ebaaf2ce1b1c3e57826f0d3631bc1578e9b3941a9c87198c7214e939d2657227bdc67f1ef55786486921d22f2417c33c95df8ad63b02aeec8cf1e51576e2b5905eabb34a2c21d9084abaf3b3476055a3889643ba917d22f1d8136b66d695a2abab07440f281ccaba747f4ac755d19c5e13c2ae7c839107e246aad5c90d2b563af2890d1a72241573625e843509e5497e305860924bd572e25d9276ab9324147bd898b22b9571e45e9364ab8b321c64b55c383a2079c0e655c1889648daadfc66326d156f60e881e703914c4e484871b0f624502979c1d125e5410e34190429d4b3a94989527b921a241435c871b0f62233c8b6915d0eba219c719927b0ad63ca2addc90f07860f548c655b98c16182496687031d81410e3dd8497119e53da870d0e1208556de4dd8f478f321c6c77951ff921e0f0c1eb9190a3d30f0c1e389189eb33f6c45e91569de712dc3da9140ab1356247798f58ab2356448f453bbab123bcc9dd52e9ab224ba28eed59123b9563eac791feaa0f562477995071e8d474eac791d2a093563c8244ee79de63b9a7b5d5891de63daa8fecef32b1247f28d7cef32b1246ba8d5cef32b1246aa8d9d58f2b123bcca8391b2a36b3bcc8da51ad9de656248d64f519de656247a84f5f9de63d7a819d589206542b6ac48ef321594706ac491c09eab56247aa8b6116f13fe6ac88ff8a087564482155b5ab1e31d2ad9d58916bd56c6ac48b5cab5f563c63b55ad8f4e495a917c9050cf248bc4c58f7aab5740b42b69170ab5324143dd844b22d94ce6486843b086a3b048169338aa5b3d34a964e95a67a3e1c7608e9522d1569e89e830f2319569648688cf0f961a0c8bc55a3809a4512ad0c90f231a258487e4fe59ef23f9294ec6092539567e4728908ab3b00f48fb510181064402acdc10522a954b68c491971fb654b2accd1a72209432e485890f078646346fe913ca13f5624ac78ef3213e47fcac990caa72b4b9c76693949ebb15647ae526d888a49b28d4d1a91ed9565e7fb8f14a1d30dec874559590f6558a872cf8521c9564e61f945b188156466ad88d31ab9563e63589090e5e31b27abd58916be3d5a864cb892191563627b898709f54b4e73c92d29dfb3bf471e89b90db5562e0a08900a5df10cc9774fe5a20a3f948c45215820a48528b1c9070e361e648b1558996a642ac5aa558798aa1c3c62b5569921e55a48c75585a1464b8c957555b9a1e32a4aad5583a8423442ac0c6b50d763af2abbce1f1c364874420890b06d655daabfd36d20c718a48314efb9216087c77d557da3f242a2abcc90b043e55e2abdc1ed291249caabcc3cb227955de1e5821f05be44f2abac761137e1d7aab9cebd287245fa7b0cf611de729dc53c8ef3016623f2ab8d3e91899411e48387a70906411aab7c72f209555b635686b31d7955ae4858879221955a64bc8fe89ec33d847af93cf1545559e483879720d5559624b8768aac726ec4375561a71e18647a9519da42646729efce61136645baa99c4bd246d424e631909318aa315ca998c330e0a4f7caafcf6d17322eaaaaec6112291556ea3d8cfcaab3242c16c90beaaab1e64aaa54efa1b653baaabc10522ad372e8c08dcb22995556241874caaa7046c8d14f6daa0e3db2854d50721513dbea838f6ea393541c8e44f1daa0e3c7284fd507213d47f6a8391fca197541c865555192160f2c16c913caa9f0b1c48350e5a1ca55361b58362aa974ca48ae55498be617dc87d55478d722422aa2c1eb03894c468a6914f04364c42aa1c3c5079253eaaa0c3c91db554fe21f88fea20f243c458871f220d510e6279442aa7b23f402e92cea7e71f54a5052ff9736432486a92fea02b072480a93f2aa773e54842843d25154b9ea0a92e71d7d54e6467849529ed54de59e85b7167d54d633b876d20d954ce62a870918ad500e9739402a8db4adca369110aa6324348b889c322f54bde68c8d1b10864bda775cc5518ae3bac997552fa3062624888552da2ae469e8d38902aa57386c70f925eaa5324243cb9058a837506c48355279da23b02a01d4152805548e7c394e9091e3e7a6eecddd227951bea3784f129be548aa92d38f21660732a91d38f0395506ea0d8f88aa434e3c8825367920e1db49b3551f9e72126c2fe505992121ec482c551d82a64172a8dc08328fd442e482910b12663bb2818cc552062315aa8cc90507260174884511f8ada447aa8bc8df12113ea67d4890caa2b237c48455139dde15b4480890d0726462a7d4c3931f51544646f890eaa1f14ec21d84f0aa1b14cc29c9056aa17230ca84c60d0bf9541e5dc938f176d46fe8df8b2b16654bde68c94011a35538ea7192f7120a5416448890caa07242c2b0866b2206270c81255018a5614c476054ff892e4ddaa7ec22522c93ea648683dd1f5145f6485917d1356445aa7dc19703262462a7cc91b0c1a22dc8c454f78eba26f43af54f59e9e524c8aa54f3995a) (q (ReplayFast.packedGroup 6 0x10d4a9987b12d2a2eac9c78627227613e44828c411eda59a48558e2f072e0e0ca728c4d239a4ed4ad791d32b124f5c6a58cf9121623fc09e8d09121a0dec11e921919224f448ea948523c647746908d11284252ec6568c9b191231ec1e59579052e485cafd961d2196088c1f28ec12006519a9ebc6d7269e3c649eb8ff724fe40e48fa8f3aa7af3b04b0e856b2cf60f2c9eb56a9920256dc47e81ef12121abc5d18b1727d646fc7ab95b3151a3d84a7895b116ea471c78e8b7b170e4bfc5d78f6f1eb6243446787a711fe04f4a71960d07ea240c5b284832b962dbca238bab1eda5394b5494e311fe2434480813d2b6e23f40f783f52d4e242448195cb09061abcb0688cf0f4e0decb4994df097a3e840e295bd26965a6cad581d7215606c40d994b10ada52649948fb1126a0e5c1c1959d27be3d3ca6691652a5a3dd47ec860b24ae44f41a6940112320b346e15693921223743d396890f560fd448188db2d2633e4a94890d09065a54b508d4b17462a347b094f12b622d945b7944717563db465a8b7b21a22e8c58b93eb237e3d5cad994f12b622dd48e38f1d170e4bfc5d78f6f1eb6539448290d7239e31046268c632b5e474c48190d516ca34246948c9123aa52148f191dd1a423444a1094bb195a326c64595b5275e42a4b3c91f8ad5330ac6199443189e56bc8e691d32d52537c25e81c526965a6cad590ab296215b4a4c867b11ba236c72e88732a1e17f424d848f28fe4ce4b3984f09cbb240c2419499121a15b435795631cba465c3058f1926724a2ab54c9092b964354241890d0d5e5834adb8aa311fa32d44678b7b0f4e2a349848ba31a12434469495292a2e5a2446e88db1a961eacb4a969319f25aa489d84f32156189cac4917122f22cac2b58db1212a3dac84f93af2b6a322cb2051f5a3ea1902a33c84106a5590664391d7193a5902ac4d0d5121a233c5bd8a8d1a1219ec3ad8ee1192242548ea9589290a46c48f191f923ba42a469093af1a2256d4a3356a9921a233c21d84352d3656ac2b685c10cf61d6cb4656a79206120c48486af2c1a56dc47e87a7121621e433594bd117a44343b588dd11b65484a6856a58f624ab2b03c9050d06581a9b1c8fd092e2434467936321f64ddc90e93df22f215ac33d9018ad4712ec25e8ebc9f7f24147b98ebf04463efab50c8df12115a7e7158ebca9631e6448688cf120a1a0c79487b122f24574736933d1d3a3e1c760848f0ed14f5e7ed93d7230e1d54a58569d8f96242c1e58f7529715a6eab6960d1d795a66a4995a0ad2f3e1ca5e56959a32346c41c883f1f16189ca86958cad27120c3d3890d297a53443ab875522f140ce8198f68ad2307b40d49272ad1f24243da938d2d115a3694e85fcad135a24484568b9212533c75e84bd22815a264dd9140ab6f56dc4845687a71e48e2954d2a92b615a1663095b4ad07508497451e9a54a47a2b40d0d517314e8e4808b2b2612427a9f3d3e71ec24e8c54651e9a3d259eab3fd29d0bfd4b5655c80f3156d540655c8ab72a024b52b3dd67b121559f609e8900acf744f44a59136ab3b02c4ace5679ac9a46c2b14cab701ea58a27f2cfdb07963f92b3bd22124763b02b3ac9931dc159ce48184830a7e1504a7cd4f912054c7e47f813d037a4c7ab38cecf1dd5543e94e950f259959be0d4957b022e53d2b36c87921171f2cab1565facbe42a282bcd191a36415c1a8834f211544a691c9129234e4092b35d4311f4202ac7a754f5815e02c4a44810529e959a66db8f5303625222b33c90d0cf23a4c8bc56659dde45bab31c90d105e19e48bc5215827648529ecce211c36387c9ec5097a12e51eab30d2e31a21597eb1e91f8a27704f40f78f5324e64e3c05984f2aa43537c25d84bd2a4152862e094a0a27344e44bc913aacbb1124877565b906e4db29f7d4ef2bdb57b4279564d962e23fc4808b2b26125932874c8ff03aa43a2a2dd5b528b64fbab2ccc492ca143a647f804521d13a4e74e8e92acaf2ebc7b752e79a324b9c68d50719bc240648384df59b7a37d2b2acb472b61594e23d93a4aca3317cada5127808a449aa80cecf2a01593ea8b890eac9b46dc819564ba1be011436a56498d8a24229d2c5c32749591e141913eabb31e9caec5645ac4e346ab21c56b1062157c3049148ac8332b4a4294bb255d508e8f18c9b284558fe8198b70ac7b40cc8d8505f8ad6210c82f563b84b230aab1ccc35189158de8d8957cac6b325cb19cc5f2b6a3212b18d3af2b6955ae335956aa847508c8ee562f9da24252b16cbab1ed958ae54688fd15424f3c8d7562981ee24628d6d1ad21514abe8f19421255e4772b13c34f06a23afa732c7cb1cc957667ca95d8ac4b10ec36b56239a324e5468d54a18ada5282b10c05701464832890d189230e4e3c89056138cd621e4b09561fac3e242a90ac1ad2429587e45e925cac3b24342b5884322f5586e2ad9196ac3322ec45b891aac2f242c3358879117a4092b0ad0d71855584e2af8806ac235204b07d1fb2b1d583632f93fe9db707641658edaac1717042e18ebcac131dc49eb540fa81e23f2b03ce852b51427648188bd213957e6486867b2bf1581671d84f0ac0723f43dd849721f5580646f8908a64b19d499255ff9d7a3b0c74555fd91fe10fc43f8e6eab3344f489c8fdb2b3157ee48688cf231a432c1f055f99082) (ReplayFast.packedGroup 6 0x431c6198c492ca259a41c393732072242c16c90d1062259ec1e588df18f6352cada8cad21a2240c86a8b7b162e4fac8df8b6516e62e1c5cd965711fe24049848f652caa2dbca23962d29ca3d548e291c9187e31348e689051706424cad790c718663124b28966923ae4dcc81c8cf923be32146948cb529765084ac88cfd28f632a49018f6b2c9a58daa8accb52a2a52146a595b529e55446a2888ff12020e1c1c989050f6234a43cc95b72d1223f4a6f81ef24e642aca88545192121c6ca284fc19b423f02823c9bd208d3f066cf8da3260d449e63195aeac5758acaccd57d21aa240aa28d27b2a2d46be48191af28a1510e1fa9372a8a34354abe545583225152a88c8ff12020e4c482890311be352c65a951112160dec5d19309162e51447b2965516f64fac8df8b75170e4bfcb2b8b6516de511cb1694e51eaa471c8e48c3f189a47349b982d921aa1ec435c90d107220e0409e8b2b2c9a58dc61a9443189256bcacc88ff12020e4c482951112160dec3d886b9027a075489381810f2e3f02accca8d09061e647a3968911fa2a8ca6f81ef2b7a36dc9a581d72b3247a4188833728be58a4b2891fd2cd2563c64390a8a8a33d7ca2881ef15415ac62b59148a24f449c47f56af8cd61b52b56d38f03aa120cae656ab891e17f2b20c1b3015e49ca7b5c905187e431cb0755b98e0256e2b39ceeb1d9a40c2a87c7a7086a3ffa894d129195939765b79446abb31a9caec50a999f2242c8eb8c9d215147e624b8762acf3241462090d72cb1544681c9510a1535214a7953af91be2422adacc91193558de5bd9636a88324240529440a5d3122c30154f3a9e64ba2b50c763135e1d82862cff72189521e24d9486a243183c890506b92121e64af89312ac5358a455c51a9a1aa46a2b04c4812c114be697c93ed20d53d0e6548f42a8035394626525799563d0a81cd27b207159c6b389030a34306bc8d052818ee24a02a66c9970c0552c623f87710e995106a6f9440a44b3af491296938ab24092af7c4b72bdd5106a209140a7b355f461a4f718cc64ffa7eac55f1fa93fe67fc8f70abcb2434af293d8a8a33d84a2892ed151944a68658c9aa6c723f43da9362a07340e44728908ab17511cb164f578902123c8b5564b92f643f281cc66b10f2538ca8b83f511fe24244dd87972072592c0ea8903117a3d5c81c88ff254224027abc8fd1eae594ca6f84c51c92558cac581c92252060448051f5ab3a50d47a7503992121e5c81c94e120b224141c98900a07321e448488db11ba26ec3cb903911fe56dc47e927303de240281cc66b2156240c45e94bd09064d947c3843b0dbe1c5499e8627218157a63e995e8a8cf3d7c8db5003989a432e63195b2a2d3324490053cb827a4f2a722ce4522d158de4818b6521aa58daafdccf7240d4f5e6159684ab1332a4688947b25c54ed648688cf0d0654c28f4d1e91215474e64e8cac9eb74ca47f35397a72e5942b42d0a72ca25a1486391fb988247ea8b4c53b22bd559e3cb9567132245a2a31c7710ec9506e70e8e172835556eaad8d1ca8073464a018d1aa623241c1639310a33b06c46cc919ca9db1aac70a94ecab831aa425995c09c27383c7099462a39347247ad4f1d9e3a3d6a8e5d1c923953d9e78e91ca9ff33fe47b355afab5e474ab34d5af191556cead78c889deb3bd4ad951bfa37e56ca7b7cbb11edd56c65a495b0acdf59bc95f4e959d2a241a838d07111f9525eb3d9496ab97572c4875667acce2412890cf03224147868f0890eabd31c74af44ef39de62422af8d4df2be154ae710952aa09f382c82754a59c3a5292a59cd9729654eae7098e1527553bf69c781deaca71c94b29521585ce4852a50c7cf29413d1e7a38908ab5b56b44835561a1565582a99c6b12a654f7e9ef890c9c6b38d477e5391a72224229ead3d512013cde8d38f369e773fdc79d4f3fa6523cfaacec1452b393db601f80e9032a014c892569ba05a5a6a89dd4932b9544e689c890a9cb71c3438592ccab9f573c68d4f2592165a2c4868ec1243a3c9472d93dead172434418856927bd45961119164aa2f545c47289089dbf3b7c4815339921a15b4aee5289892a4a22b22d6451a31440641c8d1aa8e723f4a399100ac9f2e648d456a79922325aa11cc912845545e47f89012a2e5a9cb2781eb03aa04f49508fa126722422b27c90f11be2422b53d6a72c9d4ce647e94df1ead5a9e48688ff2a2e0754480813d254223f4b538497119e242426294df098640b4a6983f52d3646642b690ab0bf15a9e47f951712024a8447e8f5792121e5c93bc7b52d11545ea8b88ff120249dc7ab5517aa2e243aae5c3cb1eea568293bc1a903d604f493b94e107ea071293bc90d119e06a40f587a7027a538cadb88fd1212545ca949689120a0fd48d2893520ba073405780b112064e3c241927709e65734ae5958d08765a6cb53856d0b825264a498fe52672464429b81bb20a13d5e7ab968aad2b48748bc568baa2e243aae5d27709e610d481656a98ada17042fe54f1a92643f27abcba3162e4fac8df8f572b662a347b094f12b622dd48e38f1d16f62e1c97f8baf1ede3d6c48688cf0f4e23fc480813d21a2538c6948909196a56dc35788fd15465aa491887cb0fae1f6c3ec890b19f2352c1fa885310ca237446d890316ca120cae58b6f205a5a2ca2384bd2b9a))))) (q (q (q (ReplayFast.packedGroup 6 0x45a6a3d9169195557a635b95e8ac97243cb258fe8a83b4304b81941cae83242c16c9728ae7f02ec546572992163afc7ce9728ae7b3bbc08e85f8ae7702d405c9180ae735434ae753919fee4e448b65719ae321b72b9bd3611d755cd623b848721f15cce09f935ca2a34e3c31081c69deb3bd459e91bf27d62c5c58a895d167d5a0648688d107c13cb62208f2ca9e753cc47f532fa65e24127ffcdb51ffd46a68d48902a5bb384496e4f519ea25a026cbcd9722a15bf67a896fc9ceb39d447f5271a4e223fab56c7972d59563e4e2958eac2722f4b09571d9c2a5c72b03ce0b2c0d5b4eb698900a15342a448656c98f9a5b22884c891221149de93b8908a68f084c9a34e799cda39e281cc23f20714a263909288abdf57bc4845609ac12241aa0dce1f2835583638e960ca31f538c1cd504d921e41348c751a1853246828cfc23d233d4c660ee9318a433486447f54cda99a1802b6cd0b32db146766ca919ca9db383ca7652aba556328ab98cda31b3e4c82b97cda91b4a4c829dbc901027a4edab41c90b19f25a0aab3d567120d42064699080ae475c8c483572da7063b02995c8cf26555a7e76790eaa68b085c4858fdb268a15644815131921a44c44a9912cae3b23fc85a887f2e39398e731969eae5716dc7445729843a59eab93d02923014aae652946b25555c9647e90191d82123487957238426460286dd0db12055c8602a8f9aa13324040f79098ae3f23fc31593c69d1b3a3474786d8ae3b15549e052dd8ace4b72b8dcf950d4e58947a554fd841e53f2b8cc9870db15c5e0c9819d1e15436e23e90daadab0654b6a5607920a2244b035715842e44dab89c47d22d55c26b84890c9b67430c6d98f14ae23517cb87c9552255541691882df05b254149d3570d9dde3c5288dc9050726017488d95189beb372c6fa914cae173d3ca4492c6a97f52fc75d51a180ee46828cfc229233d5c261138fa8ae0f3484688942129765a9c657509da13a240a739cca51946189431697029cef39dc7398f0a9b7737547cd8dbb1d7d5c161fa88df21f95c0e3bc878112355b2633093fea6e31e749b854339f0250ccb64570188f63c0ab7fd0d118f95b2e48696cb1d7d5bf6b40962cadf71ec48365417921a3afc7ce9416a81b503479c4fcf8f623f3ab7cccab28f55bde3da8fa2a03f40a410b9025110a242a6decdbd203d5bd675f8f73044e442ab79c90124223afc08993f8ade33fdc8b65219827e4862b77cdd51d7d5bb6485836d2aaf555c48556eba1d64812b74c6392759396e72892d31d81442648294e31e1e442488dc97122353c66335903d90f240f298cc2c9263154ee352953aad9b5b343858f18a313240c8c48e5b29dd372609e89009b7307546dc4dcd9d763ec48a8d3e529695076483941d22a14bfe5b78b8925fd41466e090511b9a37248a84dc19b82371c8a855f3920618acaf956e789061e6427b5055920a1ec435c868322d9382648489070f321c6c8b187552d1156567719594a4ef12dc93b4e07921a381c7048ddf1d7e0d4c76690549fff3af49c69232a68f40a410b93471ffd48661b69218adcb087c157556baad6242ab40cf61237a2cccb2a8b71215a5a0448156e3887e22142d456e189361d8aa58c7a72961530637e94c0a35346ac8d455cfab9e3462b6fd5df0c093dae6158f6aadbb3bbc8615209920e1c9490456db920611ecafa50a985d250628fcc7b523f14c8659e8b3f12024c8485456d98936143487f56d7a7423b02b6ac1a11d115b4e0ca80551b5d4c661bc9318ada3240c4579186a73f0dc49cf56cf9dde4ca48c555fbac5257ec68f5503aa06242ab66d2cd0e1a3c62b57c8852d5d4cbe0738f81265e089c88d56cb9f3a5b261139130ad8f1e9c21f84f0ad8b16dc8b055c5a13e5712b61c43f1d114cbe148932ead373df4b4d56c1ad8244dc6ed8dd3031d37766ee9156ad83377c6ec818ead7f4c147cd505b8d4e416ab5ece912539517e859945ead77028c8a2526ba0924752942d377250939e673c94cd24d5427623d909cad734c34a9b8ec0a533079c94c50cf80ba433a7b8c7cd1ee153ce3b794f2a7a3233c9e85503917a540a73ac9030ab6444473a9196ad6f51b488b550392162214a8156b5acbe5a12b59c7a7087e3ffa854c19b1d7d53ce3b58f87087a53cab1ad47b2c6a32a28fec6b1216d58a64868d0b200a4c8aa2fceef1e2947a62d690c0a82f044ca0b54f3a06a3a22a3cd4791a315646ac8890aac6f4a448789114ab1f42e4724539784c609bc62a9396ab231574ac89102a3f747ecac7564da7723af2ac8ce6d1cf217eaadac4930eb9545607d9124a1273fdc02e90f4a44b22f49125511a6521a0c776503986e242eaa8dc8fd01ce546a77cc90d02260cec77c5101a2023462a23c43f10fe55b436a50e391fa039c871545197323dba730d17913463982801d3e92005579648687cb2bc9510e48488e51206510c484871b120251441c3890326e60e4c4828ba321aa2dec58b93eb237e2d945b98b871736595c47f930927ce3d94b2a8b6f288e58b4a728f55238a472461f8c4d239a2e0c6949039121633e486895111856431c6199093189256bcb28966923ae54544809451072624145bd8b6511fe4c2458b93e71eca59545b78b831746240c86a93eb237e2dcc5c38b9b2cae511cb1694e5187e3134a888c2b2126) (ReplayFast.packedGroup 6 0x54bea9788fe9c971dc472596a0b067451c75f553facf654fca4b5831920a3f8c48d888d22b9574671695d0b05f3c3ca71890122562554a755711920242cc7779710b05b3e04a0652c3af864b0aa06cf21234a5032bd4c1f9059e5ea288fd1a7223d60ae70e8e172a454336a3492d5219a4252b87c6d90dae40a49fa5715ae2a242a9f8c901072604749f881f700ba5c3ac14d0df008a443ac03d807121d609e24b87b50eb95f0ebe1916cb04b1204305877122d557d648184812be9608e21f8e4ea82b346468d884d282a5ddc47f9821a6122402a2dd67928b65942a17d42f12194be693a92f8b03f3df4a58581da9be12fc0e24edd859e0e3c76e581b887a4acac0ccee508f6553eaa79722a7e3240402e839327e13d767ae956caa273e949c3951304522432c0bd36f1c5a43ca797cdcb1e5e46027d4c90d04523ea2c0acebb007a3732bebc7ab2fad40de3e59036aacb233cab2581390563b5a99fcdab1d964cfac08c8af2c95430e15b82b129f54f9e8df8ef527d646f459493e7162943164808feb218a430ac07c23f02a2374a803c05d200d5bce09f8da91b4a36841c396f2aaa74bd4aa98ebaa6df4dbc27c580da71e187c0e5580b87ee3fe2a0fc90100ba507a72fc9030c56397a785c8ff10f63c2ac04d70f1e29425eb189096b00f0ba4bd95615988224148e691d12c2a4fa2c02c3711a51365e8108ebb21ce00e46cb5803a0521b52c00d2ff2cad5ffe294916aaffb2d9497f57d5920204f4bea4fe190f219847f057fb91be243abecd7d91219515647f8ddb28a9473ebea89009ebb3d7448555738d0255cab4fd69f25555e8ebd18ca29c4724147118e0aa8131a0ca045131921a089c19c9130aa83075c1f7837d2a8147368e691cf2b263132bfccb6525fd4aa69548e5d11ca24228dbcf61236d5fde8149156ac4b182483f9624afeb241435392bca663241c03c82b30586452ab12d62526614fc6480811d27e15e1e4858667105e4432a60d4c10dfa10ecbc3562da8725f1a72ecba31cba58b2bf9cb332ca93dbe72e8f6ea21b443448557f19a3241bc17b890a9b47369c6d48da312160f2cba057ef83524f2a81fd019207d45ee4869177138e45eaa65c43f29955fb672491dca94f1abc47f887f294d5fae3d8867d0eb95e6611f9798afd319cc32e9572afcf1e6498957e5970e2e6ab61c87f2d855f8e4828c3f218e5962bf0c90f03525ecabefc90929be1c6ca9454a78f3a10fcafe9271294d5f7684c96f2aeef54dcbbb4f9791fe06540218f96ae970c6cba557dba4623bbc18f9176afb3487473057d78f2a5a22bded7bd12195f5608881912ef95f4e41788311bc15f4647e848d21f6395c3af57cf91ca2422be6ce9d2e315f2e48282292a315edebdb8900af93239448457c792121e7482c5793af2623fabe2d2e11d81515ea2b9744af8738cc8ae57c1892e1ed474857bf8f6a4caa9eec62127b95ef62b5890d10621f2c8bb57bb91ca2422bdcc90100ba240408c97b787263c52bdac8ff087e444aadac72d2b695ece48783dd209945961079164af6306642d788feaec33af46da9760af5f328c15a8ca4af5b3fdc777941eaf572c540b58b16af530e5c76e5717ae2e53ec48c81a31e155e9e777977caf4b23f429187af21f544667fb94e31e29443688689a1223153aea7194eaaf475c0c65257a189d246127dcc7a71f715e7e23e958caf3b22142b093c0aadf24247a3879d120e55bc779579ba03243eabccc36b273958bea34930d2c5e4c826ecc36b26b9374e1b5838b06c5376e6ed8dd32ef9377e6ef8dd92ef95c8648081952e414026486867f1e564022bcbc4791fb95e561b5927b06c55e4e21f910eaf2308448b2519191a6232c8c851e99f4e47a2bc7c43529915e362b59284af170f2c85f821f10660c32bc4c6c31e0939ae4429102aebb0ba4bae4e0b9c163834ac087b122d9399e7338e6aa17b40a48d387f3217a242a9fbd3f712155e1e4d586d69cd739ac83a5785990a59c4b285341829209149a0578391a6231cab455f792160b649529134ad8f493c315848313325b1ab57c4372d5d5ba6b7495f727595e0648487972d1d3d5e94e8f871eae3b02b06c7d92c1948be24787710ed13fbe482922124763fbc917577f815600ec6cb577d9202430c49a8feaaef7224488482cf12095bde24b88cf2ded5de685a902d2ac55dde98695d726415dd62c78ee32a8a2402bb9c8df12113986730890caee32244742886e9cbb06a44818b651cb93f3e7e78904aedf3af433e9572acc724344489662aedb43ac76592aaad6f23fc485856110f6477485a96b6aed73e1c33b871b2df55da60d8959aaecf49fc7ca575d86e25d72bb2c8d311964132bb1c79b0f26246abb0d4392d915d7e94e8902aebb08fc9ce575b921e3d3c825514780ea02048a35729a08a5ca2bacc88b112a4b32babc8d313823ef28c6cfdb11564632baac90f1e9e592aba9ceef27e55cce1b88f852e655d464d586daa7bb240c23e93dca177439c85d574f8322041c0bd52f1920a1bf49784f01843a3c048a951dd9216158443d922aa8a724341ee82d928a54b6643d92d8ae0f10bc2238f04a3b7321464e91db290a478cb8391dcae9b23f4859849721e95d2e18f8f14a1ff09d487f57498ab616bc8c15747a71e075473757459dde507aba1c48f1f6e1da287fc27321fd)) (q (ReplayFast.packedGroup 6 0x46bc70e98f69b5338846d49500b213640c642590780a64182c82cc3f120a5004c7d531585f64c52894cc7d2251640eb1e957d28b730d4624945aae9f0754022974eb203431cae958ffa53a5c426d4cda91b4e3baac7ece171c3240c2710ce1f1c4240c26cfcd9f1b423baac7dd0c721954c468619310aa4f549c99058f5ac7a63d2853cc2b27ae429cb3458f9a4765b64770514f920e53ecaa1921100f20aec8a758f7a8d259c2b09cf692ff23dbaa80d501236139e673c9612b1eb55f47b553359a32346ca3c93bf10964cd2974c60b25d163cea5d92af9a964abac78c2e92e6563bea1a9862b02722244389812ad4b5a9448256dfa872125c46796f72f82637c94e96deab4b243444895a4b1db233c24a9844b1bf50e4c6f54239a96508ac74d29d31d163ae91887d1209963a62479710b1cf22f433592750f2e1c6c932928126e9396e8be922b1cb55a5e38d9696b0cf23fc58a930d30cd6396a1a9814b1c7199c40358e19fee3bbc8a158dfa9ae3af2c6ed03330bd58b6b168908b0676144c1958db8f3a242291dc8cf24754f4e7fb8eef27a5636670c8e1d247d635e47289089cdb2434341889122f239b479458d585be5e5283bd29d20ed399e7338e511d81634ec439858b1a339a476058cfa1aa5142c66c8e5121162e676798b8b1973b3c0cd85bab1930c941909808b18f31f486558c5a052087cb8c5077a0ee3b02c61d6512cd15d26ba488fea44b242c3359224b13f44347ed9726ab0f5944b189587313d5a6648783cb2d315b2e77c96cab18305840ad9060a8f70c64aa858bfb17e51eac53d8a721d562fe9558ca8b17b45ec777982eb177087c1e58dcab1730ae475f58b7b0c662d648382c700ee6252c59d401276562c665182bd194962be6199864ac5f58fcb178f64b15b0c841928f149c5b38c47168e88b157533cbf48ec0b0bb241c10f83cb229a372cc2e58a9ac7e40cac53c5ad2f455a5648692e12d2962967188e2d22255296a528f86b1472a8c2878aa0b14304741c99808b13f42548d75865a3526192c4ec55b2a5d4fb672b93eca3b731f48ed589b88fa51b2c4cc8ff0ac25e4ab49c90b117a1c947788e492d255b8e2b096e2aaaf0b9caab5223a86e488ac4bcf8506c54536483821f07964532c4ac907043e0f2c8c0589386460c9cc045891af9e2e8ac47c8fd0106039c79c513d9216524c89e588d8f3a21e4b8d5853b0a633f2a86d50d28ca14ecae755b3b10e41629d9d0cb276656cac45c3d907aa2462c44d45b27ad621e3978908b10b224482a5883ae0e3b02c40d469264161fe0ca8055224961f6bf28b6725fd554e6199552a7bb4f7448152239d7a50e434092229cd739ac4854dd385be374ac3dd029292d61e629b847d09e161de0a8935ca3d71eec9954efd9dfa47ac0f158758ad6210c4145873a16618e40e258719e9e50c2850cf371dfa42840f0586f9f0a3762c2cd859120944ce486913312f644b2c36c39330a14bf605292fcb0d7583c3c19670b0233f6cc0857118bfe5c442fe545d9a32212c68d4eeb9dd65172c34d1272b2656bac33d4672c79619686595b32b27564c6244fc591fa021402e8f8101423f12c31d77f1d7536d66da8fb91d7961863ce8ef2ab630fcc16f8362aff706a4bfd4efba34e158448583cb1df55e4e47f88852f253d867b095b1165646daa8ad2112a2a3afac04d8091201617e48190d52abd61768619210b0b73f6c4578fe8b0b31ec49615857887a5caac2ad57d264258f2c29d47b2eda32a2c28c90100ba07bc6ea584f91fa2a849e791b4b09b17442fe4e9bac7a3c6c8d85463891a518aa0fc90103de507a867d0cf21253a5e74b8e9b0db1612e48783f32fc145d68ba877f0ef63b02c24d1b72c7956e6adc929cb08f19ac3cb86dcb08b1cb4a0458439206120c45e95f2aabb20c42d5955cb08310fc3ce86d6a26b44d44b591369bef55e46ee8df6b07f2e0ca284f5f9ebe56c45959466a08f411c483583d886e3922c10cf652c7e608458a50478cd622f482395acb0034704c0058399eaa3da48e397e5307150cea19890caa271704a8956258c165892773d8351dcd56ce63295b2acd33194b3455af98ca56ba8e6cc632cd15396a7291cca353539462753e9a7d24732aa9d3e9189d3bd677a8b72a37f46fc5b94f69a37e2dd27aad1bf1ea94eee9dd8f68a3634eec8d84f65a7762dc27b0cf611ec946f67b091bc9ebf3d7c7b24f1d910a3c72bf4d7e91d79513ea279552a8ab51544804dd3847e374a6ecc2d71bb13c067808906a723016c9c8576fab025dba7a8cf5123515f5ebeb8908a00f401c480583b91b62422b8ec5591205422e448908aafcf5f9c48457eb8e525faa82fd05f1219382e7058904aed30b9cbb4576b9c425daaba6c1ef2e995dfe120977ea5bb385496e510582764412c12c48f30495bceb798900aa830b14aa055b58f6a56d2b06c6ad2c19581e70696069c233844b8e4f718e3a3dc2944c5c325113c762b0921d0cd622f440356c98d561ca4b644fef91be2422c00d1c730014f9e9f38ba31fde2dd478e965716ca4bfac1cd6571e396006c008f1cad071af4b415837a42205eac1acf5f23795a0e225904eafcb2dec86a97e49fdf3d545ba91c6ae9f0decba75675acea3fba882c119234546ae8d59598a5df240c3158483249a4bbc88252c999f2475ca4292c92d05) (q (ReplayFast.packedGroup 6 0x3d148998eef022617f475f8f371da20ae4b8a929d0ebe3e3c37287e72b29657648488df32b95c9e0629727211d39ce47f97a31ce662742d8981aa823241c1e5947528224c82caec8fd32a245cc5d18aa325422c547af98351ed22d9497f965718fa59a46158b6f120e243416c97e12b1630ccbf18c851922325c87190d527ce4fa482491d916f640146858d291656519c65a94bb30aa6572cafcb2b28cd45ceca888fd03de2434c38890911be45cac38c9072efe50d4ca79870a2e731f4ca88ba3154623f49508b151ebe60d47b48b6525fe595c9f38b6f120e243416c97e12b16539482490d516f632448028d0b121234a461f990523b232d48b98cb5120e654448682d90796324463e8ba3154623f49508b151ebe60d47b48b6525fe595c9f38b6f2fc2562ca729049320a476416390051a1634a447f81530296053c7ba9943229a62eccaf995102a623f49509954b2bf33e4a4291e323723fe487090a31a42560ca5d92cb32be32928b9d2fd22e64e3ccb08904a2e733e4a4291e323723fe487090a31a42560ca5d92cb238a328c652946b192e0ae49908c8528b655f4b1e8b2b28cd4e6e43d938f120e0b1cca1914d1dca434c9cd8f4d1b561fc43fb87e511724a74ab18677112a56e48b9596191fe1584bc985910b1a50dcc8e595f8c5657f4c99595da752656eb309959a3c654bacabd66123d1655647f887b0ac24f02c29cd0b121a34846918d191a364c2c687834930a564de67c9936b0ab31f4483947d2df2328c652946b24020ae4c2a8f6a9f8b3f147d456e587965b926e7c90d07ba3b2c7ce8dcf1fce538c99497c2aa2b3afc02a9514b2a70e4c86c5939ac5264e2ca8c8e5121162debbf89071eea62daca7c14b2efe241ca1a8f75316a4f92c16c8fd1da219ecc16594d893654f2c2bd30530ad5046c4582b1282147ae34191eab2973424bc25949ac3a4b0aa22cf1b2fe540be67c890b192e438ca5d902f2b0633f48f3947d237232947fc878325ef438497b9444b28f5aa4a1c52e5a3724b92ca2d0e11ff14d461239350b287241c1639894b28362bca114ee79ebe3c6c773593f91fa0174483807901ce402c6e38f30b267242c15099331b555e16c578c3323b23124a4291e323723fe487090a31a42560ca5d92cb238a329464b87832f094ba6896811325d164f6485821f07960a1412a8df69edb242c48383cb058e087c8a698bb049e092c12890bf1bee469c07480531eda44940d09110b277348467e91bb2c523fe4c9ccf4121c164de67e902eb26b241c03c82bf201564ce765843d1f3a525a974cebf05725042c79d1d525965214c79552fa37247a669092e5a5ca3fe2a79c8ff29e6156c8f4952ea56346e4a5d92b11ff160fea2290e0a5cb428c87052b1a5624382817ccf91216627c99390a321c23fe481796f1a3ce50848028d08b11f33f4c4f51e5987e241486391d0b0af615c7605487a5823e1c8d289af290e1d82c4ec8ff21d6629cc4e4fc999523f22903d2071a3d4b8e97191e4a2874b8c6895421a8424792c4fd4211a25438e64e8caea3b3326c8ec51c5993632ba7aacf55238947068e091c4a38f3d548e351b99a9646e28ddcd4b237543866a590e0a1f33b9487c5833815e60caa2cd45912014ee62c893b8aa37546c8715001a002627aab9d5731d7936be6d79142b23f1ad4c8f53f9a7f22402ba7c13d2e9d632ec658900b17762ec483562f9ebe58bab71c62b2dc56286c508900b0af615c47f586db0da2402bccc2d72f315d5ec439756a15b3d94856555d8aba557289ad13512154eee7b293baaed3050cbb4576b9c365daabbfcd932efd62cec5999049ecb3d847b250e3a1c6623c8d296f0ad875b0c47f4db3a65236cc97253a791224e9a937c87f24dd599ebe196671d814b266a590d516f63d548e28f692fca472c8e890492592432cab8983f16ca2dba947c6a7251e3b02b67d4632d9e4ba28c1c555230564c647e80e900a65032a9cc89521815b2e48683932d954a3e7ca928eb1f3233cc7c5655892a52526ebcdd723293b9e7739654a29f453c48359258d063a14c929538a6eb49d49ba5311a092475aaa1c4e721f5453e8a7954326214fe609d811927f164be3d88908b14f43ac2d598a6a5f330ac97c592da7ae3212c95cb2b28cd64a697892bcb24f64647604fc7920a1eec7e3515b920a1eec8ad59258f622422c91d2b71ca239d47605885b10a2412c90c47d1e995d9e467923b2ecd647e3d8867d0de93b761ec81f91db940360cc8f9aa80b51e4a2e940520196476a1c929f1d79450e8a18f9b1dde42cc9d65509918a5422c8dc05d02aa0924b5d591991fe10f49494fa9921a484c7d48ebab22f36acaba5915a0525dbac89c5e70bd21d72c4fd89f222d644671f9112b21f014c7f55557aaae242aa86c1b1220960fe5bd90d5307d5ea61ed97a8ae735ce429a950ca3b724148638c3f2ae2449c685890b200a33e46a58c332fc6564c8ed90d119224b22ba0d46925aa5d02c86d0192b194d0602b9340b21712fc2c794a6aa0321fca9d5335a8f251747939334acd330ac4828c3f218e400aa9dc7972a754be661997e2a413242c90489070cd622f43cb88791c925a4c97c555d8ad65572b6bc6c722194ee643f93b92dad549e98695372a4d54561459514ab274734ac99668b1ef2ae429e8ab6ab0f2decb1896512b0e) (ReplayFast.packedGroup 6 0x63e4c9b4dc191fa039c6e08f38b26365445d18aa311fa4a8458a8f5f014a07bc1fa8b6516de562c6198c41189260d47b492ff2cae62bc8e38f6727d241248ec88cf1a523bacb288c85192e438ca5d8ee931f240bcc9b8d0928fa40149559731329664c271fce3f2e1d541647f887f07ea241c1e593a72a0a52e48558f4f042e620ca0357f19e6a30acca88ba3154623f49508b151ebe02940f7995d121223fc0a983f516ca2dbcac58c33306a3da497f965718fa62bc4678e7300ba471c7b393e92092241c0a7814b1eea0f2c69497f1215606cc7a79493042e32d4a038dcb19224764c418c411892656cca888fd03de4a84483890932ba3cd40a988ff10fe1abc0a7814b1eea39cc02e80a51a520fd45d18aa3162a3d7cc1a8f6916ca4bfcb2b8c7d238e30ac7b393e920922dbcac593872fe242ac7a781b329260f2c10b9407310632446e58cb5119e237446d8ecf1b425cbcc0d9645329655d4ca6848f28721e2c3c793a1086e1b5ca309232b2b73bacb288c85192e438ca5d8ee931f264dc817947d1a123294955976d200a5cc4770994b0ea664c2c7cd95111fa4a8447f887f0ac24f02ca5cc4117462c547af98351ed223fc43f86af07ea2d9497f965716de562cc5790d516f6471c7b393e92092237446d8d2932962d94c7c995ab29721bcb36881319f2652ac7cc81b1a1165363b39575234a6532c41c0a5310663e4135826f242d620e34187b1119e23fc9c388dd11b621fc357981b1c821d7ca1c878b0f1e123c9d09882b03723fc3c08dab0ef240d4c0d57f190fe30ac48383cb18fa23f4b82964b2a0a524c6848c41228e01dc648900b23020be4bf88cf9196a5e12739cc7d154660d4ca888fd25422c547af8f69238e2e8c79a8c2b1ece02940f7995d121223fc43f86af02a60fd45b292ff2cae4fa482488dd11b6241c0a7814b1eea0f2c69489052d4a59a44488e65274e1bec67c94b91ce639748eb8c332fc632148e98c9123be325c7a19937196a51f279ac90932a223f40528f351ec6239c82e4f63b2a223f40f780a51e6a3e847b1994f2efe017448389091f6a0a5c7a788e728613ed6483821f058e0f2c47e80a5229a62d4c5d91e1270a37fc7908f39059e3ed4b4091f107d13cd648489bb120e0f2c7b1977f02963dd4c5b82e51212239cad0890911ce237446d8f6332a223f495088ff120e657410f81532efe052c7ba82c7229a62ecc5a91e1316e3b24172823d242e4b1479a8c4118fa2e8c5518b151ebe60d47b48b6525fe595c5b7958b28024ecc86a8b7b2f224c8465a8c91329e342402e81ef014a656c81b993d23de0b3c1cb8fd6b2b723fc43f9835162a3d7c7b48ba330024bfcb2b96152092476469488891ce62cac9659467297658f4774957d2c62321464b902f28fa41bccad4f3591a623f402e80a50f621ae4448826f2a7a3cd424d9409308a21fcbbc878f2e0d653e48381ef329e50d4bdc98b69ec7241c163995d07962424ca888fd03de029448298850d7222447fb8f630e5e0a5c14c93e52e2a3e827b1cf6332ba2424c428ff7120e087c16383cb32a223f495088ff03de02948a698b53176503c48287b111221ae434197c3310a3fdc1e58153029e40dc8f094931e6a38148f781a92e09503e7d093851e72126c9c78909120a1ec4cae88910d721a0cbe198851fee241c10f82c70796654447e92a111fe07bc0529387119e5c54c2295752fd650e46d590b51d86388cbde961d2926525a79ac8d311fa07bc0528f35281e03a424d875f317236aa8f7cdff043e0f2c47e80a52d020f9c8f78fb5259e3cc46fc80e901d637dea628df69ec7242448287b132ba224435c86832f865a94c428ff7120e0b1c1e5995111fa4a8447f81ef014a3d8c397829705324f94b8a8fa09ec70b641e588fd014a464c46983dd07b20c541ea8f631dc662b27b1c2d911221ae41e588fd206e55e4440837306ee558c46d88dd2e0a3d8c40a95b92156547ab8ac9050d061ec447e88cf20da5034c98985901ce02f47678f011d7d45ce6518ca5056a0af496f595db2ba239c484595d9212237c47e890d32a20294483995d1dba0e4c02e81ef22e60b64694971518824bf4b8a8c41120e654448682d90796324463e8aa311fa4a8458a8f5f306a45cc61597e132ba23fc43f89090d5e34a40a9814b029e3dd4baa8ec9042e32d4315843f0f3a50dc9a99899292e49c419d90eb2ce64b2297ed2fd249650c40ec81b1196a50441d58f751df250cca3882cd254a3f9c13380c92d755046615995117462a8c47e92a1162a3d7c5b28b6f120e243416c97e12b1630cc6248c9118fa4f9cc1a8f6925fe595c9f49049315e47645bd8edd21aa4014685903b2b765204b288c85192e438ca5d8ee923c646e47fc90e121463484b30947d194651acb7c94112afa64acb1e56f998564f5c6428c9721c652ec77491e323723fe487090a31a425984a3e96f9194a51acc359200ae2b23f44869951014a657476e839305b207bcb8a92fd249650c40ec8f8f07563be498b4f8fb2a223f4b8a890725fa0f2c950917311fe21fcb938908a62f50cca3882cd04de4c5ab93c0cb2e4d5c5648487b1120e654448682d92fc20f2c47e80a532ba0e4c02e92a111fe45cc43f86af0296053c7ba97552c9652346cd94db042e08a4855826b280e4144a9e8f3509363ed4074808d1f3a)))) (q (q (ReplayFast.packedGroup 6 0x2a8cbf18c85192e438ca5d95831a4246ecc0590e11e8258a467e98551656519a79acf75297d4396b1090e49bff478c958d2cb2561591e90997e0afe35fc447389089b8f371cb2357f1b2a223f495080a503de23fcbf8890b10f615846ff995111fa4a840f78f3511fe5fc4485887b0ac22424357944b32a223f495088ff2fe2242c43d856102a64f02a25d431036206cca1b879d289642d4764986324a937fe7d08153278164b6abe992d2f25657647f887b0ac23844a1b944b0b226472bc9cc911a16325c87194bb2b06479cc2992e49e6b2414ca888fd254223fcbf8890b12123cd42c8858d286e647279ad95111fa4a8447f97f1121607bc0528f351f424e3c2b097929e6b654447e92a102a623fcbf8890b10f615849e057f19212237cbf84df7843e0f2c6d582bd1d9637dabf8c90932a223f405297f11e6a239c82e4f3598fa2a8cc1a995111fa4a8458a8f5f1ed2471c5d18f3518563d9c0f780a52fe23e845b292ff2cae4fa48248b6f11fe2424357995d120e0f2c6948b7b2b164354c578c331bfe1cbc14b8cb519224764b8a98f911fa654405281ef1212241c1e5995d1e6a1abcbf88fa11bfe1cbcb8a805d192232d46158ba315464a8458a8f5f306a3da45b292ff2cae31f45b7958b315e233c86a8b7b238e3d9c9f4904911fe0a6c14e8dbb3262164459594671e7231048ec8c2b186634a45d18da11b4a5cbcc3696452c7a239c68497269e733ce4780994d0d0250dc85a5931b2a223f405281ef1212241c1e5995d1e6a5fc47d088cf1bfe1cbc357971500ba36ec6488cb5052e30ac63e83f528623d3c76199311212654447e92a111fe3cd443f86af32ba237446d80a503de241c1e597f11f42233c6ff872f2e2a01746dd8c91196a30ac63e8aa31d9e36846d2972f329564c6c988da71e7163e665192cb29763ba4c7c88fd00ba233c0f780a51f421a0ca04940d093602fc47392cf286209acb5d8f4eb1f3310462498f90b222caca3395852a0a321464b947d11ce23fc9c399370f96488cc9b58f9b2a22e8c55188fd25422c547af8b6516de562c6198c41189260d47b492ff2cae62bc96591c71ece4fa482491d929763ba486a8b7b07ea2cacc7c972f1a522e8c595985128ce538cb1e966d2afa425cc9b58f9b1f2325ca828c84b1f334a4c7c4dc785620adc48c4dc1a402438490290a319fe450c6905585a5964764a5d8ee91a522e8c6d08da52e5e61b4b22963d11ce3424abe91e32c6246e46428ff9192e4384a3e9584aa0b58c4b28957d30ce59cab93d57d2df136ee4838e4128120ae415f849b21fe36eab8ac8cf120a621434188911fee5c526ffc8fd32a24a84cae88ff12121abc48383cb1bfe5c9ca0390290b224e1c43294372ae55c9e551995111fa4a8458a88ff1bfe2caca33890932ba4e1c2c8943903de3cd405297f11f425c9c02e9505188230ac5d18f5f306a3da45b292ff2cae31f45b7958b315e471c7b393e9209232448ec8c3321aa2dec9258907079634a46e0821d1e7236846d2972f30da5914b1e8d092afa32d447396f89e73233c47e8f81305a3c8479c940d234a126c6e386810ec63afcb0587831d964fea6e0c8fd00ba233c0ec890703de02946e093851e423ce4a0691a5059e0b3424d867b0d021d8cb05878305720af477089191d820e0c76596ee9bff654447e81ef25422424cae8f35014a5fc47d0972700ba233c47f887f0d5e241c1e583f511b62374a1890ab1bfe3a1c814900b120e3a1c10e890932a223f495088ff32ba4e1c6ff8ec328725fc40f78f3510fe5c9c65a88dd11b602947d0805d2a0a32444678c2b18fa2a8c14f993f32624c847678da13295402e80588fd32a207bc05280c51f41402e805940b018e030436e94b71e423ce4b66826909365c342fe594bb0365914ca5994c9d0f2424ca888fd254223fccae93871bfe3b0ca1c97f103de3cd4b938907196a02947d0805d2a0a32444678c2b079631f455194071b824e14c98940d1b425cbcb22994a9bff6544bf888fd03de657448492a111fe3cd443f83f528625c9c48381b3196a42ac46e88db014a3e8402e95051922233c0ec924b18560f2c63e8aa31e9e478410b94071b824e146ff8f211e720b3c166849b1d0e246477094753036652caba5505919e23fc9c38907079623f4052868331da54142c890b510ca50e4a0693ab27095416c7688ff10fe4e9ca828ec320595c9eca888fd03de0294bf88fa1254223fc79a887f120e0f2c484972712095c56b8a80c128195fc647e89070296053c1fa8f752fe24684b4c57f1920e6544cae890911fa4a8447f8f3507ea5fc43cf90b91e6a30acca88ba3154623f49508b151ebe02940f7995d121223fc43f86af02a60fd45b28b6f2b1630cc0a7890702963dd4739805d2a0a310462498351ed24bfcb2b8c7d315e471c7b393e9209232448ec8cb5270e237446d83cb1a52501c775995111fa07bc950890932ba3cd40a9814f120e052c7ba8e7300ba541464897f1196a1e7c49b88cf11fe4e1c43f86af11ba236c61583cb18fa02945518ecf1b423694b97981b2c8a652cca695752872123c9d084371d8238fc9594eeb9b823bacc98965128721e3c64284372466325c95990e31c6252ecc538ee931f142e69c3814f02963dd443f86af079640a410b90b927ca3d3ca1c8ec529724ffca4a58f9a8fa) (ReplayFast.packedGroup 6 0x2422b6dc90b0ac222f447f96db12125dacaf49922a82f24347ce94171fce37c489b5609920a654447e92a1014a07bc70d92c702a23e849c790ab121a5fc447f96091216158445e9486a16f4394a80548791fe5b6caf499232ed62422c91c8ff216a21ecc915609b2a223f40f780a502a23e849c792c7036642ac17483871f265fc495088ff21ca1a9c43f92692c12385cc1290dd0c1603bc8409197290e15547be87350e6e42dab04d53b1211386ebf890d11922243470d890b200a33e46948d0b1546654447e92a1162a3d7c9f38ba3306a3da405281ef16ca4bfcb2b91e516de30fc48288ff2c123fc4a18958b21565004b8391d52566406c7af98351ed22d9497f9657187e2dbcac5940116f643548688c91120a551cc978cb52a6a52148f191b91ff243848518d212b0652ec9658dcf25f2516cabe8483287a5f9c2698f572a6e58f45959466a5675fc48688c91120a2a8cca888fd25422c547af93e7174660d47b480a503de2d9497f965723ca2dbcb048ff12b1630fca00970723aa243470d890b200a33e46948d0b25662414ca888fd254202940f78e1b2c1250c448497f11216243481590ab1f4223fc81d88d32dca5fc4482995111fa40ac95090ab0e7a3dfab72d31b25ae54041638f7f0ee60314b7252b398f6641496591df23c646e47fc90e121463484ac18cb52975373e86391cc9eff1c6c48296a1092a23fcb7d867d216a21fc7bf5609afe24344648890d1c36242c8028cf91a52342c551995111fa4a8458a8f5f27ce2e8cc1a8f6916ca4bfcb2b91e516de30fc482814b029e58249de958b28025c1c8ea8dcf1eea32d463d9485320a37fa6e7d7f132a22e8c55188fd25422c547af98351ed202945b292ff2cae34a470d960923322dbc9de958b1212053c7a790ab02a64344648890d1216401467c8d0b1b9e65445d18aa311fa4a8458a8f5f306a3da45b292ff2cae34a470d960916de4ef4ac597f121a23244486890b200a33e468592b32fe2243470d890b05b2654447e92a1014a58248cc89090e364204482902b029e3d3c855815311fe1cf4b50887f092a241447f862b1ce94ace63d99052596477c8f191b91ff243848518d212b0632d4a5d4dcf9b9e23fc482902b121a242c16c903b0796085c46992b31102455c24191a70c56403a959c9050e3623fc31594371ce9373e63d99052596477c8f191b91ff243848518d212b0632d4a5d5707a18e449a73ac7b11d9223fc73a92c126fe12f4b834f7f91fe18ac24a89050f6223fc73a92c126fe12f4b835609b2a2053c0a581532fe24344648890d1c36242c80282d919f234a46858aa311fa4a8458a8f5f27ce2e8cc1a8f69014a07bc5b292ff2cae47945b7890511fe4e3c0ec81d3037e58247ba8909196a31ec35c976b0f6241248ea948523c646e47fc90e121463484ac194bb25966414ac583dd1efe120cbf3943711b6458c80784db09a612f446e876f0ed615542ad8f571d7a40d46e7867d25662144a8d5609a1aa4344648890d200a0b646858b151ebe60d47b492ff2cae2dbc61f890511fe592cadd8f8d2ad23f6c1e58b7b2b160f6463d9481209264148ea92cb23be478c8dc8ff921c2428c690958329763d0c65b8c972ed61c6c6429651189230d4abe887f2c12615c59e995f2c79386eca897f111fa4a84c2188feaffb5e4ca3e8cf72cc24014cac5957a37251f4cab58e3a43a638c94e57f19212237cbf85173b0aa33f2bf8d7f132a223f405281ef02a23e849c792a111fe45cc43f97fd1c2e386c803886d30ad5ff6bfe99512fe2054447e81ef014a0fcc7f889071f263e8496381b322e6233c873805d28ae2424855982d0e5e0a5ca1380bf28fe503424d867b2d1960b6ca891732e2a23f495088ff2ffa5fc40a881ef014a0fcc7f8838b258e06cc7c990e7120e3e84c16890b270e21fc16f92511ba60f2c467805d28ae242485581d9271e492c7de988b257a0b7c46783f3265219ec3409217253a5c2c2fe8ec32ca94af68bd92bd2d7e3bdc48388fd014a437c21b94272872085c9c2940c9def3bdc94e96abad563b0295ec86910c245c2b8ac8fd014a0b340769470b05b5fc4ca883f302a245cc47e92a111fe21ec05292c703de0174bfe890921563e847f888cf11fe158447e9457271e511c39684950bfa60b4c8c9006b05b1f2c46788fd014a4a74c16986d293d511eb6490b5288d45cebfe91731216241434197f132a223f4052890703de0fcc96389090f62054446798ed0d5e0f2c7d092a111fe4e1c448887f2e2a5f0cc438729287242d47618e232e8e3d3c95e8217091e645ec8b94069c7338e4c885173affa5fc48b988fca72f45b47319530a88f2214a6e94a1086e5d828b9c90532a202940f7890902a263b47d092a111fe4e1c43d890511221a0cb649761216a388ca6e57e3a00a60fabfed7f1121a0ba41c38d0b18fa2a8cca888fd25422c547af98351ed205441f997fd014a4b1c7b793e71cba539482481ef1fe243544838f93036624245bd8fa116ca23fc5d197e332a223f495097f111fe21ec436995111fa4a8447f856127815f8e4858cf9200a43946488cb5185662bc61991d9290a478cbf190e71dba49448b992cb2976560c69091bb301643847a0962919fa51f464b8c850186032470894370f3a511ca38991b20524e5c79a57e3921a40146858c7d162a)) (q (ReplayFast.packedGroup 6 0x5b3439c8f02a4df237446d88cf0d5e23fc43f871b11fa029493794f3329a51c433d80ef1ead49a6b6588cf32a2386c48488fd254223fcb8a887f0d5e054c46e88db2fe2583438d80a5271e49bca79994d28e219ec0778f5724d25d1c21b960a9e3b22f43e5866b24ce4a0478e5715b2a223f495088ff10fe386cb8a995111fa4a8405281ef1f4250c4bbf8f4f11fe242446e88db28fe3b24a1b90b4ae2b23f4ca892a111fe21fcb6588cf2e2a3424c738cf91216386c47e99512efe052c65a815102a624244dd88dd11b6237c86b8ba315464a8458a8f5f306a3da405281ef16ca4bfcb2b8b6f2fe21c6c9f390d119220174c9296cb32a223f495088ff270e05440a989092fe21c6cc769771205a12f4a94592598825854a3f93bd2332562c0d98f4f28023ec4a498215224e4754a428f8129764b2c5518b151ebe60d47b492ff2cae2dbcac594010296054c86b871b11fe432c63d8f75258a18aca79994c9f0334a447e958323ce46e47fc90e12146348468c8d1b069e0d447c0940d324a2034437547fb2a223f495080a52d96233c70d97f112121c6c9c780c329e651c647e81ef28e251fc8d296e0ae2b23f4ca889091376237446d92a12d9623fc467887f32a223f495080a51c36054cbf889090e365b2c47f8fa70c5653ca7d3c15302a23e9cca6881310dd639e47e995125425fc4c2188fe9f4f205c40d994ca18323fc86086251f4e4442b65c3f52d96654448486af11fa4a8447f887f2fe2639cca888fd014a386c4868edd2fe2434464892a111fe5b2c43f8aa3306a2c547af8f6917462d94c0092ff2cae30ac9f48b6f1a165c540f782d9200a3fc4486900505b2654447e80a51c365fc48688c91254223fcb658aa3306a2c547af8f6917462d94c0092ff2cae30ac9f48b6f0726342c02e815102a6052c0a78d292262562c61991a930d24754484945311be33e4a9f99511c36242446d88dd28a633e446f96cb0d5e5fc48688c91154660d447e92a1162a3d7c7b48ba316ca600497f965718564fa45b7814f029644c4ac58c33235261a48ea81511a52054c486900511fe21fc6858cb5290a478c8dc8ff921c2428c690958329764b2cc7d8c7b324642ac241862b2d666104937873f231154fe6208c49196a52148f191b91ff243848518d212b0652ec96598b32b2631ecb2883cb1eea315462b975529b6085c12f862b2a7e51c419d932e9fe3492c7d08ff128624e3c0ec958b215606c40d99269254a30cc8d4986923aa24243cb86af11be236c46e8cb524a21c6c3d895011c2e1dc496096fb11a63d6a928cc41189249447a7919719f252148f18f1f2ca2473496594bb2b0634848dd8ff921c2428c694886710da439c9ce991b1c02437cc3d86d4b1cf242cc7387d310c619ac45e887f0f2e236c46e984723fa563cb66960b2e013c7e48682d91e3e59ccc458ef8a32f1584c2396cd232d494648688fd1dba4a9480282d921a232446858ec904523f9c46983d531165204b2891cd259652ec77491e324a21c6c357879711fe21fcafa909d214a611c747994ca4a333e4ac18d2123763fe487090a31a52439c9285453afe2654447e92a1308623fa898c90d05b20e4c89894531f89559e6949792ad97242446e88db11be0fd4bf888fd32a24a8447f96cb3086242ab65d7f111fa386cca892a111fe5b2cc2199511c36243416c97f111fa242438d8edd2efe4a84b8a88ff03de0294a1881cb301a054c0a581d903a64a94c91887f29e6559c81484832db654fab65c90d05b223f476e977f07265c5402e81ef014a3d3cb658229233e03a41428041075644947f3918b033e0cdc0be92df1f415b2e48682d911fa3b74bbf83932e2a07bc0528f4f0452467c1d583a92d963f9c8c580e7066e0cd4a3f92df1b8a3e840be911d254a531476d56db9fb6458ac91c3cb1eea592a70dc3f51c35427647f8561117a4274c91522f8d061ec49175925902620246848d1b255d386e70d995111fa02940f797f1254223fcc928151258e3e84855938f2c36233c482868312121c6c44886b930b1649670d89050d065fc4ca888fd254202940f788ff112264944828e1b1122654447e92a111fe5b6cca8814f02a6241470d88912fe223f495088ff03de0294b04901b1212621435c87b11fee5a946f6980d10fe5834a9488db11ba38a4a798e472ef15b6e48587cb2b2a2422c92cfa128624e3c85588cf270e6494b0d96db1211586e304961a9c8f391c7cf4ded920a1a0c3d897c3203623f40528f4f1bda37ac46796fb258250343b98ecf1f021bfc89f833932915826ca88153120a386cbf888fd254202940f788ff2c12386cca888fd25425fc44678905215623fc448902b0d062424c4296a52ed61c6c7199859253a156c3159196ac136034bc1887f12121c6c46d88dd29e63902b6dc71b30b1386e70d88df1211386ebf8995111fa07bc0528e1b02a23e849c792c72156241495088ff2db62414ca888fd254202940f78e1b258e5fc40a896091fb20eac80d8ff11f424e3c0d990ab121a0ba41c38f9311fe4394353887f24d237c4ca888fd25425fc405292c7215607bc0a88fa1271e49a47c981b311fe57d485b89089be337c486e88b71176241447e81ef014a3b343b898250c1603bc7259197119a469ca0b80531e424694836932928323bbca668e7b1fc610fc9454df1a16e) (q (ReplayFast.packedGroup 6 0x31f48889153282a48347fb94e6a48f6544bf88fa124d2534c85588df121a125c35c8907058e386cc43862b25b34f1c27598b49c37241c1e581a92156453481d948d1f064bec94e8dab1c354e6e648890532a22e8caa38aa1306a2c547af81a9307243547b497f91ede479461f8e5d28025c1c63e98b323b22d945bd90ab1212237c65a97f1271e4e6c67b948525b22caca33929f190a5e4c4368d28a5b32414ca8954718fa4e6c67b938f036242ac484887b0ac21ae448397f125b2537495b924725ae621c7ba8ec309d662d296bd95125b24e6c67b938f215621ec2b097f1092e241448486b9120e0b1c63e9547282a4b5c261872d29ae43e4433885d20023a4ca3652d7b2a25fc4aa38c7d12124e3c9cd8cf725b2158443d921725ae50540d981b11f0a60a4a6e89052156125c3dd8e492c42509c7fb84b709ca43ca94fc591187e516cabe963d253e2cf2923c90d05d25052b10cec92c42553aa0ac87b0ac24adc648890517462a84c1a8b151ebe06a4c1c90d51ed25fe47b791e5187e3974a0097073166476465a948516ca2dec46f8d0b1a525e4c642945b2afa34a464888db11ba2cacc539467259658f4a5d9415255d4b5e67b938f19222414ca88ba32a8e2a84c1a8b151ebe06a4c1c8f692ff23dbc8f28c3f1cba5004b838c7d316647640d981b121562434bf8849712121ae44838ec308963d3c96b82132a9e34a47ed8387048652fc1b19329248d4e6e9c781b121562434bf889051212551c3dd82d920a63b0c9cd991308f23f72c89c58d28721ae472490b52ede5fa433e87f71d62644c9a1929ca73724340d8921703660b64aa697f1120a4e3c48490531d8642ac43d85610d72537495b939b310e13acc5a5217920a06cc0d890ab12122434bf88497120e054c0a793e51eea484c3159216a4d31eec262844b2e99454e0d990ab1e9e484c90b56219fb63db672896b6a5af4e3c95b81b32156237c4868497120a32447a792132a9e3f6c96b8e5121d64efc7b65247a48e456ab9ad58320de6562aa3d7f12a8e581cca892a111fe2414484995da3d64e1ca1c554787ea551a6fbc2b51bed4e9639693a4aa8f5fc4adb9546ac9b4e34b264dffac465a7c6ff58b59fba3d34724929d2fd25f042f58fc2aa8f551c485995103de0294c5a89091f424a84cae8904aa8f654495080a503de62d4a18890921563e849c78907058e2414aa396cb121a23fcbf887bb0796087c9378ec32e2a621cb9a8fdd21a6588443f88feac43588485a867d20da03148a9885b24d15886ca881ef316a50c448490ab2fe2241405289072a8e3e8448683cb25425b2c937938f1d865c54c4397351fba087c16388ff0f76588403c8ef322a613bc15f910f20da15547fa5621b2a207bcc5a94312fe24a8448680a5120a241caa38fa1271e42ac48496212d960b649378ec300ae5c54c43821f07963bcc277949724163e72934d7c31b55482eb6a9060ae2b241c1e582d9092e0b1c47f8905229a650c9c099331dca5fac7ee8ebd0aaa21fcb8a526f920e3dd40629942aa9b0e1c7c2954cac43243416c995103de62d4a188909215602947d0938f120a551cb6592a111fe5fc42b090531d86588402b926f0b1a50e4b9a8fdd201e42d472487f7241549beca892a111fe21ec2b0890d121242ac0f780a51f424e3cbf889050f764b649e392b72736621c9378677253a13ac7a6526f91b62374c13906d118a418498290670eee1dd4760573589da3bca94fc8ff0b1a50e443d8561120a1eec94f991d32325a3c9c697350da2216c88997b12fe964ce48383cb092e650c9c08ee52fd664ca829c8ff10f6158448383cb092e42ac7ba8f4f32863b24aa78ee532673f7485a58b5b2a207bcb658907029e3dd40a980a5121a4a8447f98b5121621ecc9982ed12f63d3c82981cb292213aca6e5933b2a22424c5a890b254223fc43d81ef2d96241c0a78f7502a6029448697f13266241c47f84971eea24148558f4f0c56485ac99c1cb302253742759490a42f23fc43d8561120e4f1caa784eb1eed553e48382132a9e501c9c08ee52e293db668592cb23be478c8dc8ff921c2428c6909583196a52eac5ad9511212243495088ff10fe62d4ca892a111fe21fc0a98561278162d646f995103de5b2c483814f1eea0b641e59381316a4f944848153254223fcb2590ab0c56650c7728907058e45341e598bb05b25fc424b9951254223fc7b690d3242e64cc9949574ae2b23fc95b918521a636ac94e8e1b8cee55d2b65c14b036250c2bf8c3f52fe25b2cca88e1b11fa4a840f780a512125c5493788fd32a249a49de995111fa0294934919921565c546158ba315464a8458a8f5f306a3da45b292ff2cae5fc4b658e1b1212054c47f887f0d5e236c46e8f1d119e23fc9c386af0f2e21fc38d98ed1c8248bca9d969b0ab610dc7fd90c09e3b3104ab888cf11be1c6c3cb8f1d16de4344648958b186631249f388ff2b26594462a8c5731fa38849248713090618acb6195fd29f239fc7ab53e7996a4b2ca5d8cf921a232445518b151ebe23f4ca893e7174660d47b492ff2cae4fa4ab88b6f2b1630ccc3491d5290a05440a988ff2a061c6c02e81ef014a3e046848fa70c5653ca937cfa128624e3c85588ff2c36233c357879710fe583438d88db11ba49bc85a847b251212543c6982b2a463e7ca7b908324c6) (ReplayFast.packedGroup 6 0x3e82925c90d1216654416c924b120a551c0d490ab120e0f2cbf8849712120b1c3dd948d3176453498e890b215624349c79714a63b3e84a6981f125f637dc3b1872b1c3556ee685890d242e242c8028cf9196a324448299511746551c5509835162a3d7c0d498391ed25fe47b791e5187e3974a00970718fa62cc8ec948523c606cc0d890ab120e0f2cbf88909058e05440a781bf27ca34a47ba8ec92e463b949d295bb2d062412addcebd0aaa5dcc48382c71216453448682d9043e0f2c8028cf91a16241446e8497192246e481d95bb1ff20f6487090a31a42560ca5d92cb194a1e043bc82b5263a3b4c95a862b2a9d485e48697f1092e2424483890532a2485c09e81d52ace42ac85881cd015602a493492132c165d94bf55567a42e01140ea813d10f6158448697f1092e241448486b9120e0b1caa387bb2ace06c40d995bd0b2216342cb85930b2a50e491a94df015640849098f751d92219442d9933216a637c7ee90f9303240047ed8e9325a641eaaded0d52a8e2a84c1a9951242e0754bf78b7b1eaa04f4984890911be32d448697f1120a125c48382c718fa1eec61f8c91174606c40d98b65237e5f94b2b91c923ca4124ade94df038202ac8108b2b1eea484c76482132fe65ccc72e8d2931664764c1b80b7328560de67b9485306e43d4bcb80b71d1639248c08fc31fb6179472f55bd98fa654490b81d52fde551c550983516ca46fcbf290d516f63d545d196572392479482481b30362241caa08045027a4c2448488df10f632d4685890d2fe2241446e8497058e30fc64892ed2b7a534c0f8926922a63b949d28e491be633dc8a7890524d24e94724887b121a237424b86b905d241e4ab188db262a5d647a690410c4a404a8a7d733229e34a4ab1829d1656236c65197f323aa3974a4298b3259652ecac191e723724c547fc975921c23d348518625280a34828a7d9512fe22414484921725da49a4aa38907058e0754022813d29a6454c77293a51c9207c40d981b110f6158448688dd0d725ccc83c956311b6538c315995103aa5fbc4839541027a5fc424b82c7201e3d3484092cd275a3b548a798e129cd559eca881d52fde04f446f97f1092e1eec85881cd29be02ac05490b324d2484c9bb97652d7a4104ab3872d0e5e4a74724981123b941ee760937920f548d62c8858d2872158448288dd092e1ae43dd94d322a63b949d2900f1e9a434c85a8e49116a22e430586070cfa48d483e8ec1111611249518f2722c143d6685890d192243d49bb8ff720c206546ff5837ad06241298ac4b72f4937ceca897f1120a242490b92ed24d2551c48382c703aa011409e94d322a63b949d28e4900f206cc0d888df10f6243416c837b2a9a558ca718e1b075664747e18eef1be64c54c1b4e1b892e1eec70d84b726ed485e48488df121a5fc424b89072a8e24143dd9951242e3a44a6f80ab127e02a4b2392132eca5fb474880ab1212243448380a92fe2125c482921724265d94bf585c30b823a2abf6d7ed0b223b8c2c681cd28724a7abf6c907242e2434ca88e91015602a490997651212237cb2394df2fe2125caa389050f765fb4c438f75287642ccb6557edb2a25fc448287bb2a8e241c24b890d1212237c90b8e9129be02ac054964724265d94ab3893f10f61584c0897ed32a25fc448287bb2a8e241c24b890d1212237c90b8e9129be02ac054964724265d94ab393e50c563ddabf6c1cd216649a4820963728764a7439697ecaacf0f2cc91964b2d96621c94fd0b328753a4690b9547154260d458a8f5f1ed2242443d85612fe2125c63e8907120a1eec61f8c9132a22e8c8cc938f16ca4bfcc008b6f2cae47948248e910b223b8ca8e858d165650c4c398b7b2b16519cc5991d920a64a7c2e1991ca53f16342c8943911be32d4486849721aa24143dd8c91253e559a748d951242e2424bf88905120e3a442e185c129220a5c14c93e5286249a4c8e5491a42e65448cc887b29ba2434c0884eb2921414e878929122253a4690b995123324e3c43d8561256e5374484890d2fe2241435c89071d22621c14b829927ca50c493484eb3169559e6428c9721c652ec77496bd2eca0b641748cf72acd5af6b5e90409d23237c24b89050d721eecc08964b1d620f2c94e867723ba48c43ea97651d224e2ca1c844b22b5485e48497f1215606c490b90211d92414c85a84791fb9414e482954720a6242490b890d0362408417690ab2fe2125c3dd862b1eed517e24b89050f7617cca2f875f1fee43cc8ad8e3d1cae3c1a7bbc90704260a5c43d8561058e4f1c95b954f1fb63ddc83a8ee5253a452c33b91dd0efa1f54aba906d0bd23894a1c5053921a06c490b902105da242405589052fe218ac8295217a42e65440d890ab121a5fc44828909120e0b1caa3939b1f42534c93492470b1a505467b92d91eea00ec8a98ee5274a3924bb787f72be55056ca897f1120a2424923886d1a52551c5508b151656519c6488ba3306a3d7c0d4983921aa3da4bfc8f6f23ca30fc72e94012e0e31f4c5991d916ca2dec85588df196a52143159793253e32128a9c0cd096e1494b0152d985b264ca923d9512fe22414484921727363e8493494d32a8e42ac43d8561092e1ae43dd96370c56491cc4392d8a48f2414484921727365fc43dd8561092e534c43d95472c6e491c67b9951121a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42a4b679329210a53b42b39412aa6b21fca9a86250b36416a940c6a7117a21e433592671c924a0473c9084aca72414aa398b511fe21fc484879732a21a9c38d944111ba236c1fa890d2fe21eecb2996af12160b64bc088ff2fe22414aa38909316a594cb57890b121a0b64855871b0c5654d2bc0d199271e54d42e097810cfa41b4a76886529e55abe38d87970d4e22f4af4866b2d5e3924bb792812c164b74a8058b5920e24241fa890d2a8e5fc448287bb32a2125cc5a9303254204f40ea943121625fbc859926929be02ac054954d26ee484c48597652fd6582ca1d92fb25061e2c7a5515bad7a50ecb1b858d27194c0e48297f1251e2422c5ad0d518fa241c48488df07ea342c48689052a8e1a9c8638c2b187e3244bf89951174642ac0d48b7b16ca47047b391d1209262d498492a1027a2a84c1a91bf2fca595cb3491d9260632d459597f31cba4be46428c9721c652ec774915b18fa551cca88ba303522d94c5a92a1154260d48df97e52cae59a4984890512124c0c3c78b2b2fe6397497c8c851922325c8718c3f218e30ac86a8b7b23823d9c8e8904923b232d4a5d8ee90f16075409e90ab11ba236c46f83f51a161a9cbf887bb28be21e439787290e5a241435390b51bc650e472493f325ba36cc63e966925f232146488c9721c652ec774813d092e241c685890d120a1a9c3dd90eb1e965c74a3e8ecd0c1634a4b30838723ce5d5c67b8cfd30a6343cca28f411a3a588c99a819531c243caa2fcb1728ce58f4c2a957d2cc23dac8f397e3240234a442e92f128be33dc67e98531a1e481cca2515b921633e46d191db200a560c69491e31a422174ca28f412c5233f4a3e8ca528d6456c3a7921120c23fdc7e352079e823474903930b2dd5517e48690051f823484b4f9945240a3d0467f96289b6710f437e86d6aeaf243417483871dde125c81d97571f0641046d9945ea607241448498d12fe159fe24b97c12cfd634625b97c6b16b2414484928f2fe164eeac1947d32754a3e94788fea2235f048fc88ff0ac221fc24b93c7256e444421b929d316a17f472998d0a51f12dcb418e112c5965168dd9944aa6b1eeca9a887f092e2434353961b251e120498194630c1660943b8931b0a4e5ffc8c288d3118a233499488bb2c323f8c7f3888b25160cf42cc8ed6ae3b30fcb8e515b892e24146518ca50ea21d3c3be9041253a41fc224915aae3b4be4bfe57e39a16479c4869793237233dcbf18ff8aa8f551cadb97f0b273348464b91bb28fa3fe467e9938a42f4b747605659acb25ff6685890d192262cc96594bb1dd2321464b97fcaa8f241448486b92fe21eecca884972a8e581c3418891255a47ac467995d28725f0c9c588ff253a0754b5483f52fdd551e1fa890d2fe2125c48289090d72241caa387bb32a2485c47f813d03aa5c7463e99511746551c5509835242e23fc0ea97ef162e3d7cc1c8f692fca595c8f2904916f6241caa08045027a4c2465a890d21aa24241638c3f19224aa40d881b331662d948ec98f11a52454c0558f751656519cb1e957d28b6321464b90e329763ba4ba788ff121a241c46f979319ee48e481d83d930b95d3e4858da32e9e62ec9835153a42e23fc02281d5027a24344848907058e551c48297f129a6454c03c95bb12122414aa39951242e23fc0ea890d036206ccc788d29192231f45d18aa1306a5fbc58b8f5f30723da4bf2965723ca412461f92a9316647645b28b7b261232d486a88df32125fc4ca888ff027a0754a6992ed008a243448382c705b24c7c87492391c360bf40bf83ab225d64265958cf728ce5214c849792ab77242c6d1974f260d5c7685881cd29be02ac054954d216649a4909890b26ee5d9446f97eb209a582c7c196bd253a1cb439794392e3a19dc9c58e4930221d7cae4922b0eea21dcbac5217921a24244839547120a654490b890b2b7604f46fb890b05b2241c1bd90bf02c2469c10f83cb295e59eca869541008a04f448482c72a8e42ac76a81c101563dd4bb995a720753b5619b995103aa04f4bf8890511ba125c35c87bb25da534c94c91531daa3b9425b943d0c5660ec9a19071230a5d6495d4df7aa9a42c2addc90d242e242c16c97f1092e24244839547120a1eecca895bb2eca5facaa68df732661644a8e858d30e6582ca1c938d287537debf88497120a2424483890d242e242c16c95bb2eca5fac16395470f7665448cc938f03a664ccaa2943130e607c4934960b25f637dcc4396bd287643c49489183271937de483890b05b25d941e5964b317645343958df723f1569ead3943ea57756e495d554dafe2125c16c97652fd61eecca894df0156553476396cb216649a49bb960b28725af2aa6c2d907963dd4b825933921a2424483814b029e237cc9155bbaa8e2a84c1a8b151ebe3da448692171216241c1e5900519f232d468590d5120a24241638c7d187e3244bf89951174606a40d881b32ff23dbc72e8b7b30722d948f294012e0e62cc8ec948523c656ec63e8f5f306a3da4bfc8f6f187e62cc855890d05b24014685890519223b8cc998b2b2a9a0ecca338d2923723fe487090a31a42560ca5d92cb238a328c652946b192e1e0c6429527320556eeadd80ab20423dd405b9722ab77241448497f12b76621c25b97c6ab77485cadd924b121665440d8890512125fc4761926924de) (ReplayFast.packedGroup 6 0x1abcbf8849721561ed468597b71f363bbca84968d26a242ec9a48cf702d640a4ac18b1723ce519cb1e957d27ae321464b947d30a633f4ca28d0f1e82556c68e937724c651e431b863b2ec55a36bf899510352125c85597310382551c486995d121206c446f97b71dde54246f183931f360664b90909b2556324463e8ba316ca2cac77a97e52cae61c461580a5154260d498497f31cba62bc96590d516f647047b393e92092475465a94bb1dd230cc81094df1a1634a487a91e92b132c5ca33963d2afa4f5cac451e98e5a3b2485a96e2a1eb32d4486909b2556324496594bb0d5e125c3da8d0b2d124dec3cd879311ba609c67b90f52b0618dc8f3891b237251e48f44de3aa8e24340d89731204208a476481b30156484c052890929be61c443c89070d5e5fc40d4849721561ed41c988ff0ac2236c6f18ff700aa433c87986370c765a349a89349205242bc39690b51ffe1f549f98eaf221a3bbc752912d0db210f49ca50afa05223fc2b087b52d1221b4857879310ce44447778eaf221a39f4423912cad1b5fc4484995103622434aa381b332ba61c446d81a92e62537c24b8de3219e18ec3da80a51fee43cc99a8055192231f486a8b6516f647045d18c2b1ece241c46f8b2b1dea5f94b2b93e920922a8458a8f5f1cba62bc8ec8c33204208a40559213196a07041c98d0b1a525a34777918b225a0e8c6ef92ab259652ec77491e323723fe487090a31a42560cb308cf728fa536c10b8f9d192e09b46e58c8518825cfc6248da89bc723fc2b09547121a06c4b98902104523b240d980ab2426241c484995d03520704c3888790d5e42ac1c997f12f6e3e6c777968d26a2439c9a49165205242bc39690b527e650e4b268de3086e407488a86d91b7a1c3c2d795d6a15f40a447f8561092e21b44339111215e407c9c0984cad1b6544b9880a515422c547af8e5d121206c4aa381a911be2caca3388ff17462d9477a97e52cae40847648cb518fa61c43578b7b2fe234a4b46872d216a4b42b46d7f132a206a424b90ab2a12324463e90d516ca2dec8e08ba330e230ac7b3890712122434aa381b311be5cc45958ef52fca595c9f49049014a2a8458a8f5f1cba62bc8ec8c3328ce23fc46d80ab242632d4a6f86af0f6a0e4cb44937b0f262374a3b963d2afa4f5c6428c9721c652ec774979319ee0f2cc1393811d965f04b465731b2ba2424aa397f1092e5cc40ea94d32df264d43c790ceb26b6544484890d2a8e6574c9a973125425fc40ea94d330e2125c3da9953269240a481e59539a52654c48499512e624a84cae97f103aa534cc3886af092e42ac3da84b731b6532c87d901909c250f2b7cc9090d5e5be4bf8595398fa65445d181a916ca5cc49508aa1306a46fcbf2965730e230ac95498af186643549848b7b162e2caca33963d2afa4f5c6428c91192e438caa3995d121a654c8e08f6727d241248ec81d51212237c6858cb5317d40f625b98db21f6139481e5731b26a3b2443c890911fe1584b98872d216a4f02c40d63d31023a6a735d3f328714b4664890d5238230ac7b393e9209262bc8ec8c33121a0bb46858d2925a1444647f85610d5e125c3da9111205223fc80f8e6b1ca221a4943946ca5d3125cb9e97b6ae635fc448486af2df1365ebb692caa2b707bc85988ff092e1ed48ad5935b2ba2434c388879121265440d89547036606a446f8c7d21aa2d945bd91c1174630ac7b390ab2fe21ed46858c911e9e3b0c02d993526124a840ea8db91b2e2a8465a8d29306a46fcbf2965727d24124b98872d2872392459599532fe6397461998af23b24ba4394872d1a5242d496e95630f1e5db4b39974d0dce5962974cb1725d15cc6bf889090d5e5be2974d4672c7a55f49eb8c85192e438cc5fd4bb1dd25e4cbf18cf72cc23f04c5f565998825962c9acf4f1d862424c9a8e11287164d648486af2df25fc2aadd6232d3e556a958d1e32eda4ac2c13c907121a0b641e59381304e47e499499351f3a4ba2c38c1b1121a551c0d998ef120e56dcbf8595db2a25fc424b81b31212551c0a9813d12b2070c9f288ff1d92657448598710d5e21fcb98871b0e5a1cbc48382170796501c31598db3076532c938935311ba4a74c0d8ec120325c4ab98c6af2df3636c7795871921a2564adb9870b2bb04f40a9995ca5a34b446208c492df25cc4b97930d255659ccb2897fcadf358f4abe93d72ffa328c652946b2df21e0ca0152d18e36241c397872d10f6125c8558de325a250e4724878b0dc61b9496e95130dae536446983a3087a645acaec8ff0ac221ec9e05589990a325cac497e29b5358c4b288da92af9513667b9300b07b23fca47983d2899551ebf889050f76654435395472c0e4ab4484995d11fe075483f83f52fdd41fe24b91eb119e41fcca3595db2ba5fc2c7ad1b531e9378e2628de2b16b170c2e0960b216a112c7ff57038c6e5c0a888d0812221551e48295470d4e5fc43dd9951121262d43cb871b2882594c9508db92166125c93492f10dfa4a44428928aa4d324344829547316a24243cb871b07ea654435394412ca604f482e8db921665fc493490b12156494c940890b05b2431c61f8c2b17464a84550983516ca46fc8e38f6723a25f94b2b976b092e075446e88db11be1eecb3f929d11a623143018eef2a6a4aa465a952923b634a41c3886710b2)) (q (ReplayFast.packedGroup 6 0x3e8494294311f420e9ca23981927494a169429446a7d74fac39685c329ae3cccbe0968f1dc2456c7508ec11f4210f49c79113323240d4bbe8eef2a154a1696295b4af1b233cbc693aca7d75fc490788ff270e5b249c6856110fe233c4dd83f532a2511c75e81c70392534c855915b247648843c593b8aa8723fc2b0920f2d9221fc46797f132a23d3c8cc94471d8a1cb42e193e522b650c2907c3f5241d657631b863b1235483e90795b72fe15e16651946b2f09483e4848907241e621cbf8995d32a20a6414b93e52862125c0f790b30f6a12dcaa19276a41f483c67b890b21aa6544cae93eb286207ac5bd81ef154260d47aa90b32fe2125c65a8c7d120e24243da9547121a0e4c6858c911746237c5b29285237e4c2485897e529be02ac054965726ee433c9098b2b23925d94bf98daf16de0654ac596232d3e539482491d5290a478cbae8d0b121a05ac0b0919d31de42ec6158d2932815d7658b94672c7a55f461a986528464b2c69494bb2eba560c9eb8d21190a651464b8f6ca50b241c486995d1212483c48588df302265449f5943103de07ac85997f1092e1ed447f92850e5a1ca485a94dd038e537c05580a924265d9482696e911fe242c2b0887b092e1ed4b1b890d210e4a747c185c1316a582c21b91151cd23b0479e97d10ae641cc79f4f6daab63d02881cf413289421e4858667210e440c74f9574a9bb23fc85a890b10f615849c794dd1c4a582c7248f6ca50b23fc907890b10f62434cae981132a24faca1881ef03d642ccbf88497120e24243da928511fe242c43d856103de42cc9c79053307a3ac2942c1c729be02ac054968924265d94b7492852876564473485c30d964a5a907d95132ba4faca1881e703e207acbf88497120e24243da9547121a0e4c16c83cb241e5d9487e83d52dd21cac2e2932d1dde5af49948ecb2266609c19a9392a7d704f4486995d12124fac48588ff10f615840a993c0a7d7241c16c83cb2e093ac648581d511fe3ac4b5e929d11a663ac8ee583d8b861704c1e8661216a3af421b94dcb2bb6574adb97f0b2bb242435797f132ba621cc30595db2ba65449f597311216241c9508aa1306a24346d18cf918fa551c484987118565fc424b8c91196a237c0d483cb291a06c40d9890d05b2496469490d516ca2dec8e08ba31ece46fcbf2965727d2412498490050726342c59597f31cba62bc8ec948523c646e47fc90e121463484ac194bb2596328ca3592112f0a36bc620805b04da536c7a75259a1ce49629f5c9090d5e5fc49f5988730c14faeca881b32a8e06c49f590e730e22434cae88ff10fe241cb98890b07960b6448486af2fe2125c8558393291a4d448108f4f1d86016ca5b95091b5e437c3968729287242d42aa937d222a4e3c2db966b20824a7474b8e8d2ae94fae48486af2fe24facc439860a7d734a463e9951035243545b28b7b23822e8cc388c2b1ece2c549f591bf2fca595c9f49049120e5cc4485890d200a33e4aa389091a163244947805d00b62a847a78f5f29b6397465a826d04c230ccc578c4118aa476462494852ca2478c6428c9721c652ecac18d212146237cca2528fae62242cca881a91a5231f486a8b6516f647045d1987118563d9c58a93eb237e5f94b2b93e920922434aa3900519f25fc44848d0b19225424395928f121a241cb98890b1212542439688ff2a8e657439490b52fe2125c1e5948d215607bcbdb973d0a1e38447ff528f95423d7c72e98af23b232d4a4291e323723fe487090a31a42560ca5d92cb194651ac9478c412f095426b98890b120e0f2ca469871121a551c47f887f12121abcbf8849721561ed41c9950912125cc448581a9120e0f2ca4697f12f822434aa3995d0d5e125c85587b5072607bcbdb92e91dde142c2fe937b253a3b2cc135509aa1242ccb5e8ecb087a4a8cc1389372e1d54264849731121606a448383cb291a5fc4be09871121a551ccae88ff10fe1abc24b90ab07265edc9748eef0c6e18eca8485fd253a3b2c21e9827126e5c3c46d8f16ae635cc4c4389092fe212dc3da879d2d115cc6cae890d30e221e448499510362551c0d981a911be31f448390d516ca2dec8e08ba318563d9c35797f1092e42ac3da83931a163244b9894df014a02ac0e09021196a2a849098ec9165660d477a97e52cae4fa48248de32612426cb9097f3255639748ea8c33315e4b2ca5d8ee92d1a3fdc86790f30c7643d49a890bb269233dc814958323ce56243969335216a05acba95335962e519cb1e957d27ae321464b947d30a633f4ca28d0f1e82556c68e92630f364cd2ac4c79d2d1143d6b468ff732a25cc40e09547121a0e4c48481b132ba06a446f8de32e42426c9558c9118fa2e8c5b28b2b1dea5f94b2b987118560294550983526125fcc72e98af259643545bd91c11ece4fa482491d5196a52ec7748c332042537c68597f11a5243d4ac489090e5a551ccae8ec921565fc48f490b503325d4a87accb5121a426c9558c91259652ec35787b51a164dec87a982728ba4ababa9cfff2ea65df2957ccf7255d5a36ca897310382551c4868393120e24240d881b332ba06a446f8de32e42426c9558c9118fa2e8c5b28b2b1dea5f94b2b987118560294550983526125fcc72e98af259643545bd91c11ece4fa482491d5196a52ec7748c330156484c81094df10f2) (q (ReplayFast.packedGroup 6 0x754bf788cf2fe2125c09e92a112121ed48588db929a642ac9d690410ada3674397878f28724ddc761929d1dfe19ec10b95750efa501a958d8ef28aa34249585319b2a232d448383f52a860754bf7966b015202ac63e8ba325422a84c1a93092fe2483c59597f31ed25f94b2b9839162e519cb1f958b29ca4124467849721aa2dec09e95471212237c64883cb2632524c8f0970516ca42ac0d88f4f2c7a3b8492c82172afa34a4b9d9407186a48e4c32819123b25db496594bb1dd237d40c981970322241c1ec988b21864cc4a8a4df59a12478c8dc8ff921c2428c690966128fa325c64293d7058e0dec7d88df52851487e90796c932a20fd40ea97ef119e5fc424b813d25421ed485894d321564eb490f856d2d9a504c6ce93770f1650e494e8e250cce1b7ac5bd95107ea550c0ea97ef027a241c90795472fe262dc43f920f32a20fd4aa181d52fde4e1c46797f1092e04f49509547120e24244dd88dd11b6237c3da87cb0ac25b24a099677015602a4b3593f52e8a5e1c0e696e9216615acbc693771d821cb4be890b51032203c81b94c322f959deca8813d07ea075490796c928265fbc46797f1092e4a843da90b11b72534c855978d26ee4104b3b96df0f165b3433384370dbd62de48598b72cd602a448580ab2926241c48494df07964e1c467849732865c1485581c11e9e3b8476482172cf6501c8fc8ddf267e1644a1c8f32b16f483cca883f52a860754bf79387119e5fc424b813d254224244dd90b129a642ac6ce8ee124421e2c3c794391d8662dc9dc54c39fb6530aaa1d9512a8623fc483905d1212237c1fa80a9015607acb65913b121621ec0d4893f039a054c2b093c0b2874e1c4678497120e24244dd83cb2926650cb828ee521563d3c9d28ee11d9242d48a6505d920e0fd4aa1966b241e23fc9c388cf2fe2125c05480ab2a8e2424a6f89bb20ba466490789092d9223fc2b0887f2a860294a6f97f11ffe164485a960b21f13ffe47f887f11fe15849e0505d92160f2ca499705215606c47a781c11dc23b2410b905d280e47e4a1b90b4a3f3125c4678ee110fe4e1c4dd91f90e5a1e2ca1c8fff2c9a4ee47fb8dab250959aebf8849732a202a449f80a51212537c3da920f310e0a5cbc693e52cd55d163e5887f2f0e5b242b09387119e125c05294df137642ac0e181c121f242d4ba250f98f96125c4dd88dd0f6a1cb487c968926f65e34800863724515d167ff964d1fee4a742fe8eef2e8a4464b365199afe2125cca89543015224fc05580a52a8e241c48494df11fe0fd43da920f2332052c0e193e51eea366a8ccd3f5310e0a5cbc6966ba16659aa9fac0ab0152524c48383cb12125b249c388cf092e537c4dd87b52e0a42ac0d88f4f03823b8410b940720ba4fd42c890b5287243e49bd9180a7eb125c4678ee12d924e1c4dd91f90e5a1e2ca1c8fff2c9a4ee47fb8dab1d5655d4ba288192cd947e624b87b52d1247e49fa8dab21f2593282ec907042e3ec48a695b52169550eca897f1241e241caa181a907ea41740f596cb233223fcc06814f03520fd447f977512123dd446f9699121623fc43f9387092e0fd40d4969d1eea26ec46f87b50ac25b24a2392b7271a3b1439685c329ae43e490e937b22764002b4cd6992ad206ec786554391fe2424bf8920f270e550c76194392dee50dc75e55b5a74a56d4c0c83a72589366e1e582e52e09453611e890704263b241638497229a650c1728ee5258a4e946cd9574aa87483c47f9387119e5fc424b954732a2241c48489bb0f6a21fcaa1890b079650c4483954312160f2c47f887f241e4e1c46797f1092e654448489bb11ba236c0a88153029625647ba93eb2d1e3b241728217271a5c14a0390ab1dc2606c799957528721e2c9dc8eab10222064ab1568f91fe550c485995102a6052c4ac89071eea4fac1fa8151079621fc90793872fe224244dd8f4f27ca4664b4e80772ac6466cb47878b2172032c8c0568f919e125c46e88db2f7e5bdc799968f1032502cb8193aca86362dca188ec9052e0b9410b938d2e0a42ac86790b303de41046ce93772ebe50e43c593a0a19f125c4678ee1280e242447f9387271a21fc4dd88dd11b6433c39694390f1642d47ff93b930363fdc94250cfa80e23fc43f89bb11ba236c3da8f3326f6606c8c090f9216950c69079387119e5fc424b9951121226ec46f83f50f6a3d3ca1896e930e607bc2b58d9d0e5250e43c5878f27725f4440c872d0e5e42d4408975b2ac54a1675595752e8a204440c886e9b3b125c3da8d9cb16f241c1e5920f270e233cbf884972a8e24244dd82c7043e62dc764829705ca08f48a69705258a42acada95751dc242d46cd58b7920e0f2cbf8849707ea551cca889090f6a483c7a798b7286261cc17381ef2e0a621c6ce4d9bac9a36aa6ced6f7271a5e329f5c907079623fc43f920f119e5fc424b954732a2242446e88db058e62dc10f914d05ca08f496297052aea42ac770981aaa8723fc43f920f270e233cbf884972a8e6544483890911ba236c1fa85612a865b249c693eb11fe158443f815327814fae9f5954732a22424bf8920f11fe4e1cb64938d052e36746cd85610f9621fc46784970f6a084c11e9285216607bc86793772f1a1cb485a94472506437c21b94271d925252941c1c7278e42ac82092830ba2638a942c23d119e) (ReplayFast.packedGroup 6 0x587c3c294d0a80b50149df8533248158c66158c3319ee31046949631214e388ca4298d90f9663acbc983d92c22321ac6ccc9119ee34a4615926518fa3214b538c972f2652ec83798d9284246e47fc90e121463484c4f8cfd22d251f4b0798fd21d549963d3866b29924994b0b956b2e3210d474e981ea04b24343eb8e6ca6eb3fdcb9255ff91fe3844aff54b1992263ca6dac8ff0c5610fc3ce8ff3090657346da5907827a641aad6d38f120e56b424196ad0e463bc4b058ede9e3352240f79272a4131e744858907241210d478c581f8cd622f42ac855f303e3b027aec90b0cd61f4443c8f5d2f1f1e9c48588bd0cd621e4933978f29624dd26dac8ff1c2210fc43f8db49c6b19ac45e87a7090621e471a978f204a49d42ac8f872ada1d34a6484351ef95bfe64896fe9c6b10ec71a936ea80f55f4b3891b0a2bf23fc85a94a6aa4b54949214f27a90a3214b9a9751ad4e52ea922c43b24f24914ba8535b91fe4d6cbce55f7b0463b027f0d5cd2c15626647f843f0c5662647f090b49fe711e47f957f782da05bcbfb94ac9b87240409e88fd03de0174830816503a2075c47e890103de017448583cb0726368c83097dd02ba370c16695f69fbf3b0423e8fdea6ef532c84a579daf3a23fa858d2132f654d6e21f935b1fc211e485a4e53921a592c1e58cf72f2545a69019168ad4f5a9c8714e23992247629f6c8792f7a1d7c80c866727d9576e48688312bb55a56482890d0d0654c4af096950ada123ca1c875f1c46395c72984f8adff5e14b7f98f2af0b30acc57978531e55e3e3d387d30faa3af4ab6978eb00b23f49e78aa1151a2dbc7738900a4b723f43da925ab2af52ec8eb8ee923c6655a972c90d1a1241bc99156e991be2422be9c82b105a6574be953a790fe4e9ab2dd019107a596ab33ca8d1542613c74d579585c25e52742ce6d26723a14b33565bacb6406282dc87320b5619e58a8a8d30ce5ba2b2ec51f2cb94bde684890d19f2242ca5d958323ce4bdc972590f832a643aae7d7db1e294a3621f928caa33242448294e129125a241149705234a37bca8c57379f625cda776c905045208f477658418d5e21fcc2056f5adea2412abfc4b72afe246a975ccf923b252146848c8525d53ee63568fb8a0c75ce483195ceb0ff010cc3f526d87e649b2ca2cca3194a5ebc95582bd1baa0e5ca2c526d85be603aadad1bf238d463e55c8ab7212a14fc8c7520f974655f2975cc9725d6474c907502f9a1233e4ac991d931e65214975cd09121a328ca3590d125d640ba801d00331e5571684a95c4a8ab19f43b45467951a23f45509466b09f2a34c27567195722adca3485372ce14bde6518ca528d646e43c392f71ff14ec6893986921ae4ec2c77ccfd2286551c97291b91a163fe4837983eae6b24346849734a97f432cc794e59a6ce3b0290fd21f1909527647e8ec12e4a1234a70949d1cb14ac684a9900acd7556c8815467a79e427abf9d2d531ee5a7ac1acd2120de614ac80cc3f32022412aa3d42123ce41bc68556e9a12a46c2ac6c51d2b19520e8029482a633237c484518f8a8236c2883c90f1196441aca8d951121e237c4844dd79bae2432c83c19503de641ac94c9050f7664a26fdcfeb1e2a37ec8c75707a8025c1ab61c8ff0c565b0ab2fc8df121d4c86a5d92cb19463294a3582b92642597a90fd45b25f13f060f797b8b16f237c487565fa1aa597a6cbcd97297548be38d922ea41f52ecac192e5a3ae51f4a428cfd23ce343c69192e4af4f560ca97cd292a5d3aae7668eab24225e9a849d0b321254a863dc84b71bc1550eaa1957ca9ff1ed4a7f522f919e48ba8edd1db1219550e8da963ca88b51147b057f19a52428aca8d9512b6e5fc2b26d4cf216a59327a0cd211e815bde39496f6a9e30f2ca785951afe265441fa954303aa5fbc24b813d2542241c48488dd11b61ed490798b71f8265441fa954303aa5fbc95097f1241e62dc4678497027a24244dd88dd11b61ed483787cb10f2487ca6f93192f0e5ba4c5b920f20de551cca889071212236c46e89bb2a8621e490f931919ee32d40548c7d17460fd40ea97ef25422a84c1a93092fe22cacbf98f692fca595cc1c8b1728ce58fcac594e52092233c24b90d516f604f446f8c91215606c40e08ee116ca58f4abe8c3530ca4764a42966b10da34a495893d7190a325c87194bb284246e47fc90e121463484ac1989f1a1233f41c9947d21365c84955566bb16e483c837954732a2241c48488db11ba26ecaa18879243e4c6467b8cb5192231f45d183f503aa5fbc9508aa1306a4c24bf88b2b2fe63da4bf2965730722c5ca33963f2b16539482490d516f62d94b1e957d186a61948ec94850f965e1c24b88cf21563b840558f4f038206c4b3580a929be04f446f94a1297e65440ea97ef241e5284bf88497119e42ac77081b120de04f4aa38909192201141638fb1042663bca2a95b51a125db4bb091e3259649b4a5d8ec12b063b346908f73328a50a4c0290a2a97f4f5c6428c9721c652eca109861287249b494e90eb1d8217f4a3e8ecd1dde33f4bbe914324223484111820f328a428c69490e7297d5ba60e696e9216615ac80c90fa9f83242c1e58fc12162537c05580a92cd64c64a498d191a36440482b9705107e4ddc9bc8f271e9e657410b879322be1de4a0350b1920e0f2c907995107ea)))) (q (q (ReplayFast.packedGroup 6 0x46fcc0290c92cae4fa4bf38c7d209232d49848cf712164f3c69490d51656613c819985f186662bc711948524122decb33992ca1172434b64908b121a224447e84b7286e56949da8e6321ed5496a92925aa41333dc65a8903121253443539209174630ac54691bd07ea1e7447e84b72b662d94ada8f67237e6014864965727d25f9c63e9049315e388ca42890b30224dc43dd8d2927ee4be46428e52af8b30ac4838c7b208e4344c578cf931e553461fa8903120a24243ce89bb29a223fc7088db50c5610fc43f94ad2996241c7f998991216575447e97c5120636d4483879d11fe18ac21f8ff33132242c1e583f52c960a6414b935f12015f164868f2b0f1e12f43c68ebd1d02240447e88ff087e1e740f7981d029e052c0a98f751cde49c4bc197c49e571e7447f862b087e3fcc4dd94cb295a21fca53982324f2457c4328f2aaad3395c3b1535f83de4f940e297b929115756484879d24ee12dc394915eac6307bc9f281c4a9a30fd4a6896312baa4d7cb4880b1015e524c89d904d028606e4acd535fa9a257549af8d092c6224243ce8cb51882241469483f5120623f4adb9277096e4dc463e872f2ad20f6c1eb890111fa0fd46488ba3120630ac09e95c303d64f2c9c781d716ca490ca329481151a46f455088fd279e3b9c7b492ff2cae55c4865980123a241245b793091656613cc6e8c331892594464296a7192e655cbd7969f00aa5162aeac9011746241462094d12c624d7c484890d12161f2c6e483f52baa5bfc0f68f53271e075c5b2805d2f525e146158a8d237a56d47b391bf1206242c43c89090f3a26ec1fa95f124f224343e5906f19ee342465a8d292b6e49dc9218c7d0e5e48fcc2d83d7165651646489481288a5ebc8e892ff2092595c801578595464c2448189bb24ca31f46158a8d237a56d47b391bf20de33dc6848cb51a522caca228b6f25fe3244b2b93e92ae24124bc298dd236a5fccb3894bea4cb242c43c88bd24c95bfe48088fd2b6e31f49e78aa112160fd49af890d20de33dc6848cb5188224146948ba318562a348de93091dce3da45958b65309e6014c0092ff31ba595c61998af27d255c4c3496fea6bf58c41fa94d12f660bb4177957b11fa24243ce890305b2242c93b872f302212dc9b887b51376241448093f787ea5ecc16c890b10f20bb4177957b11fa48c448181eb27964e3c92198a127ee3fdc9af85f1267558c6480890307ea2e8c48489bb29a258c4a64890d1a125d84b1583cb18562dec54691bd21aa3d547b388dd11b61e7465a8c41120a34a409e81ef1ea649ccc0e9641271e02c45b294f1292646fcc4397f72fca3bcc6488b172cae2a8c7b093e92ae22dbcac58c33276231249dc9651280e62229dcc90d2b2640bc97597392dce31f2b15ccf9119e2424a1b8c2b16f62a348de90d51eaa3d9c3ce8cb5188234a447e8aa1279e56dc93b84b7092e4dc463e872912022cac9848ee7309e3da4c1097e52b16595c61998af27d255c4c348e23290a58ac58b862b304650b4a4a904f27721404813562b988230ac6198c49154233e45bd8905151a58acac38c852d4e52ecc9b958322d2479cb0791b91b3e60fabb0d4c9121a233c4818909286e58c4a6888dd11b626ec3ce890507ea21e43e58dc92d264fb447e8f53271e24040f7805d24e66074b2080b1248a53c4a498f75253a3b1cacd97611dde10d48488e4f0ff21fd4760942f2292538c80653ed921221e448687cb2d26233ca1b879d24ee12dc24b87b526e24a74b549761086a42449b786d70fea40649f696430e9e3ab48e1936cad2724344678667293e42442b69222a9935344b1883cb121226ec3ce83f52c96621c14b8ef311fa2404882d1051e3158c648089092c6224344858dc9299231f4481906f1a1233dc5d18c2b16f62a348de90d51eaa3d9c65a8c41120a34a41fa8c9116ca46fcbf2965727d24124bc2958b16de2caca2254c9921621e446e88db13761e741fa8903299219ac93384352d2655ac25b981d1e2223f2b18c901174630ac5bd8a8d237a240c86a8f551ece5344484879d07ea2d948df97e52cae4fa44dd94372f1e31f48248c412ae233dc48588dd11b632d44828d29027a570cb1881ef00ba3b74b208f5324e660749c781d701624914a029213209a0f54a4090cb1c465214c648d0b28465ebca2c563198562dec54691bd120643547aa8f67237e5f94b2b93e9121226eca1b978f18fa41246209571121621e43ce8cb507ea23f4c0293cf24ee562c39798112c960f241e296312afa2cacb33578f8e365e3aa68c90129a22424b0f8cf9120626ec9048c7b120e237446d8cb5188224146948ba307ea30ac54691bd027a570c9e592152be24e3c0eb924f16ca5b9c58b91bf2b6a3d847b392ff2cae4fa4ab890492a32243468497392b6e434447e957b2f520b948ff9481192252faa68c901174630ac5bd8a8d237a240c86a8f551ece2424b0f8cf9120e26ec9048c7b11ba236c65a8c41120a34a41fa813d2a32243468494d12b6e241aa68c8fd03de3d4cc0e938f16ca493cb7391bf162e5ce4bf28f612cae2dbc9f4958b20923244bc25519827a241c24189090f3a0b6488295b70e3623f40f78f5324e660749c796ad2a325224af696e71d92582c7f2561fa08e240a795c85b1d023cac760583f9ff2415cc1f556b8f96120c45e956b297a) (ReplayFast.packedGroup 6 0x199c9c597189cd751c44368e6ab1ff240cae090ab096e4dc424b98fea113240c21f862b21123fcca4a565facbe242297ac8df121d4d364af934d25e94a8647e8d191a364c2cb11884d254242ccb9050699656240447e93cf2ccd5136a41944cb0934c24c244f2798fa3c9ac5ed8bd12195f8eb538e2329763ba468591692cc25f8ac5ed8bd1cc15ba628f90eeab835704b74890ea11322143309088ad0f5ce49b7843b2d0d529e23e853709ed5a1e9b7844128ca415c23e81952d0e13da7efc4b726e21e743578fdeab5b3d945c151a3864a468abcec167162d5f3625b933330395976b2e88fca53711f428e929aa6b360449ac55c1ab822394484534fa69e5f32ba8cff92c7a4384abe90a327ae348464297512b05534643695fcab83242446f95c0af9b393cb50d2791d8151c6c308908b0f311f4247987909e2240472b94712d422412ac6c47d2b1948b6485922d1d82199cbe655c1ab82240ca6883f52f3a0b7c48495ad07964644a5352719a16655aa53c79d11fe10fc3158ff310b221b44358e11295a39bca539271097a1e348348ebcab5b570448489031b6a241abced5c112065344485886d2f395706ae083f52b5a5a4405894d12bbe0b7c0a3961f209a572c0dc959aac3f240c48483f529a2051cad695f12bbe1abc3ce885924f2219cae09691015e02c416f8f53271e241cb0f96e720d624147c6890d2c1a0b7cb4880b1015e241c0a386af20d624147c6890d0e363d4cb56848306da4e3c3ce925f2c1650dc7f2952d2dda43f46f5957a9f1b0db40a38f8d289e37bc9ce55ad9212577c35794d105be57041fa890310b2219cad6969b20960f2c14b94372a325344ae083f52bbe5a6c8258297220a2402a8cc90d2dda3c6448056ed9d8e5bb481490912ae55a6e480890329a2051c1fa95c11ea6242448396ad0906217442c95df0d5e1e7496394e124f25a6c48397df2a315a6e48694370e365834467969b2b565a2492f875b2d5156b6a6889092bbe0b7c0a383f52b823d4c48195ad20960f2c14b9191286e240442e88670d5e051c1fa8f53271e1e7448192c7220a3c64a7094f5121a3b1c9228eef2d923af4a17847d2b99577eae083f52bbe5a4405894d1015e3f4c48481472be2242c7a9938f120621b4435886710ba587cc03904d12162434b6488d30f3a49140dc94a1286e3af421a941f1c9e578448255df9202240c484943729a221acbc78c7d11ba236c42e886710da21640a383f52b823d4c48595ad271e1e7496394e1016202bc65a92791fa64134bb28c912bbe02c40578fd30f3a538493c81ef121607440eb938f16ca2a341c383d9280a5ee4a508325244610d47828ff730115ee605781ef174630ac8de95b51ece46fcbf2965727d2412467b890b028e342c5959907288a5a7c5b791d52b165214c5791e3259652ecac18d212206556c64b8c8525f25ee4ab79006abbf2434b4994a1244610d472795df285d55be0b290baab832424a6883f511fa5704357956eab832404a6883f51216240c82395c1300e23f49e68908a94b242c45e94a4a79b242c48684b726e21e741fa93cd271e490c90e81eb10b221b4435886710ba3c949ef9277287210d4b0397ad1e09570648488fd1216240ca1b84972b825b24467923eab835704480523f921612dc9b8879d0f9621e43579787253a5aa475e843526de1b5c28e8523203248fcb218e69116a22e4756995d27595706a68890d05d224241fa86af121621e448190472eca23f424b94370f6a12dc9b8879d10da2174ae08ba31856240c86a8a8d237a2dec7aa8f67154223f49e78ee71ed25f94b2b93e9121250dc48584b71c6a31f482494d1121a0ba41fa8147070e411cbb28d0b092e324467b9371196a2d94c02958b186662bc5958e232f3e52149eb8c852d4e325ca5d958323ce60d4881955b00aa06546d755c1920a56ccb1297eb2b826044b058ebd26ca1564bfa847d230d5296485871b0cd65294a5e4f279c463c9abcfd84f21aa23f49e78aa117462a34abe8b651d355346a68979f2d8e242448089030f3a23fc21f862b1fe662644858db5120e0fd40f78f2b07961e74904964b303a0a6414b93e49e57243479584bd303a40b40a993a6ad8f5e7c47f94d107ea240c47e96c7120e24243ce84b726b63cac904890a9fbf10fc31594cb1fbd5e7e484979f2a4a53441fa925d12021e7409e81ef24e65904c0e80b12b6653c292ec79d0d4e241c4809059827a07bcc0e9312af3f5344353890b12121e74a6088dd11b654941fa8903120204f40f78f53303a4e3cbcf89031212534435394372f1e31f454691bd1216240459594451ed22e8c09e83f52a4a07bc5b2980118564bfcb2b93e920922dbc3ce981d20b21ca482395b324e602c465a8f53271e5904a608cf71a526044c8390b12c465a7c648958b315e63cc685925d08fa3f8486d579f921a56947f6979f24395496a92890d2116240c47e8909096e4dc43ce94d107ea233c82183cb2b6652e499c8e6d2c5a23f43dd86a7086a57042258857269e5272821d043120d549684588fd121253441fa86a70f3a12dc9049313120d48261e595b32c95422e481890911ba236ca68890b10f2422c480890307ea242c484879d11fa12dca6895b330224dc409e92092a4a4972904cba318562a348de89031212534435383f511fa12dc5b295b51ece)) (q (ReplayFast.packedGroup 6 0x30cc86a8b7b1a5242aca709279253a32449c5969f29594bce6db92f303ae3244b5a994529595ad6765929d271552b696594bb32ae3ba4a568c97162e32148db96b4a71724344678901027a07bc84c819529c65df477785fd091e50ba971d7352906240c48395c125ea422448491cb0352237c1e58901261204f465a943700ba07bc63e8ba318562a348de8b652b6a3d9c8df97e52cae4fa48248b2b288a3974c578e23186643545bd8d2930da641c1c990612556066464892cb29763ba497188790d5e1e7424b87b524ee1cbca46938b31fd4b8e55192e319224b2ca41890103de2cac6158a8d237a57045b295b51ece240c0d491bf2fca595c9f4904921aa2dec0d881b3016252247ba91e11d9262b46859957192e3214b42957d2c7a47ec8db52e39b6e059c58b91b72c7a55f49eb8c85192e655ca3e8d0b25c6590c8dc90cd1ff24e8c6e0573592024c2465a91cb2b824bd484489090d5e1e7463e8ba318562a348de8b652b6a3d9c48181a9237e5f94b2b93e920922caca228e5d315e388c61990d516f634a4855890b19ee237ca42973515463c9c8e595c125ea06a463e8ba318562a348de8b652b6a3d9c48191bf2fca595c9f4904912022caca228e5d315e42244848cf7196a388ca4288df261204f402e81ef186643545bd8d2930da641c83092ab269e2404844805d03de04f48308199320e61b495583931206570497a8909239606a448588df10f233dc65a86af0f3a2e8c54691bd16ca46fcbf29657185631f459594451cba62bcada8f6727d2412469490ab29c249e4b1194b1192263cc68587cb2c865e1cc748ec0a69f36dc0b38b17236e58f4abe93d7190a5a9ca5d934e9e4f243479388cf0f965a14abe963d236e46d49bb8b1715722adcc7b8e1d26ca15ac91d96432aba236c2a0942f116a3ad4753891aa96332d469488cf1a163244c7957359206237c43c8cb50d5e34a4ae090ab092e12dc9b8983b11ba5cd448184b726e2125c480813d0f3a0174ae090ab30da641c1c992ab2c4652c4c7f97110cce5b3436e5735921a5cd44678ee1297643ac64892caa963233c68594b0a113240c47e908911fe18ac48494372ba942268448ba31206570497a81a9151a46f45b291bf2fca595c6158c7d12022caca228e5d315e241c61990d516f641a4abe93d7190a5a9c47e8497279e2a84ada8f6727d2412471191cb1a5242ac9848909196a1e74a1b84b72976237446d92771dd21cbc394965f07965234734890911fa472c3ce92770e5e570497a81a9120e31f46948ba316ca2cac5bd90691856240454691bd288a3974619890321aa55f49eb8c8521124c2465a84b7237e5f94b2b98af2d4e52ecada8f6727d241247118ee92cbe0f2ca46937111b623743da86af092e42ac43c948327da0e4c6488c97271663fc94e8ff700aa17f4b92969f0ad649c2734d93722d24e8c58b843f0c5621fcc208fdf216a5b342ad85fd1cd216a2b2fc90321aa2dec4858cf72cbe33dc48588fd092e240c86a8b7b2b8242acac1989f1a1633f44678ee128ce45a2b2fd54723723fe487090a31a4260d4985946724054d3e6488c9728fa63ba844c8df121152b635794ad10fe240c315843f121a34a4ae090ab21125cd425e8cf7269e1fdc9b258efb1de64da818c3152cf53aae68c8d1b1d5651929bbca8d236e46d49bb8b169d570d3c755546791fa240c615957d28ce40c458b862b2b1947ee58b90b52dc540c643c8c2b20625c6c8fd52f5a5ea24228e5d1cb2b82597c0d9890712064f8c8e58909120623fc31594d11fbd4f8e47e8909286e457c76493e32b8206cc0d88909120606a4a1b915f1d923aec92c90e7266e23fc481862b2b82258c484990b12160b7c0d881b321ce0e149ce836929b63aec02c890103de57040d889632e165224a158dad1f423cb46f28efca2bf240c70888ff0c565a8c8af54db852e536a92cc9033132242299bc90100b60e2ca0f9851285602c46d68f13266e3cb2c4cc79d286e62628e5d65f2b8206c40d9896323960b7c92c8900a397242448195c12cbe06a44858147036206cc8738901071621e48e5923105d20bcc7e9890d2d26016c46798ff11fa07bca44942b200e058c4728db6a397241cb2f8c9118fa30ac54691bd2b822d94ada8903035246fcbf291cb12022caca228f6f27d241244b181b10366439c0a3890b071621e4984879d19ee43545bd86af2176237c6f4941f30a242640f7805d1dde4aac80391d5033205a40b297ab02d650ac9548f751d7630ccc57916525963afc8ef8ecd28d240a402e838b1216240cae090ab2d4252cc7f98e6aad43243446798ff0f965e1a814caa3235a4f5c6428c971e8640a4b2195df0f965e1cb50502999ee242c4868d0b2966560c65a902923ce614c931966a9bd32404ae0890b071621e40d48903215623f425b93710f6a125c6f488cf0f965e1cc7f8ee126e937a6433890d2b8206a447e8497120612dc9b8890112c61abc0d881b321ce051c485838b10f250dc3ce90ab1bd257040d488fd092e1ed448086af12160e2c43c805b29b23b0c47e87b5120612dc9b8890b2b82258c85588d328e239ac397918d287255242b3851d245953669c598fe9bd33dd475d8ec9296637a4a6c90292122443475e8e9d268a4a749c090410bfa5c8477793952259577ea7084bf1b6d3fce8149090a717) (q (ReplayFast.packedGroup 6 0x441c5d189032b824d340d48a8d237a2d948df97e52cae59a485593db0c564aa497c8c852d4e2c5c3188627091e24148638c3f185656d47b391d12ae2449c71186a721aa2dec4b188fd15421eec94d93a312022cac3bb877f24064c248d98f431f923ba4c9b8d0b0d0648847599830b11b6234484589992066264484571ba08e0f2c0d4890521560eb41d983b12e3659f493f571b91b221e482389050d4e3e54b8d98c52e321ea44c387a51b961fd43fc94c723024ae4ad292ad1dca3b2c7ce96d112023f9cbac954a9f432a34c2458efad4e52ec71191df240645a4c77527f91964f6c93f938f21663e84a7089090e565f1aad1c8fd0f761474ad15881921657048838905120642ac3538879310222f4af395d921b6138cc12588192166204b128908b103620447f5625ac4a34a498c9107120a431c61f8ba318562a348de95c1269a2d94ada8f6723a2240c0d491bf2fca595cab89127121631f4b348e230d4e33dc86a8b7b12c642ac3ce9921298218ac8758b172552612497c8cb52afa3214a428f6b2d4e480c8b494bb31dd5896b128908a7b711f49ed5625a20e24148638c3f174630ac54691bd2b824d345b295b51ece474448181a9237e5f94b2b9571224e242c8238c7d2cd2388c67b988125524be464296a723be2c5c98c88790d4e43545bd81b112c642ac3ce87b1311a6484a6096251d9a123c4809849271e43acabe8f6b24063d0cc7f95df1b6e56cca448cb505e645a467e91432a8e60d488192e52de60e1cc838ebf2ab653f468588cf1f223fdcb8858ff920657048559107120a4d340d499210c62189c480988d091e387c353879d298250dc3d888fd096e237494d97251f6e3fdc22586fb11163924c8e95c926721d641c398feb103441c48295c1120642ac3158909324321e4353879d311a5894c905009921a387470c88ff087e21fc9a988910fb24022cacd261154564dec9b966129066562c24c90116566122c33d8671da26202946c6a7251958be8db962ea69b4c6448752dba8d651f29fec901032a4ff26dac6370c763eda97ac48b2535441e88392f5120636d44845107b1ae441a930c4b724c1441e97a89032b8242ac48091070352243c458871f25b6234c463890d269a4fc41c9811d045223f48c5902305b63d72883d1071a522e8c6158a8d237a240459594451ed2471c7b3930925ea240cae090ab16f661f486a965727d24dcc72e896318662d948d49869121232d435795b724ce2a8cb4b978f121a3ee458b91b72c7a55f49eb90a7192233e486891d7290a2434546902f2596346468d92f710862104ae2578fab8242ac48192f5220e4dccb4b89012b6e23f4484978f0d5e499c67c90d1196a2e8c54691bd165651147b4987d2cae39746158c332352471c7b393e930d22d940d8896321aa2dec69493092f8a3ee458b91b72c7a55f49eb90a723ae6324a428c7b190a474ca5d993728fa324464b57c59202441c97a95b711fa04f49b995c112c661b4bc790052156240cb4b89090d5e499c67c8aa321a232d45d18a8d237a2caca228f6930fa595c72e8c2b186646a48e38f6727d261a45b290d516f634a49848d0b192263ccbe290a707965d04aa1569791be24227dcc903087e493c43f93871f725a8a873d1d721cd499e24187a7117a489c9339696a1cf401464391d323be478c8dc8ff921c2428c69095831e86324464b537392064dcc97a578f92064bd4bc78908a20f24041c5813d2b82441c0d981b121ce56c448192f510ce21ac9325107a5ea240cae090ab10ce441aad8c36d2b615e3e35794372f1d4bd697a95c112c63fbc48752f5b1ae4bd2818c90b05b20f2c0d881b320623d3a6d0d46b1b415ca648582d9079602c4a4490319eea478410b90309b435db48758da10876242cb948f9d1102600cb3d52f598fa2e8c6158a8d237a570497a8b652b6a3d9c48181a9237e5f94b2b93e9209243545bd91cb1a52240459594451cba30ccc578e23211224243ce86af286e32d4a658cb5120e570497a81b1211224245d1890303522a348de8b65237e5f94b2b8c2b18fa240459594451cba62bc61995b51ece4fa482490d516f6472c69493092e6a4b8c67c98c9121a342446f8ee11546324497596852afa58f48da97f325aa63dc82b98f2a99723fc58a98990c56532c67c95d5290a2a8cc33957d27ae3214b5394bb154632d45958a8d11be64dc6489169192e51f46518ca528d65fcc3c19527213d3b8648484b72b82240c48391cb25ea42240d8890925c634a463e8ba318562a348de8b652b6a3d9c0d491bf2fca595c9f4904912022caca228e5d315e5cd4c64890d11be233c6848cb51c4633e4a429309027a07bc61990d516f642ac24b93711dc23aac7ef91e3162e46e48db9750b19333e4480813d196a1e7402e81ef30da641c76e90052556237c64898f31a16632481d82970e5e522493b8dc31b6d4b8eb9a8901261204f465a89072b824bd484489090f3a01740f78c7d174630ac54691bd16ca56d47b38903035246fcbf2965727d2412459594451cba62bc7118c3321aa2dec8e58d29215621e446f948325c6243468487cb2d264bcc8e588792b824bd484489090352240c971890d0f965a4c68497352906237c4809309196a1abc3ce8c7d174630ac54691bd16ca56d47b391bf2fca595c9f490491656511472e98af1c46) (ReplayFast.packedGroup 6 0x33e465a8c9131e539c684981b103662434c6b82d92e6634a41bd81a916f604f485589070f324c24868890321aa120c5b28d0b151a403c73893691ef23e249b59121234e42343fc90952bda65648ab8cf9096e439c1d48aa33202467cc0a5227921657a445e8edf244e578cb5195ecb2b32a34b2899592a0d39163b587ad0f46391271bce372c093a7ea7089090d725f9ac87d90f12015cae47f84392e55424e48788df1211371e10d8dc6a1b324041c990d92126426ab88c9012e2204f43068607253a56e46d7867703321d7c3ba8e9f27c2246cbac8ed6a94723fc31594a2a49b10cc9264ee79dce24029cfc23f273d4d060589340a08b242c1bd9044ab83240409e8fc129126052bccc1512f3146565bd9068ae0f241461f9706a9471644a515121832244848ca55d396f64354ae958d7b1ae57029a6cb652359456648286a70df6222c8ac55c1920657049a681a931321824883890521561a9c7b388ff087e18ac43f943d0ab657f47fe84792f6a240477190b5299a4024bd88ec90cfa42cc8308f4f10b64e427b3d319220e241435389032b824d340d498990c1238644b190ab120224243ce94371ece1a0c2b588cf112248ecb3a90551fa242cc47e8ff71216583448383cb268e15ac480813d036206cc4b190ab20c25d2c81897291d864054816816530ea5ca47e6815d20294d1eb0e8f29246240b4b3d8ec3086a4d1c7a74f67920657049a681a9121250dc65a8901151a46f459594451cba4c6488389050d4e626430490c7187e2e8c6158b652b6a3d9c8e891bf2fca595c4b190ab121a476c48195c1121250dc8838905196a4c64c4c90ab26ca21e47b58cf71d9e1fdc6949091323a159c43693f2a3b7242c8ed82d91a520db470e84831e8e5f7cbf388fd10ce12f40f7934b32293876480890d220e24148638c3f174630ac54691bd2b824d345b295b51ece47444b18b2b288a397448181a9237e5f94b2b91db1a520e1cc4c8e1d1c32242ca328cf91a1655c497c8c332b2604f489390d516f6241c63e8da31c463214a428c912d4e478c64b94bb2b0664e4690946b22065f748b99628ac1b242435384832fbe5f9cb06934b29325a8ac8ad499322a54b27b5cd0b31324c2c6159107187e2e8c48195c1269a06a454691bd16ca46fcbf296572ae2240459594451cba4be461995932156571c63e8c852d4e241486395b51ece47448938e2329763ba48f1890d1c3243545bd89632b0634848818d1d1a1e33f48b48f6b192255f464b9069320e556a767cc2b220e30fc5d189032b824d340d48a8d237a2d948df97e52cae55c44808b2b288a397497c8c332b2642acc4c95c718fa3214b538963121a324464b8905218e56d47b391d1224e388c6858ecf21aa2deca5d97fd1dd264dc9559855320e613ac20c56b119e3f4641888910f964d5a8b9d84f22e562668838905313223fc7e88903313223fc315843f220e241423e89090f3a61048af84f1119a23142998fe29fa33e54c2089089fc7236c7f15939921a342c80291e32b063244c9c515fb132240ca1b915f0e52123c70b989911fe21fc481862b087e441c482879d0f6250dc8af8fd128a96266c4c9107120a1a9c8638c3f174630ac54691bd2b824d345b295b51ece474448181a9237e5f94b2b89631c3e3e54c4095d9251a4aa44848cb526325a9442c8d2923b5620688389051c3e3e54c4c8cf90d4e62048638c3f174630ac54691bd2b824d345b295b51ece474448181a9237e5f94b2b9571224e258c4838c7d079659a47118909196a4c643ce96a5308252144868d0b2552401416c8da123c64be46488c85192e4b2c7a1993a9c3f441c48286a72b82240c8558e1f08fa123c8a187a70ee2609429a853312125f9c46d88dd22ce1344a7c8eb720b5450e70f90951c2e43ac48198993102441c54695c1269a31f48a18d292632242465a8ba3035246f45b291bf2fca595cb348cf9120a1a9c8638c3f185656d47b391d12ae2449c86a8b7b12c642ac4808b2b2612511472e92f923b6321444896a52ece4154c7798a331e9450e8838905218e30fc5d18c2b151a46f4ae0934d16ca56d47b391d1120606a48df97e52cae55c48938c7d2cd2388c247860b1c2e33e486a9319121232d4a42914312121e742479107120a1a9c481929b2bde12dc46e877f0e9e2174ac693552b91450e47e8aa303522dec5b289631746241485591bd12022cac98494451cba4be464296a7297607bc8da963d2afa3dac8b48cfd22864c9cb7891032c52233c44890550bfa3fdc9e99711032a0e1c82b8d0926456266ae09107120a240c85588793132623433595d92a1e22f42418e171c3e182cc0f9186b11b441c482988d2b82240c883934d31025c6c5d181a9151a46f45b291bf2fca595c63e9669208e0f2ca418905218e30fc61595b51ece4744ab8912721aa2dec0d889632156385c70f860b091e4f6c8759095271e18ac58b92a925f23214b5393a312065704855934d03524f6c315938f091e182c7668e17220e620482383cb120a06c416f98ff12121e743d889012bbe48646db81ef2b665224a46886710ba17f477793fd1d7e5a542fe8eef1f3a0e1c1129711225a3fdcc4258ffb1fe24229d1cd292746242465a879d286e3e84480957d1b6e577c7b594892b66480c764948d32ae17f468588911cca398c82a53a39a52))))) (q (q (q (ReplayFast.packedGroup 6 0x4ebcc6b821f0796440c1bd967b2ab2555c0ad8161036607bcc6080571eea569c8f052a9a1264ebc881890d31ae23fc76e93af2126635c47f97c7121a47d49d7909324e6242c1e598d7043e23fc1bd9557121a2d944808a8d237a2caca2297c712064354b098f692ff2471c8e492a929ca0b64822967b162e440c648900519f2342c61f970728025f840d98909320e2decb999449196a612469498f31b9e516c472920eaf8f4ebc849890d24e6242c88183cb2c960a64c6b97c72f9e42c2be3d273275e440c486890b21260f2cb2598871202242414c829727ca5f34be38904a4e7424cc6b93af24e62414484890d286a60cc47f8fcf215606cc0d88f4f12063b0c02c94370c564f6c889ce4911fe1584315948910f6635c48081ef07264f946e68f9b1e2a110477791131f4a16dc2d798aaab2760448074fcfb066424cc6b93af220649cc4828909121a2404481943729463924be7989b216160ce84998d7275e440c939890d1dbb24148fa954112023b74c1953d5afd23af4760848f2fd551b6a518e4911fe18ac9ed856110f64d948ee91172d6e3b04a36867d10c25f0a939c90324e63844481927329462424a1b991c9d8f242435c8ec727aa3af47fb885d1f9d42c648081ef286a4f940e28fc12911626e47f856110f618ac0f78d931b320a64057992330220714af991dd313549ce48190d512121ae465a97c917462a348de8901165651140f79103275e424c48698d7320e04f4b208b652b8249cc0d481b11cba2decc788d29216202c402b8db720c2059c58b95e918fa564a858c90312122a344869093275e440cbe48cb521aa635c48081ef2c82570493981b131e234a4a1b8ba3237a2caca228b651cba06a45bd90ab027a641c35c8f4f1d9242c463e9593162e42d47e181992dc53f0e85a887b20c23fdca128e491d7a21bc7e194e32db957a6af490b0ab2730fc54691bd12022caca228f6925fe595ca00980123ca5c1c984890d31ae6124abe8c3528b6564c71197fd190a328c65297f32d3e4aacbf187833202386484d8aa329c664a2858c8bd12121ae4bf384832a4149cec6b890d21264ebc48081ef22065f24b2095c1187e2e8c54691bd165651147b48b6525fe595cc008b6f027a5504c83890321aa32d44848d0b24e63d4cbe695c301624e3c858921316f6562c82694e5192250dc74f8c7d209256cc480838731e246740ae93f8ab6734a4c828e232b662404bd792ab31160e0484d55b3affa516c3ce97c72afa56cc394984929e22c5c67b90b52dc650b4c1198f31c764efaae0d4352b81626e88b8153313544fe485821f07960decaab959d1ee9430e9558f9d1dc661b27cec90b0c5651acb4f8f9d0872525ac19c905286a2404c8395c103de04f41c9805d053202bc8a3986d30663e6c7b9821b044e430c0c9913f22360b34876510387ea424aa12c4bd28494ebe9d789012126243448191031212390c48582d919f25eec5d189072b6e2a8c38d8799196a2c5447f90d51eb23244c6b9227120a603c6948b2b2126243416c9005151a46f47b08f69238e241c24190d1120a310463d8d0b236e58bc86496572392585482498f33166557cac597092a562d94bbb90329c8750dc483871b0f3223fc3158483117a528c43d8e4326ce3924a0d960b1d7a4dfc90b5103a75e240448395b71546242438d8799196a635c4869093244e24147ac9103273e34a4ace8ba3120643446488c4118f6342c54691bd0726017409e81ef2c822d9490991bf2b6a543488190931eb207bcb20813d120e242438d879931ae489c482959d1206120c48688bd2b7e3eec9b395211faa5a240d88f4f234a3ec4be5550d921633e4802950d1f523ec475d97e52f9608a47769657234a375c7b991c92c2a5a24a3490492f9a3b9cc798e5d3165440e47289089c87241c45e8e42abf7342c67f8d0f1a4657ec8814f5987ea424ab17ca8d2c5d4e7e174939eab7f241c45e87232b7d489e84983f5244d3f56c0e8f53271e57b63cc89030906403cb7395ed1fa9489e48392270e362422913ca8d237a2d948df89011656511497f931918f6241c849890d31ae489cc21890b05b2242447286b917463a7cc0096571eb22c548b190ab035206cc0d88e5d16f6539482490d325de34a2869c9071206120c31590d311ca2e8c48698431216401467c90d121aa2d9463d8d0b151a3244bb59095196a56dcc798aa330ca46c49ec5163a44e242448388e50d723a7c7ac890103de240c31581c502a657f44868907121223944808e9f03de071484992273086242c16c81530d723d643d88799120618ac24191631fb622dc8c892c11c2e10e47228e3711ba3a24a3785392569458e48388e50f32240c3158483201e458c46d8f890aaa10e4ae88e37267a57b4744946f2d4621d429c9539323d4bbe1b58f8530ed3d6648081ef120650dc483879921262434c21890b05b218ac24198d706f641646db813d215605b40b3906100ae3d3c76482151eb2403c97785552d45489e48089071206120c47f89090f321ae482c90ab1d3e07bc9a592272126242435c890711ca23fc480879920b24aa463d8a8d237a2d948df8b2b288a4bfc48190d516de4c2458b91b7206651445d181a916f658f4abe8c3530ca56d48e494e520923a7c0f7934b121a06c40d990d12632342cc6b900505b25ccc6948e71117a) (ReplayFast.packedGroup 6 0x4c24a4095d32c6648048b48c972d4e495cb3093a923ce57ec90291592f45539e48288fd11ba1ae424b87b9096e597492d94e72c065e9422585212c163e0c97d860d253a5d6433b907ca4e7424c1f99102b0432414be395ff11f93a0e47f862b1216564cc08976508fa11e4724948f2d6e3a04741875ca0ef477483b53d5920e5f1cadb88fca5b7478ca01d2cb2a8f46e4a5d8ff92b06432487050e3992e438ca5d95832a8e46e47fc90e121925fc4a0192db2601541e7a891ab186a541a7e0c90102963f02a22d1bd288a2402bf8cd232fe146ee69091baa1933484bf851d999fe343a8d4cc35235146e669491b8a24f449c8ec55afab5e4762824d04923b1475689391d4a3af56bc8eb4f659eca4322b1fd63f21915606ac093d4afa75f4c47e513ba276243aa78d4f1121d648ec91890ea73f0fcc9cf53dba7b6240ab33d6671201586eb0d8902a9ff53fc47e5103a632440c48451b59dce2cac8da982124e624028f2d1c923c9440e54691bd2f8e2a8447e93cf1dce3da459591b5304243244808d29120a424c35c9103121633e448190d52552571c0d48f6f16ca2decb339707096e5f9ab83d70711ca2e8ab83ca8d237a5f1c55088fd279e3b9c7b491b5304243248e391c923ca2e0cb27970718fa6414711890d200a30fc68598d72afa516c64296a723be478c8dc8ff921c2428c6909583196a52eaae3d7c711fa440c9549093121a242c48295c70796592cc4398d0ab8f5f1c47e84b7120a1ae4bf38906a5530fd48495103af8e23f425b89050f72597454691bd15424f3c7738f69165646d4c1090c9120230fc8e39093121a635c88192a92156258c0d48f6f12062d945bd91c923ca43545c196672c9e5c1c46e94372b8e31f4c828e2311ca2e8cabe945b2ffa5f1c47e84b7120a1ee4b2e92a92156424c694910312c606a45bd8c3f151a46f455093cf1dce3da459591b5304243247b78b83120643545b289012cce593c8e391c923ca5c1c46e95c718fa6414c6b88e5174655f4a2d8c851c4650dc98497e332022c5c83c83cb25ba5234c4398d0afc732d4bf157fd91fe4b7446990792076621cc6852dd920a5a0c72484971a5230fcbf58ebd25ba43ac65a97fca0f35f1c47e89052d06392448185610c5621ec35c84b711b66474a168e5b0b1a148c45a90792afd571e481871b117a571c7c3955525ea4f12954d7c711fa2414954988731a14aa654691bd2f8e2a8447e93cf1dce3da45b2890d2126240c95488e51746600459591b530424324b2b91e5206623fcc218c7d2092440c86a8b152776557cc828e23286e528c72485610c5621ec694964b3022564c1e5922b08fa5ae4bc95033af8e241447e9033310e6342819ca8d237a5f1c55088fd279e3b9c7b48b2b236a608486491c712024c244818b652066633c8e491e5120a440c954955918fa412486a890d212623945d1955f320a388ca1b849711ba12dc3dc965d1a52592cc0883cb2f262c5cb41887b2be6236c31585611c9248ac88b847d1d824b4c42288492c164db4bf585ef2c055e4e849890d2c960f2c67b8a8d2f8e2a8447e93cf1dce2cac8da982120662e8caaf8c3f31ae46aca2d8c852d4e477c65a9792aab35f1c47e84b70d725f9a954c3f5212549ce8198f1b2775440ebe388fd096e241435c97e7120d5f1e98c97c6a75f242cace837b2aae3aeac83d90712015f1e54691bd12022caca228f69238e5f1c9d79103121a49cc4858c9121260b6480298d7043e0f2c4818cf91a164354bfc961323924aa43159559162a46dcbf081b3036224240f78b7b16ca50dc9778d292d82635c486910324e6242c84982d912025f1c0d981b125de34a49d78903121250dc5b297e116f62cac54692a92ab22c548db91bd288a3da486a97f9238e584c8e48c91200a087c1e58cf91a161ae47ce8ee30b1e16442c690b517463974a1c8ec90cfa53947a794892df64d847d89737296a32d486188652ede1cec63e904931e66194c30946904b63eb29b0d8d712124aa47ce85910b1a240ca1b90b50cfa1ec435c886510b65dbc363915cad832414620961521ae50d41c9805d1f623d3ca4493e51e2a5b0465a9361228a3b0cb7a90c3088251a4885858f0b1a2e8c72e94cf28725004c3091272cf24734c79510b83662414a1a93e500ba06c4a448f4f1f6245141c9890b05b2087c1e59497062e095c8854f9db1ae424c9d797c71212240488192731216243416c86b9036606c49778d2916ca5f845bd81ef16562a349549559162a46dc481862b237a51147b490d52ff2471cb0991c91922401410f83cb19f2342c7ce90d7286a0e4c02e8fb11e9e52249f297371e2a5b0465a914520c2430c22094972e920ce418990cd2076621cbe48ba31cba5394c3091a930d263cc54691b731f6373c63e96512ed656dcbbb8aa32c7a541cacc8c349f3b635c486910324e6242c84982d912025f1c0d981b125de34a45b293af2fc22dec4848b2b151a4aa4aac8b15236e240c31591bd288a3da486a97f9238e584c8e490ab187e47947ce88e512113e7665a8ba31cba5c1ca008f9d320a373c63e945b2ed656dcb0d957d1546425474d5861951a30d4abe986115463a6a7cec9030c5624344858c9121260b6480298d7043e0f2c67c8d0b31e6328c6528f9d0efa1e0c76595fd1d81556693989012f8e424c486890b05b2)) (q (ReplayFast.packedGroup 6 0x58ca83bc62b0ac241da856c90911be2424856927322062434c6b89012f32242c85698d724e62434881823f1202424c174987706ce0dbc87d984b16f65e6467b838502a250d4be388fd0f6a125c54691bd279e2a847738f6920722c547b288ff165612dc86b91c71a1621ec74190ab1ede3d3c4818b653086472402d90d51df650dc31588e52cce31f49ed8ba31cba55f498594e523524efc86590f32c665a9c8ef91e31922325c65a94bb2b0646ecc0590e11e823474980947d2f5e62c494c8dd529a25db2741d7c711fa42b4c6b92732206243484982e9120240e487d97990f6a125c47f89031df6528c74198870f3a49da87dd7c711fa56dc48350ad921242b487d927331ae440c86b8a8d237a5f1c47e93cf15423b9c7b490931a1624345958f73162a3d94724890b19f2240c80282d921aa239464897e117462decc1c96572b5a557ca728b6520d255f48d48cb52b6e31f48659049290a478c8dc8ff921c24324ac194bb25965a9c6518ca528d658cc3c195272a0d392654691bd2f8e23f49e78aa11dce3da47b98b151eca2cac3da84b7215a125c93998d72206435c8e390931a1621ec48190d5286e18ac47294a30ac22e8cb2b91c9196a56dc63e8e49215606a472e93db16ca2deca7290692afa46a4865930b277e58ccb5394bb21e63ba48f191b91ff24384864966122d2324464b947d28d6549c70895d29c935f1c47e890d212643ec9398e490796592cc43879d24ed39267b98903294650dc72490ad0ac218acbe388fd0f6a125c939890d30225f1c47e98870f3a49dac08d8112b26523c23e96b70e523a0493b875d1f5617a42f78e5ea1e73244ad753bfa94658e4708cc411c226472985c8fd1a32346c98593bf109a4064c5290f29ee75f1c595984f22062434480839311fa1ed425b849721f649ccc6b90d7151a46f49e78aa11dce3da48e390931a164c2409e963f21b2386448190d511ca2e8cb2b91c9196a56dc63e8f732f8e23f448090ad220643ec486813d120650dcc6b9093286a4edc85581b303623d3cc728ec31e46070472497b71dde3e94a67943928e14edebe388fd24e643ec4869093276e0f2cb2598870f3a49da9dbd7c71656613c54688fd279e2a8477391bd1ed22404984963f238e42b48819273092e24343da84b7027a436448188e51746595c8e490d516ca62a4aaf94e531ae0e4c70c95b718fa435c9db8b7b20d255f48d490cb262232d46858cf7290a396cc4392772fae32443d0947925b5396e65a97c71656613c54688fd279e2a8477391bd1ed22404984963f238e42b48819273092e24343da84b7027a436448188e51746595c8e490d516ca62a4aaf94e531ae0e4c70c95b718fa435c9db8b7b20d255f48d490cb2622158443d862b286e342cc088c91289a3104b41965d1cb53dce4858cf9200a0b645b28c912fc262a45bd955f20d25394abe8f72a76f24049db81672795396ec8e8e490b82396a856c90912064354be388fd2b6e31f465a87b5096e2a348de93cf15423b9c7b48b171eca23fc24b90fb24e6635c88190d7238e424c685890d12022cac1c99309027a42b486c98cf1c3247245b28f5129ca46b454691bd2f8e23f49e78aa11dce3da458b8f65238e240c47f890126122cac85698cf23922d947a894e531ae440c25b890d0726125c09e87b521b2386486a95b718fa32d487d927321ae424c68592a1035206cc0d88b7b31ca4d34c4881c12352541c86591d72c665a9ca5d8ee92e4233dc80291e31922479a950d7c711fa4a84c43879d24ed4a8654691bd2f8e23f49e78aa11dce3da458b8f65238e240c47f890126122cac85698cf23922d947a894e531ae440c25b890d0726125c09e87b521b23864adb8c7d196a43ec93990d72126342cb2583cb11ca33dc5d191ab2352432c988948519224b2ca2694bb254231028d6c90b19f2401416c8c912fc249ac5bd9485235a478c8d493d4a3cf46e464b8ff928fa4384b3090c8ae435a9ca5d9103121a24041c9813d2e4249cc685958323ce46e47fc90e121924b9c7668c9121c551e647e8d191a3651e4a2e930b109a6574bcd52a1acba560c950952ea7ab432ca01587fa4d65132aa3d4852a8d5e9e8f197a6aa8f478caa350fb920e5f1cadb88fc9ee749ac8d4948521964b6aa97d1e72a5d51368d490cb259652ec77496392c66325ca3e966123ce46e4a268ff89c33240447e976d25563864b908f732166149487d4f73a8d65a7c7b9987ea4e70fd4849544da1c24324a2697f0a2075f1c47e9093121a635c482910305d224243dc84b72cba49cc481943712020e1c0a886b927aa42ac0d981b130de5cccc4b890b28da23fca5189a10c563924c108e150e525fa493b886d253a5e8495353d5af8e23f4939890d2126440c17493d5120624244829437092e5d94bf595ff121a440cbe388fd121212dc482890102a2424c174927331ae0e1c481943727aa5f8435c983b209a5d9424b97eb29ce42cc65a8b6521aa324459588dd2b6e31f454693cf15423b9c8de8f6930fa2dec94a945120d2593cc8283d907aa18dc31c8c3f174655f4b1c95c31d8e582c0e6938f30e61ee4b2e98f11b2636fcc91890b26b25c449ed8ff71f5d570e5d18a8d237a5f1c47e93cf15423b9c7b491c730fa2dec94a945123ca412461f89052126342cc6b844b2d0623fc58b95412b86) (q (ReplayFast.packedGroup 6 0x4f3c5508a8d237a3b9c7b48b171eca471c5d196572392242485698b7286e12dcb00906f0f96237c47389bb11b62404595813d26125bf4a728c912cba241462090d72802508448288fd2c96621ca3854219a1232d4adb942118fa630cad796332d4e325ca5d8ee923c646e47fc90e1219259848b4947d194632943c18b652356574c0d4937128e2621cbc1565da15a23f4b7b87cb0f6a233c25b88910d0647acb2e8ea3310e592caf095a32b55592e480813d079642b4c6b9435072640ecbaa964b064a090401e805b296a070478a50d991fa4f3c5508a8d237a3b9c7b48b171eca471c5d19657239223fc24b89090f6a42b425b98d7121633dc83788df11ce2404595813d26125bf4a728c91196a56dc63e90d911fa56dc63e8cb519222e8c9e78aa1151a46f47738f69162e3d94b2b91c72392242448588db165623fc48093092dfa53944dd88df215a33dc3da9437096e635c8f5965d30821e2c875926b290a3a8c86b97d32352432c96594bb2bda3424484943712163a8c856984111fa12dc3da965d0d0622443e58497119e237443c8e652f0e5b5c94e8de12e4a56048598ff731425aa286cc9051882435ca0098b320925214a1094e12c664362a10c8fd279e2a845468ba3162e5bf4b1c97d3962e23f49e78aa117462a345b291aa9d4742b446788fd092e1a0caba9841096e1ed4b2e88910f96581c95695811d465f4a86cd6a7192e3424a5d839321b2508470c947ca7a3217ca5057d38ada5f4c9ab588f8f3a4dba78dd1bd1dce3da4b1f8f1b1ec95086a10988f27a143f647e851f088a43ba89dcdfd06193a1648286831122581c467902d1d0a2412b48d6912c8202c489d56d7921642b4c6b84351c564dbc37a8fed2dad5e0e68488ff31ae0dec856978321fa4874891969f1e125132b16c8df096e42b4c5b81a90f3a1abc0f598d7120a6214b52960711223fdc37b86c926de4064b16983b11ce23743ed85692f66596c9ef5321921641bc67b94013166449caa394852c724c84bd3557199f262bcab8930f1a32346cb19884306a25a9c64b976d28053c267848c40a9c3630c65a95b718fa551abd9d74b2f6557b64858cf720de5084ac193d1a37243248708ff991ce3fe2927ce6d2585366e14b8d9aac0324244839601249e12ec92684bd215a4e1c480871b096e233c9e886812bda07bca70805d281a533c81693252ae6236c3158799090623743c6906d0ede1ce47c490ad119e405c29e93c90b5a20dc94e855b2d613e2627884391f12156c80753d1920e242492784bd215a12ecb0093870e36533c816924d0d024f44ab9862b0f32120c48296a52df63a5439c855b201d493e483924f2c0157b648395b711f9580648488e72c02243c5958a8d162e46dca2291bd1ed2240447f93092c7e471c5d19657239224244838c7b215a635caf687db0f961f64b518cf921aa4c4c86b8c9121a250dca678b653152617cbdf94e5035249ac5bd98492afa46a486592cb23be32d4bf39634af7f23fc480813d2f7e242485695ed120e50dc81696ad1ea55efeaf690ad1212241c24196010fb21f6cb519437205a233c38d890f120223fc3cc88fd2f7e125c408886524c25ab421a925f2a665fbc27c85010bf54c4e48389092bda42b43ec87db2d461e6448286b9262557b6b00890f16562a3458b91b7288a46f47b4890111fe4c24b1f91c71746595c8e4813d1212241c63d90ad31ae32d4af688fd154607bc5b298a930be5394a7497fb16f64354c24957d2352416486b805d2b3a432c64890d120924b2ca5d8ee92b7e42ac7a78ec9042a510cc2898091dde5fc485688cf120e1c6c3cc8483117a3de47dd95211c124da431886270ede5a243fa8f8b111220a2bf8d7f128fa325cb1996392a0e3104b0690ccab7f31ec5d18b2b151a2c5c8db9445237a3da448088ff261258fcb2b9601121e04f4af688fd03de2d94c54985f2ff62decc2490d52afa46a4c6b905921ae432c8e391c929ca241c4848c91209243449658cb529763ba438d8f53038a4e3c74f8c412c7258cc64b947d2fe256fc7bc505991fe2404af688fd03de241c4848799090642b448286b90e363a7c82c96a5245e4d2c855960d1d295feea7489012bda23f40f788ff2c02243cb20813d120e24243cc98d72ff65514af897ef242a59bc9c782152dce1c6cb4491a51d3e24148e7805d27e23ec4a3995172da63efaa74cb2b151a2c5c8db9445237a3da448088ff261258fc8e38ba32cae4724b00890f2bda23f40f78b653152617ca729641196a241c4848799090631ecc6b890b117a56fc86a952129d206a40d88b7b309255f48d490c721ae56747d890cb1e9e3244868871b2bd24124b448c41234a5134be58d08a18f23fcb00890f2bda23f448589072bd22412a74d601121e242c48389092b7e23fc480813d2bda23f47a9938f0e363de2af6d5b7120d43f617d82ff21f93de64838799090622f47dd8f792a4257b29e4d3c929d1493685693870f325a8c92694949e1715847855635a9763104bf896392c69500ea5d947d2fe1487e61f921eafe3242c67c97f0a00b1e6448457f1b11e5bc48dc8ff921c24324bf890051a124c02bd3c90b19ee41bcbd35571aae24c3cc6191272a8e521463e91e321a2500aaa3d63321e65a9caa358fba35263ec879948523c646e47fc90e12192560ca5d96a7218e) (ReplayFast.packedGroup 6 0x6104c2c539796ca24249cb88e72c023d9448490ad316e224448291f531ae5674480813d29c607bc7878f9b286e5b241bd83cb043e550446f87cb119e5904a49885b29423af489d98d7121242b4c5b96011eca224448288cf12021f2cb6481ef027a3c3ca718f9b23ea5904aef983b213237549558ba3151a46f459594451ed24bfcb2b98012c2a435c62090d526123d4ca0088df2b3a32448ea94931a1232d4447837b2f163fb408281612d2252ac75d8b1716f6088cc248ebf2afa3b34a26921d18fa10b4241879909f144eec5e932922125deca5582cd03620414a7d913b20994e5e48488e7272d577ec6b959d29260dec09e81ef215a5f34aef81b102ba52acbc590d8a72f5804c6b96c9043e242446f90ad0f963d9448081ef316e50dc4679641272e240409e81ef215a233cc6b95c11dba621435c868330823fdcc2c98ad310e40ea9cbd3972b3a524cb328fb11eea3aec96295ab097a60ec46e8909215a5b247b289010f9607bc46798bd0fda3fb4ab18e270f3a4dbab32d8d706f642b408297692f165992a55d4931f623dd4a5553978f96233c48286b90f621a0cad293970fda558ab64c909215a5b2448488e72c023d9448490ad316e33dcaf291f51a12635c65a890100ba435c5d18a8d237a2caca228f6916ca4bfcb2b9801027a4c2446f81ef286e4354a1a94e311224264c288f9b188258549558c911ea650048ea93d1290a21e470695ed244a44a4a5d53d1921242b465a8891188250dc9e88ebd2d46216c67b890911be42b43e594010f3a4754a429237086a57b49b794bb1c5e4b2ca5298c6a86b3d9448490ad316e24040f7960119ee57948fa8d0931ae32d486b8ba3151a46f459594451ed22d9497f965730024c2446f87cb286e4354a1a8c412c2a59b485a8b17236e62a4aaf940122de1564b458c912c2e31f48659321224e2deca4297d51b2e57b28b7d601121242b446f98d72bca435cc5b8f65196a47d4684943518822e8c54691bd165651147b48b6525fe595cc00961521aa2404984943703de59b485a8b17236e62a4aaf879d10ae237446d813d0f96233c75e96a31c4e4dbc7f68c9122f245bc886867b1dde15ac80c977d212a19ac551819118fa46acbb6987e9ea751145d1955f1cba62a47a9979d236d4f469e894ceacdb2424b3690aca86b2404af28f6531ae580448490ad316e47d40f7943500ba04f4aa09437119e1ec434193b52b4a56ac77788332efa60240c98197072e09c46e392111d9a487422386fd0de950d64dd8908a3eb240402e98d72b3a04f4aa081ef215a47d4a1a8fc12b8261b4c8398932f6e418478c94891eea451c75f83190326065c1f88dc6abcb240409e90ad0f962424c5b9437119e3d94482988511221ae43d886832f86579485689051122242435c86830f625f0cc2087cb286e233cbf08e151c1e5602bf0d0ad120204f448498851fee3d940f798ad2e96241444886b90d061ec4be196a511be1f2ca1b88cf2c02239c46d88dd209a5f84adc90ab1cca398c9ab95eb0bf93996856890511223992af2d5a526725794af0929d08fa558471595730fde1fcc1fa900eaac3558c3f587e911ce403a8d1c2d9324641340a191a2a01f403cab091869b37239c6cd94f1016258c2c33cb2b151a2c548db986712013dee485856110f642b448288910c5657cc88b847d08f2487485a8e39314a3dea864d0c92e7250b2b73c4b70f325b9c77885072281413e25b904f0866140cc4753afac824eba86cd32931793d9648490ad11fa50dc7b29387299e4364c439470a1b3242446d88e721b22a3455088fd279e42b47b294372dee52544808b2b309e3c6c8de8ee71ed2471c5d1965723925a0cb0a8c4131ae581c86b8ec3216a372467c98b72c0236bc1e59387299e237486a97551a12597458a93bb2802593475b8eb92202466ca3b92312b422d945bd950729c159367b28909286e42b447e96f7292a597446d8433270e593485a862b119e237425b879d285a3ecc9a995cd207e1484291936d0baa174c6d89174a7772a345d1955f16ca4eeab2ed8d72c02242485698b71b5e0f2c7b2943711fa5bdca4a8ec32c0e436447397551a12236c5468aa1279e2404595984f1e3646f47738f69238e2e8cb2b91c92d0658546209387299e413c7fb90d7249a31f485a8dc919f218ac24b88cf11ba12dc86a8cb52cba557cc59940110fe1e74a1695cd0a425ce47729547312a58e4129824d2afa507491895a116ca4652a0ed0ad31ae466cab194e3283a5444aba565da6122d94c545755a86a5d5286cc8df121137264849437215a3d949c394cf0c5623f424b88cf10f615846e489009b5f2424a1b90ad1eca4e1ca67862b11fa125c467890b10f615844808dc9adee42d4a4a90372946413c21994e31b923fdc2d481991b5d3d9647e89090f6a42b4c5b9437119e2a348de8aa1279e3b9c7b491c711ba12dcb008ba331ae23fc58b8f652cae472486c821f06f6597467c96f711be239c4dd88db23d6435c74295511a122404595813d26125bf4be994e523521e74b4394e12c72310444886832b56112cad195330dea21947368f949d0b621ca3851ebb1ae087c85698b711fa241495691eb310e55461e582d92aa20c548c952ad91fa1ed4a1b90ad119e12dc4829607255a3a14341902d1d52496c6da92f4acbb23fcc6b90d911fa)))) (q (q (ReplayFast.packedGroup 6 0x385470787290d821a043ec93ff2b2e45e474c976911fe18acc6b98b72d9245c42b594f500ba558c058814f11ce47dc2208ec91b2658c485596e704824e646ca890b0796087cb09963b04b662ec797962700fa44e47a28ddb1e6d584eb0089091eca42b4467890103de550470a8e0f0e521b0434087d927fe565c8bc8e992ed223fc31598d7316e5b248b8856b29ea0174ab180b1029e239c8fb84411d92364cb1890ab2dce31f45468b2b288a46f4b098ba3257e60e472e94e51dde3c5465a90d711be3424c5795530e5233e448588cf19225bdc89394852ae23104a04849b21fd5b9e24187990e7e5b9c27894ef0a7a5032ab1c909215a62dcb008f652d92550439486c10d021f649ff88cf2b2e45e474c91710ad65da447f862b29ea240402e88e71dde3b2448581ef1e9e558c14c8f7527ca524c8aa8feb2f9a469c7d9885732313ece8d38fb2aac7242485698b72a823b247a796011eca5b243ec976911fe239c46f890b120207bca788e9d02a621fcab1591991fe1e74c8c95f6b29b5b9c39d994ca9eb42b44679858aed342b446795410fb2565c34091710ad63bbc8bc89090e521b049ff8e991d9262dcb0096c912160f2cc6b821f1eca24040f7813d06f65da4a7a8db711ce59049d78ebb310a5a9402b8e332bae3b32aa0d5971a12242485698b72c025b2448583cb31ae087c4809437119e550447f862b270e42d492694950866533cb518c7d1d863c14b3d92310fae525cb03983b11ba214c9e18e891cde38b48d398a72b420a64c4382971eea4f947a791551dde57e4760847d091e393c27d87892ad1568648488dd11ce50dc85688ff270e533cc6b98b72c023d94c1d8cb521ae5b2448583cb19f22a34595944521aa2e8c8de904f2e0a568455196131cba2d945bd983929ca3244c33926b2afa52148d490cb259652ecac196f123723fe486490e0ac0f242485698b72c025b2448583cb286e550447f90b50c56525421998d7043e59ec9189497270e533cb518f05249a31f4acb8cf9119e435448296072d4a1a0c2238aa32c3a236c46e95b931a6239c85688cf120a1a0cb0e8c3f0fae48c468483cb151a46f459594451ed2471c5d197052b4242acb098e5d2ff22d945bd96ab23ca619c405957d1a3658e465a98faacf72424a1b954111fe42d443f95629d3b06cc05781c49b3336640d894f0aa83565c48490ad316e5804b64890b0796635c10f8f65120207bca1b9541027a0decaab8e9d24621f6c3eb902d2cf642fc6ee94cf2d463b0c8d38f75232637f4701805d11ce21944299641275e572c7d8916520223c4c7f5816112020174c6b990f1e2a3fac75f839728865c5c1608dca9c075804c6b96c91216087c48490ad316e0f2c74e92312cf61f5c1bd9557286e40b47618f75232637f485f91a70fb6533c480813d2a82565c7b281ef119e2414c4296a50d06111c7fb8e2b2c3a239c46d88dd10a65c14b2095cb2b7242acb558eef1fd6058448098d71e2a3fac70194432e2e37ec160839f23da3cba808c90100ba37f409e81ef024640447a483e52d020b3c1cb90991f363afc703842d1e0a38bc222936f0f324142b55d5f92d553a76b0098d72d92242c10f8909215a62dc1e5837b2aae2404acb8f6503de50dc74e959d29f6237c48454fba9f64ca4a5588e72c8153ee480805d31ae44fcace890b043e0f2c1bd9557027a55040f790ad119e45c47778f151fd60e5c4739641275e44f4a4994ab1f6247846fe90bf04ca53ec0af82c128513b36485990f1fd6589c0ae91389d3b240409e890b03de233c48286b90f621a0c73695dd2d4a5f0cad598bd1dde3b0c74e990f1d82239c76696412c4e44f2acbd6c912163d9448081ef121242b4c5b9437119e5804acb88ff270e533ca128ec90e521f6434093ff11be239cb7b906100ba3f04a44940d2f6e053c7a79922a0c342b4c6b86c72d4950964849437215a58047b298b72d92565c47f9387299e18ac48582d90796635c10f890103de42d4a4a8ec308665094a4b8ff7062a0c641888f1502963dd446f9192af6f3f04a4489010726017448582d90796635c10f81ef215a3754bdb9061039251ec18c8de706ee428489a559792160b641e598d7043e24040f790ad027a0dec8fa967b28f662141889596ad933d9448081ef121242b4c5b9437119e58043e588df2d9223fca51862b270e21ec2b0949511b6533ca1c868127fe384c81b94e31112223c7878f0b31ae42b4448890511fe528ca4a8ec90c561f2c4808fc12912216c9e384411b9a06cc473989a9e175ef442d8f0b256e3b0423e95950fde57caacad5950fee57caacac56110f645ec88b8eef116a44ac83385b30f565d0a81bc909286e42b4b6488ff270e533ca519439292a384c3e593ff0d0218ac46d856110f63d9448081ef119e580481b959511ce2374a9890ad11fe50dca5194951d9218ac46f890103de62dc7f6805d1f8262b4ba59489209a53540d993db22253fb6a1b90ad11fe4e1ca6794a32872525434088cf120a1ec4c2092c2aa635ef48bc953110561fd47f687ef1dde5b14bbe8e391d824a7483b847d091e17b48b58f991f6d5b1685688ff286e528ca4a8681119e4e1ca1c94cf2f7a616271cc8ff1c72629421c96c4ad9324247b298b72c025b249cb90ad0f9624040f788cf0e521b0434093ff0fea62f48fa89051122) (ReplayFast.packedGroup 6 0x528c440862b1df64e1ca4a94392526533c340917f2be61fbc42e8828ad7f2424715890b11fa240ca1b9601215a635cb7b8901207223fca519494a85f50bc76088612d7d4a4e47f843925255c2e480960105ea0bcc1749231215a233cb8592c700ae42ac9ed97d9243a538cae74e2b921238ac82f890331ae580477d8ea32c020ba49188903286e241448590ad10f622449c395db2b4a382c7bd87ef2edd3a8eb008ea302a22402751c90b1212240c715862b2c0242b49c38ea310f624143d886830d722244be195f311ca1f2ca1b95dd1216242471590ad1d4621ec48287b10d061ae444897c32be662147fb9841119e4b0c397918d295262b2aeed5a52bba5f6448087ef1dde4f6c0f79573218a42ac0e6816729453a8e48286b91206236ca1b8ea29c57240c48488ff1c56576e482960105d2240435c88db319a576c9564e2b921224143d8960111fe051c85698d711221a0c71589010d5e45b47fb934103de242c82f88df26ba090c1af8f4f3012413477798ad27694d76856890b0f96580471598d711fe24049a081ef028e0dc4482890926ba4ce4b4a96a324fa6072b4ad0ad12165804c6b88ff06e224040a3935d121224143d8868311221abcbe187cb119e1e74b4a4e2b9206242448586af286e241446d8ea29c1742b448286831c1638ac9e158a591fa6294b744f71ac023dc41f998b712113dc67b898b712113dc6b008f7102a224027b8d6011ee2635c48498d52c9208fc1228243120a3d3cbf397cd12013dc6b008f71028e242c47f8ee3120610fcb8f4f7192163dc4c2195b69ee3242448184832c0242b4c6b9649047e09141218f71120a3d3cbf384bd29be5a8cb0591511dbd56de47f95b731ae58041b8959f24f65802acfc3632b3e576c48055b7ab6e23f2c6ad60131aa635a82fd05f316e242282fd05f1206241c2419601215a635c1f9890102a207bc4678e9f1ba64014a2b890b117a610c47f9039273e1f2caed949f0c4218742df93ee9d3f417c48081ef2c0205441f98903120e120c85689050d063a7c315889112121e6438d87b1245e1abc8ae8e952c3642acc0e91409d3f240482f890311fe24248568905120e48bc3d8871b2c02635c9a0868303de05441f98e9f0d72224447297c3258e59047c98e591e9e3e14bca890aafdf4e3c31097eea0bf23f4adb8906af2b5804bca98d69cab240c72a905f21013dee48289031216158431590ad10f61f2caf986b91ef64adaaf9d0ad12161f2c48185612be6477488b847d2435576eb0082f505e60fccc6b93412e15420694e8ec1230b11f48c25365a6ca4204aed56019206580447289089cb3241c85688bd30823962b00d0ad2c0224247b298b7120207bcb64959729c6271c78791f51d921ca4360868127fe4ebc74e829927ca3e6c85694eb1dde23fc3158f0f29c6233cc6b885b10a25afcb9592e1234a1e343c49109064e45ec74c8ec108fa123c27b8e570ec13a7648488e72c0224247b290ad119e62dcb64959723ea3b2439486c1275e23fc31589c727fe1a0448583cb1202237c42d8e9d0296053ca448f4f1c2a266c3c68fa30936526c77295fd2d8638dc9704e15ac0224247b290ad119e24048fa8e151c1e3b2439486c10d02565c4e393ff316e5b249d788ff0c56224448298d71d3a053c7a7814b2912653463e890b0796237cbaa8d091fd25c14428885b11b632d4787888f29c607bc5d197d72dee2a8ca0691b72e564c1497091a50f1254f4a53849b27123b028dbcb2b151a2c548db88ff31ae241486b8c4119f2242c8de94451ed2471c48081ef215a233c59e912b2c7e5f6c0dc9657239239dc5bd9615231e46bcb7e91a92c7262cc8319546a5c34b84b964e9d90a2216c46d88df11fe18acc6b90ad316e22444828f0f111e2224a71890b120207bc46794eb1f363a74b5f8eef2e56366c85581a9036252246e684411d1216ccb6c84b70f1a5034ba197b71d823a648bd56d9a15a3c3c4478889119e5f5c96686010bfa123cb6c8ec1234a4e0a9d7d8d7215a2244482890b0796087c48081ef11ce4eba8fad8d7121242b4c5b96011eca565c44889051e1e223ca7196c912160f2c10f890103de50dc46791f50c564e1c85a949508665a8c761983b1b6e623c14c9887052e3dd4a4997d727ca3f046e8949729d63e6c85f8eef11020ddc74490671db220fc8bd932922125deca45588f9212239cc47548b859a522ac47d0ad31ae2424c5b96011eca565c4488905286e47d49c394cf2d465b2448583cb0c565254219988f209e538c7878ec31b6e42d4782924d18fa222448088df10a25d546cc8e6f1c5a3a2468490eb1e76568422882e5292647cc7a79489228e39fc2dd98cb2daa3afc7688ec10f3a393a6dbc90b120207bc09e837b1f3605840b390bf1b6e02bca4951f5921258047b295972d92239c48088ff215a62dc448890523ea538c09e81ef1e1e3e6ca1b86af11be635c485821f07960decaab8dd5227e5674c1789c7119e5904b4893af2bbe3ec4a49913d29e247847899165217e42ac42d911f20223af2acbcf65120207bc48490ad316e233cb0098d72b2e550476487290fb21b0434093ff22f245c474c8eef0ad65da447f862b11ce53d402e95631b2602c40a791f72c623fac22096e7075e5bdc3ce86cd04b661e485e9926adcf58044848f65215a233c48081ef2a82)) (q (ReplayFast.packedGroup 5 0x1abcbe18903286e417c4678dd911be412c85595a911fa07bcc5e88672c0162f6c5e862b1c56241448489012c020544c6b8dd9120650dc85682df1122237c82f88cf0d5e412c0d88c9121aa1ec434198cd17462d9490a8b7b151a2caca2292952abe3dc463e8b17309255f490f8c97237a46fcbf29657320a5a9cad488fd26823dd455195b523ca41248558d0926125f0c9c78f9720ae5a7c65a8f4328fa3ba4b3091e32376602c8708f411a3a4c048ec8cf9240a1f2cb31936525624802c5ed0ad0d06580416f98d706d6240cc5e8e6d2aee5e2c94e8ec1234e461277dcefb048a090c98c8f4f2eb64134825872f315a4cac9994efb9206635cb0088ff1df618ac48287b1215a1a0c44897c3286e376446f904b2156398442a8e0b2059398685686832c020b7cc6b836b1cc23ca472a95771cce1fc4abc55a9a15a241434195a92dee56aa825c9050f6242b4341960120961cbc433924ea42b417c715960103520b7c85683cb119e635c4818147120248546e989050d06224448486af2b965804c6b8dd32c59572e47e93411eea572c726872b204a6162715d05f12065804c6b890b121238acb5f82f305ea50dc86b94892b3a23fc3158efb120205441c581ef00ba21eca2b9007252642b446792312c020ba4a4f890311fe18aca51942f270e3af49ee86812e155676b0096bf05e60bd486b948931ae38ac484959d1e9e240447292c6a1af242448196012d7e0ba4c6b890b20be23f43da84b721ae23fc3158efb10f6629447f862b096e1ed4a1b90ad119e48c4a5193871d7a50e4a67868122fe559470997bd1f96643286bd8d71c56435c48188fd12162424b5f92312c020ba425b97ef19ee43f465a93cf162e18acac6885d21654f3e48188df12024c247b88c7d21aa2a348de8b65237e23f49e78aa11dce4bfc8da9451096e63345d1955f16f641a4abe91a9219656d48e494e5165650dc68490ad20de5804a8390f32c665a9c8ef91e32976560c8dd980b21c23d0468e930122d2574c620868311224ce4c8e95a32fb142ce8599362a1fb42b447e88dd11b6125c25b87b5286e233cb0090fd29fe147c9bc90b30c6e43bcc0b97ad1c621e5491e9813259a45dcb549064afdf23f4bf7890311fe2424a1b890b215a528cb7b9494afdf240c48589092d7e48c4b0082e9120207ac47e8e2b096e5fbcac690ad11fa237424b84b70f6a5804a7f851f0bea18dcc0b923d10ba4f7aac6c90b2c0242b4c6b86af10f25634a38885d10da487479293df221a50e4bd686cf2f115afec6b905f1c565afc4848903286e42b44679601047e242c3e58901283e05441c5903903de3bbc1b1900711fe) (q (ReplayFast.packedGroup 2 0x580471583f3316e2422715ce2b316e2422715d6011c56635c856926d120142b648289090f62635cb008e2b215a0b7c480815111221a0c357916d1fee417c4678efb120a635cb008e2b215a224448486af20be233cbe1824504864c647a791a320955f0e48289090f62635cb008e2b215a24040a888910d06) (ReplayFast.packedGroup 0 0x12065804ca88900ac03)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800080000802000008040002000000000000000044000000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800080000802000008040002000000000000000044000000810000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800080000802000008040002000000000000000044000000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 86, 90, 157, 174, 183, 205, 215, 235, 251] 0x800080000802000008040002000000000000000044000000810000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
