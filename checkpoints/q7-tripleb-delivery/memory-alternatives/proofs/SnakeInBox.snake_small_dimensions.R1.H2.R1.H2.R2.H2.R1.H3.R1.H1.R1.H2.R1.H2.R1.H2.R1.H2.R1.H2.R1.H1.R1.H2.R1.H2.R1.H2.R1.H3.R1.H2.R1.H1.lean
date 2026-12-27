import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0xda19416825)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1528f4))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x10960b264)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xd5da4346)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x13be70280)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xb6d66234)) (leaf 0x15e27c4780f)) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x12163b272)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xeddd4254)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x148860)) (leaf 0x1f23dc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1f61ec3583b) (leaf 0x63e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x113e2026a)) (leaf 0x1da3346584d))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x12789e)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x144858)) (leaf 0x2023c4778ed)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xc758723e)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0xb215422815) (leaf 0x130e5a27a)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x12f82e)) (leaf 0x1f22e45b839)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x164ec2582)) (leaf 0x72064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 25 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(prev h 10 6 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 39 7 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 1 7 (by decide))⟩,(up h 71 [79, 87, 7] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 32 3 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 17 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(finish h)⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 28 4 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 120 [119, 118, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 6 5 (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 36 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(prev h 51 5 (by decide))⟩,(filled h 49 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ee1dc39867) (leaf 0x15687c))) (.fork (.fork (leaf 0x103145) (leaf 0x10de14426)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xdcdb224a)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x10aa13) (leaf 0x141e7c284)) (leaf 0x1d2394718c5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xbfd782ee)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x128e4a276)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xf5de4258)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0x15deb4566)) (leaf 0x1f636c5d87b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ba36c6a8d3)) (leaf 0x11e23445883)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x13783e)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xe6dc638a)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x14ce9228a)) (leaf 0x3e87b0f41e638869072)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xced96242)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x136e664ca)) (leaf 0x1be36c6589b))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1035ff260)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x1021c434831) (leaf 0x14f8ee)) (leaf 0x15222414809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(prev h 26 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 12 6 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 41 5 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(prev h 4 4 (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 34 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 19 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(prev h 49 5 (by decide))⟩,(up h 125 [109, 93, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 69 [70, 71, 65] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(prev h 15 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 44 6 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(inc h 8 6 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 38 4 (by decide))⟩,(up h 109 [111, 101, 77] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 23 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x20230440841)) (.fork (leaf 0x1ea1d439865) (leaf 0x1548f8))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x133836)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0xd9dac248)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x13ee76282)) (leaf 0x1c237c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xbbd702de)) (leaf 0x1a228448889)) (.fork (.fork (leaf 0xc214427849) (leaf 0x125643274)) (leaf 0x1b23544a855))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0xf1ddc256)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x104169) (leaf 0x159eac292)) (leaf 0x2023e47b8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1722dc5a8b3)) (leaf 0x18624c41803)) (.fork (.fork (leaf 0xd613c25843) (leaf 0x13683c)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xe45c124e)) (leaf 0x1de2fc578a7)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x14968b514)) (leaf 0x1ee3cc71873)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0xcad8e240)) (leaf 0x1b62744d893)) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x133e604be)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1005f93f0)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x1696cb29a)) (leaf 0x3f07c0f01c030040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(inc h 11 7 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 40 6 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(prev h 3 3 (by decide))⟩,(up h 72 [68, 80, 104] (by decide))⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 33 4 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(inc h 18 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(bitC h 51 0 1 (by decide)),(inc h 48 4 (by decide))⟩,(up h 124 [123, 128, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 65 [73, 97, 1] (by decide))⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 14 7 (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 43 6 (by decide))⟩,(up h 121 [123, 113, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(inc h 7 5 (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 37 5 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 22 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 52 7 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x2023e440879)) (.fork (leaf 0xfa1ec3986b) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x110e1a268)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xdf5b736c)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0xce19431823) (leaf 0x144e82286)) (leaf 0x1e23a472869)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0xc357f2fc)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x12ce52278)) (leaf 0x3d86f0d71a43184b056))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x12e8ac)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x1616bb296)) (leaf 0x7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xb2d5e2ba)) (leaf 0x19a2744888d)) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1388c0)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xe9dcc252)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x15069928c)) (leaf 0x1ea3cc6a875)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xd259d338)) (leaf 0x1ba2f45089d)) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x1408d0)) (leaf 0x3e86f0dc1b63486505a))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x105e04406)) (leaf 0x17a2ec5a83d)) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x173ee02a0)) (leaf 0x13a2540e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 27 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(prev h 13 4 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 42 4 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(prev h 5 4 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 35 5 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 50 5 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 0 6 (by decide))⟩,(up h 70 [72, 78, 102] (by decide))⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 16 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 45 6 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(prev h 9 6 (by decide))⟩,(up h 78 [80, 94, 110] (by decide))⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 24 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1622bc1882f)) (.fork (leaf 0xf21d439855) (leaf 0x1538f6))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x10a60d264)) (leaf 0x2023045e8b9))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xd7da8248)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x13d673282)) (leaf 0x1ba3546685d)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0xb8d6a236)) (leaf 0x14224447889)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x12363f272)) (leaf 0x1e636c69853))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x12b8a6)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x1576a7290)) (leaf 0x1fe3dc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f636c5d89b)) (leaf 0x3f83f87a0ec1b82f03e)) (.fork (.fork (leaf 0xd613425843) (leaf 0x114e2226a)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xe35bf24e)) (leaf 0x1de2bc558a7)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x148689510)) (leaf 0x3c4770ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x120810)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0xea1742a845) (leaf 0x132e5e27c)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xff5f725e)) (leaf 0x17a2ec5589b)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x165ec4586)) (leaf 0x2102202402803004))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 25 6 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 11 3 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 40 3 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 2 4 (by decide))⟩,(up h 72 [71, 68, 80] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 32 7 (by decide))⟩,(up h 105 [109, 121, 41] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 47 6 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(low h 63 [61, 59, 55, 47, 31, 127] (by decide))⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 28 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 14 5 (by decide))⟩,(up h 87 [85, 83, 119] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 43 4 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(inc h 37 3 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 22 5 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(prev h 51 7 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0xde1ac33863)) (.fork (leaf 0x1021e43a859) (leaf 0x15787e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1348b8)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x12681c)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x142e7e284)) (leaf 0x3b0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x11e80c)) (leaf 0x16a2744a815)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x13c848)) (leaf 0x1ee3646b897))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xf7de825a)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x15eeb656a)) (leaf 0x3fc7d0f61dc3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xb0d5a2b2)) (leaf 0x1962ac45883)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11b62f26e)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xe7dc838e)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x14685c)) (leaf 0x1fa3d4798b5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xd0d9a244)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x137e684ce)) (leaf 0x3e86e0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x131832)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x150870)) (leaf 0x13a2340e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 41 7 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 74 [78, 90, 10] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 20 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 49 7 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(prev h 0 2 (by decide))⟩,(up h 69 [65, 85, 101] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 30 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 15 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 9 3 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 38 6 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0xa213c2684b)) (.fork (leaf 0xf21dc39837) (leaf 0x1558fa))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x10ce12422)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0xdbdb024a)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1428d4)) (leaf 0x1be35c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xbdd742e6)) (leaf 0x1aa2644a893)) (.fork (.fork (leaf 0xe214427811) (leaf 0x126e46274)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xf3de0258)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xf61b43582b) (leaf 0x14a864)) (leaf 0x1fa3ec6d8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ba354668c5)) (leaf 0x19224444809)) (.fork (.fork (leaf 0xd616c25843) (leaf 0x11762744c)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0xe5dc4250)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x14be9028a)) (leaf 0x3e87b0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x121892)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x134e624c2)) (leaf 0x1f63746d8d3))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1025fd260)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x16bed029c)) (leaf 0x14620c11803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 26 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(inc h 12 4 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(prev h 3 7 (by decide))⟩,(up h 74 [73, 76, 106] (by decide))⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 33 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 19 3 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 68 [72, 100, 4] (by decide))⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 29 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(inc h 15 3 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 44 4 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 37 7 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 23 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 53 5 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x17a2d44e895)) (.fork (leaf 0xf61cc3585b) (leaf 0x2b9))) (.fork (.fork (leaf 0xd212422809) (leaf 0x111e1c268)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xe05b9370)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xe619431823) (leaf 0x145e84286)) (leaf 0x1d239454869)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x11f80e)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x13d8ca)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xfbdf025c)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x1626bd578)) (leaf 0x5a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xb4d62234)) (leaf 0x13e2444788b)) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x11f637270)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x12a824)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x152e9e28e)) (leaf 0x1ea3946a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0xd45a1246)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x13ae6e280)) (leaf 0x1ba36c6a8cd))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x10760740c)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x176ee65ca)) (leaf 0x13a26c0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 27 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(prev h 13 6 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 42 6 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 21 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 50 7 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 1 3 (by decide))⟩,(up h 71 [72, 69, 79] (by decide))⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 31 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 46 4 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(inc h 10 3 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 39 5 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 24 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 56 6 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0xda1ac1682b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x109e0c264)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x124818)) (leaf 0x1be2fc4f81f)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x141852)) (leaf 0x1ba36c6685d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xb7d68236)) (leaf 0x11018f)) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x12263d272)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xeedd63aa)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x1566a5290)) (leaf 0x1ee3cc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ba36c4e89b)) (leaf 0x1021f43d875)) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x11462126a)) (leaf 0x1ba3346284d))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xe2dbe24e)) (leaf 0x1622bc5588f)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x147e88288)) (leaf 0x2023c4768e9)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xc7d8830e)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0xea1642a815) (leaf 0x13e84c)) (leaf 0x1f23646b8c9))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xfedf625e)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x1656c3584)) (leaf 0x7506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 25 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 2 2 (by decide))⟩,(bitC h 6 1 1 (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 32 5 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(prev h 17 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 47 4 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 62 [61, 64, 58] (by decide))⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 28 5 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(inc h 14 4 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 43 3 (by decide))⟩,(up h 120 [118, 116, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 6 6 (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 22 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 51 6 (by decide))⟩,(filled h 52 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x20238440861)) (.fork (leaf 0xfe1dc33837) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xce12423843) (leaf 0x10e615428)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xdd5b324a)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x14267d284)) (leaf 0x3d0760e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xc0d7a2f2)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0xe615429843) (leaf 0x129e4c276)) (leaf 0x1ee37c6c8d7))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x12d8aa)) (leaf 0x1ee2e45b8a7)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x15e6b5568)) (leaf 0x3f47d0f41d83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ee3cc6b8d3)) (leaf 0x19623445883)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11a62d26e)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0xe75c738c)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x14d69328a)) (leaf 0x1f23d4798e5)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x122814)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1376674cc)) (leaf 0x1f636c6589b))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x103e00260)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0xf61d439853) (leaf 0x16fed829e)) (leaf 0x7a0b40e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 26 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 12 7 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 41 6 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(prev h 4 6 (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 34 6 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 49 6 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 69 [70, 65, 101] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 30 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(prev h 15 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 44 7 (by decide))⟩,(up h 122 [121, 124, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 38 5 (by decide))⟩,(up h 109 [101, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 23 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 57 [58, 61, 41] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0xea1942a845)) (.fork (leaf 0x1ea1d432855) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xca15424845) (leaf 0x10c611266)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x12589a)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x10815d) (leaf 0x13f6774ec)) (leaf 0x1be36c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0xbcd722e2)) (leaf 0x1a625449883)) (.fork (.fork (leaf 0xc214427811) (leaf 0x125e44274)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x12c828)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0x15aeae292)) (leaf 0x3e47b0f41d03605c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17e2ec5b8b3)) (leaf 0x13224444809)) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x116e2626c)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x128820)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x149e8c516)) (leaf 0x1e638c69873)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0xcbd9031e)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1346614c0)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1308b0)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x14e86c)) (leaf 0x11620c05803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 26 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(bitC h 45 0 3 (by decide)),(prev h 40 7 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(prev h 3 5 (by decide))⟩,(up h 73 [74, 65, 105] (by decide))⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 33 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(inc h 48 6 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 68 [72, 76, 4] (by decide))⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 29 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 43 7 (by decide))⟩,(up h 121 [113, 105, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(prev h 7 7 (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 37 6 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x2023fc4087f)) (.fork (leaf 0xfe1ec3986b) (leaf 0x2b5))) (.fork (.fork (leaf 0xa212422809) (leaf 0x11161b268)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xdfdb836e)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xd619431843) (leaf 0x145683286)) (leaf 0x1f23a472869)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xc4581300)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x12de54278)) (leaf 0x3d86c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xfb5ef25c)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x161ebc576)) (leaf 0x4e01c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x11a804)) (leaf 0x3182b04e09011a2284200c)) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x11e635270)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0xeadce252)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x14785e)) (leaf 0x1f23d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x123816)) (leaf 0x13a2544681d)) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x13a66d280)) (leaf 0x1c23746d8d5))) (.fork (.fork (.fork (leaf 0x1021041e831) (leaf 0x106e06262)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x1518f2)) (leaf 0x13e25c0f817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 27 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 13 5 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 42 5 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 5 6 (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 35 7 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 21 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 50 6 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 70 [69, 72, 66, 78, 86, 6] (by decide))⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 31 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(inc h 16 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 39 4 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 64] (by decide)),(inc h 24 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 56 1 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0xf61cc1d833)) (.fork (leaf 0xfa1d439855) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xca15422843) (leaf 0x10ae0e264)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xd8daa248)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x13de744e6)) (leaf 0x1ba3344e85d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xb9d6c236)) (leaf 0x14224446889)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x13a8c4)) (leaf 0x1b235462895))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xf0dda256)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x149862)) (leaf 0x2023e47b8e9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17e2dc578a7)) (leaf 0x14622c41803)) (.fork (.fork (leaf 0xd61342580b) (leaf 0x11562326a)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xe3dc024e)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x148e8a512)) (leaf 0x1ea3cc59873)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0xc9d8c240)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x13365f4bc)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xffdf825e)) (leaf 0x1f62f45d83b)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x1686c929a)) (leaf 0x2402803004003004))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 25 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(inc h 11 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 40 4 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 2 6 (by decide))⟩,(up h 72 [70, 68, 80] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 18 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 124 [123, 128, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 65 [69, 81, 1] (by decide))⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 28 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 14 6 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(prev h 43 5 (by decide))⟩,(up h 121 [122, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(inc h 7 3 (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 37 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 22 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 52 5 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xf61cc35863)) (.fork (leaf 0x1021e434839) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x110619268)) (leaf 0x1ae31c61847))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0xdedb624c)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x143856)) (leaf 0x3d0760e81ca38862064)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0xc2d7e23c)) (leaf 0x1ae2644b893)) (.fork (.fork (leaf 0xb215429845) (leaf 0x12be50278)) (leaf 0x1be35c63897))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xf8dea25a)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x14b8e6)) (leaf 0x5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0xb1d5c2b6)) (leaf 0x19a2444688b)) (.fork (.fork (leaf 0xa213c25847) (leaf 0x11c63126e)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1298a2)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x14f69728c)) (leaf 0x1ea3cc728b5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xd1d9c244)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1386694d0)) (leaf 0x3e86f0dc1b63484d05a))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x105603262)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x172ede2a0)) (leaf 0xbe13c0f80f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 27 4 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(inc h 13 3 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(inc h 5 3 (by decide))⟩,(up h 75 [76, 73, 107] (by decide))⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 35 3 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 20 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 50 1 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(prev h 0 4 (by decide))⟩,(up h 70 [69, 72, 102] (by decide))⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(inc h 30 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 45 4 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(inc h 9 5 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 38 7 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 24 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(inc h 55 5 (by decide))⟩,(cycle h [7, 15, 39, 47] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xde1ac2784b)) (.fork (leaf 0xfe1dc39867) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x10d613424)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xdc5b124a)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x14167b284)) (leaf 0x1e6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x11d88a)) (leaf 0x1aa2744a893)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x13b8c6)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xf4de2258)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xf61bc3582b) (leaf 0x15d6b3294)) (leaf 0x1fe3ec6d8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ba36c668cb)) (leaf 0x19226444809)) (.fork (.fork (leaf 0xba14426845) (leaf 0x11862926c)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xe65c5388)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xd219c23827) (leaf 0x14c69128a)) (leaf 0x3e87b0f41e634859072)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xcdd94242)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x13666527e)) (leaf 0x1ba36c6589b))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x102dfe260)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x16ced229c)) (leaf 0x12222408809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 26 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(inc h 12 5 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 41 4 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 74 [73, 78, 106] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 19 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 53 [55, 61, 21] (by decide)),(inc h 49 4 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 68 [76, 100, 4] (by decide))⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 29 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(prev h 15 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(inc h 44 5 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(inc h 8 4 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 38 3 (by decide))⟩,(up h 109 [110, 101, 77] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 23 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ea3545a895)) (.fork (leaf 0xf61ac2d83b) (leaf 0x2bd))) (.fork (.fork (leaf 0xd214424809) (leaf 0x13583a)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xe0dba372)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x146685286)) (leaf 0x1fa3b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xc658523e)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0xba1642a815) (leaf 0x12fe5827a)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xfc5f13e0)) (leaf 0x1822e45b839)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x14c8e8)) (leaf 0x6604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0xb5d64234)) (leaf 0x15e27c4888f)) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x139842)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xecdd2254)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x153ea028e)) (leaf 0x1ea3545a875)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xd55a3246)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x13b66f280)) (leaf 0x1ba36c6a89d))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0x1328b4)) (leaf 0x17e2ec5789f)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1776e75cc)) (leaf 0x1422741081d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(prev h 13 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 42 7 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 6 3 (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 36 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 21 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 51 1 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(inc h 1 5 (by decide))⟩,(up h 71 [72, 79, 87] (by decide))⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 17 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 46 6 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(inc h 10 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 39 6 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 56 7 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0xee19c1b827)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x10960b414)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0xd65a5348)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x13be704de)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x11b806)) (leaf 0x31c3384f09011e2284300e)) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x121e3c272)) (leaf 0x1e635c69853))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xee5d53a8)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x1488e0)) (leaf 0x1fe3dc798d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17a2ec4e89b)) (leaf 0x104a07)) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x113e2043e)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xe25bd24e)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1448d8)) (leaf 0x2023c4778b1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xc758730c)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x13165b27a)) (leaf 0x1c23646b859))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xfe5f525e)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x1656c3298)) (leaf 0x73066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 25 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(prev h 10 7 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 39 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 71 [72, 69, 67, 79, 103, 7] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 32 4 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(prev h 17 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(conC h 1 (by decide))⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 28 4 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 14 3 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 120 [119, 128, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(prev h 6 5 (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 36 7 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(inc h 22 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 51 6 (by decide))⟩,(filled h 50 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0xf61cc2d853)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1568fc))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x10e615266)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xdcdb2362)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x141e7c4f6)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xc05792f0)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0xb615429813) (leaf 0x12964b276)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x12d82a)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x15e6b5294)) (leaf 0x110a1f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1be36c6b8d3)) (leaf 0x13623445883)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1378be)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0xe75c7250)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x14ce92522)) (leaf 0x3e87b0f41e6388690b2)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xcf597242)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x13766727e)) (leaf 0x1b634c6589b))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1035ff3fc)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x16f6d729e)) (leaf 0x19222424809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 26 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(prev h 12 6 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 41 5 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(prev h 4 5 (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 34 5 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 49 6 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 69 [70, 65, 77] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(inc h 15 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 44 6 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(inc h 8 7 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 38 5 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 23 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 54 5 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0xba15426845)) (.fork (leaf 0xfa1d432855) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1338b6)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x12581a)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0x13f677282)) (leaf 0x1fe37c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xbc5712e0)) (leaf 0x1a22c448889)) (.fork (.fork (leaf 0x1a214427849) (leaf 0x125643484)) (leaf 0x1ba35462895))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0xf25dd256)) (leaf 0x17a2e45a895)) (.fork (.fork (leaf 0x10a169) (leaf 0x15a6ad292)) (leaf 0x2023e4748b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17a2ec5a8b3)) (leaf 0x18628c41803)) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1368bc)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xe45c1380)) (leaf 0x1de2bc5388f)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x149e8c288)) (leaf 0x1ee3cc69873)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xcb58f240)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x13466127c)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x130830)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x1696cb594)) (leaf 0x7f0fc1f03c0700c0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(inc h 40 7 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(prev h 3 4 (by decide))⟩,(up h 72 [68, 88, 104] (by decide))⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 33 4 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(inc h 18 7 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨⟨(bitC h 51 0 4 (by decide)),(inc h 48 5 (by decide))⟩,(up h 124 [128, 116, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 65 [81, 97, 1] (by decide))⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(prev h 14 7 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 43 7 (by decide))⟩,(up h 121 [123, 105, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 7 6 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 37 6 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 52 7 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x2023f44087d)) (.fork (leaf 0xfa1ec3585b) (leaf 0x2b3))) (.fork (.fork (leaf 0xd212423809) (leaf 0x110e1a432)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xdfdb824c)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x144e82502)) (leaf 0x1f23a4728c9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0xc3d802fe)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x12d653278)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xfadee25c)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x161ebc296)) (leaf 0x87))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0xb355f2bc)) (leaf 0x19a2744680d)) (.fork (.fork (leaf 0xbe14427847) (leaf 0x11de34270)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0xea5cd252)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x150e9a28c)) (leaf 0x1f23d4728d5)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0xd2d9e33a)) (leaf 0x17a2844e81d)) (.fork (.fork (leaf 0x109159) (leaf 0x139e6c280)) (leaf 0x3e86f0dc1b63486509a))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0x106605262)) (leaf 0x17a2d44e83d)) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x151872)) (leaf 0x7e0dc0f817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 27 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 13 5 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 42 4 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(prev h 5 5 (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 35 6 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 21 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 50 6 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(prev h 0 7 (by decide))⟩,(up h 70 [78, 102, 6] (by decide))⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 31 3 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(inc h 16 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 45 7 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(prev h 9 7 (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩,⟨⟨(bitC h 43 0 4 (by decide)),(inc h 39 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 24 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [11, 15, 27, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0xee1cc1b833)) (.fork (leaf 0xfa1d439865) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xca13422843) (leaf 0x10a60d418)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xd85a9248)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x13de74282)) (leaf 0x1ba3544e85d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xb956b236)) (leaf 0x1a224447889)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x13a844)) (leaf 0x1aa34c4a855))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xf05d9256)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x157ea8290)) (leaf 0x1ee35c5b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ea3945a8a5)) (leaf 0x12622c41803)) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x114e22442)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xe35bf37c)) (leaf 0x15e2ac5382f)) (.fork (.fork (leaf 0xd219422825) (leaf 0x148e8a288)) (leaf 0x1ea3cc71873)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x120890)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0xba15422815) (leaf 0x13365f27c)) (leaf 0x1f23646b859))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xff5f73ec)) (leaf 0x17a2ec4d83b)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x14d8ea)) (leaf 0x610a212422843084))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 25 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 11 4 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 40 4 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 2 5 (by decide))⟩,(up h 72 [71, 68, 104] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 18 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 47 7 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 65 [69, 73, 1] (by decide))⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 28 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 14 5 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 43 5 (by decide))⟩,(up h 121 [122, 113, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(inc h 37 4 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(prev h 22 5 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 52 1 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0xee1cc33863)) (.fork (leaf 0x1021e434859) (leaf 0x1578fe))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x10fe18268)) (leaf 0x1ae32463847))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x12689c)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x142e7e4fa)) (leaf 0x3d0760e81ca38852064)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x11e88c)) (leaf 0x1aa2d44a815)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x13c8c8)) (leaf 0x1ee37c6b8c7))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xf85e925a)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x14b866)) (leaf 0x2023e478881))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0xb155b2b4)) (leaf 0x3285509a11c2304580a)) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x11be3026e)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x129822)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x1468dc)) (leaf 0x1ea3cc728d5)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xd159b244)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x13866927e)) (leaf 0x3e86f0dc1b63284d05a))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1318b2)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x1508f0)) (leaf 0x7e0bc0f80f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 27 3 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 41 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 74 [90, 106, 10] (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 20 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 128 [124, 120, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(prev h 0 3 (by decide))⟩,(low h 69 [70, 71, 77, 85, 101, 5] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 30 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 9 4 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 38 7 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [7, 15, 23, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0xda1ac2684b)) (.fork (leaf 0xf21dc33837) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x10d613266)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xdbdb035e)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x140e7a284)) (leaf 0x1e6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x11d80a)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x13b846)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xf45e1258)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0x14a8e4)) (leaf 0x1fe3ec798db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1da394668c5)) (leaf 0x15226444809)) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x117e2826c)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0xe65c5250)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0xde1a433827) (leaf 0x14be9051e)) (leaf 0x3e87a0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xcd593242)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x13f8ce)) (leaf 0x1ba36c6989b))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1025fd3f8)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0x108a0f) (leaf 0x16c6d129c)) (leaf 0x18620c21803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 26 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(prev h 12 4 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 41 3 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 19 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 125 [127, 121, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 68 [76, 84, 4] (by decide))⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 29 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(inc h 15 4 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(prev h 44 4 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(inc h 8 3 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 23 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ba3544e895)) (.fork (leaf 0xf61cc3583b) (leaf 0x2bb))) (.fork (.fork (leaf 0xb214424809) (leaf 0x111e1c436)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xe0dba24c)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x145e84506)) (leaf 0x1e23b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x11f88e)) (leaf 0x1ae27c4b817)) (.fork (.fork (leaf 0xba1642a845) (leaf 0x12f65727a)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xfbdf03de)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x14c868)) (leaf 0x5b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xb5563234)) (leaf 0x15e2444788b)) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x11fe38270)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x12a8a4)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x15369f28e)) (leaf 0x1ea3945a875)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xd4da2246)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x13ae6e4da)) (leaf 0x1fa3746d8d5))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x132834)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1776e72a2)) (leaf 0x13e26c0f81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 27 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 13 7 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 42 6 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 75 [79, 107, 11] (by decide))⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 36 3 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 21 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 51 0 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 1 4 (by decide))⟩,(up h 71 [72, 69, 87] (by decide))⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 31 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 46 5 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 10 4 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 39 5 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0xf61ac1d82b)) (.fork (leaf 0xf21d439865) (leaf 0x153876))) (.fork (.fork (leaf 0xca12422843) (leaf 0x109e0c416)) (leaf 0x2023045f8bd))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x124898)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1418d2)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xb8569236)) (leaf 0x12223c46889)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x122e3e272)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x12b826)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x156ea6290)) (leaf 0x1ee3cc6b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1be36c4f89b)) (leaf 0x3f03e87a0e81b02e03c)) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x114621440)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xe2dbe37a)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x148689288)) (leaf 0x2023c4768b1)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xc8589310)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x13e8cc)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xfedf63ea)) (leaf 0x1f22e45a839)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x165ec4298)) (leaf 0x79072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 25 5 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 2 3 (by decide))⟩,(up h 72 [71, 70, 68] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 32 6 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 47 5 (by decide))⟩,(up h 123 [121, 107, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(low h 62 [61, 58, 54, 46, 30, 126] (by decide))⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 28 5 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(prev h 14 4 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 43 4 (by decide))⟩,(up h 120 [118, 128, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(prev h 6 7 (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(prev h 22 4 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 51 7 (by decide))⟩,(filled h 56 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0xda1ac32863)) (.fork (leaf 0x1ee1dc33837) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x134838)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xdd5b3364)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x14267d4f8)) (leaf 0x3d0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0xc157b2f4)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0xe615429813) (leaf 0x12a64d276)) (leaf 0x1be3646b897))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xf75e725a)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x15eeb6294)) (leaf 0x2023fc7d8f7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ea3cc728e3)) (leaf 0x19623c45883)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x11ae2e26e)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0xe7dc8250)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x14d693524)) (leaf 0x1f23d4798b5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x122894)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x137e6827e)) (leaf 0x3e86f0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x103e003fe)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x1706d929e)) (leaf 0xba1340e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(prev h 12 7 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 41 6 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(prev h 4 7 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 34 7 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(inc h 20 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 49 7 (by decide))⟩,(up h 127 [128, 125, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 69 [71, 65, 101] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 30 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(inc h 15 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 44 7 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 38 6 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 23 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0xde19c27847)) (.fork (leaf 0xf21dc39867) (leaf 0x15587a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x10ce12266)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0xdb5af24a)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x142854)) (leaf 0x1be36c6b85f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xbd5732e4)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x126645274)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x12c8a8)) (leaf 0x17a2d452895)) (.fork (.fork (leaf 0xf61b43584b) (leaf 0x15b6af292)) (leaf 0x1fa3ec798bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f63cc5d8b3)) (leaf 0x15224444809)) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x11762726c)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1288a0)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x14585a)) (leaf 0x1e638c59873)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x121812)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x134e6227c)) (leaf 0x1be3746d89b))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x101dfc260)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x14e8ec)) (leaf 0x12620c09803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 26 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(inc h 12 3 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(prev h 3 6 (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 33 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(inc h 48 7 (by decide))⟩,(up h 125 [126, 121, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 68 [72, 84, 4] (by decide))⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 29 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 121 [113, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 37 7 (by decide))⟩,(up h 109 [110, 111, 77] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 23 3 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ba3344e88d)) (.fork (leaf 0xfe1ec3585b) (leaf 0x2b7))) (.fork (.fork (leaf 0xb212422809) (leaf 0x11161b434)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xe05b924c)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0xd619431823) (leaf 0x145683504)) (leaf 0x1d239464869)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0xc4d82302)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0xea15429815) (leaf 0x13d84a)) (leaf 0x3d86f0d81ae3484b056))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xfb5ef3dc)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x1626bd296)) (leaf 0x4f01e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xb4561234)) (leaf 0x10f18d)) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x11ee36270)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xeb5cf252)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x1478de)) (leaf 0x1fa3d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x123896)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x13a66d4d8)) (leaf 0x1c23746d8cd))) (.fork (.fork (.fork (leaf 0x1021041c831) (leaf 0x107607262)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x176ee62a2)) (leaf 0x4207c0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 27 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 13 6 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 42 5 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(prev h 5 7 (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(prev h 21 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 50 7 (by decide))⟩,(filled h 14 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 1 2 (by decide))⟩,(bitC h 5 1 1 (by decide))⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 31 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 16 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 39 4 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 24, 64] (by decide)),(inc h 24 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [13, 14, 15, 16] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1722dc1c837)) (.fork (leaf 0xea1cc32855) (leaf 0x154878))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x10ae0e41a)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xd95ab248)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x13e675282)) (leaf 0x1c237c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xba56d236)) (leaf 0x1a224446889)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x124e42274)) (leaf 0x1ea3646a895))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xf15db256)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x1498e2)) (leaf 0x2023e47b8d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17e2ec578ab)) (leaf 0x18622c41803)) (.fork (.fork (leaf 0xb613c25843) (leaf 0x115623444)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xe3dc037e)) (leaf 0x1de2bc5582f)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x14968b288)) (leaf 0x1f63dc798e3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0xca58d240)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0xea15422815) (leaf 0x133e6027c)) (leaf 0x1f23646a8c9))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xffdf83ee)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x168eca29a)) (leaf 0x640a813024043084))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(prev h 25 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(inc h 11 6 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 40 5 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 2 7 (by decide))⟩,(up h 72 [70, 68, 104] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 33 3 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 18 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 124 [123, 128, 108] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 65 [69, 97, 1] (by decide))⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 28 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 14 6 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 43 6 (by decide))⟩,(up h 121 [123, 125, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(inc h 7 4 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 37 5 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(prev h 22 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 52 6 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x2023c440871)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xa212423809) (leaf 0x110619430)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0xdf5b724c)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xce19431843) (leaf 0x144681286)) (leaf 0x1e23a4728c9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0xc357f23c)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0xba15429845) (leaf 0x12c651278)) (leaf 0x1ee37c6b897))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xf95eb25a)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x160eba296)) (leaf 0x85))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0xb255d2b8)) (leaf 0x19a2744688b)) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x138840)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xe95cb252)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x14fe9828c)) (leaf 0x1ea3cc6a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xd1d9c336)) (leaf 0x1ba2f44e89b)) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x140850)) (leaf 0x3786e0db1a43284d05a))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x105e04262)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0xf61cc29833) (leaf 0x1736df2a0)) (leaf 0xba1540e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 27 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(inc h 13 4 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 42 3 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(inc h 5 4 (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 35 4 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 20 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 50 4 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(prev h 0 5 (by decide))⟩,(up h 70 [69, 78, 102] (by decide))⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 16 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 45 5 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(prev h 9 5 (by decide))⟩,(up h 78 [77, 94, 110] (by decide))⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 24 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 57 [61, 41, 25] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [10, 14, 42, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xf61ac2d84b)) (.fork (leaf 0xee1cc33837) (leaf 0x185703604))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x10de14266)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xdc5b1360)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x14167b4f4)) (leaf 0x1da3a4728e3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0xbf57723a)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0xb615429843) (leaf 0x128649276)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xf55e3258)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x15deb4294)) (leaf 0x1f63cc6d8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1b235c6a8d3)) (leaf 0x1922a444809)) (.fork (.fork (leaf 0x19a17426845) (leaf 0x118e2a26c)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xe6dc6250)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x14c691520)) (leaf 0x3e87b0f41e638859072)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xce595242)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x136e6627e)) (leaf 0x1ba36c4d85b))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x102dfe3fa)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x14f86e)) (leaf 0x1322240c809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(inc h 26 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(prev h 12 5 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(prev h 41 4 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(inc h 4 3 (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 34 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 19 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 49 5 (by decide))⟩,(up h 125 [121, 109, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 68 [84, 100, 4] (by decide))⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 29 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(inc h 15 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 44 5 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(inc h 8 5 (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 38 4 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(prev h 23 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1be35c4f897)) (.fork (leaf 0x1f61ec3585b) (leaf 0x2bf))) (.fork (.fork (leaf 0xd216424809) (leaf 0x11361f26a)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x12781e)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x146685508)) (leaf 0x1da3946686d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xc6d8623e)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0xea1642a845) (leaf 0x13065927a)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xfcdf225c)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x164ec2298)) (leaf 0x6a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xb6565234)) (leaf 0x15e27c4788b)) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1398c2)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xed5d3254)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x1546a128e)) (leaf 0x1f23dc798d7)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xd5da4246)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x13b66f4dc)) (leaf 0x1ba36c6a85d))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0x108e0a264)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x152874)) (leaf 0x14227c1081f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 28 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 42 7 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 6 4 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 36 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 21 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 51 5 (by decide))⟩,(filled h 41 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 1 6 (by decide))⟩,(up h 71 [69, 79, 87] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 17 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 46 7 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 10 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(prev h 39 6 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 25 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ec0d44de7883e10842d64de581ce03a46a24de38cce19ac6a14de18f7606c440181ac9bbf01ec3c287ba9a4f1efc34b8d270d3537763de87b51bb20c2c6a0820904c5376e151829f1a8137663da830b00da02f26ebc2a7054a35026eac319063e19943764dd3850e0a346a24dd1986231026c6cd8d1511373e6c68a869b9b36345424dcb9b1a2a0a6e4cd8d150135de6bb89a09b8f35dc4cf4dc59aee26726e1cd77133537066bb89989adb35b44c94dbf9ada26426decd6d131d36ee6b6898c9b7335b44c54d719ae225da6dbcd7112e936d66b889729b6735c44b84db19ae225ba6d7cd8b12cd36b66b9890e9b5735cc4864da99ae6242a6d3cd73121136966bf88ec9af335e446e4da39af2236a6bdcd7b119d35be6bd88cc9b0b22fc6c28d6f116136866c288ac9b3f1ecc2414d9d8f5e11d26cdc7ad043d36663d8812c9b2f1eb408b4d958436189c3e04d93848a0eb26c8cd4b093e19cc24b4d8f81ba1eda6c6ca7d1a9e29fa674c5b30b6a16dc2dc8d470cb6197c3e94c5f8f6e036462f80de9ad7352c33886890f7e3596036806898cf1ef41318c6704d1359e47288e71aeb12a43dc4d7192d635344b64d6d930e26246b4c5370f7604ac3e14d77932a35544cb4d8992ae255449487fd1255360e49f80cb1281362e6c58951127e25046be8d8b1b0235cc4a88d8311fe243c4908d8b1ae635fc4a88d8312a624dc49c8929125624744868d8911f935f648987fb1229360e4a0893f11ea1fd447b4d8b9b16360c6b989111b02240c6be88f31af2238c6bb8d691ada35c46ba8d671aca30fc61e88729acb35944404d679ace223a6bacd75113135c66b888a69adb35b445b4d699ad2231a6bbcd7711a9360e6b98d811afe35e46bd8925124e244c48a890f11fe240447a88f711de23744678d831ade35ac45788b11156227c674889c9b0722fc45c88bb01a6360a6c5cd731b0235fc49d893d125224ac6c38921121e24046c4c8ed11ca1fc44734d87925624a448987f9122936166c2889b1a9222726c2cd6b113d360e28187b69ae724146a989069b0335fc6be88f09aff35fc6c08d731ade35ac46088c3117622bc45888ab113e339c44e4d819af623426bfcd7911bd35f66be8d7b1aee234a6becd7911c135ee4648d51119535e646b8d4b11b135de6b48d73118935a66b68d69116935b66b88d6d114935c66ba8d71112d35d66ba8d77187a30ec4384d779aca21fa6bacd67111935ce6b48d6f116535a66b68d69114535b66b88d6d112935c66b88d73187630e44374d739aca21f26b8cd67111535be6b48d6b114135a66b68d69112535b66b68d6f187230dc4364d6f9aca21ea6b6cd67111135ae6b488911ad635b461a8c3310d135b66b288769ad7359c4424d699ad235ac61b8c3510d535ae6b288789ad3221c6b3c7b1110535963d688749ac7002441a800a9ac30024419800a9abf0024418800a9abb0024417800a9ab70024412800a9ab30024408800a9aaf00143f180069aab00143f080069aa700143ef80069aa300143ee80069a9f00043ed80029a9b00043ec80029a9700043eb80029a9300043ea80029a8f1ecc3d787ce9a8b1ec43d687cc9a871ebc3d987ca9a831eb43d887c89a7f002c3d580089a7b1e9c0054d3b8f26002a69cc791001534de3c7800a9a6b1e340054d338e8e002a698c745001534be3a1800a9a5b1d040054d2b8c72001a694c637000d349e31a80069a4b18cc0034d238c62001a690c62f000d347e30880029a3b183c0014d1b8c1a000a68cc6090015345e303800a9a2b14ec0034d138a72001a688c5290005343e29380029a1b14940014d0b8a46000a684c4c7000d341e26280069a0b130c0034d038982001a680c4bf000d33fe24a800299fb124c0034cfb8922001a67cc48f000d33de246800699eb122c0034cf38912001a678c487000d33be234800299db119c0014ceb88ca000a674c4630005339e230800299cb001c22f800499c7001c22e800499c3001c22d800499bf001c22c800499bb001c22b800499b7001c22a800499b3000c229800099af000c228800099ab000c227800099a7000c226800099a3000c2258000999f11140044ccd885a0022665c42b001133262148008998f0f840044cc587be0022661c3dd001133061938008997f0c940044cbd8646002265dc23f000932e611e8004996f08ec0024cb584720012659c237000932c611a8004995f08cc0024cad84620012655c22f000932a61168004994f07fc0004ca583fa0002651c1fb000132860fb8008993f07d40044c9d83e6002264dc13b0009326609c8004992f04dc0024c95826a0012649c133000932460988004991f041c0004c8d820a0002645c103000132260478004990f02340024c8581160012641c08900093206043800498ff02140024c7d8106001263dc081000931e603f800498ef019c0004c7580ca0002639c063000131c6030800098df017c0004c6d80b60012635c059000931a602b800498cf01540024c6580a60012631c05100093186027800498bf01340024c5d804e000262dc025000131660028023000d315e0028021000d3156002801f000d314e002801d000d3146002801b000d313e0028019000d313600080170005312e00080150005312600080130005311e000801100053116000800f0005310e000800d0005) (q (ReplayFast.packedGroup 6 0x244c04d89149e9f2d0473f8b429e9b177c42785e29e97094412a8d409e9302b40548d409e8f1ed42f684a71c053d16373885d0dd93c2e3e283ab07521e8440f8f0a9c4338843e04f43866e3502711cc6d18c6388a7a0c0df0f6d3cfe3e283ab103e0ea2776ceed117935e66bc89489c7338e46024f3d9c72300a79dcd791295359e6b388e89db73b6c47c4f398f7a00d463682649e6f1efc31087090d2d3cce3dc84a51e653cd632687bc9e671ee42db859c9e632bbc1478af09e5f289c2dd8a289e5b2d043608b429e57289c2de8a289e53180438b850501b53c9e03d87150f6d3c963818e870dd218fc6a14d1b8dd2346c7524f238f7a098c65882649e433aa412986e89e3f15b40c78d471e3b355c6a24f1b94c618045304f19946a28dc5138a291436203c5094f178b4e1eea78ac2670f793c4e3da80bd0fee02ea788c7870f8608a41b44f0f8bfa1772786c4e30bb93c2e75486e69e1304a41b34f078f7a3c161348f038fce099a780c21705ad3bfe3dd81af1dba0d9c63e8eb49dfb0f4477b4efb824e17e43dd4ef98ed21d9c3e94ef78756206c1d14ef59bf21bb2779c6bd0d721f4a6ffc6690cda37fc3e34daf87a6050c1d74d838342067c6a04d878972141a6b9c2e90d821efa6c0c7c106660edc1a74d7f86c61f0a6c5cd4908d536ae3dc85a1109616726d6c7b90eda35c629685989adb19cc3378d429aef2bbc14e8af09b0b1bac43086e69ddf3bbc6c28d771ada36dc4c28d711b5a36ac6c58d7f1b0235cc4b3895512d2244c6c38d83122a244c4ab895511ca239c05a84ed0f69360e47689011b062454489895712aa23d447b80c90a021eda6c1c90f11fa243449189371b0625326d5cdab123a36bc6c489329b5b36bc6c48dad126e253c6c589689b0b3b844d74eef936226fa6bdcee1135936de6db8d7b1af2253c7778dad127135ee4b28d79129224fc4a0896312ae1ffc4aa4d799dde24d44998d871de336a448c4eef9b5236ac48f4da99b523bbc7788d791af63bb46c24ef19ace23aa777cedb11f53bb677687b71176120445c4eed9172012c45d4eeb94de35645384ee99552355c5554ee7956e3aa455c4ecd96ee1c5c5ba4ee59dca3b343e08bd70e7e2f52772c7bd17aa0f245eb4ecd97aa3a6c5eb4e399c7230047628bfe9c731f0471c8c011d9a2ffa71cce390f8d36966108d6118453b8e6148d63185536b66d589231b5a3b6c6c088fe9b5736ac7718d671b493b8e76d88fc9acf23943dc88e71ace383c3da4ee1934626940a687c49dbf2a7454d822b0f853b760d487ba9db723d470b88f69db325544ab85210a3a351a76bc7bd0c7e1c0c237864a9c5f1f1c3af87610d0a38ba690c7c11a4a34843914ed58b3e1ee2769c677093a125a768cbbb06f22ef2767c6950f7d364e3e283cf1b253b362088ec50f813b2e1ff87c69d9317f42834ec79ba635140208e1a9d8b1dec3dc4d018f6e14246808ec18a22351a633c7bd04d2319c3e08357069e32e47604ec39bca00cc05f4ec1992e351275fc76b0f813af62f685f10f6a00dc05f4ebb8f8a0efc0a283a49d7313f43da4eb7824e06a275ac36f06e23512759c09d01423502758c349068e3502757c3b5077a1f42756c27f05061fb438c87b69d5719643318d469d53095c3e24d018f6e142468085069d4f374c1324ea58d2e1efa751c40f06661012750c7250f813a7e36886d51a8d3a7637788490de13a6e1dd87c49d33044c7134e9784ae0ea274ac7c106e2044c1a94e938f8a0eac40e83a49d231f041b8811306a93a3e3cf868709ce1b9a746ca27037e28a270ec6871c393a2e2c385851d1318f46a14e878d0a18f43744e8589a21a1c3744e3997fe300471c87710f7d3a0e3e18e81879e0ea273fc6cd0d8e351a73ec9d913dd39ee07087b69cf31f1419d8e77879e39aa73ac69f0f7d39ce3e2833b1ce30f447354e6f8f6e07a40714e6d8f8a0e8c41383a69cd70e8c3e24e6997d235745f54e678666100a732c1ed01c5398e07187b69cc3351c30d869e9cbf1edc3f980dc9c2f385c25d87b69cbb2c4c5944e5b9702356c5c14e4b9816392a72cc6210f81395e3db81e901b9395619d83f89ca720842004e518b621eea727c33307f539361e9827c9c6f38dc60a4e4b9c6e304a71fce3f0f7d39263cd87a89c8f087431287c09c8b132424b4e4387b604ba720c4d70f3e1bb271fc2db102a0b7271dcd5d1c7538f65dd8373177938ee1d8836b07960f8a71ccbff082a300271bcc0f1abe304271ac3cf0f8538ce2c8858f1a8538c63db84ef09e2142a717c58d0b16350a716cd69034a3852715cd071a26351a684cd091a8d385670a87ba9c531dfc3c187d29c4f0d4c40a83549c4b289c0da8a289c4704a41e881769c4318843b587249beb37d43df4e1f8c2e192a70ec6851a85386e140881704f938666af842e9c2f01f425e87ba9c2b16247054e1387fa1f1a708c24704823502707c07309561efa706c7c1069e0d5c64b836f1a8937be1268dee9bdb01b46f6876f0f7d348e3588d230d6d382e3dd87850b4d3826094835e9c0f1f1c2c08e058ede1d6a701c4fb0f69380619d8dff883e0fe26fec70f0e261f4a6fdc4230f161eea6f9c6bb1be537e637d86f50fa537de15482ab1a8137d6693869b1be71afc6a34df18f7a37646ee8def849235026f6c06f0b3137ae3dd841f1bd3) (ReplayFast.packedGroup 6 0x3b9e7738dcb1b8a37245494ee79dce2b326e5d0211b96408c52c5021a03e4084521501fa03a407c517501da032407450c5019a032406c50150199b6240644f84db19b7236c44ed4e1198a2314c6a887b71bca010473d827300b936e67708db9138d35966a58c491bae3592770cdc11dc226da761cc5318a21ed404c8ec29a9331146218d49008e38440144f1f8aca061c78f4e458d02126c6a58583096a3912716ce170c0238b271cc7a30909369619082f29dcb110c1c84da98886064a6dbcdb71b513b6e6db89451db63b944ae4dc19b6e37046d289469cd339a471c4ecd9d9a38e2818ce69206141967669030a0c72ee45e45061976e2f2282fcbb9178d41765db8bc6a0b72e5c5d45059972e2e9a82bcb651add415659f8b54a0a72cf45aa5051967e2d4a827cb3d16a541365898b2aa0972c54594504995d62c02823caed160541166d98ad69b1b29346c65043949e3632820ca25147140fe5118a38a07b289451d503b93ee283281cc9f9141d3bbe77789e6a06f3bbc4f24da9928a37026dbcdb71b52246a6dbc9171261374660c8dd09b6b305c6e84dbf983230726e3cc17183940d681a89ce9af740d44e64eefa06a3bbc4e84dc39b8626e281ad0351af6371c6df8db51b6e260a81acdc3137940ce6e189ba9ba3306c6e84e37981a38da71ccbfd1c7140c65fd8e389e7b2fe479e502f97ee3cf2734cbd31cd13b365e88e689ddb2f3c7764da1979a36826b7cb731add368e5b88da29cb72dbc72d8ecd16f5396e72d8b86a05b2d14815cb2f20532c6c813cb09204b2bcc78dcadd1dbf3b9c5644db3953236ca6ddca971b7536f654a8dbc9dd32a446e24ee79b923b9c7748a8f1dbe2a7a774cee915593b9e7738aba9b1b297c6c64dcf94ba373a6e6ca5b1b993bae52b8dca9b93408c6e48eeb14aa3c6c5324eeb9dd629ca811ca3f204328ac80fca15203b27fc80dc9ed2033275c6d8c9c31b733b844d94dc192b63b6a770cee51dc237046dc897d12b236c2770cee1134d3b964a18da5922e24b26d3c8ab1b4d3b8e4548da69ba337447718da5184d3b8e7718c2e9ba337447728da518493b967718c2c9cd339a45f38ee517b939a67348bf09ddb3bb45f28ee517b53bb67348bee9b4336845f18ee517b136867348bec9adf35bc7668b7e9adf396c5c54da39b463b345be4da39cb62e226b3cd671d9a2de26b3ce5b170936ce6d98d671dbe2a9a6b3cee9156936ce7738ac29b7736ec6d98edf154936ce7748ab29b773b9c5604dbd9b7a36ec76f8aa29b773ba45584dbd9dce2afa6e2cdc51b7a3b7c5504dbd9dd22aba6e2cee7157936366c68dc51e3629b26e2ceeb14f5373e6e78dc51e3629aa6e2ceeb14f137366e68dc51e3629a26e2ceeb14ed372e6e58dc51e36299a6e2ceeb14e9370e6e18dc51b6a26046de4dc39dc226aa76dcedb1b8636ec6d9897e9db73b844d44da79b4e3b6c6b38da31ade368477650178a621ee280ac3410f85404e5ef83d517c1404638e852d0b023e1a807cb6b16d2403c5b4830d16d5403e37f87bea01b1c6418f87b6a017352c24c8496a01317f478650079a9a0cc40878108a00b352c049807b00d13b4e6a58ed29ccf1f1c2078e669d7f08243df8d9504163afc34c4e998f820dc474c50039a9e082c1978200a003352c7224e498f861e143c38e090f75358e6b18e489fff1f1c3b6871b0eb5380670087c69ffb15940c3895712aa146428b8f1f01f61ed277bcef70f893fee273857b1b213fe637488470de13fde3dc85a1107a167a72fce5f1cf5389e71387c09feb354c0484ff388021f1a7f8c3f90f8d3fbe20187c69fdb0d7c3e14feb8b5e1eea7f4c5ab0f753f9e2ce87b89fcb166c3dc4fe38b5a1eea7f0c5a90f753f7e6ac860a9fbb0b5c3df4fdb9a9e184a7eccd5d0e913f5e39387c09fab357c3ca4fd39aae18ea6b0cd61088d3f4606087b49f9f13dc3da4fcd89f21ed27e5c69d0f7d3f2634c87be9b3335a46cc4fc79a9e08027e2c69b0f7d3f0e32987bc9f8319443de4fbf869e1f027decd4d02113eee16c87be9f730b6c3df4fb785be1efa7dacd5b06513ece6aa853c9f63352c0344faf818a1ed27d6c0bd0f693eae05f87b49f53030c3da4fa784c61ef27d2cd4900513e8e13087bc9f430d5c3e04f9f86a61f027cec3510f813e6e1aa87c09f330d843e14f9786d21f0a7cac3670f853e4e1b287c29f23354402e4f8f87561f127c6c3a50f893e2e1d487c49f130e9c3e24f879a9a14aa7c2c1ab0f753e0e0d687ba9f0335640fc4f7f835e1eea7bec2690f793dee13287bc9ef30eb43e24f778e521f027bac72b0f813dce32487bc9ee31cb43e04f6f8c961ef27b6cd610f493dae32787bc9ed31d7c3e34f679ac61ea27b2c7590f8d3d8e2cc87b89ec31c8c3e04f5f8eba1f1a7aec75b0f8d3d6e06d87b69eb303643db4f5787f61f1a7aac50b0f6d3d466a584969ea714343db4d7d8a0e1eda778c5090f6d35e66b184489e770dd41bd87d09b6b36d479d895f12c2255c4aa8d891af23cec4af8d8912aa255c4b08517128225144978ef11226136448a4d798f6a03bc3db893f128a24bc778891309ca245279dcf3b1af2250449f8d7d1af224fc7a98f3b1ea23bc449889171b4e3b6c6b38da31ade3bb46d088a90fd222aa7a9cd79127e3cec3da892b125e3d447784d7d925224bc6be8ef09ea3))) (q (q (ReplayFast.packedGroup 6 0x40766d39101203940a688091111b4e40a276fd1011b4e444476f8b0aa04f44046d39026a043369c8809020a35f44046d3901f148146b66d391011b6136e66d391011b7137066d391011b8136de6d391011b6d40666d391012032287281dd037207540e681b9038a04b369c88891012049419680990649cd3404c7345031a02640c2776d0131dd9416e771905aa0b33b8c82c4da3a286368a6b7d14316ce35ba8d5cee3172546a67718b94a34f133c2698d429c8f365472387bea34b10941e6831b03de10dc6bc51a38f6a03a40188faea343049c7de4c6582d231940b7519f8f8646760948f7ea31f1efc6a1918f0c2a3a928cdcf8b100e3de28cccf1913f62812680c7b719be11f468051978b8a170c6a351958f7215c42db8daaa3273ea43f28fd0a3233f2442c8fc4a31f19d433b8d42a31b1edc04c8f40a3171f141e981531cd5453637e914c9c1f383c3dc51898f8e16243c28f64a30f255c28b8954a30b2f145d68bb0a3072eec8b18bbca3032eec5de917f8e621cd46fe517d877e05248bdcf8d10523e228bcc28905161f428bbcdd3044e0a0a8bac63f22e71be437451718f8a0efc0a18f8aa2272b6c57e8aff201f3cc45718ac5159d446657c8afb1e622b148334eef9c6e40bc725916e9fc33f844288f169af70e0c3e150379b4e40dc6bd912f138135ee6bd8eee9dc71f145c69015171d369e4bc8da712f204544bd4da78f82405c4bd5013a0261f12880d1011b4e44dc3da84731dc544063de8ee30076369a888d1110f7e440488c87bca2872dac5b49143201e444c3de5143a2861ed28b7cc1f1ba145b66e19034a1cf439c3df516b829245a61e783aea2cf0f3c7f65165828e454a8b1c7390e6e351a8b0c307061e1f42864d0c90f81457e4ab80ef12a934ae3e087bd0c3a3f0c6958f60a2bb0c0c180515b8f8214bc8acc6171d413ae675c87baa2af011c8a951558f0a1e2c7f75153805a3e92679cf5519e635f2855c7c10f7a351c855861d1a563f0a8a8c5130a2a1f4a8a7c7bf1b2a45362538ea4a29720ec73a500189664002854c7b90b6a42a28a4c7b90b6a14bc76a4e9b8e7e3a6c3e05147841a4512689cf631a263f9a8a2c2291f8d450e8a1870d061a1ef28a1c70b0f7d450665d82ef1a8944fe1498d44a27b01dc882513b97862f1471e8bab17613b6e08f8f949b13104c6b04db79b6e362476d51398eda1ee289bcee30072369a89acaf922672b3c571513197761ce45de512f93a606044ea50c59a8a424c01890c4a25b1f0c6bf88171f2944ae5cf8bb0a253274c2b689d4a24f27f4502512581d21eda74fcb411d3e2d0a891ce751a0a3a92890c1df03d643da88fc0791fe944764e9856513a9446e3e18bad1c7a41745d98bc321f144665458e471519445e21387c2a22b37947d4511396d242245b551119516365454650f786da43da884c5b32211443e24f8d42a21b255c4aa80fb01fa3512885cf871a8544262dc87d2a20f2ce45a74cfd99fa33d42af510580d63ec2881cb4f16c1440654590cf151943fe1e78f78a1fb2e8c87dcbb3178535ce6b98d44a1f341947768e37205e371c7258db4a1ef0dac3e850f58b6e351a879ca05143543c624f8f509a131edc25c86b71a4634247aa50ef894a1a8275cc5b709623f8a67dc7b50f7a11c479a90d319f620e475c50ed89363d4268acea11a2a3dc26c5c46d1b1543ae3dd85330b6a3faa778cf53107e3bc2874c62119f33dbc67c8fc29cc31efc6fa8df3094a3982873cdf31a8e186c7e550e58f8a0524871c7c507723a4a870c3b91b5d437e3df86210ef23a9286cd0d90f89437625a8f50a1b7331c3e850d982a2435e1e98e6a9d8b1df476287bea1ab1efc25290aca1a733ec67c8fcc9e6f1efc3bc8f36a1a3027c0518d40a19f365410c87bea19b1ef41df80371f4d432e6a190bb1b15432629787391ec1431e3da803101fa3eaa862c16b100205c2861c1431ce1430608080ff0fa142fe2a181490bb942f62378d8aa177150429f8d42a173150c7c650b7828a350285ac331065e3502859c1251f7942c63df849f0ef242b2857c7c10ef218847eb50ad8f7e188483f50ab8f823dc47ba861d0a5e351a854c52f1fc9429e30b8fdaa14b3b142078f5ea1474054195833b0f8242863b68f5ca13f01cc6bacd750f693d0e19a8f42a13b06740cd8d40a13718040f285dca133075c0ee85e2a12f048c7de5095868a0d0c6a0509382f205f46a250918f7a085c1e38fa6a11f19143238ea0a11b07940eb813f03a53b1676284150f81422e26e8f50a1130c4438487bea10f1c6c38e8d42a10b421437f830d0f7d421638287bca1071bfc37c86fd0f7a1ed41df80371ef536566ca86230f794206106820f20ff1efc37c8ea4a0fb150427485dc9b270edc3e2832b1b2541ee3da8faf0fde3eaa83cc3b720ef09147c550758f6a03ec839c0711fa141c65ce8bae9acf2e445b68d66a0df2d1c5ac5025a04a2cda836cb1d166d41ae58e8b30a0d32bd45854ee79dce2b7a833cacb15bd3ba65658ae49dd73bac774501b945a2902811ca2d148d372680c8a169b8b280450b4dcb940228726d8cdb113dd3b8677089ca9e3726d44e550279dc22712816c9b5138940ae815902d16b540ae814902b169140a68129029166540968129027163d409676f902516193b7e76f8f1b15ed3b7e7738edf15c1) (ReplayFast.packedGroup 6 0x3e6a7ecc7c3023a3ef464b8d7e98db1efc30c876b1ce93c166598cb71e0931a671a8c68a13f1db43b14c6998d2427c21c843b0f420f9c1f683eb07e631b41d08fd8a3cf1c6c8534f858f763dfc3f98f849fb331b47548fd909ae13ac27187b50f6e1ee48f38fbd23da477c7df8f9b0fca0aec6598c9322293f6633d8ea90dd21b9c12290850e2a1ef43db87030f6a1ee42be8fd9195a00c47a685f11e253f663dc857d1f7a3f647a651e789d235342738d4309d6135c33d8c8b021e32b43e0912523ce1ef43e18fed045646c2636c1451f1547a626b87030dd142a63de830b2199429e31e90a6a3cf1ed4019830b1f5147be3168feca3bf323c64591de9fb3323c64587b90be2477e632816f1922477a634d09f087210ec3d083ed07d60fcc1cc839518d13ece3168f969cff00cc6a251598f82350c84391589b4b18f47ed51df991635146598cbb23da3e72634c3b90f8231a41df87bd1d360ed41dc87b923be47b43e051df9f7a05940af811102ce477c3dc8da50f7215f47a685eb0bde1f043b687530ea23dd469a8f45225a1cc46fe4da58afa477c7a685eb0bda1ed42f787c10eda314c6288d510cf61d8c7a287151f2a1edc6658f13008203a465f90851f221ba414e863f210e45fc1c783931b4a0bc43538e7f0d963d446fe85930ac63ecc7ec85510a921772634c7b9195a47b47de51df89ae13ac8928faea3bb07648d151ed991635a43b6857d0cf6478c3b187c31df6049c70587bb096e41f4843509f887210ec3d0843507da0fac1f983f1213e0af48f68399072e0e545e583bf07721ef43e08e9b23ba477c63491ef23ce1ee42f685eb0bde17c469087b5006205c464581110f821ee43b68d510cf63d1480687150f6e010c0bb8e4d03da0a7485487baa3cf47743dc8cad0eda479c8f4867b0ec531a68ee91df07721f0415e82c7213e31a44d883bf0f7a3a6c1dc8ac516322c1462991bf18da3ef40b2811114a21ee42f685eb0bde1ed44958d21165a19ec51e89e922da370c4e089c913c627d44ee89f3141640e44fd8a05144240f46c6904518a2314c88687c10f721db46a88b9916ae301c48a8f45201a1c548c08adb0f6e25046bb80412092407480c827d1cba28cc51b829d149629146e78dcd1b7636f45698acf15ce2b8c57e8af916222c3c5928b2116722cd482a8b5122862d8482c8da323522e8c82f90a9142646bc775906720d241ac5a68b5d1cb646ac5cf8bb517863bb47348e3722de392c79e8da1177e2eb45d84c698f7232b43b691e723d219ec3b151c5a17617727e9c04104f134862f684eb224a4782854cfe50f721f0485485b70b72351c73f8dfd0c3a34843978fd298db0ee43e08d69191619ec8f18c6d0f6a077401891c502e21d8c634871b1f561f0c8e38efb024e177478b87bb096e42ea636c5ed0f71477e1dc87c1213e35343dc91db0eda3d348e484e909ce421c8f48762a3df05ec84982e705c23aba8eac27f05063ab43f68f4509c61eda8f6c43b0f420f9c1f683eb07e647b421c843b0f42475415e83e707da0fcc8f7843908761e846a691d523ba0af41f383ed07d60fcc754839b07421ee48ef87b518da472427584e309d2139c3db80e923c24792636d09f23ba477c3da87b91aa231b43438f511d1e3d3470b85eb0bde17c46328c8b0222043c3e0876d096e3f947c291970b8e18746fe873b0e5e3d82636c7b91aa235340188f4d0bd617bc2f891d718ca31a46308c6d1916044408787c10eda19ec7f28f45201a09ec8da907d1a8618b48d851efa3de05143dc85ed0f6a00c48eb8c6918c231b48f091c70cf63d148068e1b0f8547be6a691dd028a3d3427484e7239247928f6d1dd05821ee40a28cad1f7e1db48f391e90cf61d8a8f5c5f920f947a60a291e2a3cf3ef46b48d4d0ea21c6c3e18efb23423c5c3dd84b720fa350a8f1c78523c532b60858c8b1a8a32b465d8d7ea24b135c27191250f6947963dc82c1213e476c7df876d210e1d8c3c291e38f8646843dd51db8f72044408791daa3c31ed42f880311f5546d638a87b70cf61f043b691b51e52170c8cb85c71c2e39fc3158dfd0d6a1cec39787511ee9477e3dc85ed21f147762be87b8a3b73d8c8ecc76d0f81475621d87a123aa09143de51d78be205aa8eac7bd057a0b047d391d5006e1ed28eac4d723a615f43dc51d39e9a17b43dc51d1823a05147de51cf82260dc41ac4c7b9b1e31ec7ac51cd822a405c3e051cb8d16383c7dc51c989d238728e3c09b09ca1eda8e2c76d0f7134a67e18cf91a52351a86ec4df21b9470e3e391170cf63d7a8e0cde506f646ea640cfad19023eaa8dfc9d313aa061c0c78d449d83143c76051bd8f7a085c1db8fa6992b05a464a816aa37703ac07687d09c9f1f1c2078e4ea373110421d8f5ca36f36dc6e0915f127d46d630085f91efd46ce842900d05ea1bc28d8d087214d359e86787bca2971efc8a58fc8a1f3135c3cf8f4ca027404c5da9063230a43e26d8c4cb0bcd45b66d3916ca26f369c4e087b5226e24ac4d88db0a237404c88d5057a02643e2766d0131d99450e8a190569dc73b8c8a18d669b43404c6d04e5ba286396a819cda720653bae8888eea9b7b44446de501f9b4e440480f8a469b7744446dd5045a22241126e1cda71b853b868808da71dc140d66d390349dcf44046d391111dcd37266d391011b91)) (q (ReplayFast.packedGroup 6 0xfcc8f68c6d0f8547b60a28fbc99df09147c54c67828a32fc21d87a107ce0fb41f98c670eae139c67787c298cf421c3e187c1076e319c1ce91ec98cf405484390790f8133be7de8efb0bc63a3c7824cbf997e0fc41f591151a9a33bc8e484e909ce350c1f683e721aa0fcc7ec8fdb18ce3aa431e87bd194232341df8f8a994333bc2748d4d09ce350c1f883eb07da0f9c88a90d523920fcc26b87b5197e3f647ed863d0f7a1f0c1f883f307da0f9c88a87a1194216243c2876323f240e43dc4ca18f7605148d04ccd996a326c6668dd31bca3514763804100660c5c6508f909fb338d4314862d1ad2322c64787c31fb2478c8d083cf1df61eec7d98e150b1232d42588feb1a8a35446a385b50f7132fe1f883eb087244546a68cef239213a42738d4307da0f9c3d090d509ae1ed41f98e81197e360468e8e350c5a35a464787c31fb2478c8d08efb0f7638542c486ad0ec63a743b586f91e0536061f883eb07ce1e8488a8d4d19de472427187b709d2139c6a183ed21aa135c3da8e81197e0fcc7ed8c671d5218f43de8d810ed61f0c73f8d958b1247ee3c287629cff1ef43dd812723423e148968fed0732326c6578dd31cfe351265fcd4d1a8632346458e351fb63aa431e87bd18ce0efc7c54c67879e1f0a71ace3523dd43562748d4d09ce350c26b87b5219e3a0430c86150f8243540868f038f7a1f041db82451ba63c0c6334cef88761e8467787b51c361ee42be8f4c99df33bc65f91fb219e36528fdccef1a9a47ec70e87a107da0fcc0a287b90afa478c3b150cfa19e391c3de4d95821e04447eb51f19a9a38747a8907f1a86479c89c4cbf99de10e48fd911508761e841f383ed07e60fc465f83f107ce44547408cef1a9a10e48fd8e1d0f42043c08887c11fae18843de83bf23e2421412290cc997f3a046a68e1d197e05143748fbd1d5236547438e3323c61d8a6cac7bd006e0efc78a816d1922374a740c7bf1f6e1fbc7dd4cefa22a10ec3d083e707da0fcc1f8874d19de1dbc3dc4cef8f7e33bc3f78fbb0f721db43e08215227133be3df8fb70f721db43e08215227147660248d8ea2731f040a283b9021e389c7de8c931a8a31947478f4ca3f710ec3d083ed07e647ec3a69139021e476289cc1451f7a31b43e151f98f7e47e410b91390f8147668ec87b8a36b356c3e951fba22a10e421d87a107ce0fb41f983f10f7215f40a291fb0bda1ed48da810f02221f047eb8f7510b61ef41df90cf23f219c48f89085048a43328fdc14523f6177c67781450ce23a04374810f022236548ed51fba3f6043c08891db0f823f5c7ba8e0f10b6359c7dd51fb8cf63a028f8c6e91d5247c28fcc7bf06163eda6cac6931fad46d633d8e8098d317ec78b4c6d9df641f2740d1e30ec547de84286e8a22b44542be87b8a22b445421d87a123ee3a046369115087231a43df86711a9a1e841f383ed236a45d46a187bf0df219c43dc876f2162127c7528d950f8146d621d87a1222a3a048da87bca3ef474c3da51f5879e1f0a8f9c0411cbd46d60a28f051d1e3d32740d11518d21efc21c87a107da0fac0878e81210a1bf437c87b502161ef41df80371d4d3a063e087bf0ed6322c33886ed201a1ba475487bf0f863a0489686211976325c8da87bca3e31ef408580371ba63c5270dc5ed0f7146d638a8ec70f6d3a3e2f887b8a3cb17b42538fce9aeb1bf437c87b51e0a1ef2707ce0f1ae945b63df8cbf028a19c46a6876f1e9a17c42f687b51e0a1ef48ba8d432162127c3e08ea51b2b0ee46ca8fbe9e0b0efc7824cbf828a1bf437c87b50f7a00dc1df81690f7217c42be8f4c9e67458c6a88d449d5b3ab437650398afa1dbc3b14e7f80663c52740c7bf0d8239d2636d115087231a43df83ed07d631b47408e7f191e323481c4e7f8c7a1ef475487c319670f3c1df8f8a9d03186466a8cd7210e19c43d086e91fb61be43de8e81191e0e748f74e818f860efc1228e80a1b715f43dc4f05806e05a2636d115087231a43df86710f420f9c1f687c118da3c1468f87c30dd2421437e86f90f6a1ef41db810f1f363ad41b880331d4d3c163e083e707da3c1431e87bd076e043c7cd9039191e436c1ad87c29e0b1f0488a843918d21efc33887a107ce0fb41f583f30dd23f6c84286fd0df21ed43de83b71e0a1f043de83b7191636047cd8cb3192635140198ea69e0b09147828c671cfe0d2c7de839d23dd39fe7cd810d1cfd31b63e0810f21a940e61f683f3028a3ef273fce7f1d4f1ef41228ea6a1ab18546ca8d810f79436e31e90790f79328665090da995b010473d5115a22a13a46a684e71a8631a43df86710f4210c421a83e707da0fac1f98cad0f721dbc1df83b90f7a1f0474d863d0df2185486a908722b640e2656c7c309d235342738d430f7e19c465690870ed631b46458c8f024e1eec2c491e30ec532b63e184e30f6e135c3da84eb0f8232b47078f331916323c08e8f9b1976332c75a836b1bca31948c981d9197d3cce3e0810f028a3ef2656c7c10f861efc0878f9b1f7e3ad46ca81451aa232ec27187b709ae1ed43df86711f7a468408e87bb0b1237943dc876f195a3f247998d1322d940e667c90aa98db1efc30c86710d8247bc63686dd1fb532fe65f87d0a2db1b446a34cad89d6135c3df86710ede47848428ea4a22b0f3c3e151df8ede3d8a8f6cfbd06b6) (ReplayFast.packedGroup 6 0xcf48a2522996c2368a913c5350ae64872912c7c107860dac7d052238a6a4872910c6690f0a1ada90fc0b31a8148762968f86a4371dbc90cc57723f539be73787b6a42f127c80b4e6f808a39ba90ac3190601484e05380ab1a81471e8e384d90f6948463db8f410fd639ea907d14320b1454e04a814122a548368ed8d670fa1482e6dc91ad1cfa44bc4e051ffa3fe3cb43df4e638f6e3d043f68e62a4132d2c903d1ab16ba396a902c7311779480e12291391e41395e3db80491cad48062c385851a8547fe5a082ef1685461662b8c5512ae255488680f10f6a461c3db516f97322e7c5da906320ca38dc8b78e4b205e461477651fd8bc221542ef51039672440c6d14d6795de0a6c57851db95e20a5c577506fa0de3b8a6c0c7c5077e3602723cac70c862b12781d1e91d1318fc7444d818a863e2a70ac5dd108617927edc7bb096216fc7f4cfe3109a3fa2762cec50f7147063e18371024244b28dbd1b709b624546db8941127e461c04b89291b8146de3da892b238e24548db4fd98f6e079c7a0516d89a2126c2ba9016a327464c3da4cb7996e3512630c7bb14223cbc682ca1b146134d63da892b236d43f68d490fca2731be43de4d198de22114373514d8ede453269dc7c10eda3dc2746ce8d1c4a1f4288fcde5223d32be7f68caf1f29472e3dd84b70b1a382a847c6790cfa350a80bc67d096e3d42795ca2714523cac2e087d29cb30a94747c20904824512719c79f1a8638cc27385dc9e7703ac0768f3b1bc933362718c8e9e3328dc78c8a11143539fe37c867122ea3a1c6a14c8f8cf61c547a251c9a01a19ec7a251738ce245ca86ac37f0fa1465e5139197145135d60eb816a996708ac3e14f7b8f7a3c544098f7a99431ef41db8ea69e03421438186fd0f7a3c043df4e35831206343e84cbf812602546a04c8d991a1f0408783ed07ce32fc71a8c8d0f820edc7cd83730f8547e63b791f8991b0fb471a8c8d194147c679191f0991b1f0c6468245196547c679c8d44a22b46a45d14ca199420fc41f3911523e238d46ba8d4d0f4210c421a83eb07e60fb486a91c909c613a427387b7210e323c2be87b8a1ab47c471a843b21aa15f43dc50d58f423d3486a87b8991f09143b187c3079e478c3c28c8f1cfe3e14666912c9f67421475350d58be205147824ca19c6a47c465f9115087210ec3d083e707e2328486a8fb31d1e35d46a68e59202e043c8478ea10c8234c439e86e90dd6387433887bf0616472c7f28d3b1a3241f2747c1451e0a4264747884f0bbd38d68f88cbf222a10e421d87a107ce0fc43de8ca121aa3ecc71a8e592272405c08787b90eda3a84698873d0cf61ee43b68f450ec634d46825139821e1f0271ac7bd1c6a43541f683e7087210ec3d08ca1197e0fcc89c87bd0cf6318289cc7c107723e6c1c6913922da1ee2682cf4d0bd637f268cc5f71bf93db62f7873d1ed931867d983ed19420fcc630876d0f7131863d08763028a478a7d9ce3521aa0fac1f6843b0f42328465f8d4d07e61d543a88fb30c7e350c6308c8b1a321f0c89683cf192e474c7f68d45045635448b184ad0d6a34147a84d19821e1f027d9d0d508721e843aa8f450e960fc41f583ed07ce44546508cbf0dd21c046778e0f1f66322c08787c1202e3f947b18d1922fe44b27d9c7511c6a0fb421d87a119420fcc630cc610f8538d686a83f107d60fb41f3843908761e8488a91f119420fcc342863d1d0e3d1437c87bf1d02433c71a871b0f82327c89c50d5a3e244546a683e707da0fac1f983f1239213a427390d51a8618f47d986f91d023f642738d4d09d2350c38d91c1021e1f027eccfd91fb53ece21c84e71a9a13a46a1863d07e20fac1f683e7222a43548e48ca1197e0fcc74e8e350e361f043e183732382322c89651c189ce35342748d430e361f043a883ed07ce47c4218843507e6470271acfdb1c6a35a46458c8f0d561ab43e191a11df63c5a650c57d0f7147d674386e90c7e38ca6bac76b23f147c621d87a123e215f43dc4c91824e44b2632c4a31a8d47c63da84d71e9a17b43dc4e1b8f860f447f64c678f860f447ca51d387021f0a65fc43b0f4232fc8e98cbf0eae1d4488a843908761e841f383ed07d60fcc1f88c671c3647c41f883f307d60fb41f3843b087210d421887a1222a32fc6338e1b0eae1d443aa81451f7a47047a687b9077217c4632816f1922351464f8d750dd23aa48fa8f8aa3e31f0438d8c610f85474e3da84d70eae474a6afc4e909ce350a630c1451a9a3ef48d08d6918da3bec3dd8d43096e3c5a64fc7bf042a3a028e0c1451f7a35a41dc84eb09c613a427387b7210e1f0c7488f9b23423bec75a836b23821ee43dd8fe10062319470b816d193e318487b83171cf53b96707907e9b373d643fb8f5aa167053c8594cefa10a1be47dc4e1b8eae1d543a58e1b09d2139c843810f0f81386e6458c8d0f7a043c3e090170f8644b41e78fed0456089c70d90850dd23a5c74d8f61219e18847404e1b821e3d3464b8d450f7a3d1438a87b70f82405c70d8c8d189a00c474787b91e2617bc2f58e0f19de1f043de90cf1ec2366c74d873b044205ac6fe8ee5198e357c1c74cef9d0245d431086f919de47c28f6c7c1202e3d8272cd0cf1d02043c72c4cef8d4e1a82633c3ed18ce32343e183bf079e33ba633c43b18ce32fc3ab87a107da)))) (q (q (q (ReplayFast.packedGroup 6 0x408696c92f5204146be96c92f5235d46b696c92f5235936de96c8db69cfb4bd473e5019a5ea4b6480c503ba5ea40ea81bd2f5206e27dc5075025a5fe4bd496c9035204938de9808e369c974c047255327a5fe2c3a992d2f513e94c8e97a89f2a6434bfc588531f8e0e437a7f3cdab1fcd3e9601e8fa49fdf1f1c7f7880b1ead4c762658ec109fd37d66898df49c57349c715531ba4b206647a650f58b6a43d26a4c02f1a914a3e0878fbc9fcf3f9c7fb8ec5251d4c668e68f62a62f1ef418290cc9dbf4bd497f92d915b63b7a777d30120623bba8b1d1d31aa6458a98aca3313fa3712880c52d22014c4e23c8d8aa6233714811d0231b994c3e3e3876d246d4c3665d8cb799363512635cc8718d632da985d3030f714c2631092cca60f0474982c10b1f793e8e3de83c71f454c0e3e3867124794c063e18c072492302297fcb050cfe2c1a97eca211e314bee6b4924922594be62dd81bd0f7538ae7b18e2b1fcd425e0879096a5ef1efc33286fd1f894bd64f4925913d546663dd8a13143e4662979cbb1257b2d2c95e52f1806a0a347bd52efa22a2eca976cdf91ce942de0a590b6a5d7419c974d01b1dd54b9e3de8d450066328285ec2451d5242f43de52e5a5b246fc8c2920aa5c7289c0dc8a28a5c306f44fd8a29140a341296fc7b500e20c2c8c952dd83ce05240eb80970876074a6dcd2d90f6e25048af8db8a5b71ad443186b29f134a547c44d359d5243626e0d2d91b8234d296cc913238e245296bca0714364a6a96ad1ab15cd3b3e3df8707094e3b3a6d2c6791b494b4e2bc857b1a854b463df8ecf10c23f226e0cdc11b6e461c4a052cf8f8a0ccc21d90e4a59b1efc37c8e74a5971b5c90152c9877e3e22963c7c11a8a085470652c58f6a03a495652c38bda3d32960c57d1e994afe6e68a3114894af69038b9ea29b45343df52bb821e3efa7dbcfdd190a3eda95cc127200d373681a8dcc9dc740d47714eeba06a3baa6e7d0351b9d410e81a90429b1b40d46c64ee7a06a3b9a76fd0351dbd4ade3e0840f065a3e8295ac7bf0ede3a92959c4cd0e061bca958c7c11a82043c3e090b51d6a389a957ce0f1ea2160c3dc4d61881a3582956c7b5006241ea955c53520214aa629f9008a54f1f1419d8f8a9d1718fc74551fb8cf647ea952c7c5065643f61dc8f8a9cdb0f4c736504b959e2ba488990471622412c592904f1672483c5a7905d245243f482b511395d2444a702c7c70ce23812951c7c70f3e19ec7b252a1899617b42f45127946a3c647979126a3a7474c6bd8d44a02b40543e2529f8ce21efa936c47f24d94a763e283bf02923e3294dca3313f6371294ccb99173d42e63e283bf21713cce6bd8f32a52f1a3c3468ea0a52b0f0474d87bca52735a48e5513f95de2bc46bb913ea5231f1487f88051cf147d68fa858f1abd4a3e8e68fbea51b337c67190e6a517421437c90cc98cb31943df4f33a3a63cca944c7c322ce0f3c943cc931f2d4a166af8f44a50712d46be4c6598ca37d2940c58924c9452e3df86bb229549fe3e283bf02923a4a8b3d1670f8549f63e181291c3533363cf8ccca4f701e4731500b895a402a93cc2830fda09fa93bc5eb0bee179293ac5810b06350a755caef1d562bc2939c3d9009209e2938c0970f6938263e183d91c1140d6529924714a1416e82d903524de272281ad03513c149be4e989d510122702936c4d3217949ae843910aa4d3146428d8d46a3ef0c0c8fb5267897233ca932c5f90a861772931c2251f8d39562b8857d0afe1eec3e3841f054210e472a4e098f86107c70450ff867643fa930c14b22ad497e3da830b006e3c4a92eccbf1ac9496e3e08fd710b63dd292cc57f0f71495e26e84e11a854956024831904f1494e0bf817b0fa1494624e8f50a49f26c478d89dd13be44bc4e0902ca49b1efc37f8fc49b67471c70e86e6a05717ec2658f549b4f120402587b6a297187c8a5503d8cf61c543735041a08240f45138a29143e284c4078a10a2031f043b68ea09a071be433886f29f9b3f346818fce9b7b1e842f051a995de2bc479886610f793bfe77f87c2a287450c8d44d6f9ade46a282ccd6f20b137366e68dbca0b740d44f151a9a352416a888d1a91749396e72d8b4716bd3b8e77191112202369c8154dbb9b7644446d98ad8a49736ec56a51ab9b762b4a72dce5b2355368e5b18da2a43f02c490f52498f16109c3dd52478f7217cc0ee87b4a3eb215c8fa511f98ae447a7d4c7b501d232fc7d451b199ae46c286ec665093e4372922c24f053e451a81cc671207148ce3839232a43719a490d51e18bda47828fccec523f1470e20f91c2a4871f1c2be8ffea3a3042c8e84db18bfa36c28cfc7850f76445c8cf4d0199ba340262dc0d518b6034483d5157812a455a8bed17d0f8943561979146a187430c3e2508b8af6127c8455079a0f21f12784c7c3083e3c226b2cc431ac948ae128922aa2a701148a94e59868639628f3c68523cd3b465dd8bbd1da24352859c33f216546468c887bea2cb02848b2519ba3361f126c9cd930f893c6e8198f1aa4831bf426686eca0e741cc3da523f8f6e01e47a052178aea485a7f0cfe10f7547a63cf91e8a47b1dbc7af523b8f0a3d7a91cc33d067e350291bc57d1eb948d685d85e8a0731e7c81c5233894e48ba918ceb11f8d48be31087790d4148b631087bca457) (ReplayFast.packedGroup 6 0x4fd66e79042a50717f429f90bb24ae4a0a998c4a526614fce8918d291ce93b0666e8ec0a7e32d2c6d15383812e4e0a90ac09924294fbe9258ae6a7034e0475553ed833a4012689c4a70bda344a6b0c1db1ac14f4e3dd85330b6a4f4a877c6bf21dd442e85d910aa7d7210472850a7a14e350a7a4cf4924294fa66c181d703a54f9e2b890f51fed4f966e58cc8a7c7491c0eb93d6a7c3066c70053df833a38029eecc951a894c5e3de824b262d36d62b890f50b45371e6e38db4a7b715f42f690f8a7b31e7c9da9398a7af15c42fc85e6a5331e7c3b591fa9f9f3f3c94c53d5a32642249b053d39ca2210487553d198c24d42934c95724d225529e7c5610ac61f4a9e6c7b50e0e11bc8f24f5790563d5a6b8c7b90af217b46b853cb9b6e37044a0892b279317b46d8538383ae04fc9c153c79b6e40b29e2cafd26494f0e596906aa78335a470553bf8f76107c8dd8de506fa04840db8d7f07ea3e129dec957218225529ddc7c5079e1f0a838cba117622f147768e691c6e374479e8da1177e2f0471e8b9920e14ee656293aea76f42ec99c4f379f5e3eac83d8e0f1e6d4ed62738d5f21764aaa9d9c0411f214b8697087c0a7632cec5a753af9dd24c9c9d6cadb20cd355e0ce8d56a713039c07580e927114eae37c92cd1f9720f47e553a980f2366a94dc1271f09355e3dd81ed1bd53f3e50987bb1f9e355c94d5251899e49429b3d36713a541365dd8f33177936ee79d8d8ea693274c68089d4a0c744448b78bb31c7a2f0c83193489d67484c75987b724821ed292ecc4918964972821d0431b7536366c68dbaa08b410c8224dbf9b1a411271bce371b7d371e71b8dc6a6434c8482653a7a6422c9a992d3211649416e82d93249b9f292c6e7532393be4c8a946d28d0f8d42f626a90bca5e34bc43de52dd83324b72936c54124d943fe87f87c4a05740ac3db51c98632472288fcc55223d46c666a91b0a12f0ce484b50018936400298fd31f0f7d49161979244a3a30cfc8e84d97a39a365a6cfcda71b3d4c36644930c9a93051c6a44eeb806203a40be803f1f214e4e9c98eeaa74b0e241c58de4a6831edc8dd93410fa147ce3db80e923e5440e596910298d31eec25c8c68a7472d3c9d0cb2d16713f1e1118fc6a73f491c0eb85dea1e312dc87851afa35e3baa9ceca3d26a14e6e2fc85710bd13dfe76e8c7d1efd4e662fc85710bb94e5e51890229993332496b4dcd965a2cd2760c7b719be3b0280fd01f1b9947968f287b4a51b103c6eb8feea66b4cd494650fba0ba43ea919cdf324654e5673e8dcaa72727ec8d7539182de1f940b6524fa49e4c8a993cafb264d4e3e26585fb26d94e363da80371d7a3eac0eb85e4a717132c99c4e158bf23852970d0f725c14e2607687c1065a4c047064cc9a6fe28c2667cccf19921f42970d3011f39355e73e8d5725c246fa9c3c95701ea25527fece7d1ffa27527cec7c11f4220047ce4d49815635229c2cec5081e3a929c1c1e903a54d1e4aa80f7268d38ae762840f1c554e066aa913ea6ff3cbc5094ffd93623ff29bcd3791dd5482e5138a290372482a8c3c9290f6a26c43db893f230e4b6284bc13d212d3d660f68f589f9f284c518929b1f9e465a80dceeb2036289c5149197037a06e478e4f0d8bf63c329a1c17b26854df68888bb2a6f707540e95379a6b6406a97ad35320394da649489b126d239f46ab92f4a6ef2b1c3de8adb1e624cca7e7d1291cf933de67b8fcea6eb2b8c9b24ffd9cfa4b647fe89d2a6e7060c3e853719492373a9b7cbbb23a62ef29b6c5710bda178a9b5c9dd26454da649487b5136239f496c911d1db14d9e78f89d4a6cb2be49935363a01a0bec74e4ff98df23fe29b0c039006e3dba9afd20f24524d129aece7d140d4d6e73e8dc49c972bbc57891a90cba1f4a79ecf3d1c954bae9759068a6b32b445715357966a4d5657c93271641446688c9326a6a7274c4ea91bf1aa6340298aca0726294d2e88a8bf526954c565088c6114364c529a8ca451b994d3e73e8a0714354d363de8035051a3c529a5cbb317864d267768eeea68f03e43e85135a26a4c9a810d0211dd54d1682e911521f743ec82b51639776458c5de534383b205aa9a0c1e31b1d425e0cd9096a67f353c6af533da4ae4ce299dcd43211712d484553398bfa3c3c42985e09dcf3b9c76f9069266f3cc45625335907a3982999d06720d14cc635f91909b37366c3db52378f8e1dbc91b52f9944e4be451453199f423e7c7629318a65f4b4c96152518b0e4942996cec518c933de67b8e029ae3129c3bc8d70a26b2b6c3de8ac71e6244d2995c6fd1f9d494625b9250a63f129c98f5329a41e4172905d2f91a893d4e4d892d8a2332b6c5688ae322314c1608d930498cb452c6324d018aca15b46a34ec19d82340423e883f1ea54a665138a30a23711ec6a34fa580563e92800c575200140be8178e4aa0971f1c20384191fe54c06203840b0fa14b9626687150ddd4906332871524814bd697a92e4a5ff4bfc980904aa0274c04888901322364a6296cd2f525b2482a771d2ff25b24bd4771516fa60245ba814d301202544de96c92f5226d415e9809056a0d34bfc834501fa5b24bd480f504da5fe413272ed2ff1cb93b8696c8ee09dcf4b6497a8ee69b934b6497a8dc8a03b4b6497a901ca06b4bfc97a92d9206a40a2813d2d9204d)) (q (ReplayFast.packedGroup 6 0xfac1f9882d0ec64a643c1877f1a62491c2f785eb25da39d437f8ebf1aba10ec92387c10f420fac41684390afa4a643dd927d0ed619c43b187c3086210d435286a91ff642ec80487b7277e3af48e38d8523ea3f5c69d91cd0a5a34b469981691a860e7467692971fd93afe8088ebe9a631eec2be87c10ed619c496084e909c6357c273948f0f6e14b429f910b1d4235fc2f28d691a6218042fb8edd1bf201e48915409a81236026d4cda903214046707849f1e2642ec80487b6a52f35a42ae4e759d4a39d42cb92971a623f5a976cef325d9448e8918f32a91f1f042748d5f09ce421c2968fd6a56b15f47a69247192947d639887c3079e3e5a6bfcd7f1ad2442a8eac43b08721ef43389487194a328c1f58431086a20b43d0942b0f6e1f0c8b39289079e47547cb91f50f860f3c6528ca309d2139c95a81431c121eeca0c948ea56b32943de83cf282e135c3da8de51a9e357c8e38d690df219c48678c4d0a7e4ad46af90110f714ad63e0820d0f724eac95a86c11c1e464c660831321ee0c540ec8e4323463664a468d44a3eb2cb465187bd0f860f3c7cb8ca50ce250ac3db941722ce35a49448bad12822b6c6a786f923ea2b145ab86ed22ea4724389927304f201046a29491230a3d344e08bcb079e36dc819905b206e3cb437c8ca5219e19c451e820d069a38f49528b1717364a0485f85430f72284c68b941127564ad42f7892b226e26c492786bd0d76164c50593e52332392c9a989fb145241046e79351208a41249c98ee31dce46ac5678e5d275e2c8c8369113209e4e9c59d8b511696483c914920720ba445483854918f825244a458f870f7152463e0876b0f7a19c498486a50ec6421ca3587b8a91f4a943e0548d8366447a7c3c67122ea1be48fa922f093e443c73f90bb210e3e1aa45c76b0d4a1a9c34887631ea2421a838cbb320e152261e990fca90f0fc491587c2a90b0f448b854838bf2472aa40c58923d65062a2cd4590f8d51fe3d0879f1fdd33a692385ed24bd36261878d88a8b7516c32a8ce89f7728148cc8a21224d31e663c8c7f1f75380e3da84a70dfa380aa3ecc8919063eeaa3dd24724b207042ef4cc9824a4a3a80ccdc1206627249b58a07203233243dc4e21877e4a5471087bca8f3383c7e84e15a1763852777ceed1ddd51de3e3879f0ce23d72a3ac3032429437e2bd8f50a00b067480287b91c1e01b486f502b9c1e01b48c851518f6e4544815510f8a5a443a98ecea91f81337e66f84712639408e80e9022a8e74f946e751af942646ba7acc7b700f63d62a38c215212551be3db894122be409aa36c7c506560f447c74eefa0623bbc81787a11b8d43fe75490fea8d71efc33990b0a8d31f1c03d87bb0cf64622a33c5891ec936261e28d889f973be47e554658f6e3ad487b803f03c603cc6c75063975a418c3e15463877e45aaa30c3b922d534263db87150f6e37ec20f87bb09723422745ce8b24c9517e3dd87851c161ad46b48cb31fd9517685b83bf075d516e884865719d132663e187b700920f4c0948e5f23e607b4784841f195e039c6cd8c991a89516620f8e12a8af1edc3e18c7b1b1e03a46f294559d6a089c7cb4c9980f6505464c54538f8e1daca2952b39d124acaa29d0871eb951461c283892375324e3db8de51a8a01d47314c999932324c0bb544f84fa32ac13c5341a682379263ecc7d288d513638a8d08a89739748274edb87660a2c78353418f864d0476d4d0999e63422a24c41b2375511e0a19445a12605daa21d2611a815106332942aa847199438a9422a87f19943b986bd261144e6754824522723a72874d0e90f7950f605b80e4a877089c6a24e058f8e15f43cf8e04a4771f1c2c4923a98cf1f0c0948c669f3332d47cc4de983da37a2a1cc37f06f21f42a1bc4e30e2a340a7cccca91f31340e7448d02a47b1f1c2be923ca86b481c9ab8b4aa867050c9525431996a32a43e181291f2550be33290eea85b139c90b50fd828643f2a15c71509c63d12a14c63d25a53f2e7ea87d29cc339846f98fcaa677378c99d541582a650529a0c37706fa4d02a12c7bb03da50927dac0ed1f69509e5e58eeca0d3047c6335205a40a2eea8a7c779229d4eb69d69068a593050c96454258f76107c0948edca33b1eec20f919ca8471be474486ee9a0b281468293509b5f0efc6d754218bf6361aa0fc6f91d124d8aa0ec07b1cc549ee3db80e724f5506ea0d87c2996332a4658827aa837047c1b8912ca83316248439298a82f32a46589278a82b053c6a054138f721ed49e68d711bc54f964fd8a0527ca1ee291fc7b701ce48faa08c5ed09ae177aa07ca311b9d50366db8dc112824e3c495540ba1764e629e6c7b509a64f32981c7c70f3e4c0aa04c3d50f89501e3da892b1b71431662890c49d9f217c76750c5989e314c862540595fa4c82a01d2e91e5e1ee2a00c7b91b923cbc9744d599c9635649064f6f887619c43e3522da45a3dba9ffc33321c54f8e9eb87b50bf2491c9f188490bc94ff689f8d531d5531865028c60a6eb2b6c7989374a7f737cc2b58ef29ecf1c4c3c486051ecd469e8d392c2a7f31e5c2f785e49ba312bc7284ffd8f6e24fc7fe4e379c6e3742881d10322294fde6c19382a7af17b426b93d69a27344c3dc501f83364ae29bfc7bb0bf215c49e95347a68e255a998c7792661408e811937f203d) (ReplayFast.packedGroup 6 0x3c846569487012632fc85b9005191a35343b684390f421bb4374857d07e20f9c1f583f3105a18fc74490b11d021e148f186af19163feca3e8f849d033a04310849f29161a82740c7c3191a0fc41f383eb07e620b4740947d05de4b6c25b929b0f7540163de83bf0f860f3c9534f27a7b610e43d093891e42498465686ed087615f4a4383f1105a45143e183cf192e4e642ee87bb0c0249ec6468d4127da3c9c8028e63016e433296dc7c325b632cc8b38d69024e3bec7055145887615f43d08f4d248e10e479092610dd2521c1f883bf0f7a18f48a283bf0f7a2014a4383f3105a213c85d8d4b1a8232340738f3702ce1f0c7de91a1252545169cc85dd0f761804802927b2289325e2a18f8a995b10e43d093890dda32b43d0882d087610e49c486e91e421f049ed87b507ce3e741dc8fbf192e4aec376857d290e0fc41f98431086a3f141f983f1290e20b41f387c107724aec65f92611a8244146a58f9d1f7e325c21d857d086210d43d08ddf1e4e31bc3dd87130e1e4a6468f876320723be43df8e811fba35741838cbb199635148ee87d09f8b498465f8d411a9649747d88fc50f7e383c3b78d1b22993f168828d4b201a15f492e8fb10f7e383c3b78fc527763f941dc8d1f1f161eec85f91f30c023514a288e629fcb1a943b14cad8e2a1eda68fcd1f2815441603a9104a713521c1f3882d09ae138c3da87b7271249846568d411fca135c3da84e30f6e4e249309487195a35046468d531a9a357c85b84e709d215f43d090871de649ac63c86190eda0ee41df92950f7a34ec8ad8e89236234946d64c79905a4eec7c5526b88721efc8548e8923621aac74e4fe58f820ee495d4dada1d2351a656d38909c61edc26b87b509ce471c274857d07e20fac1f987a1195a1db477992d71bbe328c3df91051c1e3a9485686190f7a357c1df852d1b5a3c1c7f285c91ba649ac6b485a518f132b641683e71f3a1f041dc8fbf192e473427187b709ae1ed48e3857d07e20fcc2188435195a37b437084e30f6e385c6ef807b0d621eec68e8d5f0a6a17e47054deda4ba3ec488287bf1c1e37b43b78d271fca1f0c70692251e76354402091e11cc643d473d87bb197a07849704cad8f820ee421c83f107ce0fac1f98431086a20b43d09363195a3ee41e787c2995b3e743e083b91f7e325c27187b709ae1ed48e391050f86383479d8cac98f33e140dc87baa71310e427187b709ae1ed48e383f107ce0fcc41687a11d520e5c1228e9d26c61ef49c484391d524d8c12a839b072e138c3db84e709d2521c1f883e707d610c421a882d0f423ee46a08c8d18f201e43dd941925754e269c484e709d215f46a68d5f257646c43558ef2a7133d2c92e8fb1220a1efc707876f215a1f0c706912519594aee95d87c09f73385c74e84e30f6e135c3da84e7238e13a42be80751bbe3c9c6378fb90f76138c3db84d70f6a139c8e384e90afa50643e18fbf244a38348e693891aa2468c0208d8f248e18049f386bb28bd3ee63df8e811fba0c1c7798f9d1f7e32ec6658c971a8a00c48d180411c6a07643e88cc51bca3e42779c76d210e1d8a96bcddf24b9329603691929947377c7d84e0d8f820ee47065145991a3502a43c3f1105a521c6268c4b1e9645143e150fd87a643f2a43c43b0f7215f4a4387bf1a9e0fc41f383eb07e610e42188435105a1e848678ca3194a0814104820d0f7a1f043b692d70f72521c3df820d0f8208243de8205194a328c21d8d4f07d610e441687a105963bca96bd2d718aa3ee427484d7238e138c6af84e7291e1ed43db871d0a5a37948c982bb060e19ec6ca87c31afe1eeca4694389f7315f43df8fb905760bac6448c8718fe0b8c33d942b1e8a1edc3e1900d1e9a0f3c92385ed1f2e49e413c8fd11e26331406a87d11f063e049408161254d3ee67dc8cef191e1edc33d86e90f86459c31f83cf27b635a47cb92790f6a3304662901125a2520c3dd52d7841a1f0410487bd040a3294651857d1a9e4b5c2be84e91abe139c38e852d22ce35a488552d7a5ae47243e19289079e3f4c6a252d78f6e1c547a2868722994b4688f81b303761f42808c57d1a86421c296910a9d5b3a6c7c552998bd617d42f14ef39de6383c2be87c325120f3c9ed87b500e2351402092991d5a357a779c7b709c6323a756cd211b594a668e48278a29b42ec80451d580623c4aa43c7b9290e475410587c10ed6080c1048ca51946433c21c86711a9e0fcc21d8b57105a1e842be914d0f6a00dc59687c325321c743a88d5f179652147a692470bde17ac75686ff1de63574338914d125637046a78d5f249e26c42be8f4d248e27043e08bad0f863cb43da80370ed62e6458b83bf189a1bfc37c8ac720224b4435f86bb26a64b5c2a090bb0a864cec6c89217256a475c0b487b71c2e1eec8f88f391a023c4c6418de11b2e07846d48118a5af28f46e0903320b6282c8168e7d140e288478c9371235640dc8208dbf240a15f480493d90f6e2504509915f25ae4e4c9a88ad122262ba499290471672397482a8b4f241e48a482e911517662f0c7768e691c6e3cf46d08bbf17622e7c9038b4b166a4dd45904ef3a0224b4435e8ef31bfa17fc6b194090bb93ab67a69247219e3a94808825d079e3ab294cd48723aa082c3e087a10876433c3388209229a1ed401b857d0ed6080c1df8ca31a9e))) (q (q (ReplayFast.packedGroup 6 0x49c63691cb1de53e66a218d4b27da3e64808525d8f820ee410b925d216e510c6a68c8d1916478c7cd8cc725721f0a663c7b701ce1ef49ed90cf0afa1eec8f585f927223f847f591cb198e385c2dd8e891fea0aec66582e323261f448e38db303b232740c58f4d23921c3c38981691eb617bca2d80391b4e44247b58d2d0ab53ea69cc87bf0f4220b421c843b271238b43db867b2516433c2be948707e20f9c1f583f3086210d47d490b7288632349478fbd00e21f048e6876d0f8644b41e78cb3238e3d342f785eb19d21ef47a2870f0e2645fc8f6925b0e763ab43a88f2119de32241778fcb1f0932ce1f5882d0f4210e421d9487086a10c41f983f1251619ec71687b727321efc7d490b728864a3c3e0916719661f0c1e78c8d00e2039c6a693db25be464c3de908523ce357c8a28f211f15497692e93ed1c2e1eec2fc8e0a9f3347ac3dd4fcba2123f2a7d4d3db0afa31246a58093220a01b496b93ed0f7647ac3e1912d1de61f0475a803101d24ab47d481d9060e43da9ccc7a1105a10e421d93891c5a1edc33d93db2516433c2be948707e20f9c1f583f3086210d43b787c3079e4e6427491c709ce3e6421c843b2732139c8e384e90f420fcca439389251620b471687c3079e1dbc3db867b219e15f41f883e7086210d46b4941f1ad2139c8e3876f0cf64414a40812127da383c0368ea520fe1b5c3de9139210552063dd8785290217e43e08fe10772385c748925d1f62383c752907f210a1ef401b8ca0a83f42dca218d4d191a322c77d812701ce478c7f08ef31c2e1f0473183b920f24a949c88f9b0f7a44e464e941f0d4e43dc73d92cd060e0b8c1388fb49f333e647ca8fed196638848828df5238e433c33d83cf09d2139c710910518921dbc01b8e350df243bc799825f219e3ad410b8ee51f5138d601b83bf220a38d4882876f0cf615f4779941925ae328c7c28e0f19363ecc7524e358f823a4475a92e706da37946e98041061238d26fac7bd0df243bc7998eb51aa237d4166907f1cc2383c9f6937e9beb00c46a88c491f523484707806d1be93cce3e091e71e66523a71ace351f21388685b94431a9a4a3c7de8d430f8247348f390871c4241dc3de50839ba6420a9ccc7a1087210ec1f983eb290e4e24945882d1c5a1f0c1e787b70cf615f41f88f4d2406491c9cc857d1e9a17ac2f7867b240638b43e183cf0ede1edc86791c90df245d47a291731d0e505c387871326121f0c1e787b7254a42dc7458093220a1eec8f991c11a894c263e0930929161a847c3849f221e35a47799087215e45c47ca53998f7a0efc01b8d810bba4e6430087bb1dba024c88293ed1bd601ec0908e63016e3a9a76ec7bb290e0fac1f990b728863c146468c8b00f23b728b8c7311c5138b62be84e3199a402481e87bd1d5236041e787c2a8733234a214cb199620f4c9c4857d07d60fcc21c882d0f4219ec3e194390f4220b421c843b086a10c41f983f1290e4e249458cb107d619ec9ed87c307a6050c867857d1c5a138c666903d0f7a3aa48b84e2d8f6e38b46a68c8d1992049485987c11f2a47343b68fb7062e3f5c94287629f6f315c3db80491f6e19ec7ee9465243138b63db80490f8619ec1e98e2d0cf60f4c2be8dbb197e510c6a592d72436204c8d987bd1d5218fc77990fd0f8136ee3db84e3199a40f43de8ea922e138b665f944325ae497470b86b119664a248b38f971c5a36eaa1cc7bf0ede44e4a1c87851c921eec654812919321e143dd83d3009207b476e8c7d233d32663db8ccd22e21ef2a1cd4390ec61c749425439a1fa1f02942cfdd0e364a143de4fd78ea21e147eb87bb1f0a06cca1c4fb78f0a3eda90ccf450f79486e036925d019e464aa21cf4b288532c69c483d3201a1c543db8049196219ec0a1928b290e0fac1f9843b105a1e843e1921b27120f4c80687150f6e012465887a1105a0fac1f8928b07e610c421a875128ca48649c4928b0ea20f4c80687150f6e012465887a1105a10ec1f593db0afa521c218843519321d443e187150f6e012433d900d07a6050ca4383f107ce0fac1f9843b086210d441687a124063c843df9085268232346648125260e313c07380710f823e54677871b22824c3463f92db1f0a3ca425b90bb0bb94d063db804907a63d2c65f806d2682464a64ccc9927121d2c3e18143219e10ec2be83eb07e620b43d08cc9024a42cc3e08f95239a3ab47b087310e6a3d342f785eb1bf9326665f8c99268215f49088d8f1c2e18042ee854b1fc148663de824522e1486e90d8cbf191a33243e0876d24323eda90dc7b700920f4c867857d19321eec8fd878524361db43df87c12836515c10b8de50c021ef49088e171c5a3f847f18fed0b2a32cc2f185e51b4a34346af4fb78f7607b49d454658f861edc024867b07a6050c2be84e9238e139c77987c12836515c87e8cc91bca3d2c90891051c5a424c6a28f9500623e4414a9464a68303b49a0528b88764f6c3da4fdd87a609148b8538988721e849c48fdd0f7e1bf494587b49fbb10e49c49085290e0fc41f3843b0f424f6c3da928b1fba3edc0368c8d1e96350433d90a924c250ac3db528b8ce24a2c9659138a71319ec21c87a127121bb479387150f6d4c263b687bf261251ac31090871de639d469b87d29e4f4e2421c87a10dda10ec9ed87b50e2a10ec79387a12712) (ReplayFast.packedGroup 6 0x105c27490871fe541de3dc89fb26214ab61229168a6231eec5088f2f26213ace6c18eb2a24b135c8e387b503ae449495654179bc648caa29c7c70cea514a6cac7c70cd2514a636c7c71b06393aa47d0870eda3da27d4c1490f863ea41dc948f28d946ce1819486a8673a647ce530b9d8a103c91d521da4922194733548fa91e1eec2e985db08761f1c90e87852615487621d87c70f7e19ec3e18fa9065648741dc8e990386471c26b84e30f6e4b143da843b291e1eec2ed94331d5248ec7628f9d18ae039ca4391b31cad429692490a4a43b13a4273843b0f8e176c84387b9243a4c3a6fdc25b22a53ea67d4921d0cf637ec3e34ed59ad24faa90ec43b0cf61f1a7d4c7c1291e1eec2ed8fa908763fd27d4cfa90f8e37ee26b87b509c61edc9c181a1033e1f0c7a59290a3db47b4a434fc190b63f027d4c7c11f52523c3dd87c30ba6172c2eb85db09ce13a46fd90870f721db4779921d0a5a3b526fdcdfb02521eec2748e1d09ce421c63688491b293b562d28ed49f531f04a4787bb0bb63fd2a47c5d30bb60524a4781cb033213a427387b90f8e3ea43e183b928d93ea63e090870eda3da2984c3b928d9523e3e181e50ba6471c2ed8149291e1f1c27184d70f6e1ed471193090f820ee41958fa90bb6174ca0b84d70f6a4c243e087b90f860cac0a481e509c61edc7119077291e04a41e891c71ede48f4a18924920d2386ca1980e7220a01e46538e6f251d3ea63df8e990cf61ed43e183d128623ea46a25309a91e174c2ed87b909ce1f1c27490870eda3da2a0bd48f0f8e174c8e385db211a1ee43da84d3099e505c3e18149077251b2a0bc7c10eda421c7b450778f8641dc3e0832b291e1f1c34181e507a2174c2ed814909c6135c3db87b51c4650c427187b70f8604a41e88149282e135c3da84e3238e3ea2a0bd0931d21388e0be803f01d200c47118f90a0ef523c3e386830bb6139c2749087261e1ee2a47d1c70876423426b87b4a32b1ee425091949bef0d246fb528f9a823d0c9474fb38f8e19c4a294f238f7a0efc01b8f2299471ef437c922c9dcb1f1412992909e671f1c207832d28b138d63e1841f065a47028bbd1771a89415e590901196764154907905d2022415a6fad20727874f0c5a64e218872094c7d84f578f8e3d5c7654fb58f820cb47ce4d198dce346437891c7210a521a7cec7c11a8a3ad47ce518b8f8a09548c54ca18f8a0f4419d8f8e9f630a84a3a4e9183da01240bb5117883e445a7f8c7c107723a62a43c7b51bca521c6a2543198ae1f0c0949431195e107c8e191171d8a38328bfc7bd22fe3f0a759d30f0f7149a6089817927213e9e0cd819d1e95492692487c2a49b49348678fa699c3338c670915f24d21eda64dc33b0f8542b670790aca42732fc90994110f69406682d89b11b8536763da80391b394bb697687bea22f445c3e35023a0461ee2730ce610f7d46b68d690189f0b1f0c3dd81211f0a326c8965439a35a50e2a44d4890f89337e66e8cdea5074a0c3db51738f3e45caa42d4850f893ea67d487b6a1fb43f43e2543387a250ca76dc2451db544e61299138a84350843db52c9a5921f126d7c2451b5d35861878d60a1e319ac87853dfa7be1f1a9f0d3e10f8d4cc699887bea43f487c75951a1868a066c8d04e538f8e394c7f84f698f8e3da44328f5c9fd33fa43dd52b9854e4ae2801c2412005441604991049b13076c6c44fdd9fba1f129f5c7bb27d63faaa1fd43f0f7d498612a9260a4a319ac928508b8cd6422a6b9cd731681420e6298c4f237d3a9662c8c55237d43b634390eca7574eac3df54818f6a039c03591929df33be47af4c638506318c13c541f8f8a39ac4028f789b47368c5a58b4d1e5a2c648354e0b8f8a3d743e190151ced39c63e28f5d0f8640547385467a8ce1f1a6aacd551e9d445e88b91c310ce3d928a2ccf31a8d427e754909e9f97050c75483d31cd53e4e3e18f9710063e4a870c33321c13e7610a8f9c9ae72d0c8ff8d729d931edc23f84e11d91495612992549f430b041628fa0a4ab0f4c92a4c8982ba056c7d64cef8f820cac87b8e26a4b7039c8395461865610f41299460a3db0814931517f906e3daa659c20924553dee1df8f7a9917322c3e14d2d9bca06dc8dd4f5b8bc2214c2ee4ff59fea1f1a64ec7c7254619ec433923a9b671f1c3cf8ccb8cf63fd691d8867231151de3b59476a46348c46a052b980da4fb2801c2292005331e3d08f78a3c71f0c84a8c8b844e3822646cb3b20aa483c82e90651c6e40bc776901197862ecc88a9229239737345a8509f8f8a4a547c651ef89964b0a7f6cf4b1cf14a1e9438fec9bf70f4419d8d5f1bf647bc1e8833b02864e2477b51ef8f7a47bc8f34dfb89d238742739087109237ec84f87b898db1db43dc4efb8d861b2c3e94c918f86107c64852d79e5a2c62a2ac7c328aa35127ccc7b5006603a47d55439a0324d42834c7c31a8a3ad4834509f8afa427a92ec2731f213ea60f6927aa3bf477c3dc5389a7121ee29cccd451ba6089c93c4e2d992e4022658d3890f714a2e3da817921263794a43c07123254e269c4843b0afa521c1f883e707e610e42188435105a1e849458cb11c5a1edc9cc87bf1f5235a492e948700da01c4a1c525da4ba35a433d857d0eda1f0c7cc878525ae1eec09394429f331d8c38d8f990afa1f0c6b4867b1df6)) (q (ReplayFast.packedGroup 6 0x429e3de87031a9a423c74e90a71fc61ee48b6945b1a86185c8bf50a7a11e12dc35690a69a1346dc3e18edd0392074463b9121215e465c8e387b718d25134951867b1ca61edc29a8d08a36f1f0c76e81c903a231dc89090af232e07348e391b718d2343c3e29171079e3bdc73587bd1d5233343e38e531a12025c88d87b4a36f1f142fc87c3079e1edc04b89290f6a029c0578941175a46dc76e81c903a231dc89090af232e522c5cc87c1039a471c7498ef71cd6332c25b84b1079e2d5c819905b206e28445e58e931dee39aca3992950f7a2b147548d4d237a1c0c3e38bf51ca63c0420b841d0bb217343cc879d165a3b5c6a1908f0c2e3a7467c8fc31362493c3878f4f1a8e460c32b83bd076a282c79593472082287c51a931528b61ee298ad2d9208a4fac98a8d691b9e3ef48d591cd1fee41dc97f4ccba52a1ef47548fe30e063c043cc879d0f7233ec85e90f4a2371c0c936908f25c9342638a85fb1a12508423f908ea17b516c30e917e9daf1ef476b90bd0c3a446a9e0c7b7097217ec9e0544d8f6e17ec25c944c9dbb31dc0e881cd0f863b748b8c7c5079e45c2938c7c504a639e276ec7c31dba522c3e0879f24e2332a691c4b90e2a348a938c67b0f3e07440e691c70f8a39e47908ea9048a40f43de87b70e0649c276ec1c903a231dc74587c2a2e3094c7354f878bda46528a2c71528414f069e087151a0e4512857c5710f71465e8cb937f0f71465e63b81d1039a07248cb87b5014a025c85787b70e2a39ac77b8ea90f7a3e1c66687bf1d161f0a857c7c5079e1f0a8cbd1970f893a2e3e3841f1ca53f1e1028fc6a32f31dc0e881cd232e1ef463b81d1039a471c745921f1cd60f3c3e14e8b83a231dc0e48e8b1ca61f1c20f87c2a32f0efc74951bd8f860f3c735921f8e061e7c33d8f20a5ff2c6497f4e8b83a2522c3e08c77039a3a4c3dc87bf0ef20efc3de931f0c423b3a63bcc770f71436e5a082e516853dde30e8d4698ef31dc3e24f719ee2212c7bb4f018dd6218c3744c7798ee15f43e3833b0f8531c67588f1898ef1f1478c833b0f853c663e3879f0cf63c6262ed08f0dd9408e4fd90229de33bc43db548ba91631743e383330f893bee77d8b4298bb522c80a91c718ba027463b80b118e2029c3da87b70f3e19ec38a92410dda1efc78090db1d153176a458c5d01663d0c3e24c5da916317433d879f2916471c38a903d28561bb47549085243e1f1262ec7b701563d0c3e2521f866a0cdc7a1921f18ba46f43df4f1da5c63c748cb510f8c2a4b4a7c3c6f90cca3a72a45c1d121c93a2e762840f1ed142463de830b006e424277fc7bb02523bfa737c24521714ab619d92ac994f2cb47968b35169e2d2c6bad229240e35bc8314f3b9e760ddc1be91ba9e3f27544e98a2714524be42e28f1ea5e31ef41df824525e1424e6a29093006235d2839d38919413dbe0908f949c3735449744f19a1461f0a6a8d2f91aa13a0e80a8e82a56f2c849c09364a2d33a64a1993d598ae521a881cc5718b209146e98227079e49e2759c7c51d520f3c7c54da5a19e4c5a6a8cf2f232e1eec6a892e31a8951ce3e28f4b1cd54f063db84b90e2a17ec2718f54a74b4e948dd4c9d833231863dc89fb18c14b7e3da80e725bd44963bc85b90d9e1ccc7ea4d899e9e35446b9543189d250c298cc7c1042a0dbc98c5431a8621f1c6c487bb0f0a1f0c89285d3238e173c2ed814909c6135c33d92a3193a1edc3da923b202a1f040eb8ec51fe20ee47ce8c5701ce41ec01683cf21ca3e2c0e281cb04a2324c731928f1c2e4f02a47d48f0f8d488e843930e9b13135c27187b528621f1c3e185d30bb619ec6c490a30f713626a1887c70f6e19ec27391c703ce49ec89285d30bb63624843930f0f7136263e183cf0f823fc4a2a8f9d1d8a470aa18d43109ae1ed427192dd0f6d50c627484e709ae175c2e994310f76362491187c3067610ec0a492ad0f7a10ec3da84e30f6e05244958dc11f52493c3dd8a112032282c50f912722be250489b9473158a46ac3e1833b1b1242242ed85cf238e174ca188da508761f0c19d814921c5369681b9041208649840eb91251abe3a248478d4f0c2e3694759862903a62b6c573904722061ed40368d65019a4f5483d5103a886440c12982451d52138c3db91c71e9635346af86171b4a18a456d8ae7208e45a2881cfb122d14ab61df92aca447488c3dc5089a52a3a4a8b4c7b90f8647446b98d4d211e0cec3dd912116ae2e643da8bad26fe4ff457e932117963a4c94a916919f2422437c94871632315c992936f20a2483c7798bf5220643ea8b4c7bb1a8e43d42588eb91bce45a2890d24922d31e147294d898f860cec21d9125238e05243e08ff10772103ca198c5709ae1ed40eb8d8922d2138c12882550f6e360ca4381d3060e07ac0ef912119de4adc08782af220a510aa18d43109ae1ed2a18d43125ba138c3db5431a86228440eb87c3067610ec5d691251f52406481b91c70292457c26b926109c6139c274892b1282370489b924f1416281c98a9041143e3c646e790431c36421c5e592cf1cf23a4c93f8ee517ea2e647548251076a0ef494a8ac516ae360c8d581d31ca607ac0ef84171ede2cb4757907b060e00e48399193194641dc9b7806d16324bfc7a591d11ae5386e19d843b0292438c3e0543189c61eda7b7d1bb0812) (ReplayFast.packedGroup 6 0x43446524edd8ae217ac76e539d865609641039262a0cf274c4ea90830ada458a993d32715b6419a90ac305242935e618e83d71af14a8629f92a0a46b4a443e150d78f8a050c86b4e858f8608a47044db98f6e1c546c35013975a2ce482a8b51241e48a48099115240e43ec5a591311e9d31963b68f56a0531f140a18ca0a2df2e645cf916f0f4240a2736c1431cd9454674194769e873d0c87151e58f6a135c8f24d3d9b8e110471b4d39a38e3b042ee54218f8e19a491e4e518f8a09149484e4d86763a2a655cadb208e412499b91aa9d6f1eec20f8eb6a4db18fc9365255a4aa094c18c8049195639327fecd4d1e953c760af8e90a28b3eec9b8500993f63eea995c7b509ae4caa6ffc3bf1c59384e21c87a10dd93b2e765882d1c25461e3e29251105a3f729bdc1df26f54f2e1e583cd0fa13a563e0832b1d293d4e7a98dc49f133e243e24c6398c63512880d1010f8135566aa8d729df73bec5a053118f86089c1b78f92a08f411c56d8ae69e1b1ee43e28f0d127e36dc92793110f6e26c49e591871e1a24fc6db924f26221edc4d892591bfe1e8440691ef1256138c80492d90a9a255c4aa91850a36451478e4dff9e1a24fc6db924f028637fc62653cb93824f2c8168ffd1cfa24ac4e989d5099615bc7288715284139463db85fd24b215142a392a127921e6425c81990f6e49647288f171a7234f48a8879918c9461e6ff8f0d0f6e24fc6db924f2622461c4d88c5118a6443496c892b210639f481689c1099617f42f68db902863132743c70309ae1e7c7438e85246934164fd8fba9e1b3c343e14f1d8f763c746824c4d989a462c8cb8c4b2739465e3e283d328e54f2e3dc89b1249e40b46828f1f1cf950366e0902c9e1b3c34a0681490f89503678692590f72503492785432795503651e935118c24c44786940d22be1ee46ff854324b21f141e78fa7028620146638e2d232d50363dc8a3d26a226c492c87b512523704927931118c2150c9e4894125b2255c4aa9185270e148478e93d71a093c363dc8f0d1b8224ac6db894124b250343dd8199099617b497192910f423d32971d40d0f763e9c3e2540d9e1a37044958db7128237fc92c940d25c6387c0d0819f26d23d2c3e24e1fa71e132c2fd85e70f8a4a4474990e3255a3aa494a87c10f7a1e743cc87031c3e36ac2da91949c3f1ef4494892b093613d470f90baa32b370449591950f7a36dc4a08cdf1b5642f46a353699e1a503473c52e39e1a37042f6892aa81b1e84406940c9e1b26c492793111e1a270481692e312824da4a42932d22ad5216927931113623c344e0902d1cfa1ee4971894126d2457c89b85ed1e3e34142fc9259273a353ca4292910f4220346dc84cf1c29521612887c49b7349643d0880d0bc54b8e927931113623c344e0902d1cfa37fc97187b91e3e341438a8db8a5c71f141288255273936e627185f924b21f1473c83cf0f42203421c8e7720fa4aa43de908f1e893c3692787c51e1a094412a939c989b3114626939c9e1b26c49279311225e39f478687b5125636e49718dff290a1ef43da9153273a353c3dd87c5218610e427192590f4220348a6942b19fe405a786d2e30f7617e46ff8f0d0f8a095492787c504a24e72786d0c30f4220349b687b8a5c7066492787b9262244bc73e8dff136249643e283d125c617e47868fa70f893c368618e770f4210e43de936d0f6a24ac8a98db9213a138c7868d4f0e2a42ec33e8f44a5c71f149278dff1a0a3e9c3dc92f925c61f141e8819924b2430c7c587a1086a10c41da8e8d19fa0f440f687b51c46454c6a2909d009208a418b8d34a6db135c9b64cfd89ae4b0a69ac291050939de3e283bf1f1542be92490ae98cb1c44884532d988a310c7a587c49bff1f0c19d87c49adb1efc6b6931e9a0b1eec509819913f628f46824fcf9f9e4d429cecd83273a42746305197a822465a64ed3711b9e327451e5197928244da7b8cf710f814c463dc89fb27ca4d4498881991479504e3b691c30f853ed662b8c5918a61f042078fb4a6574cac3da527f8a864a926d2cfc9232236928dbca1f146938063e381991d15361e3db86031b0d31de4e989d50ad215bc3e94f8da02a3e3276ec5f50bd1436675890d8a4a31f141e98245259140f63cf903c9d833b043da80970f6e1c5492887c70f8a3b743dd8c7703a207340e487c31c023a2c33f91b70f7d3b069288edd0f7631dca4587c103a2072476080970f863a2c93f94130f793b060e88c771d8249fc3de4ec1a38e1edc2fe8ec124a23b743dd919718ee522c3e081d103921f0c3e38e8b083e1efc7f98dff0e0e4cb2a09c7b90f7e504c98f52518f3e49443de8c650f6a1f0c3e28c7703a207348e3867b0e063c8473b4c65814a025c66687b6a4a3074463b87c5048a4a72679c04302fa05da76ecedd0f7e33cc04b87b50dfa4944332919718ee522c3e081d1039a1f142fc8e93252a319476e87bf29161f043bc87b898cb31941df87bd21d234d4744862108e23dcc29a853f19f933ce8e381d1232e3b743df87b7097217ec38a8cf31be619940e692210f8e1f0c8dbc7c5227239e2857cd69034e31a276ec7c31dba07240e88c77224242bc8cb948b0f8207348e391b71a12025c05780a70f6a4a8c3e28e931cf23fb494a8ea9103617e43de87031e0217642e687990f3a429c2378fcd1dad))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c62622c4e3267137a66f487ba98931f146248c45028a3d0a934c3b924d1488e91187c6a2a33aa484282f70dd132c68a989fd1f75455e3e283d3283d395e7608e569f1b2b3ca294e159b4e38527c3cf870f71449e3748ea925213cde5688ee89ed733c47b54fb1825204943dd8dd71b65499e3db871509c617ec93352639b8a4d6c8c2936698cb3b1463250a1a1421f1a6edcd411bb6498a770d15f1dc249b49b88c9d270628f2800cbbb0e6a2ef2755ceab1e621ef28dcd3232641418e4d88dc0a65b2704996526fa64a4c8e56d8ae29eef1edc18c91f29ccb1edc03d80491bca024c732503d89c640f2783c7bd050e3c1a78ac7bd050e084c78a52e58e064b927e1c9b11e353cd621d8333075d3bde3e2833b07a216dc2da81431f9640a477b92950f7a1c0ca2d8f351f8611c47bb52ab8a7e4aaa9b5c60103ce36f26e0cdc126d64c8c937940c991b2e6459c9055241e1f045d68b35239632349148bbb177a44c48318d6d9af635b29a8c9fb26a21ee287dd04f241e2eb49e28b3920262d3c59a9229164244549b290fb15c6419c567935b272d4d4695f93511e5e284c9ad4d6da40e36245a5526da25e4daa950c33d0452459a94fc7c3079e3e4a70ac0490ab135267449470a56739dc72c90b6a7f701c478953cf8d7a4f3c9fd4eb783363ada782c7c71f4e3cca9c7d37119554fd681191989f0707840d980791f0538063e3843b1c013f567ea86c90d8a351a816cea527f939f62a09338a26f188437c8fc29e2f1eec2fc8f16a88f0f44a234c619436503a9f2c57d27121e84a4750c3a18645f43d087c70f8a091494887c29b6f36dc9b5932324de4f1a996cc4713924c8c4d893c6a28b3b3c3df531f93623c6a767c6210ef23b3c98f503ba0764512a42cdcb204641048a994849b1b372c81190412332521277fceff0f853b866238ee0a64b2bfc99253a795fe4e9a990caff2641411e57e93a6a497492c8235165a4962ba28d5d1ab208d514e8d58ae89b9f28cc6e7535194664d4280cd0191411434680c8a0aa06f406481b505ba0b62822811d05b1415372e82d9036a5b34b646e54dc5a5b2371278dd2d9140d37066e08f1aa06737048194db79b6e3c6a849c13f212546b68d69022a86f1e7ca1b4c4b989643427a1cf430f893fb67f687c4a42b090c90a53ffa7fe1f12736ce6d0f8951dea3b87c6a0e741cc3e2525ba4b61ed27b6c7771ed9335e66b9452a00f04f4803500b8cd6402a765cecb0f8d3b6e76d87bca1e315d487850c3a18645f48c387c6a49f28f46e0903320b61edc4a0915f249e45946c69371265a26c496c50c3a18624ac6e0903320b6493c8b28a0b27ca28f46c6937113f63eea9f2d0c312563704819905b249e45949f290c31256318449f8dc1138244dc8c28ce126ce39f44d8902ca7cb4cb49f293f498c3430c4958dc12066416c9278a0b22ca31848be87c725ba1f12630d15318c24fd2861d17d0f8e430c3e2814908764ab43e15469a11e50aa861c4d7147a430c5639469271e25046db903320b6282c8b28d8d26e227ec7dd538f947a4e3c782905b1362370a782d1651e0951a6a3485ed27163d3429f85410af61c5484792b2a8d325046db924ea2fb45f42be8a3d1362370c82d903713f628248208d8d26e23eec9278db71b822504495879f23dd45168209144a2fb1f148be946921862b1c21e8ccd0f6d45f63e2824522fa1f0a782cd8d1e0a4dc2a42d3711b1945168a28d8c9e0b282c8cc5469a8d21e7c3dd81d7006e025c8618ac70f8a05241df82451e0a039ca428d491c2952163e0948512824a7c271876d0bf215f4950926d1d0638746b691b9261e40047d88f24a53f4b7c94f8f36a90b1eec4d88dc320b652145088db7249e449c8218c611b9d3c166a487bb21862b1c78287c11c2b4b3c70a4f0583ae0efc01b8149192a374c78291cd048a17e42be80970eda3e348ab8cb122a21efc18593dc9f1b1db412283bf0f3e15f47c691faa7bb09ac867821727ba3a1c3208ea11d061f12743c0e91f323af474354698f8635242be87c525ba51a28abc43d0f89311e6db9032a65b282c50392fca187430c51e8dbf20324cb2861c9b11b86416c86189b11b86416c81b8c470f7227ec5049041208a455c70a50c3927e36dc9279165141641144fd8fbaa2a71eec5088f2f236d38563e3857d28d21f0a6b5c0e700e2031a8abd1571e5e28d46b587c4a2af1eec96e87c49ad74b745088a1ea8d31f141df8149048a1f1c3cf8ec122fa0f3c0e58f8b202a48e485194691ad53c1e1098f06a65b40dc82089fb1411459681b8a0b2081449e5058a1f224d310e3db894122be3b82623cc472066416c81b8c43188e40cc82d9037048e28f48b28d491b4e1edc271924f141641048228db92331310e6df904113f62822623cdb7127e311c6228c4328861f12a42ca110f7640dc81f90411e5e27f450450bd8f860cac9884cdf8a7e3c3aa01cea52725401e0929006a03b4074a0154718e06135c7804faf82b2055c7d751af8a86438aa01d403235d37e66fc8dfd1d394aee3e0810f027a4aeca389390a1bb3e446a2528fa16e049c9475275a4ea43728cac7b7012e079c93d4daba1764f229b4c7b7012e47ca98bd0cf0c424c5a70fc7151d394f7610883bf27b9393672687c6a5c7179442485e6994b38e46cf53c3963241b49e150d18f6a) (ReplayFast.packedGroup 6 0x316662c8c57227d336e66d8cdd1d5533966718ce51d553bf66278c51227d31c60a187c498871f0c3e38f5f214649246575221a4422b42a36c7c5028651b462187c51f4e39cc3e14c438f86310c23e8bad18861f140a1892b28da31c456d8efd0f7a49c456290331b9628443dd8f2f207e1f1419d918b1cf209446c18a3d1b7e27ec82d915326e246ac58c8e5d0bf62f2c92c8f0d27fe328c567926f173239ac571855527a64d946e88eaa98e3310c3e281431dfa39e43de8ea924e21be49065137a26e1ef2735cb57199a39aa651cca30f75310ea3687b5188606743db87c524b23e9c3e2926118e2455a621cc430f853ba656293b91dd24e9a621c7c502864ffc3da87b724c224ac8198941188649b481191531b964104a368c9d2086494456291ab0f763cbc8af8bcb24b249c419d929116ae31341288acf1b0627ec8b291b9147a3dac97493b91dd24e9c6d7916f28da1f143db92910f6a49841288d830f7649643cf91fb0f0a1c7438d8d5f21563d328b7cbf516322c8459d90551732472c82c9229222a45bc90393c30f76155c2aa93d327d616dc7558adb266536be0a187bd07a636bc67a8ce71b3a329423b50d98f8a068486c4f6d8e023db2862cb351672472c82a8d75191a2d2c8628d729ee71eec5788e4b28b63dca682d0231a0a3272651d1830aaa37462db8dd0a68b48a45fa93449ee71e047f4531d9d0a42727d1c9b11e3551b6a3692510f7942463de80370616085c84888191f4533c61e8814302ed33d631086f919ea33c498e92511ee54c76928931d1f1136be0a18daf1f964224651546da8da1f0a7b5ca1113623712a36c7c528da3b947b587bb1c9a0cec1e887bb0252107c6d38ccd0f6e32bc7428de903da5054a224f6b9ed61efaa36c7c528da3dae0a18e8b1dca0cec7e586f90c4236bc7b5922d19ce367423b8e391b3e48363328e1ea8db1f1449590331b963b943da81431d161efca36920d24ce4e0c9299023208228f466d8cdd1d562e6419d8fcb16322d5c6d38adb1b5e2b147b586171b7e412472e8d3527b2393269ad1531a6a050c74587bf28da4834772833b1f9636bc7b58721177a2eb458c8cdb19ba3aac56d87b524ce4e0c51e8ac5125640cc6e59253204641046df90491cba2e645ab93bd22a62fd49b88b2d13f628145e593d126bd34d69b891fb25aa2fd472993c5165a105c20e89fb1672281482a93d1241e2b3c57193651a6a2c849148b35222a2f2c814916f240e2d2c5a08b4323fe362417282e9023e3abc0f19446a7b315349ec525393623702a36c143077251b2745ce9b194148365cc833b0f7e48348fd8e8b06761efc89085710f6a494c3db93831aee17e42aa8feb0a9a16549714d778f7e0cec8908e53082e40a41de841d24a62cb45fa83b517962e646d78ac50ae23b945ab8d7713623b828fdc5710eda1e7c8fd520d82860cec1e887bf1dca1ed49068e4d1d0a333483991490f6d48363df93bd067636bc56287bf2242050c2b88ee516ae2fd47298b2d082e10749068c65054e2f2c814918b232e0ed41de8fb11f7a494c0b289b12025483619d87bf1ca6107420b8b2d17ea36bc56291210ae23b945ab8bcb20520ed41de8d7724a626c477051499e3a505a9decee5067644842b887b5199a1e7c38d871d0f6e357c9c190ab0bf2178a855c71d0e36357c2b8879f215647ac8434ee1963224ac81989410f6a310c93687b7270628f4a428a111e5e408c8a98ee12356397456d92d5277a404ca038f1b03b2286c4fd9149241a3d3c87d52538ae215546344d77a0520ef41da8bcb06761efc729841d082e2cb45fa8daf158a44842b88ee516ae491c4d890130aaa31a2809c92b2066372c7978a11207e37048119153208a1ed49de8bad15b62c643db894127063b848dd8f1b147a46ac9e88e5d24de2b3c8098ae3166a2c849b291db1aee4834929916303c63e047ed935ea15712dc80b85931fd13dae67a8f6a9a2b1de43108d150df2199487490ef2155435e1299474a88b3dfca2252c98aae4b242b890d70f86135c3e281431ce63aa466587bd0e063c043ce87991cda1f0477b855527d548ce3329232a5931eec86bc7c3083e1f1419d812923164a8484e90d71d161efc96481431d9e487c3e050d78f8a0cec66590d70f79332e3e281431df9487e9ff90e3202a3812736ce6d27fe487c3e34e6b97ea415a9cad39526a1343e9938b20a2ff2724936535f95b62c64567926f15c62ce469a905526bd3f8e88493eaa11b0664760908c9e3b048c78e8fbca82f4ae4a2150d78f8a1c0c26b879f0cf63c8486b4f598afa1f1a67eca1319f9425e84b8f591a81488691092e8a5931ef41e982452591344e9ae8f2f281d4d769ae8dcea1c3094c21c90e09ae335c468994169daf094c8ab4fcd96324f126f1cde30c2a39829cbd365274d37266e493969b9f284c50d92211b9d4c969f79324a14f2d041768b42a4df2b3c9374cfda6ba33f2951d35d2729342617491bea4df4594937522193f64d6a82bcb1920ad3bf63e2833b1df94cae01b803b265536863e2833321f93cf679e8bcb1b4137ce84283030de13dee7bd87bc9da73b4c24e86a90d4147be8f7892b136237027e1d32d1f8534d65a791cb23fe4ada992d3c5201e4c9267eca1b26a133fe20e84170fa13a1e10b826aa17b1f0c1e790bca7bb0cac3e14f43859a)) (q (ReplayFast.packedGroup 6 0x455c129946c98e31f1c334857d0ef231c43cf8e70a1af1f0ca3687bf1caa435c78c946d028645c286bd46d0f7e0a8486b4e23828607b47114e45936236dc6e08941125639146d55271a8da1eec93884391b6539ce3e38785284149c63e187bb28da36cc0a19270a8db51b43e24fe38f7615c47f152999cfa51a2a36d46d253239cca2384e3199a50ac3e386790cfa42349db5447a532382494c87b703da0124a368e730f8604a41e887c70afa1db433d8f6918863ffc38e94471abe01e48e48d9a9c131f0c1e8812902861edc748817903da0124930833b1c12322c74294471cca427403c94431b363c7413a92a69ce71f0c1e881430f3e1e843e39187261239cc745931d06763aa43df8f090ef2188433286f921924fca94cd46d0f7636cc2b8929909c64b24a369299199a2fd427187c30f7636cc19d85f90ae23cbc9bf8a11175a050c7b68b570f3a1e847688bcb230e3f2c9848db9158a2e649fb8a3d1362370c6e5903f1b7e48343df93c90a82152c29f908f27d631a46e88e1f1dee448475586f712563c348849253159e4814682945323565014596935ea79351b494c87c30f7636cc19d87a11f9648342718ed11b724fdc3ce85f9097233342b8937f175a3db45ab93c927c6179c49585eb24a63dcc56d9187158a4fdc51e87bb1e5e28444d88dc31b9640fc6df902322a64dc48d592d5280a2fd458c93c51bd24d945718acf27a227ec50252c9a85619e433e91fb08764b249fb8db8a5331eec2fc85711b664dfca368f6d16ae1edc4a0915f188e4a647d4884909d2139c26b8a3d125626c492792531e36408c97e8c6127a2492c84a8bf51f02152c29f854f27d6423c7448f671796461c2d985b928b64e0c5628acf22ca46e456d91cb189a37e28e5ca3d0f6e457c4a087bb1256494c4d88f1b27a22b3c5719365188e408c97e8c611e5e2c649378b211676472c4fd90551aea3dac97593c29f034a6442487bb0ae217e47d493e309d2139c84a8bf51282311c26b892b24a6408c3db915f13623c6c97e8c61249e28f49e8924b1b663cbc9bf8b571796461c7c08ac515b61e2456792d515c63ae48dc8eab26ca4c8c4fd8f6b25d24ccc5918b3b20aa329c6464f819282311c94c8fa90f76135c495925320461edc8af8571109226c478d92fd18c228f49e88db3230e2b14567916515b62b8ca368f6d0f864dfc024927727064d94991924f249646e45e585f90bca4f8c5d68b571bd210d42188f81191a3bbc5cc8941188e1eec92990230f6e457c4d88f1b25fa318451e93d1230e2b14567916515b62b8c9b29323249e492c8dc8bcb1e5e050c9348b2d13f643147b590289ddf2d5c7969051175a483c82e8eef17862ecc88a922927422d3a814d2eb164532360a18b19164232349348b2d218937a68c38bcb00920cec0a18e8b1bd23f2c8149309077a2e647c09056a5331edc3dd8db325321eec7978a111282311c6e5903f0f6e01248af87c31b6617e42b8937f028644bca368f6d0f3e1e743d08ca11796461c9fb8de926120ef45628a3d173236fc4d88db72046454c9b891ab15b64b54936854b27d616dc77b85b31d5624aca0394051e364f449109011236a07647c0526d8f7636cc3db93f7147a250462389b11b6e408c8a99371230e2b143e1833b0f3e1e743d08bcb028632841de930917322b6c96a8f2f1422372c81f8dbf23563f2c6f4946d1d162fd4024915f0bf215c49bf8bad1eda2d5c9f185e727ae17ac4958f1b27a22b3c8dc8ae327064d947c0932320ad4a669fb8941188e1eec2b885f9136236dc81191530f6e457c6d98f2f28da3db45ab8a3d23d64b0c94c8f4d0bba49b4a42937112562f2c8c3854b0a7e153c9e88ac527d6423c7b38acf249616e4a2d85931e8a45948dc89fb202e37f47b58e890e764ba489b8ee9223251145fa5057a0ae1de431086650df243bc6948cf90d42351c2cb8d2a9f031eec5dd91b51e76078c0bd8f8119e216ec76a53838f763dcc2588eaaa0232eb48979010a11b10ec8464ca589c6471c93d511996322b6c88c8b211676472c82a8d7527864ccc77e8ca5165a2cd29fbd26108764fdc9c1825121b137a620e81f11af14eb6274939ea41b1be49064ed18f3e1f1c3d092c8a36b481480091b51da140465628bf516ae27ec9ad92e927723ba480893ad164551163c28ef2a12b1e1433d8ef2a91f1f1c2be948ea63b1f1c3e287c3067639348c5931c9aaf1e0475c546da8da1f128f1c0490f7607b43e191e30f7604a46ab51e3a3c61eec3e190950252107c1ec813d0336511284ac7c3212a3a146a04c8d96422cb4646546d8f7a51b48c387bca8db1f1c2be8f191fb94b26964946ca7ef10ec9fb4ca5a7862d2c9998d9d99b63552673cfdd0f7a0ee40a183d321c63a5c3d09470a00f067c8034c618f7628447978c60a3cb1ed437e91e499eb4a547c750a5807e511a963c7c30f824b1c8529454a40f46940a183d118ce3cfc1de8f3aa15740dc82089fb203147ee85d8f0ea2df24aca374ca18f4232826d7d40709ae4b0a7b6c7991ed935861de8d60989b1cec89b5043936225046db89fb140a28f49ca92c3280d32760878f4aa4db36dc78d92c312554c8e99193a6a367315c62a8c4f0f6a02648d953d392ae14844aa4e6b851a3baa651d20520021f4a82dd20b257d4c1e1a29306a27f1f041e392df2865) (ReplayFast.packedGroup 6 0x4182934ce3d0f8541063e386851ffd4de63e3878526f136de8689198a6f319a47af4d51a05e34f28dfcb41168647fc17486c7237e35449bc5421a5b24afa8fdcb2117363cb482893b123f536863328e60a56f2d048ff92b6a91314d4847521fa6c241ea897c289061209aa65bd229264a441a7abc40f1bae3d5a784c7c30252107c7848caf196d4d2e591934aa8db51b43e0912f0cca1f1490f871522725224a3687c10f8a44bc90f87150cca44e46d054899c0a4054a44521f8f8a44bca3687c10f6e050c1e98049243e1e84a108941188e1f1489789b11b6e408c82087b724c251b43e08143243e1e84934804915b62f2c8af8f2d0cca0ccc9678da108724e248c38ce7147a0944901913916ae2b1449591c7201a36fc78d8fa3212e31849e88cab25aa2b3c8dc89fb0f763cbc5628a3d1e364f445678db71f46318496a87bd17363dac97493b91dd23e2c8288b23241e4ec49148f0f173e48245968b34a8431f1c7028e73284240543e187bb2492392487e8e2303da42f4834827527513c3e5cd8f0f0f8139ce3e3879f1ce53e2e999937f27f93cfe3e3877f284147ee907922917361f043e18bad1c7a47ea7bbc7b701323dda871c7a121c544bea3687c10f8644bc19587c4a25f44bc38a84e328da1f043e187bf07b242443e2814307723cfc7c593091e16333412887a10cfe19f433c918b1e0a502c3dd512f8f8651b43e0912f06561f12897c9b11b8625046db902320821edca3687c10f8638f45d6912f16321efc5cd94250f3e15f49638c4f18a2314c735803102fa03a456287c502860ee49308e2321264e448eb87bb1422454c4fd8a3d1b5e43e40878f2f208a28149ad937127a2491497491ab24de2b3c5ab93b91cba2c845e59073165a417a963c7b700921efca3687c121221f0c1ec94250afa19ec3cf89b11b8625046db902322be2c643e2814307723fc474b92c718ae039c5e590791e7e3e2c6739073158a2d5c68c82511256403478d8adb1cae4bf451e924f26e232ac96a8e5d18f6471c65f8f01021e1c047a6939120861e143dd8173275131ee3db80e718ae1f041dc8049290e31ec908830f060e078c0f88075193a33ba821c5eb0e261efca3687c121221f0ca12857d0cf61e7c71e8bad225e2c645cd8f5f0ece392c82193c5159e2b8c9b28b21165a417a62acc5527a93bae62a8c5723663462a12c7b70f861efca3687c10f8e103c1ec87c502860ee46b09261284a313c775803102fa4aec14a82992686375c67f91471cce3b2c65f9443086a31cc87b8e111f2d50963e187bf28da1f043db87c70f8a3fc41dc814307b23ed4a12948b03d2401c79a8c931e9550963df87c328da1f043db87c7284a1f141dc83d9165a26c46e189411b6e408c8af90910286328474b90e128e224ac78d92fd280e2d5c8978b19173628f49279371195639745e58e09244150963e183d924b215c4a1287bb23c61fcc094841f028233cc77f522195b6370c6db902312563c6c97e93710f8638f45d687bb14224f447979221264a2b8c9a58b210f764d9466d8ce521ea4dfc2fc8eab27fa4bee9f58eb906e24bea714ce291df13c3e787913b1dda312c7348e369f47311c8118fa325f93bc66258e36a507441c72e922920a24bbc8a19115250531b66258dc6a28f09448a3518b8f8e0ccc21d918b18d94d2e8298b35241e495c9a551a7966a336c9aa534ba0ba48a49a552b7a4de2b3c8298ae3241e41747488dc718963bb45e192ef2452441c81f8b43166a1b3495b5345a09e441c9079344a5073a445e192831b8d47ee88a934aa5073bb46254e699cd2418488a8e3d1755417e8298b35241e40fc82e922920ca4bbc71b8bc31dda40ba72dcb4b1cb54446888905ea13744445da5115a22a417a787d1151769495e59d8b50a0a72ce4829503f96722d426e5cdcb207d40de81b903ea083372c8205437a06e4102832cbf320c940c65f99030a05f2fcc8174e9197ea41928d2cbf52061312e5fa902e9ea3383c7a84cd78f3e1f1a9e7c6b9279d4c260a19308a1db1344876521d8cfe48726b0c4311ac13e0e7c187baa5434a843e1517ba2f61f1275bceb70f754b6678d92d899ab335466b4f1b9b823c6a922c303248a312a7eed2c522d151b6a3687c49daf39748284c4b98963502743c3c71d0d49c61679458a8db51b49388ed7087e10e43e3857d0eda3da480a871d1fba1ef48d28e91211650da748d46d1dae0bfca368ed708721f1c2be843f0eda3da480a87bf1d2249c48d2871d0e36495c787909b0a9a1c549414f0f9d2251b41818ed708721f1c2be843f0eda3da438e871b24e240548d292570f860f440a18f3f076a04a421e8433086e33cc2fe8f0f23f6469c84c854d0d0212d47788f5f18864abc83a92492326351463390c186fa4302748d46d060649c476b84390f8e15f421f876d1ed2050c3e1812907a21c6c38e843d01323a4492a91a7251546963db809903da469418c91d89daf3b5c72a8dfb202a51b498b877904a60f4c0a18c711f123a8429690d70f6e422c9288e891a2931c692887bc9bf70cac3e14e55a8da1efc76b87c30676395478c4ed79dae51b288bc67b0f3e445a86bd0d71bf631c4129946ca34b050c3e183d11e7e0ef41da91a52892481a6fdd46d1bf649c40f6809922ae0d1c1a48df71d6201ec9f6825306320124a1e8f48a2af))) (q (q (ReplayFast.packedGroup 6 0x135c33286fd128237543748adb1d52380c3da8d7109ae1efc3328f470f421bf437487b9094e1de48f28d1b19d64cbc21d87c49c071f043dc8e35078e17b42538e0323ca4cac3218e471e2a41147639049230a01e497c80f11cba409c7e18f1f14364b549e291fb1d823f628fdcb170f7e28f495f8bcb226a47ea6b8cf4708721f1266ccf4727121f127a3c7b91e8e1f1c2be87b50bda43e40e787c519a6091478c87c3079e39da67bc7c5077e42dc8bd4f478f6a1f1c9ed87c70f8a334c122857d1e324a7281ecea9049640f26d8c7c50f6a334c6d885431e8d4f469e88edea2f327ec7a94d8788fe361a7e4c7c70ede15dc9bc524da49a3f229a2cfc3204e4d127c1cbbb177a4dbc1bf8f831efe45e41ad835d24f13b4e3e387850aee4e1a9e6d3532801518e12294629e8f0efc8bd53d38f820f1c74c5239a47239da841d0a31ced44764a0911d138226c449487b521064f4c9cd4cd38f721ed466987bd1e8e4f347698cf7101a1e843e2843919b133de76987b90f6a3d1c67b87c5259e4ffc1dc83331ae21eec7d393bb1ef135c62a193d699ef1ef466987b9279a1ed42f684a70e0e3d1c92c87c109ae33dc3bc8d709da71ee43da8f470f8e3b4c0e593da9da71f1c3dc87b51da64f6c3e293dd21c93b4e66987c70f721ef49e687b51e8e49643e0879f1da533763e281491fd9334e66987c4a6e706149b94cd399a63d1c66e8b1922da1ed426b87b90bda49647a687a11f4e4a443e150839362250449489c1223a420c80d516d8f6a135c3dc85ed1e8e49647a687a127b61ef43818bcb147a2b1449490330f76284479793d722da372c2a1853f13623c346df93ff1d1237043e08b9919f634143e18bad23563b9472e8f8716ae460c56d8b2d256d334e66e8f47101a067c0d08f4b029239e43e14cdd8f721ed43e393db1e8e072c66e8f47032a065c7a58cd30f860ee4195916a99bb33743e3867b0f721ef43da87bb22da3a5c26b879f0bda46246a48d1123f93a5e66e8cd302920ee43e3867b0f6a1ef43e183cf06563a5c8f44cd38f6a1ef466e87b919a61f0266ec7c31e8e1f1c3dc87b527b6072c1298cdc9da71f1c38386690ed618846ca9387099e3b4a9c3c7c7270e3d927a3c7c50f7a3d1c3dc90970f8e1e7c3da84d70afa4b0c3e0870328c21f0a7a3c7b5212e1ef47a387b919a71f1c3b6857d0f3e1c0c33d8cd3244639047af86af21d93d1e3da90970f72135c3e3879f0afa4b0c21e82530f8633763e3857d079e3c64a0f4d559aaa441a9cac7c324ff0f3c93f4dcf879e0caca0f4f1f9426286ca078f1f1b9d4e1e4338f5ea7a34f4499954618f8a0ee40a4832b28c23acc87287a11e01420e4a087b721064e1a6dac9291b6a1ed26e2d0331b82408c78d92fd26e249bc9e28dc5287136d6a108db527293ba678d8a1aa5af482496b8df4a12f1ef43da87b9212e1e842f68ee919ba3d1c381879f10921f14199937f18924ffc0a5928d0f7e129c9e686651c061f0c20f8ff3270a443c7154f479dd21ed43dc90970f421ef43e091450f3e1f149bf8e4d0f8543ae2fc90ea9dd31ef43dc909710921f147748f470f421e7c72782a5054e0ccc671cce30f893d1e19987b50e0617b43df84a7279a3d1c3328cf721ce378c73083b91a0e433c7f34ee98f861ee43de87c10f6a451484b87a11dd21e7c3e2833b1ca6492472687bb0ae23e8c7978929206628446e58b2d179621243818b570bda2b149488ea919f63d3c8c189b11b82408c8a9904524662c645d68c6113f62812630cb99158a31848d592831d562b149e28adb25a9467620f81ed02520f447bf919d195e42947844ee9a12e1e8477287c2a77346847f6502593f640929cdd2e91e3e4e4aa10d3951e3e26c4a104f6b99b63d3a7d1c7bb096216dc7f44de38f7e15e46f192d2a12f425c3de8fa31ed61f0a7d1cfa30f89425e84b87bd27361ee49e687b519b23dac3e14cd989ae4b0c997857b19b13dae3e291b988723b9284bd2cf0f7a1ee43da90970f821f1421d91451c9a1f0a84bc7bb0f721ed484b87c1259e4db29e8cc5926a536d64ab8955230a14749b350978f761ed43de939b0e0e1ee425387790f8a199491786bb212e10e42f684d71f8233dc2968db4a12f4e6c3da87bd0e0e199484b8ee50f85425e26b91270f853c863e1833b21114e6e3e2939b0f6a1ef43dc93db0292135c38193890cf63c8473c87c29f471ed49c484d70e0619ec89387c2a68b286c7e7539b8f7e1f149cd93451c9a1f0a9a2c7b50f7a4d143e287b90876135c96185790af6352267dc7bd19f61ed29cdc7bb0f721ed49a284d70bda1ef49cd853f1f8345b46a450d39b9a48a267dc47119f6434c7e0536d8bf24db29a2c7c508723b943e14f03a4d22e6266cccd90cde3c0a6fad06d1be937366e69256a56f2b143de926f256e4d12852cc4f21493b663e083c31f7e3e6c65a83871a894fae8c292d8a4031eec6a192010a6a4faa6cecefd1b394af63e2938927fd3c3e3e387a117361f145e584391e1e2d5c95e4cd199a21f127bec7bd076e091410982871ef93c966d3855e99a30f3c9524cd399a6334426a8f2499c742dc871511d938224a44d8940d22394d5e90493fd26ad44764d8911c9b8b31646729352a70f4e1c80e511d92521ed49ad911d1b8a498c6718ed8a1372e8484d4eaf9d5e4f2c7c74ce7975a) (ReplayFast.packedGroup 6 0x1eec5a18f4f0d464c4c634853528d136f66de8ca31ece1e246348fa30a6a154c8c18d8b28d14e9e81b90450f6e457c3e2943103ae3b045ab94711e0224ac96290850df2518c62a8b19281e4dbc93791ab1b7a39747a793a719b64bec9794dc9925627043db894122be3154a3193671b91318e7548e78a1eb1eec66d90f4a5f72b6c8994d578f764d9c6ab8c76a1eb33949fe8eab21ea4bea816ca110f762b143de8cd326aa40b4a00539b9382498c9cd4cb99972318a670cce126cd38063e3833b1c01518e4a08ee993623ba2931c9c1278e3d4c6709262a76b41049da5423a2563b345df8f3d1c6d445688a87a128461e7ca3154238f7e1e7c3e286650f8e4b743db87150f861f1c3e28149227239e2a31c7c5222a1e84a3187c2a117422ca1154638f8e06647265473a8e61f1288ac7bb222a518c3df8e730f7e19943e287a126fe4fcc94a87c502921e84749833b0f8548d63e2833321c94fce3de87bf0c421be43bc93f31d5248d2a31d4630f3e1f1aa31c79f26fe1f143e1833b28c635840a4946d13821eec7978a11206e075c88a87a1158a1ef49ff92911d2642245cc8ea904aa09441da8d831ca62cb4924841d082e173442487990ba217542ec879d1d8242bc7d1922727d21edc4a081df23764cb49a88eaf22c248cc6588d5b22122c648228bad1fbd518e3ce85d90baa17443cc88490b9a40543e28d61029251b44e087bb1e5e284481b81d7222a1e8456287bd27fe3a4c8448ec117320ed43e19291079e2eb4754825504a2518c9f48e53165a492420e84171f4642bc3db894126f646ec99693511d5e45846588d5b062e41147f0853524662c648848fdf9fbe503c4fd90f29fbf436c56291ab28963aac3e28b57274e441c9e28adb25a9442690291b5209a460c88485671fbe147c92d52338f7a1be431090e92466487a7f0c7b71fc23f8c70b8e7b1c2a34bc79250af882e107492487c502924a4412a8ec104a24fa41e794631d523a4c1da8d610f76075c25c8c69215e379c29a93c12376035c6b28cdd1f7a059c88d907aa7831c543dd93c11b0e5222a39c3cf28e543a63de86f921d21b948788e889a471be424f86a0a9131eec63494891a45518e0d0819f038e51caa17c7790df21884a174e1ba72e386c9934d55a0c635549965335a2524cd49a44dbda35636f26a8d3551c36334a88ac79f0f8e4b3c3e04d5592564b944a053a59e5a4ec2769c7c70cf63b4a7fcc6711ff13b6676c93a4a1a71f1496a932522663974869920f1dfa336c6aa9114a06308a4a2150d3a642483c9aa90d3222936f6a25926f1b7948e612283cf247132de7e78cb6a22b4bbc88a905320623542920d2091ade4a769be906120ca38dc8178db1a0a6509c781912aa4af2cd492b92291ade4824888937d1de136f688393a69a7b48a49c5d2ef20a531b6907922918d950de80c94369d1b4344a1b4d67a0c643429a8d17f21a131b6977911518d94a8e9519350a5e7441c6e68f2d25e5437e26b849b0cfa437a6c3cd870f6d476e97e904f2266476c6b38e8d257d342672e944b24de2d045a191ff1a1233f2669cf371a1d41467969050a30f31dc3699348a07b2d0c9044d6da5de41847488e371896414ca138bbd226235b48954f478f721ed47a387c5207a461c3db843b0f421f0c19d8cd32716150c1e78e77848a39da81ec7b9207a34f43e28dbd0f76461c3db8f470f86334c3da85ed1b6240f49ed87b49b63393492c819b033a37bc6d8503d8f8a34f43e18f47067636f43dd8e01230e1edc669903d2539386e62c8ce51c3534f63da91870f6e1efc7a387c51a7a1e8421c92409de3414c8d28ef09a7b1f0c7a38e5119a531b682991a518d94bce58c9354a0db2efc83692f2a74f48a46b7905d1d224e9c69e4dbd9b7a1f143e18f470676334ca3187b50f863d1c3e2833b1b7a334c73793d70f714c8659693209b7b461c3db8f470f86334c3da87a10f8a0cec1e78245087610e42fd84cb077e36047168dbd0b0a12e438a8e311d9231729d3d2ef20a6312a8bfd32d188e45faa13cbc5284d40c65e19030a34b2f0c8d250539786509a8b2cad122c93a465e58e90a0cb2f2c8324ecd97963b32a02d40520a54c8699090529cbb3974829504fa80a413a97ed321209d414699090509e373c6c97e5327a64e4e9aa10d32716454d969b28b229e4b18040ba8f24a63f4c7ca104eaf9d5e1f12627cc4f1dd546468c8924c9eaf3d5c3e34f7d9efa4b9a66cc43b19b1373e6e787c498ab313c62a531fa0c64c7a8c3cf470f86334c72891871e8e4e243e24e038eca1dfc3b151879e8e1f0c6698e510f6a1f0c8c387c51e8e0cec70187bb1c021ee43d08cd309ae4b0c2bc84390af6352456383cf048a39647988adb0bda4c6c5ab8431086a28f420f8a1317962eb449490331362467473b8d8125e237044e090b726d6311481191991b1a5034153894126e2412479989fb1b6a2cb496a8b99223a44d4a028f83208d380e7a38cd30f8639443e28f470f6a35c43dc534ba16e39da956d0b72559411e9bb90469aab35549145047a08e4d2a8c3ccd30f863d1c8c387b91ca21f143da8d718f4210ec9b64cd98676518a6dac9fb125226c46e08a051b6a1ee28c3cf470f86334c7288f4719a6461c7a387a10f761f0c6698f3114262c5c3df89290f6a270483190ab1b6e33646b88b572482)) (q (ReplayFast.packedGroup 6 0x10c421a87bd077e00dc3bc87c3083e0cec33282452846129c2f684d70dfa4db488192f7263637548a786c11f0a3b1c76d90cd225e4de605c92d0a42b10e490a5241992a199479687c3079e1ef41228bad19662c5ca1190c3158e51b44e08a3d0afa1e7c9ed876f2386428c49590631bfe1edc4a0946f22be490485e9003238249fc6c99079165a37949c49379142636dc77493712356512c85b8fcf00f6024c93789fb1cc6441c4d8939b0c023cdc687938d166a0c149f85241992a32cc5968f98a7e34fc45ab92409bff1e7c2be8dfe9f33457c5cc87c1284651b49ed892b20c619943e1879f0afa428c3b78f2d079e1ef41228f31175a2c5c8618ac7138228f401b83bf283e36047169389128251bc7ff8e0726f2357c5098db7273e3ba49b889b11f9e46ac7c68dc52896441c82c8adb22664d5459a93f1253a482472d8b5720d602647cc940326ed35469aa8d5118b24bd28b1c9b1284651b44e0892b281a457c51e89fb263d4bd667292f49adb441c91492ef1ada418459a8e9126aa38dc77e8cdb1896458c8294cb38f8a1ef41228c9528461f0c1e78cb30f8e0cec8548d8127be0b443d09459188a496479187b699671f0c1e787bd1966091464a94230afa1e7c33890a321220efc3e08e2d0f6e4b0427384e927ca365495c945ca7bf4f7c9f04f23992a1f0c3e392b927c20cec20f87bd0616508c7918249049a37bc1cd83a1213a049c9839459195e379416a8ce924e23d32791c7c7192a1f0c95c93e1086a0cec20f8d610f7a00dc185942321523c8c7bd820905a20b0c16990b71d9633a40cd909d1e9a32fc7d284d71f5a464ca4381d901da3cec0908f9519864f2c6968e18a4e3471c26b9192a7c31f1c19d87bd1fde4f841688def21514b06a11879f258232543de8ce905a609148544c95992a1f12636d3c526aa4c846e68c6ca55b483c7784c958f860f3c3df87bd196609141859423192a1f1c20f833b255a1e8421a8431006e0efc8548d811ef63114144828b0f6e4ae49309443213a474476592711d4e0afc96852ad8f861f1c3df87bd19664f7c9564c958f860f3c3df87bd19660914a11857d0f3e19ec8518c95271242441df8d810f8238b485087b71d061ef41df803728464f6c3cf857d028a052c85b92131be2352c9d69086992b1ef43cf82450afa1f0c33d90a3079e507a67bccf70f79475e8eb8c9523e13bc65968b990f82373459a92291adb35b49778bbb19ce3bc28f8c07123e133de854820919ed44569ac8cd3266e4d527ccc30504863e627b7c7c306e23dbaa11d423222a1f1421e8ee50f85508e88a87c5087a094c3e183cf0f8e15f478c941ea16b441c7b592f29ad70c2c01b8d6b078e376483d925f258a42d49589423056e3a3a88ad1150f8a05243e18cd90afa1e7c3e2867b079e091484153999e7644b27cccf9919024e62896c7c3225a4a7c090943aa47348e43e25275a4ea350a703c71d1c0d336688a87c30f8e33643e25271856649c29f5d2bf27d6338495f53d3a7a6374a670d2a319c24b62892c78122494ece0748033051a4eca6d0cda10f7d44563de911520121efc8728671259e1f04a3586210f8a05248b9863f1d12488c84391010876326c84f5173a2e61ef487292cf0f8240243df946b222a4aac73f84e9283145ce3dd900921ca4b3c3de87c10f8a51ac3df8671222a45cc7fc84e90f6e4b7491152cf8f8a43942be90090f7e1dbc3de9115259e4f748ca8ea90f860f3c1dc919aa32b51048ca93dd0ce21be474e900d0f864da41e791c328a94b3e80487bf222a1eec9678fc8a1cb1f143e390e50f7a40243df911525ba51043db50e58f8e10ec8728ea925221f0a872d0090f7e1ef487287c10c421f1c21d86f9029219949bf8f211cc143963e38333087643928d3c9fb1ea539863de8cf91cc140fe58b926f22662c5c3df9107207e469c74f50098f8a075c3e190090f7a48d466687b70afa3b0433d911528623c640a483cf1d1a0ee4759947123ee4b1462a8ed30f7642f4a2a8d45222e3fc2746d115246a19ec3de94311e8a2b6c389870f201a2eb4804946d138233344a0932d1d1a311c3db915f0afa2b145ab87c117323fd47b6930f270e1eec9fa871d0efe1abc9b49195208a31dc596936f13624f1c9ae91ab21a63fec73f50d39632434c8d6892b21be3522769ced326163fc47ce50098f8640243e2832d08764392804cbad0f8651b44e087bd246a33344a0932d1d1a4d443db915f0afa3b0433d9115158a2d5c3e08b991eda1f1421d943102924b748048f450f7628449bf90450e1e1c4c79785f90f0a4aac56d8eb91f8239e44d88eab1256480c8a890491dd22c6462a8dc9281e355c8268f8d226649bc9909355241e373482e922925de414c7668e371e7a2efc8958df5266627ec8105455a3825152700d2c51a31508e07480e7286550869799333245250849778b3520a64b5ca115235a46a1f0c70087c4a46b1f1c3e2843b246a1f0c3e387c5067610eca3687bb0bf215c4797937f14223b0488a87bd286205244d88c6328e23c048428cb11e1a44847298fa3215e3722658cb2d158a1eec7978a11206e44543de87c70f861f1421d814918c651c44958d6720c632c482294311e021be458c86f70ae21f047b68b99175a4dfc5ab93a7285619f433c90bb13f63b74879940f1b7a50ac33c867d2176) (ReplayFast.packedGroup 6 0x284c7478ac51a1249bc7128f339e663c148dad0d5213938965968bad0f862e649078ef119a64ba48df8e25220e46d485c4e8f9d1e42dc91c50918f8610e477251119362508ca368a3d222135e60f78d789e0f15c49f150a18f7a1f1485083b7048a3c1c84892f70f8e490434194231ffe1e847e487bb246e405491e9249238244345098bad28da4e547968f31165a430c56389c1147a4f6c17e8c4512562d5ca37906328c636dc9b891ab241242443de92410f8a09146ee5209962e512c7e7926f220e48a48a1929d24122cd49aa8adb22653ffe6c987c2a14342443de87c5048a2cb492092f70f8e1a0ca11857d0f821f0c1e790a10f42381c7ff90a3267a1ef484892410f8a09146ee533d9b024cf47cc87b6a1431f1497b87c70f860f3c3de82450afa3c64a0f50918f7e42443df92f70f8e1f043cf92410f7a1f1412292f70f8e1a0ca1187c3079e15f47ff90a121461c746c0933d0f6e4bdc3e3876d24821a0ca11857d0f8a1ef43cf90411eba1c746af82451e9a42a41598ce8a5ef508c97b87c5269635c44958d672482208c5ab83f10f42452c84887bf1e5a2c5c3de83bf048a0ccc59689b10ae23cc48618ac7147a1f0c5d683cf1c7a38b43db894122be3c6c56d93712092512c9c68df0a6971ef472887c2a2971ef43e283bf28464bdc2b8824522961e84416934b1c5a0f3c3e1534b973249048a5882316ae2cb49a58b170f7e3cb456394230f7a430c51e946d25ee26c43e28d7112561edc8af89c11ace250478d93712356512c90783f10f421f047988bad15b6359c78d9371165a4b549e28ce6a69749048a587c5105a1ef412282a7054a4d2c1e787c2a2971ef472887c29ef74afc6f852f7a5ee1ef43e283bf048a508c7bd87a1105a311464b83cf0f853dee3de8e510f85377615a90a8a5ef4bdc5cd87bd0f8a49043dd87b71bba10c421a882d07de3dec58b87bf10462d5c1f88ac72846430c51e946d138225049968db726e246ac5098f31165a3cb4a25920f13624f1c8a58fcf13f643ca8a5cf2d24de441c9148f0f166a4d5456d9132a22327ec9cd52f7a4821f143dd87b71bba10c421a882d07de3dec3df87790f7a0efc12292f71e0e19fca11946d12824cb44e08a3d13624f1c8888cfd271a452c9a95111936249043e287bb0f6e37742188435105a0fbc7bd87bf1e5a2b1ca1187bd218628f4a368941265a36dc9b891ab162e2cb4a25882316ae3cc43d08adb25aa4f1488392291ade4bdc9348779077e09141f283f10cfe457c01b8a131be244cc5d59355079e2cd490491111d22371c6259053213641bc835937722f624ac25384d70dfa46448a78dd50d823b6c866934d225e473c9bc9176a2f7508ca368a3d13f64e6a97bd42328da27044a089b1278e2e643e092410f8a1eec3db8ddd086210d441683ef1ef62c5c3df882316ae0fc43d08ac70f7a430c51e932d1b6e4dc48d5915f14262eb45968f2d25ee512c495920f28c63f3c93791071ada48a479b92ef22f64e4a8a5d14b12553dee93087bd077e00dc12282a706160a948548dd71ef642dc15982ad05120a2c96893051d4d37763de8e510f8537c69379133220e4d549148b351be138de9148cf78f862eb471e8cf699cf441c91492ef1ada339c8998e911c6e50e28bdd06719ce45ea6f8d2091be149063de87c5048a508c92087bb0ae21f0c1e78ddd0f8e1e7c8f58dff1bba49043dd8e731bba1f1c3cf87c30f7a1f1412292410f7615c48489265276a1f02739ce730f7d37fe3db92a91bfe38748514ddd8f8a1f0c1e78bad0f7a0914a1192410f760efc01b85f90ae23cbc50890c3158e28f4728833b254e1e8421c8d71271236040a581451c5a2d5c4958d3927c637743db89411ace1efc58b915f22a63ba49b892bf235649bc9e694230f7a1f0ca3692410f7639443d085710bf21f1412283cf0676360469c8d71077e4a9c0a5803727c605146ee8b17147a27044958d6722a64dc45638f2f142238b44a087b722be3ba495f926f218646ac3df843916ae4e245d689b11e5a3b5c56d91331a1e2cb49d853cd8f822e6c71e8f2d1dae483c82e8e911b8e312c82992ef24522cb488353b1a76248a46b78d6d1e06495a62cd107245228443dd8d6d25de3cdc67394011d2238de8338e369a1f28443dd93551a1e316467293cc9be335bc9be911122f53aee90790b9a45233de82e92ef22f73a4471b52658f7a1f14a1183bf006e49943d0879f22f633dc0a5809321720cec3e350b98f7a1f141df857121723aec9eb93e31be149963de830b284600dc2fc857126da42642f1926523ae497a98dd31b267e427264ad2ef1c6f414c6258dc79b8e1e8471b4d51a78e4c7c8998d50a48349043e2538da84651b44e0946f0f6e457c4a08a3d13f64c7a920c7c3079e1ef4122942324821f1c19d938d0f8649043e3841f06760f3c3de82452846325485e900323820edc93f8d9320f237946638c45086a49840a29443213a32fc03d91051d96398ca2a8f7d03c24ecc184818d260132563e192410f8e0cec64a83cf0f7a091465987c1077e507c66392f7165a26c4a11946d13821ef412287c324821f1c19d83cf077e331c6c08c4512824d445cc87c1242a2d5c8af8c951e5a2eb46598b1721862b1c51e892b22c63c6c9b891ab24de512c9078d6d15b644ca9c6c7b7077e36046638c44a5ef)))) (q (q (q (ReplayFast.packedGroup 6 0x2d5c596915f2142270451e87c3175a3ccc9598b99158a27ec80c94371b7e42247bf87a128d225049968fbb26e246ac98d8adb25aa353c31e86e11e024cbc58c892b1b8a4ab26a7ce211c06508ca36853f0a82423c3e1854321123dfc3d090a128d24c6c56d92b924c23ac49598ac5147a27044fd94371b7e40644a0932d1f764dc48d589b1278e10d47998b99175a2d5c596915f28e224ac98f8d4f201a1f0c1e7841f25724984758853f0a86358485091c71abe1b5c8f993611d5a324409391a11e76459c0b28e5f04ee325a6a7cf01163249bc956cd511cba4ab298dc7c3079e107c95c92611d6214fc2a190a11e8a471c26b84e70b92357c744931b1a9e505c09391d12342459c6578d191c0247cc0b28275192d422693092b90f863ccc1e7841f1d623584850942327121e7c9ed876d211235e49488fed27723e3c6318fa71922049c8e891cd02ce057c0b28f3b22ce32bc8ac827704da139c7c891f727f63512969d20f1c6d380e70187a10f3e3dfc3e14e03a4c24ae43e18f330f860f3c20f9423259a3d6c27484e7238e31148508e2128224ae49308eb11ac21f0470187c3079e107c95c92611d62358496690a128463aa431e8e89283e4b4c6a6843525c6505c8188dd7248e3f1c915929f251249e49628cc49c07380c80686d723e648c44318f5b09d2139c2be93891de61aac8f38ffca46348c421a8ead1a9a324409381452342357c79d916726c2397c0b28277254d380e3e183cf083e508c9668f5b09d2471c62290a11c42504495c92611d6235847019231086a37cc92c85710af24b4c7c2908f1a9e505c85b8c91024e468479d8caf1c0234640b1816502b601048f992a704de3e426f9d42321423884a0892cd2572498475887c3083e380c918843515b61f04a368c451256493c4e0946f147a25048af89fb263e359c8318fbb26e2492c5d68f5b09d2471c5ab8b2d1ac24b8c92389b1258a37cc332908f1632353499294172062397472c9289158a35cc8998d51276137cea1190a12822491c9628b9928da3114495924f138251bc51e894122be4c7c6b390631f764dc49258bad0f862d5c5968e9d1be6313c37c912d16323cec9928ebd1cba2b149078d511de13cce79993891d453ab63e183cf083e4ae49308eb11ac2505c7a590311bae3f1c915929f2512331493c53618f860f3c20f92b924c23ac46b08d4f0c2e505c85b8c91024e3cec8b3907b1cbe4d8413b8eac998b3314a438d450fde0c1c15d92d09c07508c85087c11eda3d6c27484e7282215f433d876d210e3bcc97192771d3a37cc6278e030f061bdc69087d3225a474c39d8f751ee214b430b8d5e9ffb507c7fe8e32a66f4d6499b52fda20e4c9e56d9324a66f4e5c99b9326a01f413c80792fca34b441c91492ef20a6312c6e391a520ba483c990900f28093c0637c86650c421de47808f451d123fec3538d229e673ccc1528dd7216e407a959c3cf048a4aca751cea3054a0fdc9474ea3883e3a8c7d391b4a59b4b343e08b2d217a2e6c8488b570f86508c51e946d0bf217f44a0932d1b6e4dc46238d8d142651cc3df8b171e5a2b6c655944b241e32dc3d0879f1b2633dc56289fb24524b548799107278a49bc77e905a996f4b345cd909116ae51cc3df8f2d162e1f045969423147a51b42fc89c10bfa25049968db726e2311c6c690a11956512c9078adb1426213c8af9411125651bca318cb7259a1f0471a90bd1bca1f0c1e7833b109e17f4300857d2712507c62482511e96484ca0e4cb7996e33daa39d2cd0f821f0c19d92b9081e51cc3d0879f28fe3934152909ca8e74ae496687c121221f0ca11884f21425044a3987c10f860f3c19d9389257a3fbca0f5473a4c248c479982a507de4a3a84ec19b213a052ca39528fa51e375a7f7c251216d48c695c92610f860cec20f8e4d03363e9c84e8dd7206248c47e392a11fde4a2416782c91bca068c15f9271223e51ec8ea8d44a59b508c8508f6d21222d5c3e183cf06762eb451e946d0bf227042fe8941265a36dc9b88c471b1a284c2ff85f722be2cb456d8cab259a508c51e946d0bf227042fe8941265a36dc9b88c471b1a32ac56d8b2d21423db48488b570f860cec20f8a130bfe17dc427860122be4ae474992611ac227ec8798f7f0f4210d4a08892b28de3d4c7e78d0916323cb437c8665285e3a3c3329205200246048268ca51de93a3e74782b10572375c6a68c911d6e3cec70b92711ff63a247804e8fa84628f4a3685f9138217f44a0932d1b6e4dc4850884f0f425044495946f1f9e4fbc7b68b570f860f3c5d685f70c023a3c562913323b6386c88392291ade4d8c754905d1d22371c625905325de2e6495290d5216d34263e18f7f086a1e844fd8b2d1426342499282a51bae397485b9239203e2b1471252cd8f7e2c5ca1f914528d63cb437c86650c421de4725892b28964b34976946f0d761ae48c3920519fa4c948938df1158a0efc1228cc724ae444488a51278cca0f3c19d857d27121e7ca0f9127227213a43528ef2a6c71e845d68f011d3a4d8c8e38ca5230247cc82e94551d222e6464a5411a8e2504431f94289eff0f3c19d8e4d1f4e507a749d2b90f860f3c19d841f0bf218049c48d791ac2507c1288fa71e9642dc7c28c91024e4ee47498f3b22ce3dfc657815f02ce09dc13690dc9a131f0c4fd8b2d0676) (ReplayFast.packedGroup 6 0x1f0c19d8bad23722d5c9bf8f2f142242846228d390f6e25048af8ee9257e492c6b690f51c7a4cc433d86650f7e2c649628dd9158a27ec93192e922ca2e6c56d8ea4a6631f0c6b68e3d228a508c9bf87bb0ae242842fc833b21ea26c46e18a3d27ae24ac83194851ace454c9b88f2f188a1edc8af8a1112823ba495f924b175a46e45ab93311736469c9988b9b0f8635b471e9145284651b49bf87bb0ae242842fc833b21ea0ee44d88dc3147a4f5c4959063290a27046b3915326e23cbc62287b722be28444a08ee9257e492c9308d3927c62eb48dc8b57258a3ed47f8840f1ad6521c6f28d73158a1fbc83d8f8d15b644cc816939716320b347df8faf257a2cb48d2502d958a44cc3e18e3d175a2d5c50887bb24de3b5c907905d205a37349148cf7257a05544e99401165a50828d3c7bf162e3cb48d38adb25d24c9488a8ed7274a483c914905d19ee4bbc9c490531ca23b345628dc7266641b479e5331a84651b48a287bb1362370c51e93d71256418ca4289c11ace454c9b88f2f188a1edc8af8a1112823ba495f924b0bf23d6c273857123d62eb48dc8b5726fe4284a229331228a1eeca11857128da47ac2fc8f5b09ce51143e18d6d1c7a4dfc850833b21ea26c46e18a3d27ae24ac83194851382359c8a993711e5e31143db915f1422250477492bf249634e497185ef27c62eb48dc8b57258a37645628f8d15b644cc9cb93211d4a2c6437c8f2d285e4494378863d2402164c91789fb0d764d245968edf24ad4cc63df8b1726621be4796933515b650049f79359264a44548288b2d2761495e9b29256a24b3cb43dd8a110e261c3c596925726ca4ccca009349224a31da752c9c11ace454c9b887bb1e5e284477492bf158a3e348998dc320c652149259397264240b46e69229228641747488dc71896414c9be8df5266650047528d73165a4ec26b6d42328da45143dd89b11b8628f49eb892b20c652146b3915326e23cbc62287b722be28444a08ee9257e492c2fc8f5b09ce15c469c91eb27c62eb43e191b916ae4dfc3e08b991ada19ec33286e30cf21b6c84787bf163248049138dd90b6e2b1475589fb24c64ba48b28bbd23061c7c3908cf89adb2e643e0942328da45143dd89b11b8628f49eb892b20c652144e08d6722a64dc47978c450f6e457c50889411dd24afc92585f91eb6139c2b891eb175a46e45ab937f2142511456d8d6d228a1eec7979423147a51b49eb892b188a1edc8af8a1112823ba495f89c11ace454c9b88adb27de15c48f585f91eb6139c3e09445173226c46e19063290a492c69c92e30bde17ac9f18bad0f8646e45ab937f214237645629133278a2c6437c8f2d285e3aac9cb9321241e3aec5cc87c123022cb48d24ebb8de218f49008593245e27ec35d93491dbe4d9477853c5958a44cc6b3915326e24fbc5cc8bad264a40b4990920f1de135b63df8b1726621be47969325266a3b5ca00920f26b22cb46b65165a2ca4f1479b8cd32642373475d4dd9867600dc6ec92b2a3731f148dc87c2a28b1f14850914523de49642bc87b709c6422c8dc87c2a4b3508c8f78579228a1edc27190a124b21e8421c9298a4b31efc8f7857d24b239343e151efa14247bc37c91450f6e138c38a86651c2644e494887c2a3df508c85091450f6e47bc3df92a90f423dfc3e152a98f6e138c73e92a928d246e43e151ef999a46e43e1532da65a47bc4a05145a28a1f0419983b9287e4ae475493bb192d4ae6a11946d287e26c429f8543228a1f041998b9b25721efc3328f2d21421be458b915f138228f48d790e3257a10e4a2086e916ae3554a3889411abe2b6c868892b0c2a2cb49278f1b27564dc435f86bb19564d24a259439241e4c9488392291e1e2cd488a89fb203950fe850942325721efca1f8adb16ae45143e08e35217a379459687c3079e0ee41998b9b0cca3cb458b946d147a4b343d0879f198e394487f8c4904a244e45628d55241a32fc4fd900d21a240ec7dd8e5f26e209c48d592d515de512c9e292d2a59b4284a1192b90f7e50fc56d8b57228a1f0471a90bd1bca2cb45cd8f2d162e4b348af9441282224ac927938d28463d6c8e387c3079e107c3e083b906661efc33290a128da15f49c493f9257a49dc9488c491f4e44e47a5900d0e2647cc72f94551b4e09dc89e806b22ce0fa47d78d691f7e4f3c2af538d9362508ca3689c112824d4451e8f1b271a4dc4925932528964b4e88392d2a79f433c9e793aaa87f46e43e15145965a508c51e946d13824ae485091451256359c83187bf13f63eec9b8903b287e3db47968b1722be1f0c5d6841f06760f3c7728b5715b632aca25912b0f421e7c3ce8d79283e39447548fa7158a48347f9894128de4c7c9929133220e48a46b7942717323c0c825840b1ab237c2895d2b90f7e3cb458b90a1284651b4a358665266218849d587c31dca27048a2892b1ace418c51e86f913f640ec7dd93711956512c56d8b57175a1aec9a4915f28822504a37931f264a441c9148d6f225649a4758911516ae3cb48939256a2572e645ab8f2d2882250456d86bb26921be48938d6d26b226c480e5427a5de41847488dc71896414ca138bbb177a44c48958d7b26ad3ac64e08a3d13624072772c4391dc94ae695c92611d621f0479987c29d634ae49308eb1284651b470189b10a7e150484785431c42)) (q (ReplayFast.packedGroup 6 0x33949e851b98f8a2eb43e191b916ae4514a11946d26fe1eec4d889c11e5e284481b90a1147a0f3c19d93d70a86150429f8e77211e2b146df942d284651b48a287bb1e5e284481b8a3d27ae1f0c1e7833b0a8639dc5628dbf0a8214fc5d691b916ae4dfc2fc857121423ed4a11946d228a1eec7978a11206e28f49eb87c3079e0cec2a18e77158a36fc2a0853f211e2eb48dc8b5726fe42849b687a10f3e438c6318cf517323554868915326e246ac76b9423228a1eec7978a11147a481276bcf8d1dae2c6479690e9285e2b6c8c18eab23493b5ea11946d228a1eec9eb87c3079e0cec2a18e77158a27047978a11206e28f46df91b92142150429f908f26da1e846318d5521a2454c9b891ab21c62e643cf8bad16ae26c47c6926f1dae24ac9728adb128244cc9e38b2d264247fc883920f19c53b5ea11946d228a1eec9eb87c3079e0cec2a18e77158a28f44e091b92142150429f908f26da1e846318d5521a2454c9b8926f1e5e284481b8dbf2356438c5cc879f175a2d5c4d8940d23fe3b5c9078e9123722d5ca118a3d228a51b48508d5521a2454c9b8926f0f763cbc50890371b7e46ac76b920f26fe2eec5de8d7b27fa4d5456d9132a6ab4d546e69229165a509a748d05d1d22371c625905325de48a459691069f6b1f045cd8fb51fe246bc87190f51c7a4af48868d891ae24cb4a34892b21a2518c8a9940f257e46ac7c68adb234950b63df8b170df23cb4a1690bb1d122b6c30a8d55241a368473090d10f6e250466d91291d36454c8af93c7165a41249a78d131f1e512c95f87a1271235c46f8903f12563c0c71e90590f8228f496a89b11b8a339a8d2d133165a4e5c8d251ff975a2d045a191ff0d9a41349c0916513f646fa9b6d42321423db4a3689c1228a1eec7978a11206e28f49eb87c3079e0cec2a18e77158a36fc2a0853f211e2eb48dc8b5726fe26c42fc857126da4cb4a34892b21a21edc4a0915322be3ba49b892bf23563e34a228d6116321be4a16942f1d122b6c7558e9d22661c4c3879397264244946ab8f031c7a483c77393651de13586a11946d228a4f5ca228a3d0f7615c499690d122a64dc48508541237214fca3487b722be25049b68d610f860f3c19d85431cee2b145ab937f136217e47978a1118b22e6478183b9235e43d421a90db165a429a62cd0a1284651b49eb8541237214fca348941147a45144e087bb0ae24cb4868915326e21f0c1e7833b0a8639dc5628f2f26da24ac3db915f14223ba495f8f8d13623714a2290371b7e46ac5d68b5718b22d045a191ff0d9a41349c0940098b33b5c9078b2d18b1429e4958ee9257e3e344e08dc5206e36fc8d58bad1cba2b6c6f850dba1b6429c6c4811326e64e42a00d36728024592a22c5410a7e423c3dd85710f0a511427384b7202e3d342c98fe89dcf24ac4fd8ee6a7af508c51e91450f764f5c4958d6722a64dc44d88dc320c652143e1833b23722d5c9bf8f2f142234e43d0879f1ca22b148d593e30cca1efc58c8b2d240a49bc72e8e3727c6199458c9423147a45143dd93d71256359c8a993711362370c83194850f8634e43d08e51158a46ac3cf833b079e507c3df8b2d14223cbc902926f1cba1b64754879d0ae217e497185ef0bd62eb48dc8b5726fe428456d90b517323c0c1dc90f5081e48746f88fa316863bec6c4873b239e433c69450b5a3722d5c9f186651632508c51e91450f764f5c4958d6722a64dc44d88dc320c652143e18d390f42394456291ab0f3e2cb45088f2f240a49bc72e937f15b644cc85a922922863e345d690a120ce509c7b58c6c9c6f1f045cd8ff1241e36248838e36a40b4afc4fd90f2a0cf46e45ab93e30cca2c64a118a3d228a1eec9eb892b1ace454c9b889b11b86418ca4287c31a721e847288ac523561e7c5968e5d241e1e742b885f925c617bc2f58bad1e5e4284833920526b63bec97491071e6e338e9149426a7c7508c51e91450f764f5c4958d6722a64dc44d88dc320c652143e18d390f42394456291ab06760f3ca0f825504a23aa4424879f0ae24f8c5d691b916ae4dfc2fc8f2f142242846719423147a4514a3689c10f764f5c4958d6722a64dc44d88dc320c652143e18d390f42394456291ab06761e743cf940d0ae217e497185ef0bd62eb48dc8b5726fe3cbc50890a115b64b5470f86f90dee2c646518d57269e4d6c95f92e922664c9466993211b9a48a48a1905d1d22371c625905325de4df45cc8df521ea4cca70fd42328da45143dd87c31a721e847288ac5147a27049eb892b1ace454c9b88adb25aa26c46e19063290a46ac19d83cf283e3aa43ce88490f3e15c42fc92e30bde17ac5d691b916ae4dfc7978a112142387c37787b712821c3c8c0915f1dd2355c59692bf280244cc99b9321216a48a48a1905d1d22371c625905325de4df45cc90f526664d9481292d699c71f0487190f51c7a338c6248f7b0f861f0471e83b906762eb47da8ff1081e0a9c0368f571b122cb48aa8c751e1a513496294871f1a37948278faf15b63efc7a18df09ef71efc58b8f2d241a2b6c3db894125aa457c7748b2d209e3dea9add42328da45143dd89b113824f5c495940d142227ec9ad4d578f7644a46ab8c7718ae1e042dc87751faa1ccc9a94d39a84628f48a2946d0f764f5c4958d6722a64dc44d88dc320c652142b885f927c6) (ReplayFast.packedGroup 6 0x1ee49eb93391cfa1f0c3e3879f24fe1f0425a9222a0673d1c8dc87b89c433d1c71087c723721ee2710cf4726fe396c3cf8e2120664fd43e0876b262e1ee4850857d2606490c7038d5f0d521abc6918d02a7eb1f0c9fa825319a14fd63dc93f5073a519c1cf8e210ede1f0c3cf857d23863dbc21e8543188a40cc98193db1e8e42847ad843305f610dc17c83b9283e02649bf8e5b1c2e094c8f086a91e821f0c1dc8f3b1bca3e4c9ce8ca9216e3e7c815815702b23c4a7a0cf4123261804707902b217e397c6d24f5ba7ea150ca33843305f610dc21e90331c421e7c7a3809926fe396c70b87b9188a490c7038d5f1eb6180462f918d247e4e62a33d0331c421e7c9bf87bb0b121e14a3391451ebe4054762908f0a863c1c3e1508f84a633443e153f584a6373c3e1541fa0661ee43e182fd283d40ce7a391b90f7138867a387bf1c4240cc17e93f4a06740cc84753f58f86507c3dc5033a6fe16243cf8785270e1f047af8ec528ce405412987c324fe3c1a847d3d7147a423c3dc93db125640cc83193f526e2284c4fd90f31b1a1efc8d9857d1e8e42843dd825322ba0c0c58c879f0132457c9bf8e5b13823c64a3a82fb0866478471f806d24c21db47b69243261e504c9cc938713621f0c5d6871d0d521e0c3bf940d1abe2cb45a18fcf1e9a492c92385eb1d7a512c83d8ac5210200e4016926f216e35041e78e4b229a441c6688127096a12b45cc8caf12824d9c82c8adb2416354476f9035166a368c94e52618f7e3d1c129915d0f3e0c0c3dd87b927ae15f48f08e3f00da3c649ed91b301321f041dc92610f863a648f692b09cbf1f0470791b309c63d0472f87c31d323ad47ce94871c4e0b3c98c810f1bb6491c62d51e19e8e026407491e11e9a138c7bb547584a61efca3a8f46a2bb026421b831b22b938fe7a380990f7e0c0c9eb87b927b6464c07680eb0afa3c648d987bb26fe094c18c915d08664e643e083b91c7e1f0c74c943319de31ac6678c891c754e662be879f0eda4e629bfcf470cf61f1c8dc87b89cb7396c3e3937f0afa1ee29bfd37f0f6e17f42718e5b0f8e1e7c12990bf272a3d1c66f87bf26fe1edc2fe84e30e2a3d5472d87c70f3e4f5c7a684f304a635f46d38ec90cf63c5c85f90991c161db43dc4e0b8f860f3c9c392491e8e0c0c3e38f5d1c1640548438e8305fe10dc17d84331ea20ed48639075289e3f4489690c11a894e563e08cd10f85337e72d87c70f3e4dfc3db84e327ae337c2fe85dd04a61c5476493950f82335493a87b89e2f4dfc3db84e31cb61f1c3dd8f170f0a14cc9e08fe8a6ff396c3e3879f04a619ec9bf8fdd08660bec17e843705f210f472d87c70cf63d1c04c879f04a643e43de93d31f5a00e43f2802d006245a47b48f5f202a49243dc93db210248ec3e183cf27b61e7c1dc90bd238251547168de5290e520491f8fd10f7e35043008e0f0df23fec6a6907d231d48ee3e092430e3a357c8a68f5128d6464c8d99398a6ff1eec6d9937f24761f0c3e090151d8a49fc783c7c107723c1c7a3514d8f8e1e7c7b4871d1abe19ec7af914d1d12471486586011b4e49ec9cc8e5ea1031f1c33d93db249240543e187bd1e8e026484087c727b6492480a87c30cf61ef495083cf245604847888cb51e76521c8568fd0a1031f049ce87c3245647048408de528f145a67a38fad00624f4c7ee82f9087a396c04c87b91d8a1f1c9ed8f190eda1dbc3e087bf077245a43e14fada7a63f7421e8433086e0be472d87c70cf63d1c04c879f0f724f6c78c8fad1cb61f1c7ee843d0f724f4c87c82f91e8e02643cf8c8101d247847a684e31eed320670787c7087a1ee49ed8f190f7a10cc17e843705f219ec7a380990f3e32049238f4d0dbe139c27492230f861f041dc8f631fe13eb67d69193248e03a47a684e709d2488c3e187c107723d8c07380e90f8e19ec9cc4f639d8a1dbc8b487be9fe31f041dc87c70cf63da47f88f631a16463c98c948699031f1c9ed867b0f3e32047d58ed90eda4e6276cc7c727b63eac6408e0f1e321ef433d879f1db2351464f8ec52731327e3e083b91c1e327c3b787c322d2433c7064c9f8f821efc64f8cbb1f413b663e083b902263fc47628ed91f353fc63e083b90f863fc474a90cfa19e41fa9cccf691ebe1f0c80a924927314f4e72d87c70afa1ee287ccfdd05fa0be421e8e5b0f8e19ec7a390f927a615f43dc50f99e8e3f74219843705f210f472d87b921f2396c3e387b90afa3c647a38fdd086610dc17c843d1d86396c3e387b90afa3c647ee82fb04a64c0c3e19249220647047634ec38f7e3b0c74350f99d861f029e9c09927a6039c3e3879f1e9a43e436f84e709d249c48d98e0f190a1efc3dc91df23f2428491b8d0b231d4f4e0738ebd0f713a1e1298f47006e3a1c9e987c29d871f1c2be8f1927b619ec04c879f28264c3c921871d0f86357c7a692471d7a3b0c79d912c9fbb396c3e187b9283f1f1c129857d1e320f3ca0f4f078f8e1e142c480990f724f5c9ed93031e0e1efc1818fdc9cb73d1c8dc87b89e2f16243c28f16a53b4e1c94e86a91686396a714ce290f8d423ea3687b8a7af1ee4a118f46a06f19ec3e3537f8f8e1e14a3351458f8e16243c286710f3e4e1a9e8d0870d0e4e1aa36d46d1e8d47163a7871b2389339604c83031fa14fae4d893ea9c8b15f47225333a666))) (q (q (ReplayFast.packedGroup 5 0x2c645969033199a25048b790bd1e5e4fac92590370f7e335c98589b127ba0ee427384e9291e1f0c74c91c70f6e457c6f28d73227e512c5628adb1aa23732875d0eb1b12512c97e8e3ca0773d347a289b10bde17ac56d903b0e261c3c8dc8d3f235231dc951901d27de4c949ac9115209e4bcc59a92291ade450c9c38bad0d4a40f49be51b9a37238a285ecf4713621efc3e287b920ba4f7458c89fb286e45f4a118a3d203251b44e093db1256418c7dd9371165a0ee42738cd709d2523c3e18e991736471c8509033199a1edc8af89410f76284c9a290bd2736492c9938e5d241e37949058d451ae64b7c8838ac515b6334c9998da29bcb3d1c3db83b90f863a6485e8de500624b1402091f303b2076c18e831719de43dc0ad925d253d417682e87c49b9b1ee466b94231eb247ac9e88a3d13f640649ed892b20c63eec9b88b1922864c9c6e64e3da70e450a6d1cb2d166a368c71e546da8da1ee28bed1b922f943ae8dc90eaa7a346e49e853f5a3724fd2722d1b91c894e1e8dc93869e7f46e479f548fa372523a911d1b924454f968dc93e4a4ff46e493f5477a37251da6d9d1b91b6536568dc8d9499ab46e466a4fb3a3723eca666d1b9199947268dc91c89cff46e473f4e7da37239f281bd1b9206d4ce68dc93389cb746e472d537fa3724dfa710d1b91c41335e8dc8cd69ebb46e47ae4f59a3723d628d5d1ab1f1a413a979cb2d25e545be8b787b4a5e74bcc6ce9106a6fb4df48308db1205d46e68dc87b8a68b284c9a24f979f2e4a1c65c8282a5f34be43dc53a39e5a4e8a827cb2d209d45f6a118a3d1b7e45f45625345a84628f4a3689c12689450e9149142a1d73d643dd93f521d5450e8a18e3c9c5f4e5c97953d199ae3d6471093f527a238ba827d04f280a3cb47e6505da0662d5a71ecb9b0f821f0c5d68e3d20b9397658c8b2d1cb94ff69fe8d89286934f69078d3ca0bb41749c54d3da0ba34f29c5d38b205d34f669e902ea73751b49cd8f469c8b508c7225303a3723d6498153dba372508c9ed87c6a05f40bca1090649cef39dc3e24ce599ca1ed2a09d1b928261f1a851c33b21461f1a717d3f51c5d41068dc90409edb3db4850546ba8d64282702d1b91c0945f67a3917d0f8d40ee7dd903b271d40be8178dc6a847508c7a3543793f650da80cc9fb203142868508f46a05f508481753d1a7a21f1a9fac7850f8d391672287c6a7cb4f943e3527f8cf61f1a666cccd0f8d47268e487c69cff39fc3e34e7d8efe1f1a99cc7830f8d396e33887c6a6ff1c743e34e218eda1f1aa10d1b90f714ca69949420a37346e47a35033a0661f1c3cf8e210f6e138c9bf8e5b04a6) (ReplayFast.packedGroup 4 0x3d6482093db0f8a0f3ca3b830b048a428493f94131eba428c9bf8d811cee357c01b939f028a4724789807100da40c47cb51eb8f7647ac9e850a1a1421ee2a3bc7b91f761f047ac87bf28ee4dfc66b8cd51abe1f14850946b206639fa7accf590f713eee3dc8f471f761f1498193f50f763cb4a118a3d27b624ac6b3906323324dc459692491c0a40548e087c3079e4c4488690ab22fa284c82e8f592142335c8198ccd19562b6c4a0934527de403c79f91c709d2139c6ca914327464c9c99b8b171bca482c8bc92e89e7f3d1c7dd90a10f8a4c0c9fa87bb20662b6ca118a3d28da27049ed892b1ace418c8cc93712492381480a91c10f860f3c988910d199a25049a293ef215645f46558b2d1e5a403c99c8cd71e7e284c82e8f591cb63d347a29175240626c42f7870f0d5e373c63b8ffb27ca4e4c8a1933727453eee7a3946d1382335c3e28b190f7227ec80c90a128463d649ed8a3d1256418c7dd937120ba2cb481b9033199a1edc4a0916f22be40ec7a3946d0f724f6c4e090a120ba1f1458c89fb286e45f4a118a3d203224ac8318fbb26e22cb48198ccd22de25041dc8f5927ba40dc3df8cd709d2139ca4787c31d3242f49fa8f2f27d6492c8758f47286e1ee48be9423147a27ec80c946d13824f6c49590631f764dc4850905d0f8a)) (q (ReplayFast.packedGroup 3 0x2eb48508cd71c5e34f49148bbb177a44c49b7904d26fa0e0c7bb93fd163245d48058fb29a7b2cb48278e2f1a79508ea1187b8a7af42843e2903319994be651e94230f71488e7dd87c119ae49fc27484e724461ee2a3bcfbb0f82335ca3b84e909ce49fc91187b8a8ef3eec3e08db31e8e51dc03880e725f247ac562915f21422b6c7ac8fbb17321f0466b8a1321564f5c93f8a3d1e9a4e1c99c8e7d1b7e491c5d687b913f640649ed905d20823db472285eb236e24ac6728e4b136243cc9b88ccd1e8a4afc96a8941230244cc8d5939b165a4e5c99451eb8f723d647dd87c119ae508c8f58f470f863eec3e08e2119ae) (ReplayFast.packedGroup 2 0x3eec3db90a10f8a40cc6664fbb8f863eec3e08db320ba3d1ca3689c10f76488c9eb894126a245fc8cc8fbb0f823d6466b927f270e39f499c90ab28ee47ac562915f21422b6c97c8dbf26e232ac96a94231e9a1ee49ed8f6d0bd624ac725934522663d1c7dd8b99209e483c59687c11eb2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x44008804000080090000000000000000000004080000010200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x44008804000080090000000000000000000004080000010200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x44008804000080090000000000000000000004080000010200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 79, 86, 172, 175, 187, 206, 215, 219, 230, 234] 0x44008804000080090000000000000000000004080000010200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
