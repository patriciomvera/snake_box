import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1da3a4728c5)) (.fork (leaf 0x19224444809) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x17e2e45b897) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x146685508))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x12789e)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x16a2744a815) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xc758723e)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1322240c809)) (.fork (leaf 0x17e2bc5382f) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x12f82e)) (leaf 0x1f23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1d239c54869)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x1398c2))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xb6d66234)) (leaf 0x1f62f45d8b3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xeedd63aa)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xd5da4346)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0xbe16c2784b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x108e0a264)) (leaf 0x1ba3544e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 1 7 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 17 7 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 25 3 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1de39c53867)) (.fork (leaf 0x19a2744688b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1da3ac728e3)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1101a7) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe7dc8250)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1b62744d893) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xced96242)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1422741081d)) (.fork (leaf 0x1822c4578a9) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x102dfe3fa)) (leaf 0x1c23746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1a22c448889) (leaf 0x128649276))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xbfd782ee)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x6604c)) (.fork (leaf 0x1da2c45688d) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x12d8aa)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14227448821) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xdcdb224a)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0x1ba3544e895)) (.fork (leaf 0x1722d4598a5) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x104a07) (leaf 0x10de14266)) (leaf 0x1d6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 15 7 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 8 6 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(prev h 23 5 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 4 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 12 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(conC h 1 (by decide)),(inc h 26 6 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15623c45883) (leaf 0x115623444))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1ee39c6b8c7)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x128820)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1b22644b889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xcad8e240)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xde13c1780f)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0xffdf83ee)) (leaf 0x1be36c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f63b47586b)) (.fork (leaf 0x14224447889) (leaf 0x124e42274))) (.fork (.fork (leaf 0xb615429843) (leaf 0xbbd702de)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x87)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x12c828)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13e675282))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xd9dac248)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023c440871)) (.fork (leaf 0x1e62d459893) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xfa1ec3986b) (leaf 0x10ae0e41a)) (leaf 0x2023846e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 7 5 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(prev h 22 6 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 11 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 61 [62, 57, 53] (by decide)),(prev h 25 7 (by decide))⟩,(up h 112 [110, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x19a2b44680d) (leaf 0x138840))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xb2d5e2ba)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1722c454889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xeb5cf252)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1de39c5786f)) (.fork (leaf 0x1422744d895) (leaf 0x140850))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xd259d338)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1622b454831) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x105e04262)) (leaf 0x1fa3746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1aa2644a893) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xc357f2fc)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x640a813024043084)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0xfadee25c)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x144681286))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xdf5b736c)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x17e2dc578a7)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x12622c41803) (leaf 0x110619430)) (leaf 0x1d639c71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 16 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 9 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 24 4 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 21 3 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(prev h 13 4 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(prev h 27 4 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x11e23445883) (leaf 0x114621440))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f63cc5d8b3)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x148689288))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xe35bf24e)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x120810)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xba1340e80d)) (.fork (leaf 0x1de2fc5782f) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x10a16f) (leaf 0xfedf63ea)) (leaf 0x1be3746d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1d239464869)) (.fork (leaf 0x11218f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xb8d6a236)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x20238460881)) (.fork (leaf 0x1d62b45588b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xf0dda256)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1418d2))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xd7da8248)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0xf61cc2d853)) (.fork (leaf 0x1762d459893) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x109e0c416)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 14 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(bitC h 54 0 4 (by decide)),(prev h 22 4 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 2 4 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 18 4 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 11 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(prev h 25 5 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19a2b44888d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xb0d5a2b2)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f63cc758db)) (.fork (leaf 0x1d22a453889) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe95cb252)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1de3ac738af)) (.fork (leaf 0x1762744d81b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xd0d9a244)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xee19c1b827)) (.fork (leaf 0x1e22c457891) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x103e003fe)) (leaf 0x1fa3746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1d638c658ab)) (.fork (leaf 0x1a626c49883) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x11e80c)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x79072)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0xf8dea25a)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16629451883) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x12681c)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1021fc3d86f) (leaf 0x134838)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 16 3 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 9 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 23 7 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 20 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ba36c6a8d3)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16e2bc53827) (leaf 0x1458da))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xe65c5388)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1722844c889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x121892)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x4207c0e81b)) (.fork (leaf 0x1822c4578ad) (leaf 0x14e86c))) (.fork (.fork (leaf 0xf61cc29833) (leaf 0x101dfc260)) (leaf 0x1b634c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1de3ac7186b)) (.fork (leaf 0x16224446889) (leaf 0x126645274))) (.fork (.fork (leaf 0xe615429843) (leaf 0xbdd742e6)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x5702e)) (.fork (leaf 0x1d62ec558a3) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xf4de2258)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1c22844e899) (leaf 0x142854))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xdbdb024a)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x18e19c27847) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1e62dc598a3) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0x10ce12266)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(prev h 15 4 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 57 [61, 41, 25] (by decide)),(inc h 23 3 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 3 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 19 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 12 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(inc h 26 4 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d239c728a9)) (.fork (leaf 0x10f18d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xb4d62234)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762bc568ab) (leaf 0x1478de))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xed5d3254)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1161ef)) (.fork (leaf 0x1ba2744d88d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xd45a1246)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x1021041e831) (leaf 0xba15426845)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x1518f2))) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x107607262)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16a2744c895) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x11f80e)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x12620c09803)) (.fork (leaf 0x1de2c45788f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0xfbdf03de)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x145683504))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xe05b9370)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1da3ac568ab)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x2b5))) (.fork (.fork (leaf 0x18624c41803) (leaf 0x11161b434)) (leaf 0x1e63ac718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 17 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 24 7 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 21 5 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 13 6 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(prev h 27 6 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1da394628a5)) (.fork (leaf 0x19226444809) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x17e2dc53897) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ca2d452825) (leaf 0x1448d8))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xe2dbe24e)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ae2644b893) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xc7d8830e)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x19222424809)) (.fork (leaf 0x1de2fc5788f) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xfe5f525e)) (leaf 0x1f23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1f23a4728c9)) (.fork (leaf 0x10d18f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xc214427849) (leaf 0xb7d68236)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x2023f470881)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x12b8a6)) (leaf 0x1aa34c62895)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x17a2744681d) (leaf 0x13be704de))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x124818)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xba16c2a853)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x10960b414)) (leaf 0x1ba3344e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 14 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 6 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 22 3 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 2 2 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(prev h 25 4 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x15a2744888d) (leaf 0x1378be))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1de3ac738e3)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1622a453889) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x129822)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e23bc738af)) (.fork (leaf 0x1b62744d88b) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x122814)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622bc54831) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x1035ff3fc)) (leaf 0x1c23746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1f63ac718cb)) (.fork (leaf 0x12e25449883) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xc0d7a2f2)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x6a054)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xf7de825a)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1c22844e821) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xdd5b324a)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x15687c))) (.fork (.fork (leaf 0x1021f43a85d) (leaf 0x10e615266)) (leaf 0x1d639471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(prev h 23 6 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 4 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 20 4 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 12 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 62 [64, 58, 46] (by decide)),(inc h 26 7 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x15626c45883) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1f63ac6d8cb)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x2023e4748b9)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xe5dc4250)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1722644a889) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xcbd9031e)) (leaf 0x1161bf))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x13a2540e815)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xf61cc31833) (leaf 0x130830)) (leaf 0x1b634c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1a224447889) (leaf 0x125643484))) (.fork (.fork (leaf 0xb615429813) (leaf 0xbcd722e2)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x4f01e)) (.fork (leaf 0x1d62bc5588b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf3de0258)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x12589a)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023f44087d)) (.fork (leaf 0x1762dc59893) (leaf 0x1548f8))) (.fork (.fork (leaf 0xfe1ec3986b) (leaf 0x1338b6)) (leaf 0x1d639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 15 3 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 7 7 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 3 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 19 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x11a804)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x110a1f)) (.fork (leaf 0x1d22e454889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x12a8a4)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1101ef)) (.fork (leaf 0x1ba2844e89b) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x123816)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1e22c456891) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x106605262)) (leaf 0x1c23746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1aa2744a893) (leaf 0x12d653278))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xc4581300)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1de2fc588af) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xfb5ef3dc)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3945a875)) (.fork (leaf 0x16a2b4528a3) (leaf 0x144e82502))) (.fork (.fork (leaf 0x10aa13) (leaf 0xdfdb836e)) (leaf 0x10f1cb))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x18622c41803) (leaf 0x110e1a432)) (leaf 0x1e639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 24 5 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 21 4 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 13 5 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(prev h 27 5 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19623445883) (leaf 0x114e22442))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1da394668c5)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xe3dc037e)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1422644b889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xc9d8c240)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1021c436831) (leaf 0xff5f73ec)) (leaf 0x1f63746d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de3b4758ab)) (.fork (leaf 0x11518f) (leaf 0x13a844))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xb9d6c236)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x85)) (.fork (leaf 0x1d62bc558a3) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0xf1ddc256)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13de74282))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xd8daa248)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xee1cc33863)) (.fork (leaf 0x1762d459833) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1021e43a839) (leaf 0x10a60d418)) (leaf 0x1141df))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 14 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(prev h 22 5 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 2 6 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 18 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 11 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 28] (by decide)),(prev h 25 6 (by decide))⟩,(bitC h 46 1 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x15a2744680d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xb1d5c2b6)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1722a452889) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xea5cd252)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xd1d9c244)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xde1ac1782b)) (.fork (leaf 0x1822c4568a9) (leaf 0x150870))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1318b2)) (leaf 0x1fa3746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d638c5586b)) (.fork (leaf 0x13a2644a893) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xb215422815) (leaf 0xc2d7e23c)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x610a212422843084)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x12e82c)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c62cc51883) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xdedb624c)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0x1da394568a5)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x15787e))) (.fork (.fork (leaf 0x1021fc3785f) (leaf 0x10fe18268)) (leaf 0x1d639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 16 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 9 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 5 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 13 3 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 63 [64, 55, 47] (by decide)),(inc h 27 3 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1de39c71867)) (.fork (leaf 0x19a2444688b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ee3cc6b8d3)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe6dc638a)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1da3946686d)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xcdd94242)) (leaf 0x2023045e8b9))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x1025fd3f8)) (leaf 0x1b632c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f63bc7586b)) (.fork (leaf 0x16228448889) (leaf 0x13b846))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x11d88a)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x5b036)) (.fork (leaf 0x1d62ec5582b) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0xf5de4258)) (leaf 0x1be3646b897)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1822844e891) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xdc5b124a)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x107147) (leaf 0x1da3345688d)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1f61ec3985b) (leaf 0x10d613266)) (leaf 0x1ce39471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 15 5 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 8 4 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(prev h 23 4 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 19 7 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 12 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 61 [57, 45, 125] (by decide)),(inc h 26 5 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xb5d64234)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x2023fc778bf)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xee5d5254)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ba2744d81d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xd55a3246)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xa213c2684b)) (.fork (leaf 0x10e1b1) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x132834)) (leaf 0x1ba3546685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xc658523e)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x18620c21803)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14c868))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0xfcdf225c)) (leaf 0x1c23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x145e84506))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xe0dba372)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0x1de3ac578ab)) (.fork (leaf 0x17e2e45b8b3) (leaf 0x2b9))) (.fork (.fork (leaf 0x13224444809) (leaf 0x111e1c436)) (leaf 0x1ea394718c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 17 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 21 7 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 13 7 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 91 [92, 89, 95] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(prev h 27 7 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x15226444809) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x17e2e45b837) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ca2b452825) (leaf 0x144858))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xe25bd24e)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc758730c)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x15222414809)) (.fork (leaf 0x15e29c4782f) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x12f8ae)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x11b806)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x2023fc60881)) (.fork (leaf 0x1762b45588b) (leaf 0x148860))) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0x12b826)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023c4748b1)) (.fork (leaf 0x13a2544681d) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd65a5348)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0xf61ac2d84b)) (.fork (leaf 0x16e2d459893) (leaf 0x152874))) (.fork (.fork (leaf 0x1ee1dc39867) (leaf 0x10960b264)) (leaf 0x1fa3746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 14 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 6 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 123] (by decide)),(inc h 25 4 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ee39c53867)) (.fork (leaf 0x19a2b44688b) (leaf 0x13783e))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1ea3cc728e3)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1111a7) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xe7dc838e)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1e23bc758af)) (.fork (leaf 0x1762744d88b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xcf597242)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x15a29416825)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x1035ff260)) (leaf 0x1c23746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1de3ac5586b)) (.fork (leaf 0x340580a012223846010) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xb215429845) (leaf 0xc05792f0)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x6704e)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0xf75e725a)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1822844e821) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xdcdb2362)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0x1ea3545a895)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x185703604))) (.fork (.fork (leaf 0x1021f43d875) (leaf 0x10de14426)) (leaf 0x1d6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 15 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 8 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 23 6 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(prev h 4 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 20 3 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 12 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 62 [61, 64, 58] (by decide)),(prev h 26 6 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19623c45883) (leaf 0x13683c))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1da3ac668cb)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x112a23)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x1288a0)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1422644a889) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xcb58f240)) (leaf 0x1141bf))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xba1540e815)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x168eca592))) (.fork (.fork (leaf 0xf61dc39833) (leaf 0x1005f93f0)) (leaf 0x1f637c6d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1da3ac658ab)) (.fork (leaf 0x16224447889) (leaf 0x125643274))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xbc5712e0)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x4e01c)) (.fork (leaf 0x1762bc5582b) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x12c8a8)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12581a)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023e440879)) (.fork (leaf 0x1762dc598a3) (leaf 0x154878))) (.fork (.fork (leaf 0xfa1ec3985b) (leaf 0x133836)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 7 6 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 25] (by decide)),(prev h 22 7 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xb355f2bc)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x10ea1b)) (.fork (leaf 0x1d22c454889) (leaf 0x15069928c))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x12a824)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1422744d88d) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xd2d9e33a)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1822c456891) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xf21d439855) (leaf 0x105e04406)) (leaf 0x1c23746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d632c5586b)) (.fork (leaf 0x16a2744a893) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xc3d802fe)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622bc5382f) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xfb5ef25c)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x144e82286))) (.fork (.fork (leaf 0x10915f) (leaf 0xdfdb824c)) (leaf 0x394368670cc1963084504a))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1de39c578a7)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x14622c41803) (leaf 0x110e1a268)) (leaf 0x1e639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 9 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(prev h 24 4 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 21 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 13 5 (by decide))⟩,(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 27 5 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13623445883) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1ba354668c5)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x148689510))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xe3dc024e)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x120890)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xda1341680d)) (.fork (leaf 0x1de2bc4782f) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1021c437851) (leaf 0xff5f725e)) (leaf 0x1ba36c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d239454869)) (.fork (leaf 0x11318f) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xb956b236)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x5)) (.fork (leaf 0x1762bc558a3) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0xf15db256)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e638c59873)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13d673282))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xd85a9248)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x20238440861)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x153876))) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x10a60d264)) (leaf 0x3bc3f8700df1b43384f05e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 14 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 22 5 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 2 5 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 18 5 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 11 4 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(inc h 25 6 (by decide))⟩,(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xb155b2b4)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1622a452889) (leaf 0x14685c))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xe9dcc252)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1b62ec4d893) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xd159b244)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x620bc1682b)) (.fork (leaf 0x1622bc48831) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x131832)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d638c6586b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13c848))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x11e88c)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x2102202402803004)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14b866))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xf95eb25a)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1c629c51883) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x12689c)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1722d452895) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1021fc3b86f) (leaf 0x1348b8)) (leaf 0x1e63ac738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 16 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 9 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 20 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1de3a473867)) (.fork (leaf 0x13a2444688b) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1be36c6b8d3)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xe6dc6250)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1da394668ad)) (.fork (leaf 0x1b22844c889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xcd593242)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xba16c0e81b)) (.fork (leaf 0x1622bc56891) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x1025fd260)) (leaf 0x1f636c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1a224446889) (leaf 0x126e46274))) (.fork (.fork (leaf 0xe615429813) (leaf 0x11d80a)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x5a034)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14a864))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xf55e3258)) (leaf 0x1ee37c6c8d7)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1422744c821) (leaf 0x1428d4))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xdbdb035e)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e62dc59893) (leaf 0x15587a))) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x10ce12422)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 15 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 8 3 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(inc h 23 4 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 19 6 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 12 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(prev h 26 4 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d239c72869)) (.fork (leaf 0x15e2444788b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xb5563234)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x15e2b45588b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xeddd4254)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x2023c4778ed)) (.fork (leaf 0x13a26c4681d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xd4da2246)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xde19c27847)) (.fork (leaf 0x3603c0588ae1582a048030) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x10760740c)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1aa2744c895) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xea15422815) (leaf 0x11f88e)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x14620c11803)) (.fork (leaf 0x1de2c45782f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0xfc5f13e0)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x145e84286))) (.fork (.fork (leaf 0x10218428821) (leaf 0xe0dba24c)) (leaf 0x1ba3346584d))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0x17e2ec578ab)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x2b7))) (.fork (.fork (leaf 0x18628c41803) (leaf 0x111e1c268)) (leaf 0x1e63ac71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 17 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 88 [87, 86, 84, 72, 120, 24] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(prev h 24 7 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(prev h 21 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 13 7 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(inc h 27 7 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1922a444809) (leaf 0x11462126a))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x17e2ec5b8b3)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x147e88288))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xe2dbe37a)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13e84c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xc8589310)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x108a0f) (leaf 0xfedf625e)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x11018f) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe214427849) (leaf 0xb8569236)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x2023c460881)) (.fork (leaf 0x1762b45582b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xf05d9256)) (leaf 0x1ea35469895)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f63d479873)) (.fork (leaf 0x1ba2744681d) (leaf 0x141852))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x124898)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0xea1cc2a853)) (.fork (leaf 0x1762d4598a3) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x109e0c264)) (leaf 0x1c237c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 14 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 6 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 22 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 2 3 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 18 3 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(inc h 25 5 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x19a2744888d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1ee3cc738e3)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1722a453889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1298a2)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x122894)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xde19c17827)) (.fork (leaf 0x1822c457891) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x103e00260)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1f63ac7186b)) (.fork (leaf 0x13625449883) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xc157b2f4)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x73066)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x10316d) (leaf 0xf85e925a)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x14e29451883) (leaf 0x14267d284))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xdd5b3364)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17a2e45a895) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10e615428)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 23 7 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 4 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(bitC h 53 0 1 (by decide)),(inc h 20 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 12 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 26 7 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1de3a4738c7)) (.fork (leaf 0x19626c45883) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1b235c6a8d3)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xe65c5250)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1b22644a889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x121812)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1622bc568a9) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x1308b0)) (leaf 0x1f636c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1da3ac5586b)) (.fork (leaf 0x14224446889) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xbd5732e4)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x5602c)) (.fork (leaf 0x1d62bc5582b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xf45e1258)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1822844e899) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xdb5af24a)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xfe1ec3985b) (leaf 0x10c611266)) (leaf 0x1e639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 15 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 3 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 19 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 12 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 61 [63, 57, 45] (by decide)),(inc h 26 3 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1d239c728c9)) (.fork (leaf 0x10e18d) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xb4561234)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x2023f46e8bd)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14785e))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xecdd2254)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x114a27)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x123896)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x20230440841)) (.fork (leaf 0x1622b448831) (leaf 0x151872))) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0x106e06262)) (leaf 0x1c23746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xc4d82302)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x11620c05803)) (.fork (leaf 0x17e2c45782f) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xfbdf025c)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x145683286))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xe05b924c)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0x1622bc568ab)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x2b3))) (.fork (.fork (leaf 0x14624c41803) (leaf 0x11161b268)) (leaf 0x1e63ac718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 17 3 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(inc h 24 6 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 21 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 13 6 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 27 6 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13623c45883) (leaf 0x11562326a))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1ea3946a8c5)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xe45c124e)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1722644b889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xca58d240)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xf61dc3a873) (leaf 0xffdf825e)) (leaf 0x1ba36c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f63b4758cb)) (.fork (leaf 0x12223c46889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xba56d236)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x7)) (.fork (leaf 0x1762bc5588b) (leaf 0x149862))) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0xf25dd256)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xd95ab248)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0xf61cc35863)) (.fork (leaf 0x1e62d4598a3) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10ae0e264)) (leaf 0x116a2b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 14 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 61] (by decide)),(inc h 22 6 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(inc h 18 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 11 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 25 7 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19a2744680d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xb255d2b8)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1d22a452889) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xeadce252)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xd1d9c336)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1622b41882d)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x105603262)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1f63ac6586b)) (.fork (leaf 0x16a2644a893) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xc357f23c)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x2402803004003004)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x160eba296))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x12e8ac)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x143856))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xdf5b724c)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x110619268)) (leaf 0x1d639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 16 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(prev h 9 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 24 3 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 5 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 13 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 27 4 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1de39c63867)) (.fork (leaf 0x15a2744688b) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1d239c728e3)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe75c738c)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1da3945686d)) (.fork (leaf 0x1762744d893) (leaf 0x13666527e))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xce595242)) (leaf 0x2023045e8b1))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1622bc56831) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xe618c29833) (leaf 0x102dfe260)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1a228448889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xbf57723a)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x5d03a)) (.fork (leaf 0x1622b45288d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x12d82a)) (leaf 0x1ee37c6b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1c22844e891) (leaf 0x14167b284))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xdc5b1360)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0x17a2d44e895)) (.fork (leaf 0x1e62ec59893) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1f61ec3585b) (leaf 0x10d613424)) (leaf 0x1e63ac728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 15 6 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 8 5 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(inc h 23 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 4 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 12 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 61 [53, 45, 125] (by decide)),(prev h 26 5 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x139842))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xb6565234)) (leaf 0x17e2f45d8b3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1762b4558a3) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0xee5d53a8)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x2023c4778b1)) (.fork (leaf 0x1422744a88d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xd5da4246)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0xba16c2684b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x1328b4)) (leaf 0x1fa3746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xc6d8623e)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x12222408809)) (.fork (leaf 0x1de2fc578a7) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0xfcdf23e2)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x146685286))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x12781e)) (leaf 0x1da3346288d))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x2bb))) (.fork (.fork (leaf 0x15224444809) (leaf 0x13583a)) (leaf 0x1ca38c628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 1 6 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(prev h 17 6 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(prev h 21 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x374c1108dd48817272415f44098a2e1832201c73d0805101e32c8a090cbd10162a2887c827704ec0e444038e76072211ac15702da077a0edc23507ee076c200c6cb12cd0ffe4ab856513ee158a1fec8f9120225d20cccbe903322faa1fdc95f1256151432e43c9879225921fcc74103910fde4b18235137608c21fac9310dce21e211ac23512c50f3e11083ce80ff01fc245895c87e70eac4b443f183e607b40e3407580ea120c4b243b783fa0eda1f6c10b06390fae289858c87d3079427a854109dd0f96267895287c70bf41f0c3c1074d0f663e387c912e90f161e2891112b90f0e3b683c2879b1ea43d089748797097412f81c6879306d43a983c38ee2077a1dec4d312a50ede0fb81c6874725741e0807d031501564ae8969074e01540c5439981ae03640e8439591ee23941d743938d7a20dc40543918e461c9c0e4438f92ba064c4d4818e836b25943a781b50ea50e364a9838d05b6071c0e58216871b254c16d807101710e2e12d8259038d0e0e11d824103a10e066fa8e0485370a6c6254375853631221b7c29b188d0d9e14d8c4486cb0a6c621422f845e2d721afc22f16b50d761178b5886a708bc5ab434b845e2d52124c249169d0ca61248b4c863709245a5431984922d2218bc249168d09361268b30862b09345974313849a2cb217dc24d16550be61268b2885ef002c59042e985122b3a172c28915990b8e1448aca85c30a2456442d7849e2ab2139c27315390b361398a9a84eb09d4547428b84ea2a32125ca7f0516092c53842c9851629b20edc94f03b502064a78080858b165c27d856a8557078c23b872f08d50a860668954853f31743658c5e853730fc0008c4085271c5c38d8974851f1fdc3fc81c8850b255c2b589d90ad109565528aa704a312044ad424d964a0794593424996862d14088c5190a3625740888966848b2ccc4d18b34845f2d440f48b52845712a44af410d96262c4457489a115d5002e0058b01161d002e147810d05122b441438ac3050a2acc1398aa3048a08bc124824d04a208ac0058e031c0228ca005c00b148108ae1158a4e84a3094452c424d849a299a124c24914ed08be1178a86848b095454a410d85120a1c127827304ea2b945738ad315aa2b3c55f8ac1156a2abc54e8a8f0526092c1228a6f14e229ac52f810d14b90a4e53f8a79018e2552147c289050e093c57d8afd15d22bac1468ae1159e2b045568aa5132a2a9a146caeb15d22b4c4ce8ad485170a2c52d81e114b90a2e1228a5e85132b140f38ac6850f093c1428ab0849f0a1c144824f049609145408a8314f629bc5388a6b14be041c52e428984ea2a42143c273153d0a16142827504aa2a4a142c273154109d65448003151509ce54b81e315310956117824f150908be124822f14e90926126824914c90936128824d14ad094612882551c0237fc5184255801628fa128c22b1499093e117824b14e508be124822f14c50926126824914a90936126824f1bfe37f4517424f801628f2126c22b1495092e117824514c108be124822f14a50926124824b1bfa37ec516424b801628ea124c22b149109161178a51048a09246fc8df7145109260058a36848b08ac522422f845e09146fd8df9145509160058a38845f291c115c94f1485002e4a58a34801300244eb800a844b00244ea800a844300244e9800a841b00244e8800a83d700244e5800a800f00244db800a800b00144c2800683d300144c1800683cf00144c08006800700144bf8006800300044be800283cb00044bd800283c700044bc800283c300044bb800283bf25444a6897083a3253c4a5896e839325344a8896c838f252c4a7896a838724ec00541c1922a002a0dfc8c3001506f636f800683731b7400341b78db2001a0dac6d7000d06ce36a800683571b4c00341898d9a001a0c3c6ad00050616355800283071aa400141818d4e000a0bfc6a3001505f6299800682ef14c400341758a5e001a0b6c52d000d05a6293800682cb1494003416189da000a0adc4e90005056624d800682af12640034155892a001a0a9c493000d05462478006827711a4001413988ca000a09bc461000d04d622f800682671174003413188b2001a08fc457000d047622a80068237114c003411988a2001a08bc44f000d045620b80028227104c001410f881a000a086c40b0005041e204800281f3001c203800481e7001c202800481e3001c201800481df001c200800481db001c1ff800481d7001c1fe800481d3000c1fd800081ab000c1fc80008187000c1fb8000816b000c1fa80008163000c1f98000815f000c1f88000815b0fb4004409d87d60022049c3e9001102461f28008811f0f34004408d87920022045c38b0011022617b8008810f079c002408583ca001203cc1e3000901de0f0800480df06e4004406d823e0012034c11d0009019e08c800480cb045c002406381d20002030c09100090176045800480b702240024059810e001202bc069000101560338000808b016c002403d80b2001201ac057000900ae02a8004805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x11964ab859b095101ae0f1809700fa01aa21ec1e508791156232896888a720cc41a845508a50b16162895687c70f8c4b444cd8956172415543af92a613344f083bc875725a41d789c90755033606680d0880f101c4af409583ce02522ecc3af12d10e9e1d3896887630ec44b4431d863a259a2e8c61512b9173e2fa895a8b7b184c4ae45bb8c1e25722b6c56d12ad0a0e14189648b730004357420d841a23122dac82f12cd16ce41489668b63088448c45af800a1b822d6c82512cd0f9e4168966844b08941f340bd817a254a265c4cb12a5132626489528b4f13344a9459d8cb6257a2ccc65712bd16563aa89648b1b1d444b241c5800207122c5c75312c9160e0f587d281eb079407a453783d214da2bec1e300d503060608952817302e44a940bb8176254a05fc0bf12a513be0f0802c863f0c7c4b34327864e259a192c32512cd0c8e1918966828305044ab405f8006017a09ec13d12ad050e0a1895683770794277418d831a25720c7c18f12b9001e00381ba832306444ae45698ad2255a2b5c56b12ad15962b289568ae7089449c4237846e258a116c22d12c5159e46a8968801300244a04563919a25a22aec65d12bd155e2f8895a8aab235c4b4455391a625a22a3c8cf12d1032e0658954819303244aa43a9875225a22a0c1e308d50fbe32f895e866319644af432b8caa257a189c00907dd0b8e195833112e509d618982e316362c745898b11021a15041718b1b021a2c745808b0515de09d4569822b15a915064a980df15fe2c14577827515a6028c56a42e396020b8a01acd03006a341229ac95f0cae27ec32d413f827e255a299c2010412071a298c0a7014a071a297c9530cd611fc1f2452d972a167c5cb40cf819e2552295c8a90a5321f4509887489d713ac53e42e385c62c2226bc4d71b91149e26b8dc684ab095455444bd897a2ae2292c1ef12c5148e4b286bf0f7a1d3a290cda31b4a14841bf89668a43368c4558da48a3f32c41218cb28a3b2fa43118bea8a37340c3b98d04810b085c04282188a3316ac0b981df0a0f00140e84503984a0b5c61144f797ee2fe45f48beb17ba26d45ea44f38c1a2572278c2b713360b0205bc9530172266405b44ed82160c92258c21f1312086a245c2bd137e0ada20cc96303de0b9c24543e18ede1dac4ba43218e4a1ca417bc3e112d10b961bc812506a90b5e4af868c851b145c2c6428985221dcc4b242338466258a143c5590ab60722127c32112cd09360f08418849315542a681c8848b256c2fc89ef0be908be27c85f0818b1cbc39581c88153222c3f2848c80170914276822f049209cc5a0824d05ca0b5c005824f050e0a245908b23051a031456a8ad316262c445528aa7015212c44a940c5955a2b0417b8ad316222ad4062895485ef2b3c55e8acd15c62bdc5808b0a85af0b5c56e82f7021a2bca172c2f7021a0b9457b8b0d00162c8a276c4d116d509165bf8b7d09da2db41228b6e89db09cc59e832906be0c562688b6884e70c5427682e3161a09cc1728af889db2c7c1718b0116110b8e1398af515e60a3413ac24b15b109ce12582d715bd092e17184ed09e209cc13a84eb049513c612a8aaa89db12f455d44eb92aa29e40298a7a89d330c40038c3289cf31ac0028c6c89bf258c63c820718f50bae4aa8d3705d634e226cc4d91b32227c6cd44d992ae36641b18d9a89af37142338dc289a737941128de685d337b40048dee85cb0b5c57182e9097a0a1c55f42d785ca134c12a82d689a712f455e4255954a256c553825500ea254a268cb5f12be15745b0429f92c6317c62e829f03b2259a0c5c18b12b9133e4ad88e3098b14042f844bf92ba145c3438614897b2ad403f8ab689772c4458984b789c2136c0ef44b5883e132a259c6bd0ead12a6212856c831306ac0c48806893b17dc4ad444992a60b54165844907c9126e446887a8933222c43d43eb87d60722197cd7d065e35fa24bc80d141e203a24ac74d12c9124e2f7895a892316340b2858e891f2fa45f5863d12b5064e0c9895c891b21dc4fe887e875b0eb44b4448b92c60e0c0e88483808e0fda240c96912061fac466446d8fc21f8c0e444698ace255a233c8f512b5119647087d711ad118e33586690cde254c4ab803b01751186268895288bf04240c5445d861a0c2c0e3445b92ca1d4c507875488b30e0c10c44578e9e259222ac4dd09be25d2229c839106a20cc41b81df09ae13644ba44519afa20ec6bf444f8b4e25d2226c88b0dca21da029c05312c5068e5f481a317d50fe63a183f888831b8c0e440358ef61ddc0ef4029907a20fc4ba4025806a0094013802908820342225c7ef0fda0722224c47b12c908c61188962888f2e6c5d840d181a22552222c95f0a72197a221c75712c911064aa82e712c510fe3b489e50ecd10f627b84ee887336b41068dae81a7034c4aa44378ce2257a219c1df0d721d5a066c955132e0332207c2bb138a0ada03fc07f12a9020e66a8cea8103350c0f58d44807b373c2194029804e00940148035081e0a8401e801d00320044006895500fe265c0418080870f0bf41d341dd938e0eba0edc61712b9020e0ed8083070e077221ac96306f208c2206c40d1bb110ce2068dd6886320d44198974882f20ac4b344158a8a24ac43e441389fa077a208c5c709dd103e4aa82e712c510264868408881b)) (q (ReplayFast.packedGroup 6 0x1bde6be884b1afd059e5ca8167172d1bd628683e702fa164a127c967049e26ec19246f39abe35c208dc28d0a2e046a376cb950b562e5a370cbbf178d142e4ae850b0b2605dc0ed46df92ba142c2e881770b2505460a881de8dbb03644aa46db8fee1acc2dc46d9840a07fc0e3409580f6025227ac4f503911b5e5ca85a5172d1b5648183c712cd1b4e28b88a9051a046e08d85928da31afc27f8839100d143e4ae861d0a1d1b3e03a847f01711b3667d8d108d970b9c4aa46c1989a073c6274665809e19920ebc1d703891aee2b281310ad51ae6443889112e91abe454828c8d5b358c6ba8d848d570b9c278428985120742354c655097a10343028315007a0d7a30fc61f03bd0af615e89c105711a9e23b85408b7b187c24385bc883b1074126443392ca0f241e1847d08651a961e181df0d721652351c88b0faa1a22350c9650d7e23cc22b436b86d60d5234fc9530f7610ac4a9847f0cee132a0dcc96503be0f0c23e85948367077c0dc81b3100d05562ab815509391a2633a8688888b25944798522814319a4222409f813e02840e341cf8d86073c4b2469d86b600ec10b469b8392152c126469989fe212c403450f8a1e174234bc6690a72198234ac957010a057c0a0454f884209322a5c54f0a960722349c129038d15864a984530cea10941d7453f8a8614fc0e4455f8abe1584404469188460932184c7fb12d20c243f889668caf259423b88f30cad1a3629f843c8caf259435f86568d13204440786bb0cf313fc0ef41b7901e06dc4044675906e20e40ef430386060bf4339c8e30a8d094612889528cdf151444688808ccb00bc050812309dd197e0bd8179038d19761838305038d058e09e89ab027d057e0af816303a1196e4b488e10fbe151a32cc7e70fd207220c1c183030e16b232bc9650f4e115a305c95f0a7219a42ae460792be153c256832a8183254c06089930175180e6ae8d728c0335746b743679aa634bc1b345ff9a12346a2fec31919f117ee66f8cf88bf3337c67945f7996e33322facc8d194113a66468ca689bf13a426f45f397de300a2f7cbef1811178e5e18bd88bb72f0c5ef42f985f22ec2016c02d171914665b98b8c8a0700b45c344e796e62e1a26cc4d30c023472269c3650bfe342a1b2c3190bfa33d218cc3190bf6338218cc2cd0bf2333a166c2cd0a0632e2166c29f09ce328a14fc29f059a0c641b28c54853f0a7c64742cd89a60b342fb8c1a89a713442fa8c0489a30d2c2f98bf086970c5c2f78bda862f0c5c2f18bc4862f0be42ed8bb285f30bc42688b9c85e300b41a58b88805b0c5c17c8b74801b003c00681e1009a0fc401642ef85de0bc2208c5a502e2146217ac54b0fb6079428984f908210bce17a82f28497092c305428b84962c1414584d916310c5e125831709a62c1a26bc60309ad10e621c86068cab180c30346539af6362a327cd791b15192e6bd8d888c8f35e46c446459ab235a2321cd591acd18ce693836e8c63340468b462f99fe345a316cd011a2918ae67f8d148c533354676462799ae33aa312ccad198518866578cc28c3732bc662461786ba326214dcc0f05351856608829a8c272f9c5fd461197ce2ff2307cbbb17a1002e0058ba88c1b002c5d3460b960a0c5a125c60b04962b6a305cad715e10ba66ee82e886bf376c17443299bba378218acddb1bc109ce1398b90859309cc5c7400b84e6002c5c9427585922dda139c60b062a0d7c194827504e62cfa305c2c916f518261648b7885d3377c174440d9ba2103226bcdc109ad181e6df84d68a4f36f429346059b76149a21ccd970871180e6ca843889d7364c27544bd9b2213aa1bacd8f09790dbe69a837485d734cc1b740819a6202041758d3c810302046a446019a0e17fe67885fd99ba17ee66585f9996a140e64f84e7853e322a1aecc5b06b90d4e62c83528637315c18d44df98a60c6214fc36509be139c628829f18c1139e2738c6e89bf137c63e429b98420a6a17dcc1f05f50b8660e82e089d3306416643658bee0d942748c170a06309a274c4e9186917de60085f597da17ce5eb85ef9782178e5d785db973213465c2834b85f22dc218bcb1705150be626c84d106960c5c59b8b1505f113462688b6289b32c0c269cad715d909565358254870329a412a42e987020ba42698dea85d30ba46f94381870213642698de889b30ba46f84439887236ac26c8da0887310e46da44eb89d636a426c8d9e89d710e46d944bd897a369c26c8d9c897b10e46d8437586ea0bac6a04375810235321b7c36f05d634fa1b7c0811a950d9e1b382eb1a750d9e0408d4686bb0d741b3829f18d10d9e2738c7686bb137c642435386a60d7414f8c6686bb139c63a435389be320a18dc31b06a60a7c632435389ce31ca18dc4df19010c6618c831b053e318a18dc4e718e10c6626f8c7e85370a6c18c8503185d0c662748c3c85f70dd417d850318590bee2748c3a85c30dbc170850318550b862748c38859b0d9c166850318510b362748c3685930b241ae827516760c6a164c4d116cd0a2e145835306320bec59c428b89a22d9212ac2e1097a0954166828b059213aa282c50512b510b6216803f12a50c0e18187dd12cd11c669682d51a550bbe4aa82ef12c5113e3b7876b089e0f0a235c1e308e211aa259c9650efa12ca254c87d06fe258a224c2d30891) (q (ReplayFast.packedGroup 6 0x2854414481581aa20523fec0b5015e1bc43fe47f981861fe204ac02101291bd637a89668fcb1eec42b46db81aa20f2276c725106905ce1e08172827703dc09d402f813200ba19ac6e50db50bfe4b383c109d9080610082fe83db0c140f6432f9afa35fc19783348ecb1d944b245198c121462067c95500f6033a2e1c5c30fc91cce399895c90d71bc437781c88aab240c2aa486391ca154a430c9070aa5217e2e5854690b725a422e83a890af11fc427c6bf11e61d6217fc2ff0389213669182ea909722a4248404f809e13ba424c1c9049214442e08840817f254c01880be908f19740e2442b885610b410b48458cea13fc405484392ae107c3c1484189f206ea41fc4fb03bd20f605a87230d92205241dc8f10ae520d647285c50f711fde4ad87f70aad1f9623b87e484570b9c16140a3814608ac4a9482f88da1232416c4710c8520ae277842d07fd20a64af86870de2154440e482785e20be42238167170120961ad874d0fb90a5614a851b12c9034e4aa80cf131e034a410cd0d103f1df468f8080903b1d54195481b81c2255240cc95307ca2764230424b8b36092a3aac5d50ba607220bec17d03bd0a5668182951a091c565898b1101c22552329cd5b1abe35dc3298655081a1c5401e86050eaa12f240bc8ed0ae5205623686b70b7117fe2ff83668e7735846bb86531ab61954301840d1b0e12f439d48038dde0a1a220c6e90881200625684ab08951ffe3d5879e8943257c19589e70ab911ce25084730b861f9205ec0bd12a51ff6454824910e91fee280888d10111fe61c886a68fef28042494207840e258a3fac95d17a614743f9cbdd17e51ab63bd86ac8e0b01640af431d8e0a259204ac399012901e618e807906491fc645188ad07c11026204895c8fcf1cd439c81c88fcb1ce4244854083db09640e581ed03890b8e018821681b7036c06e82e3073113de5fc84f717a62f7229dc53b083e093219ac33512e510065f4828d17d507660ec84008fbb086c4dc82188faf030404bc0970132071a3e9c77b1ac51e864ab81290f411f4633688970ae51f3e23d81de8f9b0cdc41d89668f9712b425581c88f8b03244cc80ca8f4b257c25687a48f8719a42ab47c18a0a201a3dec11101e91ee648388d88f4b02d405787a512bd1ede02884348b67259c2da89f30b651ece02380cc8f5f19ac4ad42518cd611fc265407580ea09423d0c95706b61e82303c60712bd1e96334853f0b311e8e2e588e511b11e8601d813e88b307c422c416982d216423c8c6c90b711b7647188d8895f129c25786dd0f2106364ae8191132e06323cac66b12b51e4e16d869c8f23254c01b82db017d1e364af85cb0cd214d2267c4cf12bd06160c2895a8c0f1a1c30347898fae240c46c46d58fae1b5236ec4a70dba254a267c6870c15050e2828142830b172c267413b81fa04a407a4059854201640644115822a061409d46d59206100c46c417392d21b5439b855280bb02e402e80ba82e32e545cb817102e60742032c13f00ca05023c3c1cd043d1e1606d80dd12e51e0e4ab8501111a15920ecc1d912c51e0616b868703211c6604d895304560fba381c9650e061632354c95f094e24b429a4381870235dc32987550d5118ce1c086a889af0e0426b447188e218ca1b3c71908e20d9a1bac38106e9020623880808c13148430444df8d82137a14fc5210d82095414f8ca686371b0418d44d18a4209542688c0886a71b041a946178d82185a164c521059109d62908274805b0954290802c84e71484139431984aa1b04290831919e50d2e290825506950d9612a86c10a420d92166c2550a421b041668ccc8a07095429085028eff095429084d118050be6290825505f10bc6290825505e10436290825502190c5e2908255062e2f7a307c00b0c1d17f629086c104aa17f232ac3810ca910e61c0843889d70e0427544bd870212f2322c7190c89190e38c864285d711c4175436f88e234a41b7477d8e3235523bdc7191aad1dce24f84a303911da624f84a3051d1d9e08581908ec713dc5de8bc68c73220c444897488cb255c23284250b361d8a146c63b0c72077a0c1c5d30baa1a1c4b38517030607242a58113051902f605f898701791d962c68a0b0b1515b64ab856d0ec727b423447058f561c123b0c241006e08723afc4a910fa1d6e454896680eb01d44ad41f583ea07ec0e3475792d2175c48385628eab36146c384511ada35c23a9c957083e19dc2b2475184aa148417884470a591d3e10c874d847a08fc4b9474b8706074c11b474992c632fc28f47439976147a3a0c40d0e77181401e87148e6716ec50084f28e630f744b4892b12bd1c7e41d833912cd1c76445887e8e2719a44ad460d8d6e2022005c5210c1a1c745c0871b0e26002a38ec2c900151c6e0b38b6c8e33353c1848d508a432ccc2828b34870314844b142558e32095421683808e33255c1c0804104a91c5e16e89528e2b378c174471384ea09ca352c6a512c91c461b983548e1b14b45b7470b909621240ef47099626037c58844fb89f60f9a2dec5bd12b900be026802e8e0f24a43ef88d8805f00bc27746c392ca1b0c382c47f08ad1c0e4f0844282db155c0b685ce838b07540e242dd85ba1f044b244fb835616b2145c9570b2e13ec16289dd0ad9092e2cb81de821b092c086828a8dfb32ec37dcc911949) (ReplayFast.packedGroup 6 0x20612b894111fa020217dc25711fa250417d429b84ae253414d4653929a194a3a8c94d070119fe4a088fd0ea117de12b85f6853f250447e867f053d134647e894109a118a612b86288107095c041402d91fa00b218cc25711fa250433f8318869723f44a0834a86cb095c4a088fd0cfe0d92166c8fd04ae2504166450391fa140a3bfc8fd12821dfa17cc8fd12820be2178c8fd05e1043647e810c888f25042234317928223f418b400b9282002c5dc8bd08bfb095c4a088fd0cfe17f2206c94d081900f64a6803c9327095c668498f92822eda4c6c9411769262612b8cd293030394163442f885e260410f442f8f7610bc26546a18f761a8248cc21f05ba1a7448c821a930f11fc3358979023e132a4bcc66b0a5e25e41d7413f87de21c42ce406f828601bc09f44ef92ce109c21081df089613ea021c04309dd26164b483b113660ea24c1c95505ce0ada2a7c66b0aa2171c46f87730842153c26a89550996014c06f82e7013603320b6c16d07910ae615c899f0581260616e891892ff06d411a497d92ce143441c83e692f71384264461f913a14d230ec61d0c3d032e03d80ca92f3246c4bbc2dd042d25c601980a7001925be019804a92db14c415b496b925e129c330469d85a61a72405c94104ae23f464e82cc8e83253421c874082c3231c0f3870a82b7056c0b088088f8314144058a210f812586446854510ed17be2f782e092b30d8c43b485f92d2238c42f4951937a08524a7c6bf11a903f607e80f781ee03d24a6c94d12ce372c4878dcc929b372c1bf8dcc84af331c12b8cc70e52332212bc96504ae3322307c941176e183a27bcbe309ed1ede3db89629127224c20a494b87ca276c1de494981461b2c20746238c4606844ae42358bd614bc265811f0469251e1ee859889eb107c27a49458aae08d42e7494392ca1c843d5858a92832eac44e8bac8ec725745ea8be10ec523b64b284f10582254c16a88ec927f0b4c482493d844e087a01cc03904821f7249dc03908b124e63e98d74926f246c10b4935879a110a171c2db05c514ae2a8852a906f20dc408469382561a4a499c5f309bd246e216804112ad246602084ca922f23f4296895702e21c54413491597d206745f547f383422ef45f58bc70fe5244e4a9807305b602f2488c2e701360aea482c2e701360afa2dcc1c90fce16e247fc261056d08b64b18379040608b246bc8d711fb2b4c0518ad491ef2f245ee88c4913b22744af48f5878e32a2478c9650f7623b623f849491d323a42d980f312ce03bc33a48eb8dca1bac0e448e98d8e259a46fc5c70b92072246ec965092a28642c648d79602043246ac9650f4e110a469c87d142a21ea443c8a90faa21ea20bc6ef0cdd06ee2ac81ba87cf105c50883e68d8304b409783ca85a304ac09483ca858f0b1c1684633894a153a290c95f0cd614d2269c95f0b9614d21aec2e117e6301a12ac96508fe1ee2040c67f01021484360825509a63482170c67f05c10bee33f835c853719fc3088be305362fdc30b8c0b0c4a0bec04183c70c5632a44168cbf0c8e334c443863289bf19fc26f48d18cfe0bea30ac67f0c29233e33f829a859b19fc16647b992ca239422b404b814e012c2774225876a0892356c7370f71189e6488cab0e92186c669862719ce18ac67d882d1a22191c42686ad0c651d266558748919b1f8c42046e197ee13dc28e86e0918f1f3438f81d0851b0a344ad450b92ba142c4f286de8b6f2e542db8b96918b2fd45de85e29187356c6af417d8d7605f42b540a18b7e257c34384cf13d202823e7c8e10f111a9607780f30d4916be3e7896483130f0c0ef870b0d7a06242d747cf8f9e0f223bec9650eda1df23f4c061031d10f63f4843c918301ec069446b890a11aa119c963046e263c11948bf8cc61a142ae48bd910a228c44048bb92c60df4028822c916f22dc4b348b983660cec43e48b786fa0fb245ac9690e7e158a1b1c363111a255a33fcc150352304a139c67f04e622cc5c5427384e62e8a459cb95172e26c45c048b192b6238c2ab48ab8946153a2e6c807143e2022250c55109410e1e2df85cb0b9a25744b483c104a60f6c1c348a792ae19a43c143ed92ce0f041f6489f8dce1f54454888b110100be095802e816f254c16d803b016d22762e6895a912f258c02882e7045911d623a8540912321fc4fc8874910f339c6c28cfb1aea344442687d290e72dbc28c8957173e2e840b38b8109cd208e6b588231ad921b62c582d490af0b9c36c840e8ef707bc3bd435786ae0daa424c51b1a19165e4ab859709fa15aa029c05312a916b64b38517115216b2423c24d00811df635e870285a30b444b9477b85960b023a2c7451011184e47485b08c23184c3088be917d62f845ea89b517a5169e4ad88e302a9054e2d381530995101e203833107ba25a2322c8f312b5190e051859888e311c4322436f86de191218dc36f0c850b86170831a85930b245d1467f84e62e92322c77b0c8913663bd8d6486cf02046848d2086bb0d9c36082550a4213621a9c3530d820d7464d467b86a6325a1e3c35319290206040877c85d7349417541b38366259c454437f92220f1c4ae41b386fe258a0d4c1b312b619fc0d489528367255c33d895a826f256c4ab8501113e05542b5849d026e05dc0d9484581da211241ec46d109120d600a88469053)))) (q (q (ReplayFast.packedGroup 6 0x1dc43b2443785a6085a215c6bd1025105e3e2895487d31b9c44043958576103c4364027804e0dcc4b1434192b623cc262428597d2188c5f5404d8a260fa2013c02712ae01344af834506820d1c19d8285086e128c4b3895b05ea0e444ab853d12b611fc23488f30f0625742ea826508550d263458008866b0b743dd893d09f50a161a3804d068a257c01384a712c625244ab80a312aa0b9c27d87250ce215140b288e108ca056a026c02712ae01344ad867712be24ac2a285cb0b3109161b2851b0bfd05964ab853d111a165a026c02712ae0134338895e809b0cec4ad802712ae0d1c29e804d05ba10ac3c1404d804e255c4ad847f009a11a44ae404d804e255c29e834112b611fc0b2889d048a105c4b4834706920d144d981790c3e21444aa82c504ee0f0c4b1828504c2094c12e83cb02da14c402685ed10550a164ad847f07620ae4233826510da0cd42ab4165804e255c29e895b06760d1c0b282dd08561e0a0b2c027072a256c23f896903660a14130825302c90a16013839512d20d0419d8347068a0e9c1d483c508ce0a1219ac7270e4611fc27a84cb09e20b9c4aa428592ae14f44b3895b08fe223428087d50f060a1424988e9085610b412582d302ae0cd22ecc63712e90e564ad847f004e255c234802712b60d1c19d834512ba0f8c4b4834107820e5413085d9138e175237ec95f0dbf237c29045d592ae14f423f888d0b2e11943c183c310da10aa161c5d505851a8647d897482cb259c4ab853d111a11943ea845b0786259c4ab883909fa0f9c0b282848d13257c49785450b3111a6234895a8c7f1f54337446991e614043fb4417882e257a13bc9570b361094234426584ca09dc4c24417804e255c3388545125e06cc4ad847f11e61404421855711be1f8420b45a5913a16620decb810379163e08f83e4804f009c4af447589f6103c12a4027804e24ac1a0833b068e0d241a289630e221c944b387cf004e172c4ad422f88fe0236479822e804f009c4b4808d08ea257c1a4834506820d1c19d89630e22259c1308253094e255417382bb05ba256c2a7c47f11e60bd42a6c4570a231adc3b94489993a258c644851f0df911d64b1808d004e0d1c1a2809d12bd0236046895e88c3153428888cc86af1eac26542c3891211d2046c08d12d2258c1ab825304c2009c19d8347068a256c23f88f30cd604fc48c82450aae089c16188c305ba0aea1abc345068e258c01383570e420adc173895486af0d1c1a28963011a009c4ad847f11e619ac122855705860adc1738954858719ac479847f068e0d0419d83450aa20d2438889670f5624bc44f88c2837b140c230408d92be258c4b481bd04c2094c0468027068e0d1425184a712aa0b9c15d82dd12b611fc479813111bd06f60468027068e0d144b1895f013b129c4c1408d92d2163c046825304c2258c1a3895b027e06cc4b387d512fa23cc3be80270676257c34e847f0b7e19ac4bc895d123208a411384b7019902362c7895b113a0d041a283a9074e258c046895f12ce1f541a08349068a0d1c1ab809d08fe009c19d85bf0b8e17240de895d05861eec35f88eb0f22153a161c66b08fe1a744bc89190452089c4aa80cd13020b0a2c7c37312c513ee16e87ab057506f639082b705ce255209fc47f0d41009e051802712be04fc49585510f5e166209fc95512be029c04d81bd004e028c1a0833b068e0d240d9896904a609841e584fb0aa2256c23f88f30cd625043be813f0aae25143438505026604644ae859102f21ef227dc37912c513ce31181d08983257c4958520837b06f44ad80270146257c495866b0aa216620dec02712b623cc23f80a306820d1c1a2895f0a4219ac497885110ce04fc122855712aa1a1c04d82b912ba0b744c2823504ee1af424a81bd102112fe39287ce82a31b7c25f84fb02a213ca230c4470e1a209a07dcc9d12c6324c6528742804f009c4af40f781f603da0bbc6bd106d05a64be815b8efa16ba098c6b708ad009e01385cb12b502462d285ab03bd01be0bb8168804f009c479895a804f257c230834506920d1c1a080a312d2009c130815b12ce1f5444e83a9074e023404e833b036615444ad847f0cd6171c1c88721078a25f4474895501360ae416e8091099614bc098841f0842041c08781df1232211c0ab89170926141403741318262106c31f84ca88c30de44b1415b86e6258a013c02708fe256a08ecbe917e5009e4af80270f76222c35f815b08ae1d644ad85c9070e23ac4b386db0faa1dc446f82870d1222ac20d811d0e1d009e4af8969113a028c1a0833b068e0d241a281b30d3a256c33585c90b8e25e42c782dd0f561efc2608217004e25344b387d508c2255415c825307961df44be83e7022203d428287c10926125c35b815710aa237c34d843b03bd25de35b88de929b0dcc4b1458f8b7e25741a3833b014625e4335889d068a06cc4c384cb1236085c14e82cb10da0f8c0da815912ce077c3ea897c88c3257c2a8894108a6249434583308263252c23081170262163a4a5c1190266163a4a0c3af12360cd64a5897707c9010e39286c9066900960128042863b1adc18e46058c0a00f248bc08b058e25cc04482c091fb0ddc3a648c38d3a132c4bf891b0596085a313c941122d095e12b894d0c4d0e064a684d911860e02413c94111fa209a39dc94d0e75) (ReplayFast.packedGroup 6 0x1064b1808912ae010401d8149029a053c0a5895f0aa2259c14d8957007615440d9892f133e21d44d38141040e02cc055821b044e0a8214dc2d303de269c1ee891112a901064ad804112ce1b6c4af895312c607bc64e81b30aa221d449782f50ee60a6a020c963193a01044ad45258d0e16fc33043498316016c0c8416992120d22020c20712a6257c4b3852512be15444b38957036624bc3ce878b02d209441658041134d149614d80a312aa0b9c1c4854f08170b5420584fa853734644af8967015a36e44a984510a3e32246b5851b12ae06cc6c68525043e089c2b889870b760f741608d5b04a6336467783dd16de09d4139898f11ae21cc4c68bcd0c1e2ef45e38bff053516ee0d9895f12a619ac2a8808912ce267c3af897911120cc44b3868b0b02114c1f345718cd615444ae86870b7e0fba292c2d5059605a2044c95f12ae06cc2a880890ae225a449585248ae3258c044895f0ae224bc16983dd03de24444aa457192ae259c4af8551133e022401d81b30f9e211a217c6870b7e0caa044c95f12ce10bc4b387d5011110be4b489031256115219ac42f043502264b1895f01120cd41ee8953094e07bc051895505ce13ec1c489670a9e256a19ac95312be02244aa84a705ce07bc051855112ce267c2b882d508160cd22b8c95f12a6022425381ef12ce028c4aa82e70712153c4ad448999de33ea1c4c253132906064cb88f68113258c0d98d8d16de257c1c48bff0b76060449583dd12ae235c439898d1b7202244ad42e1903e3434166ccef19ed02260448cd91a3207bc28f896708a2322413a82730c1e263c5e68b8111ae139c4a98d6b0a3616b40b482d5043e261c11d86b3193a111c5e48cef1ab60a6a0b4c95304a214bc08f8168811307bc12982cb057202220c0c1ef12ce257c2a881b3133e21d43af82cd0d9206044ad88831112254c2a8896708fe19ac4bc88f306621a2c342845307c216d43ac88fb05c10b364af85510ebe06cc4b3899f0b7634640f78389059a256a170c7b50c710b36444855110ea147c4be8c8916de09d4139860f131e2ba446b8873131a2f343088bff119e185c5c084e712a6259c28d89571b1a02b433586df12f214846dc83311602043c503868b0d0a189c1288c9d17aa1d8c22988f705aa1ed43128c0b07ce301c10f863911a215c4170898711f60f1c5cb8c91091223a46778749132612ec5de8319131233a416685ff0c5218b467d8ce51a2217f44268d0d06de207c26c873a8b7706cc4a9895f0aa2259c49787fd10ea1bbc36f895a8923041c248416991e605a22d6c8f30ef9134626882e084a309444a9438992be259c0d987d502a1060e2df867882a3259c2a8895d0d0e1b4c35785ad0a2e24344a981510712174c0c18755090e11ec3b98875020e16ec320815707790ace44586bf10110a9e15982a6934f06cc43a899f040e085a41bcce519de33da2ecccef19f514962928837086d123e5f48beb091e176227ac8eb09ea07223f2c3c30fc926963b885949347111c2ed477b977a1dfa044c1ef04a60b2c3bd8089043d2686129877a933f0d8c3ea88b88fdb1bbc36d45ad92ce243436487ed0b59246648c8846933b21cc4c64941997a264a48cc88b0ab2156c47589188d4f118c2ae409f8146250404f86a705ae042403f81790315266e3da852e933312ac4354997868e2fca12ac2d5059609524cac2cb057d1fce22380050fe605c24c5cb1301c62c4241fc6f10dde20f23a8cd610ea117ce3358773128d039e4b3850f107d039658880e501cd16762f9859c8cf319ac43f85f393fe0fba0a8c95d12ce1544343851702a10d1e28e8bd482b30d1c0ac87e489e717cc26f419d97d22fac0ce84f2858f19e424b41a3836203220ccc1ef0332068c4c382c693032f545f988c5130210020d0cbe917d610040d0819d0a0d261e5f48beb034206741c1482b89b235d2152c2b1054a10dc10b891b099517ce29385f2870b17041c2462795d22dbc4158447000a189a4c1cc8912c6327428f851293031bb4223458f8b1e132a4a6c09b12a92506051832a927b24ac0d987df0a52154248cc46d0f5d245e0f481d0919b302c46848c39afa231c6bf487f8b7e19ac2ce4437807610da43dc6ef0f3a20a242acb9f1319088e1118216908f21e45108874849311b4124887c906f0d8c3ef887c90572ba44a98b6f12ae111c41386d709751e1e11d87868fef10445cb47cf840e10da3e2ccbb1325088e11182148f7b139c2234257878e0b8412b47af90f627fc43f45d591161f542ea89ff10f51e8e2238bc8858f0b1c10f4527888e178a1bac36310f100f61ba852700791e7e31c887c8e87324c65243eb84920faa38eccbb1326338a07dc0fb13251bd633584d28d672e545cb817103ce0242250c687094105460a889668d47301c1704637888e2f245ee45f786c6234a073c0e712e517563ea871c854f0a9c10b442d8912264a10fc21f131608721c4c6f5107d05866be81611afd0bbe177837312c50e1628a8840835f06bc150434791e61a8a006c03100190cee16b832a85df257c177892f0aa2259c44f895f068e009c4a9869d067610dc2a88957085a229c4ad42f38f4e1b9c3cf42ef804e254c4aa8347068a258c48882d2815b1fac49589030f450226056808b044e02241c282ef05e60e22289c5f50bed13d63598790898b)) (q (ReplayFast.packedGroup 6 0x35b46ad8d7d0a6214ac6778bff081a03440ba895a81a30344223895b0dae1bb4111416d925636e44ff82e71342336468c81ef0a3e0db41bd89531912146c0d98d8d02da254c34381990146060c4ad419985ce26840f7852b02ea256a0b6c95d17aa1d8c0cc864505ee13bc3be8cef17fe23341e38621010618ac0b6829d043e08ec64e86b31952111c5de8cbf11ee178c25b86a3126633ec64884e9130634443e285f9109a20dc2ff836f08e905b64a982e7134219143be81ef06fa14ac4ad847f0cd6115c04686b70ee60944297811f0b5e05b4324849111bd088e479815a82eb1a1c479847f013215340c140c9812624bc4af409392c6257c04781b304aa024c2a88529108e1f8c10386e711d6256c23b809f92aa05d4488409392c60954169895f12ae00ec0d9804103de088c10f83630aa2089c114887d108e0c243f087e3038a027c12a82d312ae07bc10f822712be15440d9808f12b6024c4a682ba813f256c1a2895d07821e74378886b11be0aac04f80c8868b05044aa425592a609544af838084ab254c1a2895f0fbe06cc047895712c61544423887d12b619ac23f85cb116220142de84d3014609521c0c95b08fe19ac04681b30aa214a442387e10dd61dcc37e4345868a2552046c95b0b8e02321a2c96312be32245b788d70a32254c28d81b300823634047827504e6002c4ab837b06fa0db428f82e717021544273884708aa2f343088bff081a256c2de82a31a3226844ae8bd50ec62c0466c8199119a189c1e388f70c421a8c0418c910e9212dc3168bbd0bc624cc27487c519c61764688884d08e236e46778cf71a1a207c1c0408f868a023a02fcd5b0c01011e023805e855f33f468841878b961da4260408f811e257c2a883dd0366061c4a989c9111614a442383f50fc6081c475896312b623cc23b8955120a0b3c29142a582f61222151c5bf0941061e0d9895b0aa2222c1ee852910f2061c3f186eb11be17ca14bc7a711aa05be4f18594811f257c2a8895b12ae023c4a9895f12c60b4c01d81b307ba07bc14b8223043e0d8c10d822910f2061c3f18955013605043ce86f110d6237c26680c980fe0322049c847013220fc37787cb0b85001e0b78006811f257c02082a512b615444ab82af0546087c33580a307ba1664203889d0b9616fc16b895d07820abc4e483d30126258c19a823b12aa029405384a90a62197408483ab0316023c03d874d032a1062254c95d0a6204240c6448992ba06c41d1437597aa25744c087f311890a966448bff16de09d4139800b12ae01044af859d12b62ef45e58611081a2f545f0847f0cd6257428d81b31b1a024c1ee8963193a0df41b6851f03de0a5c0cc8b810c4a102c5fb8551171623344aa8b01078e043465484e7197e115426f8bc717ba2fcc3518c91194a1f14264862d0912154433584a7054a16f41ba44899a320e240a08cd90c4e338c24485e31a2224cc426898308e217046dc88e50b96134c3b487b90aae201425445c19a22213466c85fb1a1a207c26c873b0bfe33bc2fc45bd894e1bc437786fc8b7703c407585ae8b3b257c1ee895b0b7e1282161c49f05850a5e0f78227052e087a2bec7f7172915c6483870681232e540488b968a9f1364329453785ce122e1e5848a8a570b5428484fa8a2b13fc29b425583de095223acd0d103e13643a8425584aa11d4284c227043d071612e81c489eb25942f2897e88171eac2054353919e0d4a277c6150c2d10364678616865310341944315881a0c5226fc9890c5113264c48ce8896f262467342c98592263a139c273131d118660688d088ab2e844c642358bca08d204ec0a3013910be217895e884f21fc4af41838306257a20ec4a712910fae078884487cf1bbc4144385816a205219dc0af0ff10cd60088834812b007c04a43018fb60e1214dc59d12bd02662e08460801b0264006413f827e259213cc6e90c65095e1f3896684370d8c45c40a18142257a09dc301027507ee2e987db0a2a1a320ddc383018e0fda0d7c77b09bd05d6167844482b3112c27a40c986760322020c9670faa01020a8c9550f0a06bc4b940e98aa210ba068cbd50ec623dc6058c0711a2095a021c95501b21eca020c95b0086257c02081b301a2259a073c43b083903462ea88f311d613e4159404392b6257c074892f00821cc40d989670086258c068847712aa026c17380e70baa111410382ba81d3259c4af80410a55010e4b4892b008607ec24040e784a60b3c15e40d18082257c0ac81b312ce254c24f84a3089613d42ac85290ca205d449589690c9a129c39881e501d225544f380a30f76258c173895b08fe034414d80cd04f21a940dd8427043503464a9847f036605d43dd896712ba0544486851513221ccc2de807f09de0344073421b843606e213cc85702f6094c42b82bd00fa09e42be429b8366014c4c883ea81a325ec068421b8dfe1be43d741bb92a6132435284b681c7011c07182a082eb259c28483e702ea06ea0acc04112be259c0ac895a83f7177c143852882b3254c3dd82510a5e109c0ac404192ce1f5402041f583521662020c95f12ce01044b4890312561152059c1fb01650236046895a829f05e40bd81f4829b1efc40b414b824604840e341498efe137a0a0c1ef05a624fc4e4891081971b6c14340b3824625ba055c33512a502264aa881b0195) (q (ReplayFast.packedGroup 6 0x16c09681d102d6057227ec95b0cd2012c1a0847709fa1e9423644fd92b619a41a0847f12a625540a04497911a054e4ad88f30a02202435b81b7092e2554334804b07b616840a986bb02fa25740aa847d036222742e385c911be124c3a9828d12a616a40a08967115214aa209c6bb082511ee35b855e842322343ea821088d3020c315414d913205321dfc2d307960d7a172c1d3047608e2132c125045b057c0ae4229805e071a109c6690a0215aa108c4fd1072125a0fdc72111ce1dbc4a741c5877e0bb4189417f8fb208a20a9c95b08d21404479847d092e06dc0be412f8b3615a2025c04b125625a2025c92f1256255417382030a6e04bc185830d0a62154c15d86c10796012c10987b6825f080c29b812f10de054c4aa814082a707140a982030a6e0de4360835512aa0b9c02880a3057608441fb415392a6080c29b886f04c215140a989e10b4205fc338846882ff05fc4ae415392a619c4101853704a609842a2822d0b4219140a941c592ce254c2a286db0b42170a0a9c16502b504be4288867025e259c4aa85370b5a254c338820305ce0adc05182b905ba15140e2853712aa16b44a9820305720b7417382b7014604bc4b3815312a619c42338747130a132c4ae841f03f60e420a9c6710a8a054c20f817507210716116826505ce01440e2426592ba261413284670efa16ec209422d92a615b4172835a838b259c48689530ce2247c42e892508f616d40ec822c82a7254c0a984130ada1682097c9550a6e16b44a9820305ce0adc051812f038a154c159895d0d0e060c4ad417f82fe170a2ecc6b70ff505fe1c286db02fd174e0e981d08b87256c23f86690682210c46f44138cea203c0bb84128a9b05f4407452b90d618fa21fc8e50a5508c64b485d710c104be118812f12d21c9432d85cb12b508c6097892b12d101260248230886722343ef880884d314c415f41c192d2172c431412f840604ba0cac1950e9904be4ad81cf025e0c2447987fa837f172c25f412f87b604ba0d5c4ab0b8505fe0ec88b682df10cc1e1816e825f256c33481cf06f222344798501100e202450f85450b42153435d83c303561c84097889d119616fc134895d0b1a05fc17f41ab839e22344ad850111e6201c4048a1f12ce151433485a10a9a1aec1e181ab02ea11fc3a9834107220e1c2c641ab92a605044aa417f88fa1c2a097c7210ad606fc35d895b11e6055424e817d0e1607040bf81ab05fe257421f87c907b20f34490883a825b04bc09645c192ba06c40c545af8d0615722b6c425075e04cc2b6447b8ac2114c23d88188b5b080c35543a991e61b0a134c27d04d20ea20c5c95d0782042c0c545a992ba0f043b345a38cd2237c2cc45a186b60b922cec51910aa14b22cac95501ae23022a9c2e712d9153607880f909fa05f4403412d825a071a188cbbd178e0c444ad453787ba24ac4b4452b8aa6289c2a344f991e613e423f866b0be114a64aa80d7019d148e33584a70b3114265f98460898b0d8c3ea87ae81a30f1c068422f92a6128c11744a180760b4c05d4499942e23c2248ccbf09bd1226499851d12b511d63cc8797065511c641f884683c7009c0f18952861f1a1c0d4830f13d21572223c2d3057111163b98182881f23ac24c43ab878616a41f041ff8d0e15441d540098f92242c3478008838b07fc0e243298ee61482174c32905d10fd6373892f10f10eae335896a873f22742e583a68703119c472898481cb0394589437591e60dd21a3c5ef068e13421bac47d09890db668682ea86bf026c11543458cf632a20bdcd0f05d501ae0bd806a844b069c11241db93ca076a18ac53104550bbe23d89a480830bbc02043118bb60602187c1a901190ace0bc83e2855705ec1f1429d80ca0742114c6b70f21078e0fc869c82870c541af409f8a6225c429b40938286155a047c95f0b9619ac354408d92be16fc34383ee80af24b447086ac8083258c0478041011a257c049892f127a027c0f181b311161ebc184895d0452094c13282bd05ee015c0bc86d905722552114c95b12aa24bc09f8953028104761ba811c83c7010404f895d011a257c49e8093125e023c103886512c6256c0f188f309f20aca0f1c8eb03c611dc4aa82e70452094c20782b9014e19741324229827e11144888952813f258c020808d11161afc4af809313fe027c0d987af0fc21f8c1148955125e050212ac7f50d4508a64a987bb0586072421088ab0e1e258c02981ef04861b2c1fb409f8126257c497808d011e081c4b1895b04520b0c23b809f12a508d62d085a312e908be4a987bb08420942114c6eb0dca20f2113c1ef045505d64ad85c70cd608ba046c9550126257c497808d0282258a0a7c10d09cd034665480c9997e12da046c953019205d44ae895b08fe2274479895f0cd6155c2e7808d029e05e4049892f0082023c4ab895512c60b9c0688305073e25b2068c95308fe23cc06881c50b5a14c4295854d0469088e67785f882eb25544af8953012627fc49780c9011e255c343889d12c607bc068895b0cd61c6429581748333094c16582b8819303244b1416d87960bda064c0c912a903460f789a105961422064cb6f04ea09cc00588d70a3201041be8b8109ce11545e6861103de254c64480930a363634047895705ce032468c89a119b2257c4958db902da0c14188830f060e) (ReplayFast.packedGroup 6 0x258c0ea88ba8c3324ac4b4448783be1874243861889a322a426846f992a2085a374c28d0925169e4b483c103b905b60b689688a9f153c4b3440983921104204433d86120cf44ac404992c60e0c1be80490b4d1b7e11d86de842f0d8c32282168dcb228c44188d28d8f20444f7880c8adf14042b74215839a085231dc6e71116157a30bcbbd03450c062ac83008bdf1b1c4b4459d8c2e34122a7c8a912f90c4648a850708010be62a888a910e901362e387ef009900163008bbd0bc6235c2ce831112b617bc17c8285080200140b8424d8de20932285c2fd0a150cb61b7854e81b7036c19683330f0910465cb8b9517d22fac142863b08211b861ad81f1007114fe280853e80070a1400142ff9aea192c17f46df839a087236ec0210a6508ce343881c80470084011896303e20e0c0e983730465000e28e840112ba000c48a81d08a8702bc22085428db722742e582f68cdf11b433746c78fbe1b6a06bc95301ae244a144c03500060a2232cc65912d1142e1ad86dc88131f9c2b3411b92ba1024243890d0a2e142c08d81df0cea1b1c41846dd83e21c42092c9690e4a049232cc6590db7238c2a34691859e14ca340c1f902a519fe18683ca8ccb0d6c01d8084836f140444681b68c83163438180750171169e3a581d082fb169c280817d0c81158e02584c512ad15564818555140a158a111c2231a1d195e1ed82030c29150e2a186908c9b15442a046438a7a150229fc9570a7e159230ac253082505760d8805102b914ce4a983990a660742201c969080612020dec8d70379180633f882712ad0dfe1bf890f12cd17b643681cf042d175e38489548adb07c449b42c985922e54139827516de2db44d78b9689f3171c27c452b8ada259227ac5ed09e9068e0d1895a877f07bc1df44d1925e14aa0b7c16f12c90c3e187895e85f313440c0c2f9030101b64b3895d02060634036824e8b7b0be43004445888a257a02bc5d700ad0ca6194895e8b7728542de45718e6e15c22d0c0af0cad12c625889548acf1f6430a44a18942254a291c52312bd13160f885a085bf0d6c262422585be0892155c2ab12d10ace159896885df0bbc4b2437586ea25920ffc5bf03fd061e0c3895e82d322bc0b440e981d2257a151c2a312bd0e9e07985ba815b1c9405641dd92d207741d3454792d2159c50e85468ba319344af406b84b601aa0edc95d03b617420fdc1fb12c908161028664829b1a040a642098a6e190a017c209005d0b0e39382c285130a24681459d8b3a26722aac55512d11b2e1ed81f903311b2600e801902e11b06011801f02e1126e29e849a8d6b00fc05c4297852e2592357c8bf12bd16ce33a81df0d8e16ca355c7df10bd1aa64af89530f3616f44ad416382c6255a352c21b04311a761758d0d1a1e146c66d85f8878b22741e288c9074d168e4af85450b4518862d1895e837b06f4310406592ae0d6c01d82db08b207c4032879303961a4a260c95f0b961302347c967064e26a4191468384061922144cd05052a0a2233cc96304060de444b465b92aa0b9c02880588507259416780710505195e3758287115508060e582008ca70d6c3ee46298c52259a134c2e704d1085611d821d042a081c0f983630abe18ca328c39903361e12326c33114060caa2afc55f10f10afe05184a7057d192616789048c8b22344ab803a88cb255c338853908c9165e4ab85390b2d08c64b4892d0e6e08c451187568b4f256c2e5895b0a0219a42d3406b80e201aa320c50111c6203a31fc53712bd18ce4b3865d0c53074c45b462791161232311c8550a5a2672310cb8112ae2db429687bc8c2f1dd43bc89748a831f542a046158d6a1e42307c95f0b96182a05dc953006e036405d460183021a8a2ffc0750e26155a2f2c5cb0db912c60d88594815712c405545df83a20e0c0e982328b870d6c00c801b127514ce03980bc845314cc114426581fe09920cfc8e30b85025604a8197033e25ca2e1c7370f1116b6342868b07c116a608885908adb0f8449a412d825a25a22b5c1a90cd219ac05b89568ad3188c04a455f944a21da2a0c8a911a513f6184889113fa0d1a25fcbc70ec62f8c37043e592a611fc3d583e4892f06a444e8598856f028c15b431792ae254c01d805d0d29060646b8609171621545e483170302256a17fcd85097a0bfa145c9570a720a2a209c2cf06bd0fe62e48540868f223443b41a386960d1a0a4cbd5029101f64aa807d03450fb64aa8b010e12140a17fc4390e82181429b814285bb2594397865685b30b6438b418b92d20fe4494854682e305c44ab852c830b1ea440b416b8032006c00e841882b30b9c4aa405f80be360a0a9c69306b60d52025c203009504b61e083f2824b25a447086590a8d027e16e82b880ab0e440ac404b911a256c02a89690b9619a40c288f30a02012c3ef87450a8d01562a2895b009601542e5809f05fa12fc4b3409f911a256c02a85cb09fa054a02ac055111a0bf44b3830d0616273c184895512b623cc28088090d6e027c2e385c911be078402d804b0a5622a204fc95b11e60c2428088090d6e0bf44b3830d0616273c4aa8669009605542098125013e16643e582f480b70f2c2a94055911a0f6c4ad849709fa16fc4ae89550362227402885010cd216842b587d512ba0de44b382ff07da16a41e0810b031601b40e981d500aa))))) (q (q (q (ReplayFast.packedGroup 6 0x13a63f480d28517255c334828a86bf0b6416584568647324c274422386be088a18fc967063e273419146b1809608144ab46738ce625a2172c37d00a20b9c17246ab8a3e258a1d6c455075a2dba337cb810cdd12de25b8435993a3292021c95505ce010a00bc7a30e1a16da00ac963002e005436c84348a330b5c20344558a32215422a88b309cd16d65de895b06ba180428e8bd50a4d0dfe1bf83c10b69101629b83db08091aa622384d28857077c33a842a8d47207c1448d0c8d1f215438d810c8cf7259c1b9868e8cb32594479858c8b83257432f85c087571dbc11a83aa88bf05e422f43fb92ae226c1fd43b18762256c23385010f8512d63b986710969084e1098956884717943b1418f835a065c03d818e87f7108c1fd453f8b960f6c29b8658830f14fc4978186821b043442a84551166053a0c3c18712d2258c0a089548cdf17d45c58455075a2dbc0a7413f827e259224cc5b70f462dbc296413f8d7e23cc24c813e8c47178c2f286110ec61b22016c5f5005912de66084b68993330426444df9982137a30dc67b0c35185e33d8caa878f0f1c30d4609878e32aa230cbf508c118065fa86a285930b245e545eb85922f32005c2c9001509ce1398bca8bcb09cc5e645e384e6002a2edc6010bb516ee30085e28b6f18045e4451991ae14622d5c8d70c110436086851889eb1ac40e441818302185a222c5eb09e90bde17b8968828f11144af4145828e05120d1c18103450fbe37383ee836b07bc0da45a18e8e2552291c52312bd109e213895e842f222c10b44158fbe10522c4c8ef0fa1150e05885428b0f16ec4af427584ea25a2235c72708d50dc61b889688acb02d42d0417f8e4605fa07cc0ed01f114fe29f8aeb06a72ffc46b860904e6255458085070e12188c2b2858706a616fc46685e50c02133c5b7424b8a72092c2b745678dc61cd42b3453f830e25a429f84a712aa05044b1453f97fe19ac0c389690b6e322429f8b01021a182413985870b7e14d22c3c5650e2114fe3358b01021a18244ce83ad0a7214d419885c90b8e161c2c489550a7e14e422082790cdd14fe0a0896287f7255c334853e84eb24ac35541878b6e32244af8bff0b9609d433488d70c1209cc0c3895f12561cf4047895f04ea172c4aa878d0946127c39783db0cb1061e1fd86870b560d4c46686a90c460eb4283858915d6061c449473d92be172c13a88d70c1209cc5ff8aeb0e7a24ac4af473d899e141c2d586230e211cbe30e896284eb2ffc5b7827504e6002c5de8bcb0c220d4c46684bf11ae2672388c3530d522332364c8cd06a51aa65e687628beb043430445e5979a2f2427b45b797fe10342d5827311ae1822188c95d17a614743884285850a1b242db83108b57002c3088bbd179515960058bcd0c21141e4aa8b010e1200b2278c86b11010d2e01581d082930d2c0a444898406244203ec95505ce01f2223c963088e254c253895505ce028c4ad80ad12ca0e260f78388888f258c3f5892b12aa240c0a087370bca256a0a4c489029101f64aa805100f90fbe103864912c50dee38a898b0a0e12ea1afc5fb10910c4e24a88dd05b20b0214ec957039a0d6c14e403f807e00ec2b242ed8e5e25a2123c953012e0e6403980be846f15744f483ee8447336c2fd8222819b2e545cb86c902c216aa022c963048e08da015c02b008a033215bc941193a17d20dac2d306bd0666176837b0625047e1ce86a9088e257c1d2889d040e047c0cc8954823f256c39e896508ee23944aa82b905ce24fc16c82b712a614bc12881b50cd6047c4a244478d52081c4af892b088e1da44b284f112be24ac354820710d21dd41ce83a50aa62552223c39d074a25544af889d05ce111c15b89530f2a16623bac17912b613b44ae47698d520e74103819912a913c6354839d074a081c278895f00020a1c495839d074a2274103809d0b3219ac4ad44f192a613c417389548d530e941ce82070d520b4c1af89548467259c0ea88b68187035405780c312be15443e582328ecf20cc106475f92a6129c128475b86fe240c0ee432b81460caa07cc0f905191d5e0e7856c838325a439281c08eab081c0cc472f85fa169a33ccc9d12c6189428f42ff8fa60bfa22fc95d0782117a30ec2d303de244221ac96305ce187203bc9630cf2080c173805100ee10d21f9c03b06b60b4c0fc8084875b2e04296872e86af254c253835686e30eb44e783f285ef197c17b436986d20dc44b94753839e078a0dec1bd0bc51a5e46f869680731b842a885f70df200e23a8c551125e227a2cec59d1a05186e30d8c9d19511d2e36c861489cf235c273474987a60f5c4b9448b8166122a222c68701321112291c92f0a451d1e02882e7082d109e25384268e8b129c29045f7915215442fb411d823a1a8a3a0c52112b51c1639087fe828b0514382473b8e2a262c48b84ba8e6724bc17c472f9716215238bc30910ee220417e875a8c8324bc435844b05f10b8e0fe82e28887110c16a86408e27238c0b9819f12cd0e364ab83170242048c1c6435786ae254a362c83f105d1ac636286b10b711c465f08bf68e1f11b41a3470b8dce189a322c88b0c89135623f84d4880b22342024415911a10521f4c88b07d11be610381f1108d05f64ad88e312ae22340db866902f9191632283630df115562aa89688dff0d8c1ad88d28c3b) (ReplayFast.packedGroup 6 0x1e7437786f1080a237c01d864d06c6214c1c6412392ca0b3c4b18093040e1cc4497891112a9024e049809b12a9024e025804f0faa06ac497896112c6048c0bf88f300fa01640b182d3007607bc0ec82df108e049c2ad8287062e237c23b81a90962024a0ecc04f115106ae2428963028225520b1c5d5115105460868b6f111a221a091c9650096121402789630faa2554399810184a619240f7407d80fa013c4ae8301090a2554091896302020502091c04b009e1f544b1873312aa12140a04101835621aa07dc7d5110622843d7407d890a2594129895d12aa01f410389630c9221ea03ec96512aa012c02787d5090a258c03e83dd05f101f6242854c809f013c242805900fa258a027c04f090a257407d83dd054503ee4ae896312aa12140a0892f041d01f6119820512ce255403e8746809f258c02c8485007607bc07d823312ce255403e89550a621d1c091804e80fb026c03e40fb820225742df851d02a2258c0f7851f030e259c1be805915d616ac28d8167090a255458085070e12050442a8721035617941888bff099e233412a861b19de327444b834503b212443158bbd09da24cc64980fb086a33ec0b186e704460e1414342238b7e04044aa804b12c612140a8814103561b9c393860682c704044ae81ab00960a246dc851b12ce01646c6898319ca33dc19685f919b220fc0b1420f820212140a081ab0e4207bc4b3837d00b208141df81e50d0e21ac44b81d9070a16ba0a8c9630e6224bc30e8954828b020c316410180b212144b28963040a04040a2812112a905162df8485028904064aa809b00b2258c1028967090a0054080874700fb0c1c03e410195d616ac02c81670a0e21542f28311193a08c4025848512c608144aa81210b7e15c46dc851d12ca1a4402882e701361c24580892f04a6336c4b38d8d030e147c0f7854d0c4a01241fb83d307ae33bc5de808317fe133c080823f047a13b4466893304aa054407d84b707660ee41998ce319f6093c318865d1ab60a0c111820f130508c611889548467259c18282328463258c2428965013611820e0c27b025901de5b7845480b3012c1ac848512c605044aa404b80960f6c242404b92aa012c0e081b1013608c44b1807705ce01443db837900b2196c13242318406258a025c23112ae012c4b1423192ca1214129854512c507060e083db090907064aa823112c6257416481c10d62158c18683be838325a448381c0846325744b2896312aa080c16784890c2a08c2164c92f12c625541ef861c854b1f2c310412180a225740d889670242257408582a4824318cc090421585b60d6401d892f12c615444ae848512aa06c4028877f00d6085409087d50a820bd437185f70ffa22343228641039617240a581f505921a5439e8594824325744b3831f02160f041be812102f208b21acc551125e255c44682130af615dc46988470fc21f8c37889990d2d0c7e4b3865d0466071a0b1c92f0aa2211c454896306fa16fc343832b013200ec24282db0d4e03a425684ab105e11b41b1888d0c8a073c0e685b907320764080831f061e019c0b142c98cd206a416d856b00e61a5211cc1ef1329082e105823882bb254c3d5875e828b255416582530cd607bc17382bf0a6a14dc49789a080fb259c1be895505ce18a4119810b00fa05140a5815c8017002c3088bbd05910b1e490846e844b0d64112417791e605dc33a82c6892b1af424a477586ba140c4c584e1034106560ca83828c7724bc31d444d8fc2113221ac43509911a46010801f0032254c04d869089c32c4c2708b108cc70c1c07e415f8b8e1564291409392ae057c04945af850e1e22292c5510a49144e64485128b13198c2d7438d83ea0e3207ccbeb01f22fa2242c9690b961dd2237c7ad0b110fe6242846f07f1057e042815e8a4f149c38a85028f131f2c2e8477f824600320c2c92f0cda22240c247679142220c3b344cf8b6e2dbc26740cb9006032a2a6c253036913b65e9895d0b7602845b741dd86121f7c0ee428992561f7c276422399ee35b42fc8223065a35f46bf86f70e3e0a222a2c203082508b61a4822c88f711b423d41b792ae15144468501036e15323bdc7210fc910760f7841c8b6b268c2da4779856e338a347cb8b0d1d143e4ae890d0a1d1dd649585ee8ed301ac11446a18b9625a208ccbd50231067e2e5892d033d0ef63d183bc82db25a417e83db02d9070e0e186a08543037c150474792aa14c403e81c68807156420147018e0209423a0c7c509911cf605185988e4f222c236887688c30b9c1c4409f813a027a1decbd517ba0ef4230457191c615c2265c2cb03de0c5225bc3450e4d0a161ae82850b690bfe64884b6813f027c26541198f460bfa08bc119022d1cd632f812c8c2f0c1c17b44b78c2e12da26ac7bb09a90ef65de852686af00ec48d8356822f045c1de47119316068225ac89d0e810d2e0d983730e2102c605880b50969005e5c0866f0a06005a02cc05906951aa6354895e8d471a8c6af472f8ec612fc0508bbe8e4f032428f44e98a5a1e8c2968bff12b602845ea82ff97ba16d2175c95512ba01ec27442238bf6088c68982eb06360bfa196cd131a1a0d9c175832c8e23154443a46e391521be2304cc910c11135633584d48db323fc1ca46c992a625543848aeb16022ffc4ab852d16da256c0d780a117a9)) (q (ReplayFast.packedGroup 6 0xf044ad847f027e23cc077812102ca24bc3c183c302560e5448d858d10da1df405280a7039e077c32e821d03ce0922077c95308ca255c29c81ef0ce225941c7888d02ca1e0c24383c301de0984391809d0df909260368382824322741a040ef92ae107c4b288f308fe12dc2c684b90d6e1bf2041c38f07b60f744a9800b12ae19c44b2888d0b2e11941e1895b08fe121c1248723002f1adc32c400b871e002c05981208017257400b8083125624bc1738bff12b6259447980ef1b1a25944a9813f0a363364580800a82570c8420188fe81df254c4b2847f0cd607bc1c789670a160cb4168812b113a197c04e82c10aae173c19a82d5088a073c50b88ec81070e3c04180b30241020e4b2895b12a604fc173895d12ce0e3c00b851b078233645ff8b010736363404188f312a611fc0f78725011e1bd405182bb06be13e4288408380162594479847f0aa2129c0c289430b0e17442d688a3108d002e1d68b81068e002c64484ef119a0f1c0418cef0c56346464e8bbd178e03bc21682ce8737254c33581ef071e259c17e850b05a202741cf8534865b142c16883e2802f0e3c00b80b3024106864a987bb0e0103be5ea8bdd01de257200bc95b0736005c5b7896702d625744a9838f07b6154444684250342259428d8cd9075a16ac5ff862317020d1c466813f19120f1c041851f193a23d4064862d099e34646c683dd17aa35b45de8bc717ba0d742168ce3055e21341b7832d19de33da00bc9650a3633641d685ab071e2ffc3118b81068e23344a9895b027e32241e380830a3e327447a80c90c5a133c68c839b16020f6c6c683dd17aa35b4273801717ba04742168ce3055e21341b7832d19de33da267c96511e611fc1ed855107ba129c0c28587128612f43f88846897b15443428667080d0e6e1c7896511c21544392839b12a607bc173895b08fe172c26082bf06be13e435b85f2871f12f44ad40d39106034a040ccef0101034e45184f0806700cc3ee406192aa257403d80d300c20e3a25ec48512bd107620e8952884b19dc21244b792ca11fc1628277079112c664e807c88e717b42c640ef81de14b4239448997aa25740ce81d10a4e24ca243c9570cee121a016c02d075910962cd84250add121e2a48842887325a43ef87250ce50fee1fd8968865314dc1ed832884e724ac47182730da906064b489290bdd03e63ef8438800b0014376818081df2f545748b6f08aa2f1c5ee895d12ae0d7408e80f905e203bc388448381921aaa240c0c90d5511ce57489530eea16d2237c05917b9117e33b85010be110e6494870a831725a42e288e30132062a21ac69f16dd10ce4998411035d032e2da852d08222dbc065442b921a145c3438486802f2ba41d68953002e1e8c5898b110e2a136c2be43bb87660eec1b8442792be1a1c21343298aa21134445866b049202bc25185650dd624642c283308493154433588df0dfa1574194849f0fc621042bf8248865b2084415864f048e0ba411984bd1ab60cb2166c7d502010996166826488070294053865c84e724ac2ee85590b31092e2ef8962847307bc059805a844b156c112410d91d6157a07cc10d178e2ba44a98bdd06ba180407c840281c70b9c11c40e184e6092a014cb13162212ec2718028805725540158482819f033c07181d0819f255407080ce87eb154444288a307e90a266b08288865b3614228832c882f223429e887c88270a1c32784511ad9100e25d85ba87f724ac240402989ca00a21d6c5ab07590efe01d8824868f17ac3b142958fbe0d1a148cd031a0a0a54148877702e20efa1f7c1cf0a02238c21943df92d21cdc49487eb0aa90efe00184f2877324e4172cd8d05c90eae280888d08550e3644686428197032c1ae43858e4205ba106c85904190de66c684bc86cf066c0ca40d1993a03421acc7e10c190c16275830486a7356c3794305846e0c12167ccef00fa1b34426836f19c60b3a1a2c309068d0b3e6ad8cef1ada33dc132884d1272193c167832d9ada259c6c28d871afa35fc37b8d7106721a8a021c9550136010a18fc01f0db90c5e11982e8859f091c16743058466050a016c10d0e3600b2172c2471b0a0b3e0a184bd04650a0e6af828281030d946878080859334341b342bd89b2192a144c4d91aed0a1e3e9864a85071f4c6bb426599fa344a12accfb0c5d092e2f18610848f36e432a42379b7210e2119cdb90c0900460088246846319a4125422593fe100a111c76b075508562df8588841f17142b84205815e0fea0ecc1ef05c906ae1a9895e831f0f44112415f82be257a058c0b112a5058e11b895e824f063c4ae412388be2572065c0590bb5024e256854280fb12dc4b1405988aa16da027c66d111e20ea025c04b009e1f5402c807d012624bc4b181230b7e0b0c0658522824725740af895505ce01440d8841700fe1334065886b03b221d2049c48512c605044aa407d80b2013c025896500fa048c37384a701260852091c07d040e258c242896504a619244aa4093860211cc435407d8096013c03e87d505f101f64b1848512ca094c1678731125e0af404d895480b3013c049896300b201f42428955036205042d0879d0dde1bc403f88df067621ac17a402d805a2152080c8a90aa221f202cc123009612144b28253059e258c0498207009e1f5402c8955013604041f784131152) (q (ReplayFast.packedGroup 6 0xa0a07dc01503c225744aa896303de259405882d50572097432f8cef12a60b9c20587bf0f6a2ffc57485ab075a108c466800b1152257c2518b01090e01fc5c088f3045e32242ad80ad0a36336468c866b09c21bb421d841b0a060ebc08c84dd0266252c09a82ff0b221a2c3b383bd1046114c1f089751ad616c41e0863d095102c65ff8ae90b560eb421188cd001622a44b2895512be254c00a84a31602121c03f8b8111e61f546ad896305ce08bc644855b03c207bc28f8bd512ba02b428d847f19b2346433580b104a2163c5b7810f020e04ac16f887501f60bfc48f8145105a04543948a1707c623b40e780ab04761cec35981af06461c74157884d071e35ac09083350cbd04564b283c90b1616b44254017802e2592070cbbd01c101fe2d583ad08462334311861b078e04ac21a8c88802b257c4b2895302ea00544b2896312aa0b9c0f7839112be14dc00587d512ca254c2a882f90202220c444807f0146102c08a407f8a6e259423f866b0dfa101c35b85ad0cb100564a9896512be05d44a9896511e60e443be82bd12aa257c00a8b0112be254c4b288f30efa258c028895d036204fc644800b0faa0b9c0f780ad0a3611fc66c8bff1a322ba42d580010d6e04c42ec83eb0816255c5b78cef09760294053853102ce052c22a82f10772197c082862302320f1c25883bd1ad60df40ec40158ee6072400588a911e61f544a9847f0cd603542e4846b06761bf414d81b700fe249448f86850b0202cc11680150b8108b64be825703be0e5421841d983b20f0411643958f6a163a15ec96312aa0b9c0f7895312ca11fc4af800b05ea0e441ca8d5b1a3233644b2851b12a604fc6448bff0b560eb43118423119a0f1c4b1851f12be255464e88f5019205144168b0111e6002c17a83910efa2e043ea8451015a11fc33582bd12ca23cc00587d512c6147c4a98bff1a32257c33585c908d606dc6778d5b19b2259428d8953027e32242d583ad0c46108c46683c711ea03240a2882d11e6002c228895f015a11fc366884d050e091c0a18233068a0a0c4108cf70e3a1bec215812a857b072435b85d907d619644ab8b6f0ee20f0c095809119de1bec21286cd0e3a0af21cac0a3072a1dca15ec5fb109a208415e442b88be2dba1decd5b028a0ef2212cbd515d2254c35584e10b1e06bc3dd851288270c0409881c888230c04201c17f03910f8e4b288f309290e9e4b2800b12a60b9447983a6822b254c4b2847f00160bd43b9811502610f761b7835283230a1c14183dc81ff25741c180ff06ce06421c4c93907110ef641683bc87bb091c1c4c345068308cc144c14312620ba201ec2891ab61144209803c862f22a43ea841682572e0427383ad02321b5c09542558e82095418b882d19b6191c28d838882572e0457484e7075a2f544a9811d023204ac237403d868a0d0401e42e58faa05da15ec283057a0b9218ac51b06290ef6366884d071f356c228838e877316ac01685e50ec62f54178846f07470ef4208850887371dbc3b587f10f3d0de6327837907350c5e3a0871d0642099418b42e19a320b84415400b80162552196ccdb0e39089e4778226807b0cb46c0803d05d10e6e01e832d05d10e56205813086bf36041af432199de0c821c7c64707710c5e416884d062d0d4e415864f048e0ba4119835306f10e263668247109a0ca619482e8862f24e41438237068a0c5a194c939053f0d1411941a383460524649829e80230ca44af400f803e003c008437b8cde17d434743799b0e0de21afcd8709d508de6c28236868b36141bc43419abe180a01ecd8d0079091e6c68246865b363426b425589220952190c4df04a90c7e248862a863b1244316431589be18b202cc05909ed0ade15b84c8860b0adc67242cf8f8a339215dc6b512a5032e15d80ca813f027c4a942c18b7e10aa067c0cf12a90afe3b28472805700ac4b14227923a089a00cc019063d085617e83448013248c0044205842a257a05ac0b504090aee016849885470b9c4d0403391b623e446c4009915a0022005c96300660e3c005895312b6023c26080a308c1089e3d888890ae500ce019895f12b6258c2a8800b12ce0e3c0f6895f12a619ac12982cb083a07bc113808d062a029c30b895c83771a4c28540618cee211c41784a5083e14ec2bc856e8067258c019895b071e0f744a982a312be1544335800b04a60f6c16582e703de0afc29084b50ba214642e481bb0b0e1c3c42385850a7500ce0058967071e258c0f6895712b60f744a982a312ba0f044af85510cd6094c1ed83d307ae0b2c0b582e703de0afc25a8519065206ec2c382b5108e01840d9824b00da040c183833d031a0e8c0cd81c7032a00ca0ddc96712c607b44ae83c1071209a4183812300da01ec0dd424d8e4223fa005c95f071e258c15d82e703de0934005895b0b7e1a1c4a9866b0aa21c6447f896509f6259423f81470263259447981308577256c005895303fd017e6b68d611ae2361c02f8304849b0e3c1ee800b12a6256c151415b92ca254c3d58721094e163c0ad421d883610ec126420b92ca23cc395831c83ab0df4028833503aa082a095c6c106f5002e005895e82431c84095400b8016258a077c95312ca11fc22b80b112ed020e4ab8965111a23cc25b400b8016254c232808312ae14e417381ef0ce225941c7896712ba) (ReplayFast.packedGroup 6 0x8040f8833f06a22234006803f0cbe1f7409a806d0e9a049c1c1400f92ce25a417e83c112ca258c10081f105b6257c2a882ab130a0acc1cf82f70376119c1da803112ae140444686df0cd20ec42ff821307fe058c2cf84c305ae255401b800f0332025c09980db017d05be4af85cb125a1cdc0b783db0fbe19ca0b7c95f0b96259c49687370606258c1b98965040207c44aa816f12ca258c4af892d03e2172c2a883ef0f1a1e943c984ab051e05f20b7c95702a601ac2f74169812a069414e41678d9625520abc7430a3e1c720a8c06b0e95052e0e78658827301d40984083898e020a09ac3bb12d102ee34c81b880bb017405d855112ce01b41c181d1010e081c3528134810f259c0e9834b091a0c9c0438644826b02ec02e824a8267259c127867b0206174a097c07509860aea07fc50112ca226c3d386bf01fe05ba091c88d11e614041ac86690de221ac46f84cd027217c2090c6f3046e0d7c1a041158bd20afa070c92f095a12ac36240d984ce0702023cbd512ba2e044ab8b6d01c2053c142403781b200dc1208046822711dc15f410f870a259207fc0ff12ad02d64ab80b5042619a446f85750cc104361d68b810a060412080cb81020210ca085c4ab095a0a3a083cb010cde2e041f6810588de1c3431b41018bae06f207fc429025d03f63d384770eb103ee05a840881c319bc5c0895716da14b40a7863681a3146c15740c792d21cb421f40b18cfa089a046c96508fe028c3b984fb0261022607b81d080df0dec2f5405199de00b2024c6cd04ca146c196402d859e099467b869c802b00544ad40298f9205a200ac95312be005400587d5125e161c17c401592be121400a89550052028c23089628053257c4a9802903061a1a014c0150052028c4aa846112c500a6005895f011a14dc016895f00521542016c957062d00a658089630a3e002c4af89530cd6023429b87d5193a2ba42d580e117fe16642e385c9016232242068625002a25742d2808900a225540d8802d0ba2059c6ad8d19115201bc2a781010d1616045b7888904ae115401483b905e223d408c86fb009102c6445810c8113172c22380890ab61662046c01512c60a8c4aa40898b9609ca028c01512be01444ab895500df002c45487d5080a1d5424d405192be15444a9801512c62554151853716021184051866b041217242e38519096a002c354851f17fe16ac1d68423119a188c4548d190faa103c18b8c8916de327433c812b11ea1bec0168d5b009335ac005845119de0952016c461014e029415183d307ae0b9c0f7895d04a60b2c0f683c10cba09a4254812d02460ecc03d80c7032a0fda009c013014a122a00ac953002a257c01684a30cd6156c046403d8016254c229899b086100b64af801512a625544b282c308fe002c18084110722081c209896305ce102c05181830d0d00564aa8963007a0144173895312be00542ad84a3005a259402487b50f7e002c3ea895312be19ac20382d712ba14dc2d283d307ae07bc45484bd0d161604218825707ee0f04085834901fd01264a9896512be14dc251855b001609440878847115100f64b1895512a6257c33580150ab6128c01684070a6e251c5ff851f1a3212f45808ae90b5603844af8965045e322420683ad084623341e3868b001622a45c089530946156c5ea851b19b219ac6ad87d511e6121c18b82cd108e01245b788831112044c0878c9d028a04ac1f08251075e1bec41687b508a61c7431c81c3091e0abc309884d00de055c2f08393177a12ec04885fd048a208401e40498b560eb421188cd0192327447a402d9602258c4aa82e712be259400a822f1912254c251855b03c207bc4ae800b015a11fc5ff8d190cd623cc24380b1036201440b3802d0e52285c126809f057223b4052810f0836107c16c81cf0d7a05445b7852f0112012400587d512a611fc07881e901f605da024c0491ad6075432e82f680932ba42d580e1081a108c46683c71602257c0058965015a146c66c895309760bc408c82ff022900b64aa8963016201444ae81b1002a254c243896511e6002c3ea8b0105ce257c11784a303c207bc28f8bff1a32041c16a840b0572029412e83cb19de197c0a5810501a2254c2438b0115d216ac070895f12ca08bc644840d094607844ae800b015a146c66c866b09c2106c0168c9d075e108c3128089119a23d406483bd1ad6197407e804881a303441f58211039e01042a7805112ba06c40ec40d192a62594479877d15d216ac0708c89081a147c4af800b015a146c23f8cd9078612ec0ef8659005a079c0e78423043e23341c183c70cc635ac068411599de0ef2068c0d10779041e4b288f312a611fc335852f0b1e0f243618089074e07a407dc38306c602aa058c96511e6002c3ea896312aa0b9c00a81e103de25744af895308fe19ac05882d508160ae4130825d0efa197c07d810709fe153c1e086e90951041e4a9896511e625544b181ef01620b5415c82610efa03ec2008d5b1a322ffc4af801509462c04243807f0a3633646778469105a07844ae825d0cbe0b9c2058ae90b560eb421188cd00162e04228822f1912147c5ea80ad08fe19ac1e184bb0cb2140c0e7821f04761acc08c82ff077a1b346b5884d078212a4143828d177a091c24981bd028614044998233193a2dbc1918983068a0d9438e85fb0592)))) (q (q (ReplayFast.packedGroup 6 0x352001cb6f006e17242e3886b001a259c44e803900762ffc33785bf068e2334644892f193a23d42a88187078e00145ea896312aa146c6b689690e12147c16d831f007e21ac4978c89014612b4253801908da13d45758bbd02e2000c0d781a310160adc182802d00920dbc012403f8ba20b5c06a81b48073257c2a8892f108e255c446870f042612b42ba85d0806f00144b1895f0096001c4aa89670a3600344b481ed1ada2e04580806f0e1224bc2a8851f05b6061c6448bff0a462bac1f68037000e011a01bc95716de00ec02c8d5b177a233406583c7193a182437d8741062a00dc2b58073050209fc3228cef00920c6c01c820703e61c5c39a403992be012c4aa87091602147c16d8b8117fe1b7c3b08171118605243238983048e00b41c4403797fe257c02589550e122c042a8852315d62e040378059119a32241f68bbd0196182428f892f193a1bec3a08d5b00760b6c0b1873d0d0e00645ea810113060c14132831b19de07bc36f8171004b32745de8aeb191200b467b835305920c6448a807a801b257c00280ad000a1cb44af827512be172c003892f000a23944b3817312c625542a886af0e5a023c16d81ed00c6255c01d87df030a1c1c02b86e5006624041fe83e1079a0f6400681a90ad601cc13f864510ee081c08f821f04860e0c2c1806d01be0c1c3eb400d92be001c2a8892f12c6018c4ab87df000a015c2e5803b02c6134c3ce82d712aa06d41ce80d4800f25544b181f1006e00ec329823f047a00143c9827f04de09f40e5800d05b6257c017856b004a25a4035818f0cbe216c09a83d5077e1e1404a81ad034a001a01bc95700620032012c95f125a00da006c96303e200144b3803912d20bf40068793007e09f431f812d113a00944aa400d92aa257c497896712be255c334808b12be00e44b18957014214e42808669001a258c4b3803912d2255c280895f0cd214e417e83c1040200141c089850db60bdc0aa85ff093a09c413e82e3111a12bc2b48137058a1aec0c4813281170e1c29a403992c6259c1b9820103e200144af85cb125a1cb4181808b12aa00e425584ad0a7e049403581528117257c4ab8539001e05f201fc2ab007d0096002896712d201ac01f82fd07820b6c4af802503ee07f41db8343069e197c0848663025a01e41cc82810ad6018429a402592d200144b3806b007e0f5417e83c1031e00ec16d895f0f26199432981cb04fa09bc13f869306e215ac0bc865f0a6a025c01284a7017202f429981a501ba036c081832501160da432883ce80c3028c25380bc807f25a417e8985056609f41db87928073257c49684d3000a15ac13f81f90f2500de4af85cb0d52031a007c95f125e042c3c6400592c600140f7893f12a900164af804b001e15444b1851f12ca0b6c66d818719122e045ff892f12aa2c04384866f007e00dc01d8d5b193a189403088a90062114417a82cd0faa00e442386f916de19143fe899907ce1bbc2c386df17aa0d1c46f8aeb033a233429a8005177a23d4258856b0df601cc136871d064205c468182650bfa0c6c040836d032101864af8963001e24bc4b28037007600fc4b485511ada036405f803f12d2259c1e0896312ca07b44af800f12aa24bc01b806b0aa202844468047113a171c2e4886b108e08543878061036601b40f081c7021201e403d40bf96de02fc33584a7084e12d42c383310a32035206cc96312aa06d206ac967078225544af855105b607bc1eb809b00860f4c36f82eb03a2040c0368781067a066c0ca87dc817f257c0258b811602053c0c3851f193a18944b28d5b007601bc4aa870905b6336c6448bff15d601645de88cd019623d417f86fb0e3a0c8413281ef00861a4418d86df02e2230c0a486471306091c0288328815f257c49780470b8e17241cf886b09f9011e4af8669125e154430587a50d1212ac387846d1332105c2bf868c806f255c018803f12c6257c025800f12aa35b4644818717fe2c043378b8100de255c39788cd078e0284023860919b60bfc3348551111a140464e82130d761bec2cf8321006e05846ad8cdb0a3e1c74132895f12ae19a40b285510a02223435d8035125e0c6c323824705d208cc1a2893906da33bc67b403f92be067c4af800f12c6259401f808f12aa24bc2e587130fbe238c01d82db12ce1ab40c080af073a0e5c036807b0dbe081c04340af92aa06d203dc6910831018e4af85cb125e1544307878d082a0a542bf843d133100fe4af85cb125e255c3d2878d09560a3c2a8817c801f258c4b2800f0d062552018c95f05ea24bc01f400f92aa25944b181f10062255c3c981cb0076194c4af82db001e067c4b4818f0b8601ac01787690d26197c09a80af0c7e0f541df81ad034a0a743d0807300f6065c03180b7084e064a057c1cb12d2255c017865f026a01ac22e8693047e08f40c7803b03e2054c42d837711fa09ac13d8168800f0d6c22c8195000d00fe26880af01aa12ac2d1403192be24bc007803112be0bd42e484d08063257c33482f50a6a12ac268400f92c62594018896312ce259410081f105b605bc4b483c105fa003c1ea83d1007e25944b1816f001e257c29c8669014214040068954807f255c01d835b0f26194c11e823f12aa01ac01782290cbe04ec1b880d908b209ac04a40318d062552006c96907a20f544b382fd0782) (q (ReplayFast.packedGroup 6 0x1894234866f125e32245ff8bd5068e041c466811d11ea120c37d86cd0e3a001c18d8cf706a624e4164864f0bf2091c4c1801d053e2bac4af804b17022ffc6be8d7f019a1c7c3e68bbd091100ce4ae85bf0d0e028430380c3085e058c4ab878f035200ec36781311079008e0018cef04a6259466c851b1392258c30e800f0e12257c0258b8116022bac281802112ce0f041d083a512be172c01d892f01360b4c4b389630aa2083c3ef806d00ba00fc0fa879d010d00864af818712c6147c64e862508d2012c5c08b0100de19bc4978d6d19122ffc4ab80370d921cbc274832313061de446682ff0bf617e4068817b05920f72007c0031392258c129825d04be09844b381bb0042000c677825319b2259428d895f030e258c28f8c9d0c4a11a45ff804b1702272430e8b0100de19bc4b3825d04be06ec4ab872f119a32240508b6d029e14b408c82ff0d9a1bec38e800706de33dc5ea816b0046067400787091ada2bac36489830bf20b24415864f00be2ef417d400f800627244b3825d04be258c0dd800f0c39007e11b835f003d00a66ad8451024100864af8551114e255c3348082803300bc1ad803b03e2096c16d82590f260e2c329869304ce098c11e823f012a03dc22c400786da33bc67b400392c6000c16981ef120a2552001c95f000625742df892f0c0e030c014895f0006257449780c30aa2001c454847112be012c001895d0142255c49785bf0aa2001c454801912ca1a1c2e888010dfe1b4c28b816312c600ec0f88020805325a4147818a8033257c4aa800312ba24bc0618551005211c2003c95f000625740508957007616fc2a8830f0d0e24bc10286070186058c3368007003200cc49785bf0d0e1544195809911e611c4236883d018a22b435b839b088500ce4af895500062574343892f0aa217442df816312c60b6c2b5827f0c8a038200cc96300322552004c00907c1001e6b6896717fe000c4af804b1702257405080770bd60c444668c890a3a2f4c2df85510a462bac4aa8709020e0d743048187078e2c04343892f0ba2255c187816312c60cac01d8b6f0a3e259466d82db0052035c060856b0902356c5de80dd01c206f464e864512661bec0e6826d0ef2260c19081711a0609942fd808106ca0c6c003836d105500a64af800312ba02844b186870b7e058c187856b00e601c403240218a1e1c840ed83c30bce0452002c9270051000e4af800312d224ac2e584390009000e00189550282258a00dc95711e6229c446847b0425000e010801b000600144b1802592be24bc2a880250ba21a1401c803b006500e61c68956806724bc01487211152154432688f305ea1f540c288470df20d8c1cd811310d500964af88010f3a1cca010c01b07be255400c8962803f08cc00ec1430c7e0ba200dc96303de257c002802512ce00cc4b483c1007200ec4b1892f0aa22554390800300c6006c44e85bf0b8e1724501886b05a606d41e983d7067a08640428061003e040c1b3818c8037018c184895f000a00944b38039007624bc2a8896312aa00744b1851f000633644af80250096154464e8c8917fe25543848b010a462bac5c0806f008e2dbc02c88cd11ea03240c38625000a146c18e8d5b006635b400d801f0d82230c2de86fb0e3a0abc18d8647048e0a24119834512720db46778cf6803b015c00e80210476092c10d82d30431018e4af8005004a259c0198969078200e44b1892f0aa22554390800300c622742df85c70b92280c1cf806d10d6211c0d9804300c20084125406392be00140128967006625a401c8963125e154447989550e42000c023806306c60d84033896312be0094497895512ce00cc4b483c10206093c16981b501360f5c06d84630a6a12ac256879d105d019e02b801d0042092c0d9821b0082211c3f187e1039e1bc40e484770f16115a031c025008e00144b38033007200ec4b1895500c600ec4b389690782040c1278067066601a409e81a7034a0b4c0da83d70e9d018e02b82d3010901864aa839912be0b4c04d84190b2a1464030878f02721f2a02bc95f125e154401fc9550732257c169809b08321a9c16b85948073257c4ab80470b8e17240918038806700140018cd912c600944b3895f0096255428d8721006e2e040478aeb07da24bc2a885cb0d5e2394580866f0e12147c6b6818719122ffc6ad80470bde06143ef8707041e32745b786e5006624045ea83b90c4a23d41fe83e1079a0434064831d03d612cc2c5811d08fa1bec048871d035e0abc4c1831b0bf60db449c800719de17e2003c2c90de60de46c08d7d1afe0cdc0da83d7000d00de0318956804b258c4aa8025003225a2012c95f125e172c4aa8963003217ba007c95f12ae003c2a8817c80330f6c0da400d8e3a1aaa003c09b1afa35fc19c83990942069c0d2832e800700144af82db12c6001c2a8892f12aa000c45480190c9a0bd43ea88470c8a1ff4377800c8033001c001838d12ad00363e5858704fe237c0fa80b68007257c0038955001a25a4035892f0aa2258c4b383c1006e171c2e4886b108e06cc00c81f307e21974677810900f2000a00cc95f000e00dc2e485c710d600e401d896305b61b7c677800392be012c5c080071602000c4af8007006e17242e3886b001a259c44e8039007616fc49785511406258c4b483c10e1e02bc25685d10a32) (ReplayFast.packedGroup 6 0x25540188b6f02560bfc0a280150dc21144003895d05ae006426984b505da35ac5ea835b03e2147c12982cb045625c409a87871ab602940ce885b08ba0ed41b5802b177a039467786b30346202c00686cd00a217ec2fc831b050e24e41648028804f087437e400f802a001c262830b061a003c4aa402392ae00c4005401b92be008c00d863f000e00540f8800b12a624bc01380a3083a027424f84a312ca098412e825f12aa009417381e5061a102c02a81530ea60bba013c92f002a07c400d80230066255417389650ee2254c23c863f000e04fc47986d9014a029c22e802704c209740a9814b03c5009e00a81f10036008c0198955125e254c23c89650ee2001c173863f11e61b6405280a708ba03ac079800b01e20b044ae8925123e2174433866b05720c4c22481cf08a6009c34081d706fe0e7c4a24033925e18fc00381591341008e4af80070036008c0198037007625541738925123e254c33580ed002a21c442e886f10ce21444b2847f06b618fc0f8800b027e23cc17a817f0ee6051c2c7811712ba0b5420582b9014a029c130825d05a211741e5865f06aa078c0e787030b9a1b1c282883301ea113c2d4403b800e006c01b80150c7e1314185830d0472255201bc92f12bd00ce00a885100462594172800a80571b6c1e288e8804b00540f8855300b60b444b8402392be0054003892f0d96255200ec95308fe19ac3d5858f11e6002c0d086d10ef5006e31f80150016254c4ab886f10e2008c00d863f000e0074497895e803b05644d0401b92ca00744af804d004a127c251801b0ee500964aa895f001625944ab800712a619dc23c804d00420fe40058953090e100a011c01510e221444a989570cee002c0118015000e0094497895e804b1b2c4aa402392ca09dc1724021802a07c44a982610722107c04f401d925e257a008c96511e6001c00a81f112a6077c1e1877d0d7a0984476400f84a6132a004c5b30015001e4af8955000e25a42e589530cd6002c48187eb07be089449588b50e7a038a003c969001602b44b24003800e257c4ae85bf0006003c4b1800712be257434385bf0aa224bc195847512aa195c004400f8aa21b9c49780c30c0e1c9a004c95f0b7e1a1c2a881630cda24bc10286070142255c18780c300061b9c236883d007622f40044007801e1c844af8003000e24bc3d3804f12aa1b9c2a883f50c76189c054884711161afc22687e312ce258c0d988ad0f960f0417382f301d2174405a809b0f8e008416b86850b5a161401189750d360a5c42782d3044201d409780bd034a125c06e81dd00da0ac43a4839903a60112007c03305620ad4154803719b625944af804b1702001c580806f0cde2554384892f00061b9c2a883f517fe356c31d8627108e0b1c445844d0022259c6b687e312c6327401588ad15d61f2c1f681ab177a03a42e880b5097e032c5ea86850b0a1a44466861b00fa167467788c3028a003c18d8647048e0074119834512720db467b815702022dbc0498024806f000c00380f8806725944af800712aa24bc00186e70aa218ec07c80a912ce258c2d3817902a1001e0038954805f1d144af400792be154401b896500061c8435f82970ed60dd416e81fb12be0b1c3d38007009600bc00282f50ace00cc22087cb01ce043c33a850d046a164c28a88a50c6a25d2017c03712ca000c003802f05ba1c8435f829712c6259c1b982fd12be0b1c1ed8203125e1744256846d07d20d6c3f883550d5e00e616886da8043286c35f88f3004100de32b896280670bd4204402f800e000c4af89570a720a2c019800312be255c29c8669005e058a019c9650e4203fa017c5c90b8e0e1c07d8966804b0a944af40238006257c25386fd04f2108402982a109a9001e001800712be1d42010c4cd0eba03f200cc3d506ee0712007c6cd04ca055c5de8290800f259c4b182fd0782257c345868505ae000c10183db05ce026c02186150a52259409987a70e420b1c0fd86bf11e6231c46a852b0eda088c44a80bb0d8e0a4c106400392be000c003801912c600844af804b0aa2001c454800f12ba24bc06185bf0c0e112c343811a804305044aa401992d2172c39f83fa801f258c007814112a9003e0038963001e00644af8955125e001c45489630aa2000c16d82f50faa193437c88470ffa085c377899904ce237c2b58534803300944b2400f8006258c010895f12aa003c4b2892f000e154417a87ed0f96174416b8955005e09741f982ad05a2010c1e5867f0cbe1654044400f805e096c12c818f08ba197c00c8377001d0086003895712c600c40a08954800f257c001800712d21cfc13a400992ca23cc35b80090885003e01781f104b609640c781530cbe0f5400c400792aa000c129896504c22724169896312be154430e809b125e00cc4af80031392258c30e892f0136094c4b2826103de0b4c4b385510782001c33584a70f56161c0ff847f0ba21c1425a82d70d0a1a2c3e388f30b2a1b0c4a1876f001e10dc10f833d0491003e4ab86b9096d001e011800304c233bc129896519b2146c4e489630c3a003c384895f00962e045808aeb0a06008401d896702d624bc04d82d31ada15446ad80070b7e181c061842f061e20f43c786cf0261001e384895f00962e0400189c912c618745808aeb0a0633bc1298cd912ca146c0c3851f193a))) (q (ReplayFast.packedGroup 5 0x4242895a80030004001895a800300044ad400592b600064b1895f12a600244b2847f0a36336400a800700020f6c68c866b003607c40058ae908a204fc17a81bf11e63224006852512ba2f5430f800f01e203cc3b884bb002225545ff82e700262c0467786d917020eb403f810d0a06029c1a384690746047417f86cd109a0dbc002801115d2001c000800912ca00540f8800b05ea254c007866b07b600344aa8013075a03c407984bb1702006c2928b010a062ffc5ea810d023a04fc6448cd90a3e1c7464e86fa800b00144b2851b1a3233dc410864705c2007c6ad86f2802300244b2800f0ee2254c00a81f1000e00041ed800b05ea003423f866b0036255c24389550042005c37e400f92a600540f8800700020f6c004800b05ea0034335801b0a4a25744b2800f0a6a255400c801d000e00040048965001e254c00a81f107b6002c17a800d003619ac4aa80190022254c00a81f1000e00041ed800900160bd4006801b0aa219ac4b2800f06621a2c4aa853506b61f54479813f08fe1404446814d004215843be80ef102608c416a875680230b9c2a883310d161a1430f87d5115223cc23f854f0022163c16a87bf08160ae401e80a7014a098412e82d104ae0f2c0a98041022203d40e787c0803b00e42854019802a0f6c185830d0049004e173801507b6158c059801308b9003e00587d511e6254c335895702ca11941d5400d813a09844aa82e70119002600a800702ce0006003801507b60064574800d001e0eb44a9800101e603c425d8b81094e006c0ff895d1602140c5ff8bd5020a04741a388cd00161d4464486090012057c2688b6f08a216ac311861b002a19ac30f84c105da35ac1ad80eb080200d40f381f10a3e0b2c3c38d5b02e206bc1918cef177a1d04190804910160c6c182802d0c8e33dc49c80290592327418c401992a6129c00080090016255c17a84d0801b254c000847912ca1dc43d5872108b5002639c83f8800b35ac285812902d900064a9801b0002109c4ae802f0b9219ac253896507ca008c23f835702ba1c843d5801506b607c409f820b11e60ea42a5815b015615b419881e904760a6416b82a7019d000600a800707b60054011835b12a6129c335801b000e07c4005800108fe0d5c05684b512aa094c165822b003a029c05282a704fa216a000c953094e006c2a8866b0046005426981ff12ba001c25a82ed12aa002c45481f10faa25f412982cb04560014052834d0d261d6c000802700110016005800512a602c4253801b0aa219ac00783310d0a00bc2e4815f0faa034c2ce8ae9075a16ac0ff8bff0c462e041a388cd0ea232241e38cdb1602) (q (ReplayFast.packedGroup 1 0x256c0028003001100060008618801300042a340078002001a001c0010005001635080018002258c002814112a9001e3ef89688007238c4b4400192be) (ReplayFast.packedGroup 0 0x4af80070002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x82000804000000080004000000000000010084020000410000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x82000804000000080004000000000000010084020000410000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x82000804000000080004000000000000010084020000410000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 58, 77, 86, 91, 100, 158, 175, 206, 215, 229, 235] 0x82000804000000080004000000000000010084020000410000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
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
