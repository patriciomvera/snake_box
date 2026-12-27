import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x85)) (.fork (leaf 0x1b627c4d88b) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xe615429813) (leaf 0xf3de0258)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xbdd742e6)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13b8c6)) (leaf 0x1d639c71863)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x17a2b44e88d)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10d613266)) (leaf 0x1ee37c6c8d7))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xdbdb024a)) (leaf 0x2023045e8a1)) (.fork (.fork (leaf 0x19e2bc4888f) (leaf 0x144e82286)) (leaf 0x1f63ac718cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x4207c0e81b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15587a))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x101dfc260)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x121892)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x13766727e)) (leaf 0x3b8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b235c6a8d3)) (leaf 0x1622b44682d)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x11862926c)) (leaf 0x1c23746d8d5))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0xe65c5250)) (leaf 0x1111c7)) (.fork (.fork (leaf 0x1aa2d44c895) (leaf 0x148860)) (leaf 0x1ee3d479873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 19 3 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 26 5 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 12 4 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨⟨(up h 71 [72, 87, 103] (by decide)),(inc h 42 4 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 38 5 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 29 6 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 15 4 (by decide))⟩,(bitC h 34 1 2 (by decide))⟩,⟨⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xfbdf025c)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x11f80e)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x12fe5827a)) (leaf 0x3d0760e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x17e2dc578a7)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x1358ba)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0xe0dba24c)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0x16228448889) (leaf 0x1458da)) (leaf 0x1da3ac6686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xee1cc1b833)) (.fork (leaf 0x14227448821) (leaf 0x2bb))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x107607262)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xd45a1246)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x15a2444688b) (leaf 0x1418d2)) (leaf 0x1e23a4728a9)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xb4d62234)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x139842)) (leaf 0x1be36c6789f))) (.fork (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x12a8a4)) (leaf 0x1b6334658c3)) (.fork (.fork (leaf 0x1422644a889) (leaf 0x15eeb656a)) (leaf 0x1fe3dc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 21 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 36 4 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨⟨(up h 76 [74, 80, 68] (by decide)),(prev h 49 7 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x72064)) (.fork (leaf 0x17a2744d81d) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xf7de825a)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x11e80c)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x12be50278)) (leaf 0x1ca38c628a5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ea3545a895)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x10fe18268)) (leaf 0x3d86f0d81ae3484b056))) (.fork (.fork (.fork (leaf 0xa612c21803) (leaf 0x12681c)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x11218f) (leaf 0x1448d8)) (leaf 0x3b8760eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x15a29416825)) (.fork (leaf 0x1c22844f899) (leaf 0x1578fe))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x103e003fe)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xd0d9a244)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x15226444809) (leaf 0x13a66d280)) (leaf 0x1d239c72869)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0xb0d5a2b2)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x11c63126e)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0xbe13c25847) (leaf 0x129822)) (leaf 0x1d232462889)) (.fork (.fork (leaf 0x1ae27c4b893) (leaf 0x15aeae292)) (leaf 0x1fa3d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 20 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 35 3 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 27 3 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 41, 1] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(bitC h 6 1 2 (by decide)),(pinD h 43 1 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 39 4 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(prev h 0 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 35, 47] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨⟨(up h 75 [73, 79, 107] (by decide)),(inc h 48 6 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x19222424809)) (.fork (leaf 0x14227c4d897) (leaf 0x153876))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xfedf63ea)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x120810)) (leaf 0x17e2dc59897)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x133e604be)) (leaf 0x1ce38c63867)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1da394668c5)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x11562326a)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0xe35bf37c)) (leaf 0x1ae33c638c3)) (.fork (.fork (leaf 0x3485909a12c25049812) (leaf 0x14fe9828c)) (leaf 0x1de3ac7386f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0xea1cc2a853)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xee1a433827) (leaf 0x10a60d264)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xd7da8248)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x14167b284)) (leaf 0x1da3ac7186b)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xb8d6a236)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x13a8c4)) (leaf 0x1ce394718c3))) (.fork (.fork (.fork (leaf 0x1a214427849) (leaf 0x12b8a6)) (leaf 0x1b633c6588b)) (.fork (.fork (leaf 0x1b627c4e89b) (leaf 0x14c868)) (leaf 0x1fe3ec758db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(prev h 37 5 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 14 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 45 5 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(inc h 25 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(inc h 41 4 (by decide))⟩,(up h 117 [118, 113, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩,⟨⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 125 [127, 117, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x5a034)) (.fork (leaf 0x17a2844e89b) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xf5de4258)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xbfd782ee)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x129e4c276)) (leaf 0x1d2394718c5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1be33c4f88f)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x10e615266)) (leaf 0x1be35c63897))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0xdcdb224a)) (leaf 0x1a631461883)) (.fork (.fork (leaf 0x19e2bc4f88f) (leaf 0x145e84506)) (leaf 0x1d638c5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1822844f89d) (leaf 0x1568fc))) (.fork (.fork (leaf 0xd619431843) (leaf 0x102dfe3fa)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xced96242)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x13866927e)) (leaf 0x1e23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d239c728e3)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x11a62d26e)) (leaf 0x1ba36c6a89d))) (.fork (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe75c7250)) (leaf 0x1b232463889)) (.fork (.fork (leaf 0x16e27c4c897) (leaf 0x157ea8290)) (leaf 0x1ea3cc6a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(filled h 25 (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 19 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 34 6 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 26 7 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(inc h 12 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨⟨(up h 71 [79, 87, 103] (by decide)),(prev h 42 6 (by decide))⟩,(up h 117 [113, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(inc h 38 7 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 15 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨⟨(up h 75 [76, 79, 91] (by decide)),(inc h 47 7 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x18620c21803)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x152874))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xfcdf23e2)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0xc758723e)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x13e84c)) (leaf 0x3d0760e81ca388620a4)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1722dc5a8b3)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x11462126a)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0xe25bd24e)) (leaf 0x1ae324638c3)) (.fork (.fork (leaf 0x13625449883) (leaf 0x14d69328a)) (leaf 0x1e23bc758af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xea1942a845)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x10960b264)) (leaf 0x1ea3646a855))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xd5da4346)) (leaf 0x17a2b44e83d)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x13f677282)) (leaf 0x1d239464869)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xb6d66234)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x12263d272)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0xc21442784d) (leaf 0xee5d5254)) (leaf 0x1d63346588b)) (.fork (.fork (leaf 0x1b22844c889) (leaf 0x161ebc296)) (leaf 0x112a23))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 21 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(inc h 6 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 37 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 14 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨⟨(up h 73 [74, 77, 65] (by decide)),(inc h 44 7 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 25 4 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(inc h 40 7 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(inc h 1 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 32 5 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 17 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨⟨(up h 76 [80, 68, 108] (by decide)),(inc h 50 6 (by decide))⟩,(conC h 8 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x610a212422843084)) (.fork (leaf 0x1ba2f45089d) (leaf 0x150870))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12e82c)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xc357f2fc)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x12de54278)) (leaf 0x1d239462865)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1f636c5d89b)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x11161b268)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xdfdb824c)) (leaf 0x1ca334628c3)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x14968b514)) (leaf 0x1da3ac728cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1c22844e899) (leaf 0x2b3))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x105e04262)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xd259d338)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x13623445883) (leaf 0x13b66f4dc)) (leaf 0x1f23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0xb2d5e2ba)) (leaf 0x17e2c45788f)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x11e635270)) (leaf 0x1be36c6b8cf))) (.fork (.fork (.fork (leaf 0x19e17c27847) (leaf 0xea5cd252)) (leaf 0x19e334658c3)) (.fork (.fork (leaf 0x13225c4a889) (leaf 0x15deb4294)) (leaf 0x1f23dc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(prev h 5 4 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 35 7 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(prev h 43 6 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(prev h 39 6 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(prev h 0 6 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 31 4 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 16 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨⟨(up h 76 [75, 74, 68] (by decide)),(inc h 49 5 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0xba1540e815)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x154878))) (.fork (.fork (leaf 0x10aa13) (leaf 0xffdf83ee)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xcad8e240)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x134e624c2)) (leaf 0x1ee39c53867)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ee39c6b8c7)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x116e2626c)) (leaf 0x1f637c6d89b))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0xe45c1380)) (leaf 0x1ce35c678c7)) (.fork (.fork (leaf 0x1aa2744a893) (leaf 0x1478de)) (leaf 0x1de39c6786f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2023c440871)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x133836)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xd9dac248)) (leaf 0x17e2dc5783f)) (.fork (.fork (leaf 0x15e2444788b) (leaf 0x14267d4f8)) (leaf 0x1f63bc758e3)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xbbd702de)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x125e44274)) (leaf 0x1d6394718a3))) (.fork (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xf1ddc256)) (leaf 0x1d636c6584b)) (.fork (.fork (leaf 0x1b62744d88b) (leaf 0x1656c3584)) (leaf 0x2023f47d8f5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 7 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 37 7 (by decide))⟩,(up h 115 [123, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 29 3 (by decide))⟩,(up h 109 [111, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 14 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩,⟨⟨(up h 71 [72, 69, 87] (by decide)),(prev h 41 6 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 33 5 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩,⟨⟨(up h 77 [78, 69, 109] (by decide)),(prev h 51 6 (by decide))⟩,(up h 126 [125, 128, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x87)) (.fork (leaf 0x1422744d895) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xb215429845) (leaf 0xf4de2258)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x11d88a)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x128e4a276)) (leaf 0x3c43c8730e41c630851062)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1da3345688d)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x10de14266)) (leaf 0x1ee35c698c7))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xdc5b124a)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x19e27c4788b) (leaf 0x145683504)) (leaf 0x1f63ac7186b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x14227c4e899) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xce19431823) (leaf 0x1025fd3f8)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xcdd94242)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x137e6827e)) (leaf 0x3d8770e81ce38863066)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be36c6b8d3)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x13783e)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xe6dc6250)) (leaf 0x19231c62889)) (.fork (.fork (leaf 0x16a2744a815) (leaf 0x156ea6290)) (leaf 0x1ea3cc728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 19 5 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 34 4 (by decide))⟩,(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 26 6 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 12 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 71 [69, 79, 103] (by decide)),(prev h 42 5 (by decide))⟩,(up h 117 [113, 125, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 38 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 15 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨⟨(up h 74 [78, 90, 10] (by decide)),(inc h 47 5 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x12620c09803)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xfc5f13e0)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0xc658523e)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x10c177) (leaf 0x130e5a27a)) (leaf 0x3d0760e81ca38852064)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ee39c5b8a7)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x113e2026a)) (leaf 0x1c23646b859))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x12781e)) (leaf 0x1aa33462845)) (.fork (.fork (leaf 0x1a22c448889) (leaf 0x14ce9228a)) (leaf 0x1da394668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1722dc1c837)) (.fork (leaf 0x16629451883) (leaf 0x2bf))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1328b4)) (leaf 0x1ea354698c5))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xd55a3246)) (leaf 0x1fa2f45a89d)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x13e675282)) (leaf 0x1f23a4728a9)))) (.fork (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0xb5d64234)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x12163b272)) (leaf 0x1be35c6785f))) (.fork (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xed5d3254)) (leaf 0x1d636c668cb)) (.fork (.fork (leaf 0x1b22644a889) (leaf 0x14b8e6)) (leaf 0x1ee39c5b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 21 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(inc h 6 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(bitC h 58 0 5 (by decide)),(inc h 36 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨⟨(up h 72 [68, 88, 104] (by decide)),(inc h 44 6 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(inc h 40 5 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(inc h 1 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 32 3 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 17 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x79072)) (.fork (leaf 0x1ba2844e88d) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf8dea25a)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xc2d7e23c)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x12ce52278)) (leaf 0x1ea3a4728c5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ee35c5b897)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x110619430)) (leaf 0x3d86f0d81ae34863056))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xdf5b724c)) (leaf 0x1ca324628c3)) (.fork (.fork (leaf 0x14224447889) (leaf 0x148e8a512)) (leaf 0x1e23b4758cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0xee19c1b827)) (.fork (leaf 0x1c22844f891) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1318b2)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0xd1d9c244)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x13ae6e4da)) (leaf 0x1e23a473869)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xb1d5c2b6)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x1388c0)) (leaf 0x1c237c6d8d7))) (.fork (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xe95cb252)) (leaf 0x1d234464889)) (.fork (.fork (leaf 0x1ae2dc4f897) (leaf 0x14a864)) (leaf 0x1ea3945a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 20 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 35 5 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(prev h 27 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(prev h 43 5 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(prev h 39 5 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(prev h 0 4 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e27c4b81f) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xff5f73ec)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xc9d8c240)) (leaf 0x1ee2dc598a7)) (.fork (.fork (leaf 0x1f61ec3583b) (leaf 0x1346614c0)) (leaf 0x1ee3bc73867)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1be35c678c7)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x13683c)) (leaf 0x1f63746d8d3))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xe3dc037e)) (leaf 0x1ce35c638c3)) (.fork (.fork (leaf 0x16a2644a893) (leaf 0x150e9a28c)) (leaf 0x1de3ac678af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0xea1cc32863)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xee1bc33827) (leaf 0x10ae0e264)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xd8daa248)) (leaf 0x17e2dc5789f)) (.fork (.fork (leaf 0x19a2b44680d) (leaf 0x141e7c4f6)) (leaf 0x1f63b47586b)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xb9d6c236)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x125643274)) (leaf 0x1e63ac728e3))) (.fork (.fork (.fork (leaf 0x1a21842884f) (leaf 0xf0dda256)) (leaf 0x1d636c658c3)) (.fork (.fork (leaf 0x1762744d893) (leaf 0x164ec2298)) (leaf 0x1f63ac6d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 7 3 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨⟨(up h 61 [53, 29, 125] (by decide)),(prev h 37 6 (by decide))⟩,(up h 115 [119, 123, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 14 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨⟨(up h 74 [73, 76, 90] (by decide)),(inc h 45 7 (by decide))⟩,(up h 119 [117, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(inc h 25 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨⟨(up h 70 [86, 102, 6] (by decide)),(prev h 41 5 (by decide))⟩,(up h 117 [118, 125, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩,⟨⟨(up h 77 [78, 73, 93] (by decide)),(inc h 51 5 (by decide))⟩,(up h 125 [117, 109, 93] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x6a054)) (.fork (leaf 0x13a26c4a88d) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x12d8aa)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xc0d7a2f2)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x13c848)) (leaf 0x1ea394718c5)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x17a2d44e895)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x134838)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0xdd5b324a)) (leaf 0x1c631c61883)) (.fork (.fork (leaf 0x19e2bc4780f) (leaf 0x146685508)) (leaf 0x1f63ac5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x14227c1081f)) (.fork (leaf 0x14227c4e821) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1035ff3fc)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x122814)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x15224444809) (leaf 0x140850)) (leaf 0x1d239c728c9)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1de3ac738e3)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x11b62f26e)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0xa213c2580f) (leaf 0xe7dc8250)) (leaf 0x1a232462889)) (.fork (.fork (leaf 0x1ae2dc4c897) (leaf 0x1498e2)) (leaf 0x1f23d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 12 7 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩,⟨⟨(up h 71 [87, 103, 7] (by decide)),(prev h 42 7 (by decide))⟩,(up h 117 [125, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 15 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1322240c809)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xfe5f525e)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xc7d8830e)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x13365f4bc)) (leaf 0x1de3a4738c7)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1a2334648c5)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x114e2226a)) (leaf 0x1f23646b859))) (.fork (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xe2dbe37a)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0x13625c49883) (leaf 0x14685c)) (leaf 0x1de3ac738cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xa213c2684b)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x109e0c264)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x124818)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x142854)) (leaf 0x1f63bc768eb)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xb7d68236)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xf61d439853) (leaf 0x12363f272)) (leaf 0x3846f0dc1b034050060))) (.fork (.fork (.fork (leaf 0xa213c26811) (leaf 0xeedd63aa)) (leaf 0x1d633c658c3)) (.fork (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1626bd296)) (leaf 0x3e47b0f41d03605c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(prev h 6 6 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(prev h 37 4 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩,⟨⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(prev h 14 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 25 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 117 [118, 119, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 2 2 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 57 [58, 61, 41] (by decide)),(inc h 32 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 17 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩,⟨⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 50 7 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x640a813024043084)) (.fork (leaf 0x1ba2744a88d) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xfb5ef25c)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0xc4581300)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x13d8ca)) (leaf 0x1ea39462865)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1da394568a5)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x111e1c268)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0xe05b924c)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x16224446889) (leaf 0x149e8c516)) (leaf 0x1fa3b4758ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822844e891) (leaf 0x2b7))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x106605262)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x123816)) (leaf 0x1822f45a89d)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13be704de)) (leaf 0x1d239c64869)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x11a804)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x11f637270)) (leaf 0x1be36c6b89f))) (.fork (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xeb5cf252)) (leaf 0x1d633c668cb)) (.fork (.fork (leaf 0x1722644b889) (leaf 0x15e6b5568)) (leaf 0x1ee3cc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 21 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(prev h 5 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(prev h 43 7 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 39 7 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 31 6 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 16 7 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨⟨(up h 76 [75, 68, 92] (by decide)),(prev h 49 6 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x130830)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xcbd9031e)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13f8ce)) (leaf 0x3d8770e81ce31853066)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ba36c668cb)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x11762744c)) (leaf 0x1f636c6589b))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0x1288a0)) (leaf 0x1ce35c63847)) (.fork (.fork (leaf 0x16a2744c895) (leaf 0x153ea028e)) (leaf 0x2023c4748d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x2023f44087d)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x10ce12266)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x12589a)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0x142e7e4fa)) (leaf 0x1f63bc7586b)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xbcd722e2)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x126e46274)) (leaf 0x1d639c718c3))) (.fork (.fork (.fork (leaf 0xc214426811) (leaf 0x12c828)) (leaf 0x1a23346288d)) (.fork (.fork (leaf 0x1b62744d81b) (leaf 0x165ec4586)) (leaf 0x2023e478881))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(prev h 7 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 29 4 (by decide))⟩,(up h 109 [101, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨⟨(up h 74 [76, 78, 90] (by decide)),(inc h 46 6 (by decide))⟩,(up h 120 [116, 128, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 26 4 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(prev h 41 7 (by decide))⟩,(up h 117 [119, 125, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 33 7 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩,⟨⟨(up h 77 [78, 109, 13] (by decide)),(prev h 51 7 (by decide))⟩,(up h 128 [124, 120, 64] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x7)) (.fork (leaf 0x1b627c4d81b) (leaf 0x168eca592))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xf45e1258)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x11d80a)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x128649276)) (leaf 0x1e63ac71863)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba3344e88d)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x10d613424)) (leaf 0x1b235c63897))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xdbdb035e)) (leaf 0x202304588a1)) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0x145683286)) (leaf 0x1f63ac718ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1025fd260)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xcd593242)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x1376674cc)) (leaf 0x3d8770e81ce38853066)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ba36c6a8d3)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x118e2a26c)) (leaf 0x1c23746d8cd))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0xe65c5388)) (leaf 0x1151c7)) (.fork (.fork (leaf 0x1aa2d44e895) (leaf 0x1488e0)) (leaf 0x3d87a0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 19 4 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 34 3 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 26 5 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 12 4 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(inc h 42 5 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 8 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(prev h 38 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 29 7 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 15 4 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩,⟨⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 47 1 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x11620c05803)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xfbdf03de)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x11f88e)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x10a177) (leaf 0x13065927a)) (leaf 0x3b0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1de39c578a7)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x11361f26a)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0xe0dba372)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0x1a228448889) (leaf 0x14c69128a)) (leaf 0x1e23b4668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xf61cc1d833)) (.fork (leaf 0x14e29451883) (leaf 0x2bd))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x132834)) (leaf 0x1ea3746a8d3))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xd4da2246)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0x19a2444688b) (leaf 0x13de74282)) (leaf 0x1e23a472869)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xb5563234)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0x1398c2)) (leaf 0x1be35c6789f))) (.fork (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xecdd2254)) (leaf 0x1d6334658c3)) (.fork (.fork (leaf 0x1722644a889) (leaf 0x14b866)) (leaf 0x1ee39c6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 21 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(bitC h 58 0 4 (by decide)),(inc h 36 5 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 13 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(inc h 44 5 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(inc h 40 4 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 17 3 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩,⟨⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x73066)) (.fork (leaf 0x1ba2844e895) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf85e925a)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x11e88c)) (leaf 0x16a2cc51833)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x12c651278)) (leaf 0x1ca38c62865)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1be35c4f897)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x110619268)) (leaf 0x3786c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xdedb624c)) (leaf 0x19a324628c3)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x148e8a288)) (leaf 0x1e23b4758e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0xde19c17827)) (.fork (leaf 0x1822844f891) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x131832)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0xd159b244)) (leaf 0x17a2ec5983b)) (.fork (.fork (leaf 0x19226444809) (leaf 0x13ae6e280)) (leaf 0x1e23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0xb155b2b4)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x138840)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1298a2)) (leaf 0x1b234464889)) (.fork (.fork (leaf 0x1ae2dc4b893) (leaf 0x15b6af292)) (leaf 0x1ea3946a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 20 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 35 4 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 27 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(inc h 43 5 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 39 5 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(prev h 0 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 35, 103] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨⟨(up h 75 [73, 91, 107] (by decide)),(inc h 48 7 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x13a2340e80d)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1538f6))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xff5f725e)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x120890)) (leaf 0x1ee2fc5b8b3)) (.fork (.fork (leaf 0x1f61ec3983b) (leaf 0x13466127c)) (leaf 0x1ce38c53867)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea3946a8c5)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x115623444)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0xe3dc024e)) (leaf 0x1ce33c638c3)) (.fork (.fork (leaf 0x13a2644a893) (leaf 0x15069928c)) (leaf 0x1fe3bc758af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x20238440861)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x10a60d418)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xd85a9248)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x19a2744680d) (leaf 0x141e7c284)) (leaf 0x1f63b4758ab)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xb956b236)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xee1cc29833) (leaf 0x124e42274)) (leaf 0x1ce394718a3))) (.fork (.fork (.fork (leaf 0xc214427811) (leaf 0xf05d9256)) (leaf 0x1d633c6588b)) (.fork (.fork (leaf 0x13e2744d81b) (leaf 0x14c8e8)) (leaf 0x1f63cc758db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨⟨(up h 61 [57, 29, 125] (by decide)),(inc h 37 6 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 14 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨⟨(up h 74 [73, 76, 78] (by decide)),(inc h 45 6 (by decide))⟩,(up h 119 [117, 127, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(prev h 25 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 70 [78, 102, 6] (by decide)),(inc h 41 5 (by decide))⟩,(up h 117 [118, 125, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 57 [59, 41, 25] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 18 3 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩,⟨⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 125 [121, 117, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x6704e)) (.fork (leaf 0x1422744d81d) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x12d82a)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xc05792f0)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x12a64d276)) (leaf 0x1d239471865)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1de33c5788f)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x10e615428)) (leaf 0x3d86f0d71a43184b056))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xdcdb2362)) (leaf 0x1c631461883)) (.fork (.fork (leaf 0x15e27c4780f) (leaf 0x146685286)) (leaf 0x1f63ac6586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1422741081d)) (.fork (leaf 0x1c22844f89d) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1035ff260)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xcf597242)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x13224444809) (leaf 0x1386694d0)) (leaf 0x1f23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1da3ac728e3)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x11ae2e26e)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0xbe1442784b) (leaf 0xe75c738c)) (leaf 0x1d232463889)) (.fork (.fork (leaf 0x1ae27c4c897) (leaf 0x149862)) (leaf 0x1f23d4728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(filled h 38 (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 34 7 (by decide))⟩,(up h 114 [113, 116, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 26 7 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 12 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨⟨(up h 71 [79, 87, 7] (by decide)),(inc h 42 7 (by decide))⟩,(up h 117 [125, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(prev h 38 7 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 37, 47] (by decide)),(prev h 15 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x12222408809)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1528f4))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x12f82e)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0xc758730c)) (leaf 0x17e2e45b897)) (.fork (.fork (leaf 0xfa1ec3983b) (leaf 0x13365f27c)) (leaf 0x1d239c718c7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1ee3cc5b8b3)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x114621440)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x18e19c27847) (leaf 0xe2dbe24e)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0x1a625449883) (leaf 0x14d693524)) (leaf 0x1e23bc678af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0xde19c27847)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x10960b414)) (leaf 0x1ea35462855))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xd65a5348)) (leaf 0x1822fc5b8af)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x13f6774ec)) (leaf 0x1d239454869)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x11b806)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x122e3e272)) (leaf 0x202384688a1))) (.fork (.fork (.fork (leaf 0xe21442784d) (leaf 0xee5d53a8)) (leaf 0x1b633c658c3)) (.fork (.fork (leaf 0x1b22e44c889) (leaf 0x161ebc576)) (leaf 0x2023e47b8f5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(prev h 6 5 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨⟨(up h 61 [62, 57, 29] (by decide)),(inc h 37 4 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 14 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(up h 73 [74, 65, 105] (by decide)),(prev h 44 7 (by decide))⟩,(up h 119 [120, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 25 4 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(prev h 40 7 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 32 6 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 17 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩,⟨⟨(up h 76 [68, 92, 108] (by decide)),(prev h 50 6 (by decide))⟩,(up h 124 [123, 122, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2402803004003004)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xfadee25c)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xc3d802fe)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x13d84a)) (leaf 0x1ea3b472865)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x17a2d4568a5)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x11161b434)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xdfdb836e)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0x14224446889) (leaf 0x149e8c288)) (leaf 0x1da3ac728ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1622b41882d)) (.fork (leaf 0x1422744c821) (leaf 0x2b5))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x105e04406)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xd2d9e33a)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0x13623c45883) (leaf 0x13be70280)) (leaf 0x1f23a473869)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0xb355f2bc)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x11ee36270)) (leaf 0x1fe37c6d8d7))) (.fork (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xeadce252)) (leaf 0x1b633c668cb)) (.fork (.fork (leaf 0x1422644b889) (leaf 0x15e6b5294)) (leaf 0x1f23dc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 21 3 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(prev h 5 5 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 13 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(inc h 43 7 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(inc h 39 7 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 31 5 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩,⟨⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 16 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨⟨(up h 76 [75, 80, 68] (by decide)),(inc h 49 6 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x13a2540e815)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x1005f93f0)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xcb58f240)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1021fc3b85f) (leaf 0x13f84e)) (leaf 0x3d8770e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1a233c668cb)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x11762726c)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0x128820)) (leaf 0x1ae33c63847)) (.fork (.fork (leaf 0x1aa2d44a893) (leaf 0x15369f28e)) (leaf 0x1de33c5786f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2023e440879)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x10c611266)) (leaf 0x1b235c698c7))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x12581a)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0x19e2444788b) (leaf 0x142e7e284)) (leaf 0x1f63bc758ab)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xbc5712e0)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x126645274)) (leaf 0x1e63ac738e3))) (.fork (.fork (.fork (leaf 0x1a214427811) (leaf 0xf25dd256)) (leaf 0x1da344668c5)) (.fork (.fork (leaf 0x1b62ec4e89b) (leaf 0x165ec4298)) (leaf 0x2023f47d8bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 7 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 29 4 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩,⟨⟨(up h 74 [73, 90, 106] (by decide)),(inc h 46 5 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 26 3 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(up h 71 [72, 69, 103] (by decide)),(inc h 41 7 (by decide))⟩,(up h 117 [119, 125, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 33 6 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 18 7 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩,⟨⟨(up h 77 [78, 93, 109] (by decide)),(inc h 51 7 (by decide))⟩,(up h 126 [125, 128, 94] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x4f01e)) (.fork (leaf 0x1422744d88d) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xf55e3258)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xbf57723a)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x12964b276)) (leaf 0x1161e3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x17e2bc4f88f)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x10de14426)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xdc5b1360)) (leaf 0x18e31461883)) (.fork (.fork (leaf 0x19e2bc4788b) (leaf 0x145e84286)) (leaf 0x1d638c6586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x14227c4e891) (leaf 0x15687c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x102dfe260)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xce595242)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x137e684ce)) (leaf 0x3d8770e81ce388630a6)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee3cc6b8d3)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x1378be)) (leaf 0x1ba36c6a8cd))) (.fork (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xe6dc638a)) (leaf 0x1a232463889)) (.fork (.fork (leaf 0x16e2644b893) (leaf 0x1576a7290)) (leaf 0x1ea3cc6a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(filled h 14 (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 19 6 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 34 5 (by decide))⟩,(bitC h 48 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 26 6 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 12 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨⟨(up h 71 [69, 87, 103] (by decide)),(inc h 42 6 (by decide))⟩,(up h 117 [113, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(prev h 38 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 38 [54, 6, 102] (by decide)),(prev h 15 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨⟨(up h 75 [76, 73, 91] (by decide)),(inc h 47 6 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x14620c11803)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xfcdf225c)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0xc6d8623e)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x1021e43b859) (leaf 0x13165b27a)) (leaf 0x3d0760e81ca38862064)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1622bc568ab)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x113e2043e)) (leaf 0x1f23646b8c9))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x12789e)) (leaf 0x1ca33462845)) (.fork (.fork (leaf 0x340580a012223846010) (leaf 0x14ce92522)) (leaf 0x1e23bc758e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x20230440841)) (.fork (leaf 0x1c629451883) (leaf 0x63e))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x108e0a264)) (leaf 0x1ea3646a8c5))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xd5da4246)) (leaf 0x17a2d44e83d)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x13ee76282)) (leaf 0x1f23a472869)))) (.fork (.fork (.fork (.fork (leaf 0x107125) (leaf 0xb6565234)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x108a0f) (leaf 0x121e3c272)) (leaf 0x1be35c4f85f))) (.fork (.fork (.fork (leaf 0xa213c26849) (leaf 0xeddd4254)) (leaf 0x1b63346588b)) (.fork (.fork (leaf 0x1722844c889) (leaf 0x1616bb296)) (leaf 0x1ee35c5b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(inc h 6 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 60 [59, 64, 44] (by decide)),(inc h 36 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 44 6 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(finish h)⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 25 3 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(inc h 40 6 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 3 (by decide)),(inc h 1 6 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 32 4 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 17 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨⟨(up h 76 [80, 68, 92] (by decide)),(inc h 50 5 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2102202402803004)) (.fork (leaf 0x1422744681d) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf95eb25a)) (leaf 0x1de33c6384f))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xc357f23c)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x12d653278)) (leaf 0x1d2394628a5)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x14227c4e89b)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x110e1a268)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xdf5b736c)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0x16224447889) (leaf 0x14968b288)) (leaf 0x1e23b4758ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1822844e899) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x105603262)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xd1d9c336)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x13b66f280)) (leaf 0x1f23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0xb255d2b8)) (leaf 0x1de2c4578a7)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x11de34270)) (leaf 0x1c237c6b89f))) (.fork (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xe9dcc252)) (leaf 0x1d236464889)) (.fork (.fork (leaf 0x1ae2dc4b817) (leaf 0x14a8e4)) (leaf 0x1ea3545a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 20 7 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 5 4 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 35 6 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 27 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(inc h 43 6 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 39 6 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(prev h 0 5 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 31 3 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 16 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xffdf825e)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xca58d240)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1021f43a86d) (leaf 0x134e6227c)) (leaf 0x1de39c63867)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1de39c678c7)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1368bc)) (leaf 0x1f63746d89b))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0xe45c124e)) (leaf 0x1ae31c61847)) (.fork (.fork (leaf 0x16a2744a893) (leaf 0x14785e)) (leaf 0x1de39c678af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0xee1cc33863)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xee19c23827) (leaf 0x10ae0e41a)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xd95ab248)) (leaf 0x1fe2fc5b8af)) (.fork (.fork (leaf 0x13e2444788b) (leaf 0x14267d284)) (leaf 0x1da3ac6586b)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xba56d236)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x125643484)) (leaf 0x1d6394718c3))) (.fork (.fork (.fork (leaf 0xe214427811) (leaf 0xf15db256)) (leaf 0x1d636c6588b)) (.fork (.fork (leaf 0x1b62744d893) (leaf 0x1656c3298)) (leaf 0x1f63ac6d87b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 7 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 62 [64, 58, 54] (by decide)),(inc h 37 7 (by decide))⟩,(up h 115 [119, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 14 7 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩,⟨⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 51 [59, 35, 19] (by decide)),(prev h 25 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨⟨(up h 71 [72, 69, 79] (by decide)),(inc h 41 6 (by decide))⟩,(up h 117 [118, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 33 4 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩,⟨⟨(up h 77 [78, 73, 109] (by decide)),(inc h 51 6 (by decide))⟩,(up h 125 [117, 109, 61] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x6d05a)) (.fork (leaf 0x13a26c4681d) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xb215422815) (leaf 0xf75e725a)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xc157b2f4)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0x13c8c8)) (leaf 0x1ea39471865)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ba3544e895)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x1348b8)) (leaf 0x3d86c0d71a43184b056))) (.fork (.fork (.fork (leaf 0xa611c21803) (leaf 0xdd5b3364)) (leaf 0x1a632c61883)) (.fork (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x144858)) (leaf 0x1d632c5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0xda19416825)) (.fork (leaf 0x1822844f899) (leaf 0x15787e))) (.fork (.fork (leaf 0xe619431823) (leaf 0x103e00260)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x122894)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x19224444809) (leaf 0x1408d0)) (leaf 0x1d239c728a9)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1f63cc758e3)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x11be3026e)) (leaf 0x1ba36c6685d))) (.fork (.fork (.fork (leaf 0xbe14427847) (leaf 0xe7dc838e)) (leaf 0x1b232462889)) (.fork (.fork (leaf 0x16e27c4b893) (leaf 0x15a6ad292)) (leaf 0x1fa3d4728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 20 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 114 [113, 122, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 12 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 117 [101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 15 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨⟨(up h 75 [73, 79, 91] (by decide)),(inc h 48 5 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x15222414809)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xfedf625e)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xc8589310)) (leaf 0x1ee2e45b897)) (.fork (.fork (leaf 0xfe1ec3983b) (leaf 0x133e6027c)) (leaf 0x1ce38c638a7)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ba354668c5)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x114e22442)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0x107147) (leaf 0xe35bf24e)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x1a626c49883) (leaf 0x1468dc)) (leaf 0x1de3ac738af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1a233c2884f)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x109e0c416)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x124898)) (leaf 0x1822fc5789f)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x1428d4)) (leaf 0x1f63b4758e3)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xb8569236)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x13a844)) (leaf 0x1d639c728e3))) (.fork (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12b826)) (leaf 0x1d636c678cb)) (.fork (.fork (leaf 0x13e2744d88b) (leaf 0x1626bd578)) (leaf 0x1fa3ec758db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 6 7 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨⟨(up h 61 [63, 57, 29] (by decide)),(inc h 37 5 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 3 (by decide)),(inc h 14 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(prev h 25 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 2 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩,⟨⟨(up h 77 [78, 79, 69] (by decide)),(prev h 50 7 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x13a2544681d) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xfb5ef3dc)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0xc4d82302)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x12f65727a)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ea3945a8a5)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x111e1c436)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0xe05b9370)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x14585a)) (leaf 0x1da3ac668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1c22844e891) (leaf 0x2b9))) (.fork (.fork (leaf 0xd219431845) (leaf 0x106e06262)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x123896)) (leaf 0x1822f45689d)) (.fork (.fork (leaf 0x13a2444688b) (leaf 0x141852)) (leaf 0x1d239c54869)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xb4561234)) (leaf 0x17e2bc5582f)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x11fe38270)) (leaf 0x1be36c6b85f))) (.fork (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x12a824)) (leaf 0x19e3346588b)) (.fork (.fork (leaf 0x1b22644b889) (leaf 0x15eeb6294)) (leaf 0x1ee3cc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 21 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(prev h 5 7 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(inc h 36 3 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 31 7 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩,⟨⟨(up h 76 [75, 68, 108] (by decide)),(inc h 49 7 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x13e25c0f817)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1308b0)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x121812)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x136e6627e)) (leaf 0x3d8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f63ac6d8cb)) (leaf 0x1da2b45582d)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x117e2826c)) (leaf 0x3786e0db1a43284d05a))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0xe5dc4250)) (leaf 0x38c398670c818e30843046)) (.fork (.fork (leaf 0x1aa2744c895) (leaf 0x1546a128e)) (leaf 0x2023c4688b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x2023fc4087f)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x10ce12422)) (leaf 0x1be3646b8c7))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xdb5af24a)) (leaf 0x2023045f8a1)) (.fork (.fork (leaf 0x19e27c4888f) (leaf 0x143856)) (leaf 0x1de3ac5586b)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xbd5732e4)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13b846)) (leaf 0x1d639c718a3))) (.fork (.fork (.fork (leaf 0xe615429843) (leaf 0x12c8a8)) (leaf 0x1a23346284d)) (.fork (.fork (leaf 0x1b627c4d893) (leaf 0x14d86a)) (leaf 0x5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 38 4 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 29 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 15 3 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨⟨(up h 74 [76, 78, 106] (by decide)),(inc h 46 7 (by decide))⟩,(up h 120 [128, 104, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 26 4 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 12 3 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 117 [119, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩,⟨⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 52 0 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x386e18e82f49c331b5436d88209c271a6c7094e1790261f642d787570e79385670286731c271a7c6b14e11837a3572707c4ef114613a2706c0c5018e3582705c7d70f8e0bf2704c64b0c9e357a703c61f10153816406866f1a8a19ca701c30f0a3d380610081ff1ab937fe0f381ed1ac137f662b8c669b6336c45764dfb9b622baa6fccdb115d137de6d88ae69beb36c45724d939b2628226f9cd93140d37c66c98a049bdf364c5014ded9b2628026c6cd8d13f537ae6c689f89bd336344fb4de79b1a27d26f2cd8d13e536466c889dc9bc736444ed4de19b2227626efcd9113ad37766c889d49bb7369c4e64dd99b1e25da6ebcd8f12e937566c789729ba7363c4b84dd19b3625526cacd951289373e6ca89429b2f365c49b4d8b9b2e24d26d0c9271b42362c48c4dcd9b4224526e5c8050b7d3726402838e9b8f200c0d64dc58ffe03926e1c80300e137062dc873a9b7f13bc44584ec9b7b121c2764dbb89e211d42674db988a611544104db79022167c3a687229b6b02f44034db395fe16f45804db195c235ac5714daf93be11f44f04dad8a8a151c2a4854b1ac618fc32188209b57060c24885389b53019c0314d87899e22042664d81929a253c6c1c3c5101136464e88d6913a536364f7849313e136264ef885113c1361650584b11419364e4fe8d7113fd36964de89bb109626426cfc9a5015e269a6d3cda7136e26944d38d991b4e36746c789b71b3e259c4bb89891b4e363c6cd89b71b3e26e44ce899f132226144ba8da512c936664bd884912f9367e4d389a512ba20fc4af4da79b4e367c6c789791b3a25ac6cc895b1b2a252c6c98d851b1236346c88d831b02319463188da9b0336044744d839b0623da6c8cd91120136366c6890e9b13362448f4d859b0a24ba6c9cd931279367e6c78d9d1b3636546cb898d131e25ec4be897712ce25a44ae895f12ae251449b8d9f1b16361c48b89191226241c66e89049b3f249c49089230166367a6d3cd8f1b3a366c4d089a31322368c4c4897712d236964aa894d1076253a6d1c99112f621144be4da19b42240c6b289049b43361c4834d9f8866201a6c7c96d1ade25ba6cecd9b1b3225626cdcd9b1b3a363c6c58d87125224ac49189171232244c4838cdb120936766cb89389b3736544a34d999b32365c6c9893a9b3336544a44d97926235b44994d95927e359c4a04d939b0a363c4964d859b12361448e4d899b1a36244864d8d9b22363447f4d919b22364c6318c6111b1364e6c088e69b23360c47a4d8f9b0a362c48d4d859b1236144854d899b1a362447e4d8d9b1a363c6308c5f11ad363e6c088e49b1b360c4794d8b9b0a361c4844d859b12361447d4d899b12362c62f8c5d11a9362e6c088e29b13360c4784d879b0a23e46c38d8918b631644684d899b02237a6c3cd8311d936166c28d8718ba316c4694d879b0223826c2c8ef1b07200c4754d818ffe23726bfc00910fe002a6bec00910fa002a6bdc00910f6002a6bcc00910f2002a6bbc00910e6002a6bac00910ce002a6b9c0051062001a6b8c005105e001a6b7c005105a001a6b6c0051056001a6b5c0011052000a6b4c001104e000a6b3c001104a000a6b2c0011046000a6b1c805100220726b0c8030ffe206a6afc801100a20626aec7ff1006205a6adc00b0ffa00226acc7fb0015355e3fc800a9aab1fac0054d538f7e002a6a8c7bd0015353e375800a9a9b175c0034d4b8baa001a6a4c5d3000d351e2e880069a8b173c0034d438b9a001a6a0c5cb000d34fe2e480069a7b171c0034d3b8b8a001a69cc58f000534de2c680029a6b162c0014d338b12000a698c587000534be2c1800a9a5b16040054d2b8afe002a694c4a7000d349e25280069a4b128c0034d238942001a690c49f000d347e24e80069a3b126c0034d1b8932001a68cc497000d345e24a80069a2b119c0014d1388ca000a688c4630005343e1f580069a1b0fa40034d0b87ce001a684c3e5000d341e1f180069a0b0f840034d0387be001a680c3dd000d33fe1ed800699fb0f640034cfb875e000a67cc3ad000533de1d5800299eb0ea40014cf3874a001a678c3a3000d33be1d0800699db0e7c0034ceb873a001a674c39b000d339e1cc800699cb0e5c0034ce3872a001a670c393000d337e1ad800299bb0d640014cdb86ae000a66cc00706aa001266bc00706a6001266ac00706a20012669c007069e0012668c007069a0012667c00706960012666c00306920002665c003068e0002664c003068a0002663c00306860002662c00306820002661c003067e0002660c33b001132fe19b8008997b0ca40044cbb864e002265cc2e9001132de11d8008996b06cc0024cb383620012658c191000132be0c78000995b06340004cab81f60012654c0f90009329e07b8004994b03d40024ca381b60002650c0850009327e0418004993b02040024c9b80fe001264cc07d0009325e03d8004992b01e40024c9380c20002648c05f0001323e02d8004991b01640024c8b805e0002644c02d0001321e0158000990b00a40004c83804e0002640c025000131fe0028023000d31f60028021000d31ee002801f000d31e6002801d000d31de002801b000d31d60028019000d31ce0008017000531c60008015000531be0008013000531b60008011000531ae000800f000531a6000800d0005) (q (ReplayFast.packedGroup 6 0x35b46408c831aca3a747268e4f0f3e39dc70e8e6710113b0e37f86fd1abd39662f1860a9a17077c4054d3394862962722c69511261a3a727c0c1100d393674e8035006e00cc64680391ada32046418d650f3e39dc72684af1a3d39367268e4f1c3939367268e771c8a201c06185790f3e39846998d0b1cb2202c11b8ec29a17203c2f2860d0c1622b46b18d0b19fa0ecc6884d338f3e10942118d33101e0fdc6af846f101134466888d5e9cb3396474586e50b263afc67e8d629a6734cc6a2880b046e203c2f0860b0b2634c475e8d63112a396a6a2ce8b1a8a1b9468a4e4d9c9a1b9c3cf8e451c3a396473b8e611d863b146af83d119ee3a7c3494ec588de2022761ce591a66178c30585931a62358c67e86929a7319dc4064e558b721edc72a4d158b26345475f4ea584823a92699cd331a72182a760c695112a1a4a75fc5b11a661a4a6a2ce591a8a108a75ec5931a66358c1e6868a9a17342c68384229d770a8440f4eb99ce2183275bc80702fa030a75ac48d0e753ace60c8d7918353ac642f815a9c9b201c0bd80c29a2b33fc6b14e579a06395a73ec1791cf539e612382fe9ca3176c35f4e5397e22fcc3ae875f1ac5370e0c280c2991f030c4034e6b9ac6167433b4e3f8dba389a74ece9d006a00e401b8d6d1aca1e7c73b8e67101139b62ba85791b69321612088109cc7201c41e80bc9ccf399c1de8e63101d3a7664180331d3a399c6468039190a32047368e3f1cd6323c3cf8e771906320464280330072323401b80351d3a39b41eb8e671d1638fc7358d6d1aca10947308dc31ca6320c6408c85006600e46468037006a3a747368e611cce108c1eb8e8b1c7e39ac2bc8d6d1aca31a440785db1ca218343138e751cf2122c2428d5f1a8a34cc6988e7c9ca7203c2ed83f71ca612bc3da87911a2a39ba643c4af0f21323e1eb8e9d191e31e463a8c87190231b46348e4c9a272da45bd4e95895e1ed42ee8e949cdf34d46af4e53884a0fdc2bc84231d16394c24584851abe35146998d311cf9394e730842507ee394c40882471cde203418584230bb618343138e750a8214e40a287e705f939ae41e8147100e39ac0ad4e43978235dc5e14dc3902a1fcc4074eab986a3aaa71fc033007238fc4074e4d9c9a370a737ce611cde390c6af848b1a261502757c80702fa02f2756c87105f9345e12382f69c93392468b8ea29c9b393403982e7035d3a7e74f83b31ac53a1e7438c3e9d573a1c61e4e999d322032754c74b0e922082753c5e50c153a9618582fe9d471d044094cfb99f610f2750cd471a961822731c3b71cc53a7e69d8d3d0c1133ee443843e9aaf05146ab88089d37068474d4d578a8e150274dc5a71021347e2658d1f09913a7674e8e9b006a00dc01980391ada3594373879f1c8a39dc40783f10bca109c305860d0d7e34146998d4319ee357c6b184b308d6132272ccd091cb2358a724cd271a46131a74ece9b006600e470ece451cee371a74dc035006e00e46b68d651d36393e3cf8e451cee20241db83bd1cc6203a72cce591a92182274dce9b102a201c05a83d7006a00dc0198039190a320c6b68d651c9e202c11b880f0d9a38fc7148569084a108c1fb879f0bca12bc730860b0c1a132c6a18d1f1012358c2378d0d1abe196469886929c9f3a6c40a8807016a0f5c01a8037007200cc6428c831ada35943728e4f0dca205401a8037006600e46428c831ada3594198879f1c8a203c71f81591cee051421284231cc2202470e83f708de35146af86591d39393e3cf85dd095e1ed43c88e4f095e17743cf8e451d163a0c3068d350c52189c72481591cee051421284231cc2132c4048e1d1cea34542798d450a46357c6ab8cfb0d221f843ed88209d3b16c43494e858fc63a1274dc7f3101d3a6610c8869043539666848e589d2f13cc2764e95919e1e42749c4f309ee2082748cbf1051a2fca747cc29062630aa746c62311161882745c60b11761822744c6ab10413a1e61c8d7b18753a0674088069a2f345c68c84c69d0b124429b4e838c561e8c3064e81886e225c21c4e7f87ee1092688cd131a221502724c5591c92109468a83f51abd39f636c86929cf704f40ac4e458d9a203a736ce671cda15647224e798a8222ac29c4e778ac2202273acd0b1a42358a739c4e5114e139a737c4231cc2342c6908e231cdd39c6314862b104139be6b1859d0c1139b60ae8db51cd715a46e3c425112e108a726ce4b1c9a371c734c5bd1025399e366880e9ccb34346b14e639cc211bc23a8d5f1ac617842c9860a9cc3132445384c69a8b34347118d631a8a182272fc5b10c313976133886904d1396e68686929cb335146b14e579a9a358a72ac80b0c3622ec30c4e3f8ab238fa70ace151019394e2388d5f0bb216643054e518cc214541fb83b09c9f1fdc4074e4d9016392c43581de9c97078c4054e498ab212d471d4e4785f22052722ce3f101d390e2ec8e418b2e182a71fc6cd07f6109271ec3d71b8538ee1b8879f099138e60dd81b71ab938de408826304d632a41448d609c2306fc7084e358d1634fc3484e3381e609e2718c5010a0a384a717cd6908de12cc2344e2d9ad2051424784689c5716d43454e2982c6218c0ae4e278d2622e43484e258c3a22dc3104e238c5a189c6b14e218662050408c81589c3f0dbc316860e9c3b202423a85470a4d) (ReplayFast.packedGroup 6 0x3cee6a38d4b1e763a82806c15b10b2057a805c8090a4e224429250099ae20a2c075812f01c603f2803c81505fe218c17c4e639cc6393a72ece5d10213a36746880aa00b0bf440a500385ea2052800c2ff10293ffe13c88129ffb148c4044ffb8a4220227fcc52710113fde6ba85849feb08544064ff39ad616427f8c73d10253fbe3a288129fdb1cfc4094d7b9af61fb27f5c73b10253fa63a188129fcf18644054d7d9afa0ce27f2cd6f07d93f8e33a880c9fc319c44064fdf9ad6064a7eec67310193f6e6b683a69fb335dc3764e259c4a202a7ebc62310153f5630e880a9fa7098c4084fd19ad203727e7c21310193f3610b880c9f9708644064fc9843a20327e3cd7704793f166b884a89f87359c0314fc19aca00c27dfc6bf101d3ef66b981b49f7709ac4084fb984ce20427dbc26510213ed613488109f6709ec4094fb18506204a7d7c28110253eb613f88129af335e41754fab9ada01727d4cd6908d13e9e6ba818a9f4b07744054fa38e4620427d0c72510213e7e39388109f3b07944054f9b83b6202a7ccc7c310293e5e28f88089f2b1c7c4084f938176201a7c8c0b9100d3e3e17b88149f1b10f44034f8b9ace0ec27c4c441100d3e1e21b88069f0b10fc4034f838872201a7c0c43b100d35fe6bf833c9eff0a3c149881e9efb12bc3cf84cc9b3335a4289848b08d13cee45e860e9edb20443d28ee31d9537866f08f6d138a36944dd89bd138e113440389a71356265479d897b012e25f26cac97b12fa100c4074f6d9eda36544d389a51b3236544d28f6d1efa3cec4cb897f1ba63ca46c08dcf1b163cdc6e689111066244a6ccc991132a366479d4f7d92f602344be4f7b971e32045c84f798382070c6ae4f77947a13e451f4f75849635727b9c0bf100d36f62788dbc9ddf383c77784f51ac53dc635886b310413cde79b89249b2b36544d74e8f9d1e30ba7b7ce8f18593db66ca89b09b0336044a84f299e5225827b5c80907823da640485490a453d9e6088c131ece0b8c4094f6798221ec46094f65969a07bc5a74f63951a15345474f619012151c23a85269ebf2e3c3508b909ebb35cc6b04f5b958e3d045624f5995322a344328a8e9eaf2d343178b4e9eab0b7440587b905ae204a7a9c0f305013c5e7118f171ac53d4634e869910413d3e32686511c37386c40a4f4d9022067c7a5c30b04c53d2616d8103056d3d1e2f48f4586d2182a7a1c4b3096e357a7a0c1830afa201a79fc16b02b53cf60b5815b1b43050c0a08d5c9bb70f5421b4d9f892213926d1c2230d4220326c7c1e1101536764088247057a098a6cdc27d1025369e6b2835c9baf12ec25c8d5e9bb32024293889f0a453646239851e9b1b12242a3853a9b2719543298d5e9b132d340fd8b4e9e733ce46c48d931b1a378c4f68d911bb2375c6d38d9b1b3a363c4e689bb139e25ec6d18d9f12fa26f4202894e9b3f25544b48d9f12fa25ec4de89bb12ba257c0548431100d367e4bb896512ea262c4ce8d9f1365375e6eb89851bb636944cc4dd99bb636946ec899d136a369c4e74d899b0a285a79cca29144e3ce46c48a189e73378c4f48deb1be6365e6c28a149bc7378c6cb8d95136a3ce46ec899e9b2f272c6ca89af134a269c4e489bd109a26ea6cacf39133626646d18f3b9baa260279ccdd51bae261a6eacdd51e723cec6ca8d971e6e368279dcd8112a53ce679489629e6f3cdc40389230716248279bc9211c3a248a79acad31aea2b52799cb0d1ae62c3a798c80f163617e458e4f2f901e2ee436f8bb69dd730243d08c0a9d1f3a3c6158ee318513a3e4088e8f18563bac6144e8f9d1e20526e8cc471afa31226d9cc4f1afe31426eccdd7131637647948d9d12cd375e6eb8db31b0237426d9cf2912c93cb67968b0115fe36cc0d588129e5b202c57f85bb16013cae23d851e9e5325741eb895e9e4f26ec4de846108b6358a792cb4716ae2d645a68b4f168221bc59d4f238bce1b341b3860a9e430dc43668e8a9e3f35bc6b04f1d8d9a0dc42f0860a9e370dac2684f19890e13aa78bc59d0c2534ee306861306de34ec6b14f159dd61f0417f4f138c6e2082788c80b0c32188c1bf8f071ac618cc4104f078c623c1a787c3bd0a513c3629288089e1711ec2924f0997e20a6c5f94f078c6a358a782c79b0f213c0e1f7836506b93c0637485c29dff17743cc87909dfb17bc4074efb97e20a445f94ef989d23bbc6798d629def204439188b30e493bd64038d031a1a10e2779c66d10193bc628e88089ddf139468c84e89ddb15d424584e49dd70c3477188109dd30bec40a4ee78dee1be46af4ee58cae203a771c7d510113b86403843b19563b7e2238d629dbb16e434a4edb8bda17cc6af4ed984ca3b5e144828b1ac13b5604780911ab93b4e12e825b1ab93b4631e86471ac53b3e4068673116619d2655c807087633fc21b4ca79026329c655827e9d9b19bc4064ecb8e42204272bc6951cae1a2a764c45d08be2082763c74f0e961d243a68d6308ae11644104e9f97e21d445f94cf79c2619d2762c80f11321afa68ac0e31cb9396e408828b01c609a26a2c17d020238a2688c2f105da0562733c28310a609f270ec057071a202a726c5070a0a2082646cc8d0fee203a74ec5e11abd3a3e6148c2b1d1e1f244064c8389da221c2754c818d5e1aa46b14c8d806a00dc0198c8d0072))) (q (q (ReplayFast.packedGroup 6 0x3f5a862c895079a4312675c4c919d6133a87ec7970f3a208286ad0d5101543ee1e98536a1f30dbc3cf84f51efb3df487bc89b099543d61b7879f09ea132a879cbdb21e32fa45fb50ef8b721eb47eb50ed9b463582875cf2d1e5e3a1c7b78df31d5637f2874c285103d439e0b58d449aaf04f485988951aad43962d885990dee3fca871c5491ac543862a48fe4a1bf12ac2568d5ea1bb1e7c23d85991e86133286dca6d1501436626384cd02e212c471450d5a19e22d486a50d386de434a86bc79f0c19435640583810f6a381a869c79f21a31834457860ea19f202c1c087b51fa943361dd8f8a9cab0e2472a50cb900e0f543488e351cca3e32864c3c10cf1431e2a483cd0a79430e40386e3218543167098d630b561a52861c80707aa0e247c350c186da18348468cf1111a10aa85fc3b71f1542f67658d231f3d42ee0ac885702bd42e61b7860d216f33cc26550b586c6369a859c4850a8e14fa858cd291a3a14fa857c4750a8e402a856c7992157168c854c60b19da184a735c80d1c2a384c1e08e6aa14f0db4223842aa14b384c6b1859d1fc5428e403844507963e327a4c2bf1e91428640685a30fa63b3284fc3710f4a182a84ec2cf056d426e3688371078615842125097a12e0ae4181881ea13305a40ba8e28a12f20442d1847b1ed942560b4817302bd355e2428d56a12720346b18e1307823f8a848c49107aa1f8c29b508f8fae3b8c406508d99e233b4213508b9f2e341c7865089877a10a2843c81120ce41c2842c4890a7d420e1e48445088542063db8d9ea0ff0d9c6d3507d820e357283dc7ab09ee13a283ccfe71faa34f477c507786d2369a83ac703102a09643808812a0e7358c71185ad1fad41c64088f9f1f42167c23c8d629a8f3e846a38ecaa0df1b0c3658ea8a0db11e47fd506b8b323fca834c3c90a921504452853ca0cf1d34832c74f1ac53dd61248f749d4b3a9440a506383323f7a830c25704aa357282fc30b0601399e73388129dc73b8c1898810a0bb00f408b8fc0a0b716c47f9505996e22e1282bcb71170137365a88b629e6f2cac59f4f3396562d0a79acf351e6540765498aa4a0432a4c555502394d229f26fbca69150536166c28a349beb287451a4df19b0a28ba80fca1d145d3cc6798901f1be237d457b4f319e622cb280fd01f1bee408c55e501fa03e4084553501f9bba407c54a4ddd9bba407453f4ddd9bba3cdc5354ddd9bba373452d50559ad6202c2d986230bf616426eecde51bba29126f2cd851bca28c26d4cd6718de38046d44d859bda361450f505398d631a46b280511c7200c2747c7e90b8137460c480769dd708e403a4dd585ce039a6f5cdeb1ba93ca66f589ab1e523bac4e14ded9bd637b46e889ac9d673acc7474f5b9d663d6a796cf2d1eb541465f78bfca09f2fb45fe504d97de2fea825cbed17f541265e98be0a08f2f4c5ef50459752373a821cb8d173941065c58b9ca07f2e345cd503d97162e6a81dcb6916f940e65b58b7aa06f2d245ad503596962d6a819cb4b16b940c66ef8b369b632ac46d8502f956636c2816ca8b153940ae5448a9ca0532a2c54f4de394c229d279ccf3914a1378679c8a4e9bab26ac6f64deb9bd637544c14deb92fe265a6fecc411bf937ce6208c44a04f409c51c4d97a04e28da79cd0271e7228ea6f7cdef1441409e8138d971be637ac6f08de313d5409e6f78a24a04b37bc5114dfd988637f2743cc371d0d3a3e6138e8e9eb730947474f6f98463dba759cc071d653cb66028eb29b17300c6c54f2f9802362a6e7cbb51b9d36065d98d809c872ec47218f2f1775390e7218bc49bbf2bf46ef4de795f6379a6f4caf91bd13cce57a8df09e6337d47988f3315e63cb45814f339e662c42798cf31163d36c65618db09bf72b046fd4df9957e37e279acabb1bed37d68118df51e6a2ae47ad8ac89e6b3cd456b502395464086548901f94f640765338f3794ae37365208ddd945a37966c28a1a9bdb27047944d859dd636146f68de513c626fc6ee4d859b0a283a775c9a91ba325fc4c94dd39226374a6d9c9111ba537f66fe8db31ba231326d9cdb318a937f66fe8eeb1ba2312a775cdb318a53ace7598c171dd6303a759ceb3183d362e6c58c151dd630326c5ceb31839373e6e78f2f177d373e7218bc89b0336047978bbc9b03390c5e34ddf9bbe36047968b0a9b033ccc58c4ddf9e622c9a6f3cde71bbe3cb45844ddf9e662c5a6f3cf31164937a66f48de71e5a2c1a6f3cf33162937a67988b229be337c46f48f2d160937a67998b129be33cc45904db19b6237c47ad8ad09be33cd456f4dfb9bf637c47ad8ace9be33cd456e4df99bf237c47ad8acc9be33cd456d4df79bee37c47ad8aca9be33cd456c4def9bde37c46f089e71bd137be6c28a129e533ca46f78de71bbe2792794cd851421374e6e98f291b02373c6c58dcd1e6d406e23f88089e271b9c40382370dca202a788c545101615242a585471e2216b46b1837f0c3a3c1c7894ebd9a623af280cc31d063e3b74409501782163cfa78cc4f11e3140566b4824501c2037278dc4f51e353b1e6b3808700de018a73cc815061639e2781cd651e053456408828b1a293b263a4874b1d923b1a809cd6b032e090c0c950119aee1ac4376500f9ad2043c07780dc9cab39544054d57827a355a750c7970f4e1e426d5c17b1b55) (ReplayFast.packedGroup 6 0x406e408901b1f2948b636c868aa45720347e488391f9935de6bb8820a453204c7f788a31fd9489e0268e62a44b46fc6b68d60a44735b46b152218b6a3fca90fc5b5243d41ae2f0906aa43f16dc7ff4edd8db23b7290ec6cf0d8e3fd290dc5e11fe548667a0853ea42f038c145826c992f36d464b8f90a42b202c7ab8b529e63184c8548f30a093168c3cc8613215a3cc66a48d62a2df15bc8b7509d8572427276fc4451dbd409606480cb103d32d665a8d60a1d711ec3cd84c89a2f20541858d16a3e33d040bd8f8ca2d716ec0d5880a9ecf0db4206840721c2358a8ecce9b23b23fca8cdc80d23363f82828d0511ece45aa828c8111ece2fac82891f121d544b67b3912ca08b3d9c87551d3a3a64112721d1d31c8536be6d790249e6b44a479a4dd39b5e44a46e98f31168537a68948de89bcf44a46f35031a25240c26cbcdaf1b2d37be6d78dee9b0b374c6d78d84a04f36bc8134ddd9b5e374c6ee4df19ba636bc6f84de59b5e374c6f24ded9b5e374c6f64deb9b5e374c6f54de39bc2378a796cf671e593ace7b38eb29eb73d9c7ad4d8b9ece362a797cf671e5d36ce6d99048a08f36cc8234d81a3a636026e7d1d31756373a909cdb3179d48466d98bd09d37169474d880ca41f043c0888d5ca41b0fbc25d907ea417046408d8d5c9dc3201c669837d1dc1480678d836b09ea4802904c5510a9e358a903c5491bb148162f7880aa4073f844578fdca4032274265519d8d9246728ffc80b07121edc7f351fd8f5e204a8fdc3cd0d1d47e60828f3ea3ef26f422689baa3eb05e40b051f38d3e33fc34851f197ee2fe474f8be517cd47be2b084c8a3db2fc48df8bf2a3d705ec045815ea3d3374c6d78de51eee34ca8f3c1e903d6207a8f2c37706c2369a8f1cb3d10162d5c5ac91e19eca2d048efcb29165d47765a98b551eca2ca479b51db8a7222a429b51d98bb2177c6af51d78a2220228eac549079214ea79cc5dd0f2147463a88299102544ae2cd8eca9bc336bc6f0912b1456455c8e88f38a257365c79c5157a2ae28626d9cbcb20ea2f326d7cdaf10113d9e7b3880b0f6a304a6e9cdd306e636ca894d129225620328e9cbaf0da62eb28e8cdef204d4296852880ca39f0ffc1e78f8aa267022c0be9132a1eb12bc87a51cd86d23d1c6a1860ca397042c8e4c2d3056d471e40586e123314716200838320ed470e0248c8d1f81470659e8b40a37f1dac3b48d62a37b08a4117881ea1cf022c87351bb9abe375c20083831b4d35066a08fe8a373357c2398dd71012357c7738d9899bb204423c85991d9533d667a8cdd1abd46de1ff84011abd447688e880ca36b352469e868ca1f7448424890fb1bad3df627a84af1ef938be6af8ec3091e38ba8d9c09d01323fd28d6c051235946c63ef87e7200146be6af8f4308de33aa8d6c03b1f813e0e6728cef1f0546ae3678fbea353337466d8f86a34f3e346718f86a0e320446b190710b3e352c3094f99902a1f7c7cc51a5888e0db485391a3911a109a8d0c449089620828cfc80d0b4a46761e18ecca337223c69c4f0d9e1a2234836519990161ed41c48dd720f1465e16a82b6a0db20242a3906c9e1b20242a384791e1946562dc8746a3271e9423d8e60a32315742b28e70a31f0dc43cf8f431a3d46360cc9184a317202c3da83891fcd46263068d430c15461e25791729a433e5c6908ffca30b069c7ef5183807e3f028c0ccb5044e35828bfccf119da108a8bec80707aa3a026a0cd411fd545ee228844f104145e60b5810b02b945de0be88069b7f13c42428dbea237446c309517583e235828b9c4f108ea36ec44284d0a2e313c46b14d038d16441c34a8d031ac545be27984e8a2db1f7c1ea868aa2d72fac82890eb22d32fdc5fc8e9117c62f9a67ecd0519fa3e0a8b3cbe717e94596249853ea2c70b1c8af5161901215241e08da4a2bf0c446be4f29a1d2399a6d2c8091ff6226c7fe4deb9bd63694794515d88f620228adcb2f168145665f8876b17e5455e51e8131147d455687e84caa1df43bc40550d5901618b486a51539c26391471385af0796358a8a8c4871fd2349c2764d9b9026366c4358faea16f0dbc85b90d2a29f2f645f3514d8b5e358a8a5d0f7099943d60b8816b21e945266f98dfca23f367c248911ea28f29945365145890a13b46928540a287121429f8d2509d9450631690d29a0f05f40ae51239e86448a687cd0f1a0e3f7268dc53d1a3614da684cd391a123b3289fc177030243a289ec17102d61e7c6dd513b827204ec6ae513982ee057289bc80b1faa22d4703513588de357a899c16b0202057288cc8090a8e446274ac79f1d2944c65b78b72a25f28f427f8a3ea25b204c5f28e9120962fa45fb90eaa2572bbc74d8af0a2532bbc2d28af0a1d30a1c87451278d2a340c345512582de05a440f512388d63ea27ccc8cf1f31448624887af1b3e447e67284eca2271514889511d8b3a184c6a48d38a23722143084d598712201a842c54721093c2e0b88f0b101134b66968d5910414466404817108ea3c3288ad115100d445e6b28da0a22b05f47c851138a962082888cb87172d443e5cb8ba49df3334c6678ce71df144360be811302b1442e0d48fdea21333a46708f82a1b343dc86c5107901616ac34a8d491fad44168628e130d21440e0bd8e7a997332e440f51019016388c6b190ff8b56)) (q (ReplayFast.packedGroup 6 0x4892948cceb2522133a861d0c30aea201a9aac5f1070e3f9a9a9c8131fd623247f8534d8dba4d329a8c5750922150a9a7d33d2675488e5f88bf30ebe488a6c4cb4d169e36248ba534d901e46dc6af85e71f7d4d2e2688885099d4d269a28fd2a68f201c9779028a68b11f4404534399a6335c8525341901e1b1c728533f870213d4274523ba476203299ec4f309ee3862912d23524494cee70992ff079a389a99cc08b100d32a66548fbaa66f4914814523ba47638526cfc3831b3d466e406869b23354cd683385af1fdd4cce64783d70a75394640786d91ca14cc603692989f3b202c7ce88371b1d3b465a68ed1169d4cbe23a854709e23f12996c80b05c201547cd532b891e3ea2719c81305c238ca994c45708ba394a993c54b0a75409e55b92ef156936ce6d99027264a28ca813d02714954c9651e8a3f10ba28aa911cbf124462fca991c7ad10254c86408847b0b463e544648eca9eab3d541698fe8a63f22fc7624e3390260c74719531d8bce42d28d6c10d23594c6e1dc8f8aa63320842a587cd1ff94c5e34588c10d194c566d092a91fa14c4e5bb8bf7170e2fa4988cb9725a648f2758ceb102b94c3e6908d62a61b165c6c98ff2a617375c27253098712367a983cf4102f214f2982c4f71d131a8c744530389e211dc2674e1d871638744035301902612443d78feaa33716848cd52ff9c26358c2d786949e07331c78152fd9db6492297dc599213d367e2ba8d9ea5873414961517d900e1b8c8be4f039e863c0a814c15b108e0582816d02d20522a345478a8510ca29e26efd2a90616401a682c4271a0a10928f5c13d23d537a61998814a423201c4d28d951bd5425e5a68645169d32fe65f9096a15f42bc40451d3a3a648426e7cdcf2421411e6e790469bf337e46f44d979b2e292a6d9d027149948469088db2a25348445ee4de79bce44a46ef8b38a5f3379c59a52f79bce2cca6c0cba71b014bce97987af10254bd604b83f3100d4bce17187bb10154bc604b8403100d4bbe2b38808a0e741cc40552cb9dce4b2a964cc7125914a1e6659286a2a345444094d57a3ae355a96dc6d125b54aee66592baa5634ac44044dc19b82204a8e2c4ad238945760b5817122ba133a770ccd11dc146b604491aca48b05ac0b8915d09913c367868808a31b090c8c650e58bc6439282ec1bf20b93d4e409831d1ea536a66348da8a5ab070496a520d8bd24832951cccd2545494e12a9252a4870e0c9214efb97e22fcc77d9244a4470a949115203a4062032976c50d076a0f1c7c551638456458a6facdaf1be93dce403806d1ee549562869254a5d73d040bd91da9f2717dc2fa8d5e9c9f201c72788471f254ba63cf9188a5cf168c3cc860aa37346e440452e5858e0b0c40f52e382863e6440452e181263f0a96fc8151da63e3a96ec81506623e3a96dc3c325ad4b667698fdea5af168c3e986789d8b203c7df8ec507fa057296ac25323094b4e5d28d80a5a33b6c40552cfa0ea1bec7c752cd80a63f02965cd5f1bae122c28592bea59341848c252c790220b141428fba9f333e6440a52c58f3e0dc43054f998c9a1f1c2878f98a58746246b152c186ca43aa95fc4731f5148361c1920ca57b204c3a685af1fd94aee663864b0b6a4a1a8ccc80b231616c48cc52b989ea13aa95bc5af2242358a952c7e3254a204a95acf4121754abe9578d98a5673d040ae52b188da151c7fc52af88fa3f4a956cfb71f7611f43d084c8a5574a8c6af52a9849a093c6ae4ef190123bc47cb4e039022380c87584b71dcd4a9e7018810a54b1f9c3ef90070482205292ac3bb24a94a8e6648cc50a1638ba950c093012a357294fc8071ee620d4727529da3a6411a94dce9f10254a0e9419289103d4a3e9478f5f10194a664038f73106e323a721cb932427484c5d18e42a52f1d8c5f95295819e11344035293900e0154757517189ea45c2948cd271ac54a3e5c7822717214a364de89bb019e47dc403510f970e443c6c0528b9d22394c4095289969a49ec5a752879dce166c7f9528599ce358a941cb4f169a07d4940cf57101549fe5a6886f169d49f60fa81f9103d49ee31781f910153a762f38e9ca4f3202c370927787123f5287fc80b0db243fa7c3c8070dc23e1a93ac53d114214ea847d08f101149ce409828b01da366a938c50d07a642fa937c3fd12fa37ac4d389a523ee022c4c88dec9b831eb46e0526d87ee0edc2869254a4d704140848d5c9c0711ec3cd8eca9dc7202477184190826380c778c8a91de149a61b88569099146065c791811721499e53c8f6324cb2a0454b51ef86e247ba931cf2f21e74844879526197ee3cba792cf2523c5497e3708806a33b4674406525d901215847b0525b89e2121427652599012151c6d24d1ba34e346c86552578cb219746af52558cba0f4c7c5525383fe06540db91849eff03240658f7f1c193d6654d8f5914f22a02928c16110860562927d0671fd133ee67d8806a49b02547e0524b9aba3b547e05249870e12b4923c3651b4d491614a881ea48712b47814e6997e22fcc7848ebaa2d745ac7345241826a04dc40f5223851a0a8c4098d610eba488a91fcb9717ee2e945f48d81247b48445ed523b877e358a91cc81305aa3ffa91bc81305aa3eba91ac2970ea2204a919c80d033a48aa918cf9110823e4a917c3d70d153f2e36786c71f95) (ReplayFast.packedGroup 6 0x203c2f282ab054e348436c90d526b2438c3c28dd90a16357c2d8930ca68f4fbc772880f0bca4ef49a386d105a6428440553479012203c15882ad23d24d1c65cc3c31026203c3c286d125ea0aac15392f323d234843f1880701164fb4212836d09224c046a085b521c6357c2858dd8a1434bd49ef537b8bca12ec9bd4ce399c6108a9f7d3ef102a4ef485088090786203c15582a7055e0ac415692f323d219246908807227232e432485e505560a9c15882ad05a6202c86a86d9278d32e640987e30f0a12447f58fe91b8245ac2da880b1fbe375c16c8da11aca470c0288d5f259638b49a2912d1fa63ee41858307054a0a8c9018cb91ac24f9c11992eb192d4f5e15582a7055e0ac4156919727ad4fbe40a90a102824fba9f8c7550eb620829e5c8132796357a776c3891dd94fbe97a880f0bca1b4415582a7055e0ac415691e927be201c40592a10f0a472488593e9a37e204a850d3bd05560ac41568f8f1a2e400c84788090786428415582ad1f1e20241e1908f2006345c9f450a1a176056c9778ef1268a0f0c40786d105560a9c8f486490fce4e9440390a11f7209bc40993e709224baa9f6c3f906ce10929f5cd4121c54fa697a880f0bca1b4415582a7055e0ac415686490fce4e949ef8fbf10161e1433f91c926014ace2a48547214934861fb92709c0f202c70388891fad4f1e169880b102a20241e191d70da24f1c73c830b04de1f9c7dd91050fa63c329e3c8151012475c85093c7211e348473592ef2566355a9f3c8130fc61a0c3c29300a7cb0e1483f4f55a11e382c1378fbaa4ab04f440984910fc6203c364880905560a9c92a87851bae3d5498093e51f763f4c3aa93451b323e4c7df87ef0fe21b5434491130a754f963e9871923394f8e2cd919ca7c31d746b153df901e192436c8fbea7af203c8f4880710261f8c40483c305560a9c97982db1a8a202c97786d90b72376498b878527ad44e60b391389d5716e475553dd88da36629edc813101617bc32486d90fc63f9c7eb868b0f0a339c86284891b81400640a8303062a40029ecc5490a8e444c3198d62a7af14bc2968fea9d571b8c1ea87e3262d45265c192d3172648f49098be917b22fdc5f38f5b17ea3a1c6c591491edf3dbc75551e9917e3656364864920714d5e40a8303062e4012896d08f0fa63f4a81cc3f1275f1b747df53ada75a4ebc81c5051a75e44a4828912d26ad36c69d693af1b614e8e9d18d9523d1374e9d7912ca08b4ebc8224dcda75a3732813d3a31b2a409c6e9503ba75a40ea689d3ad1a2536166ca8d849bbb36549d18ddc9be336546f84de59b2a37926f5cd951bd534ce9d18d329bc74e8c6f14de1a74637845308a769d0f4ebc7434eaba75e3aaa9ead3ad16c94f4e9d18a5ea7a34e8c52e53cfa75a2d9a9e6c6d121414f2e761848f1fd54f26409836d06ce358c7618d409bb337649a44d43a2fe384c6b18d431fc54f1e7dd826f20014f1615582a7055e0ac415692f32392204c24886ef26f94f0e0238fc0a783205480088611f1d34866908e149ceb381473a53bf9026121c3a7937ca1c7151c87153bd8fea203a829c03f20a54eee0708fd0a37f1f8c9804cef99c633bc27553499ffa402c84793489f2f4d147cb4cbd8dc6462a65ccfb919723f4c65e8fb8a46b48d46b791be9aeb35d440f53b987121ed42745021a04237e29dbc79b27094d967089364a76b0dbc6b153b381d2037c7e853b1967649fc59e53af98621f9c61953ad96be203c32f8b609eb32a1c7ac53aba2d634dc6e553a989261f9c39c8d9aa74f10a4441842c9ceb3e5c73a8ffca74b203432486c91fb94e8e52991d714a94b46662880b070e4b429c4c8152712400a9d0d23d17d14e7e2f585f11abd4e763cf8c86a72b08b49ca4d9d9022067c6ce507d821a41f29cdc4af27093cd679b901da03a3cd29cbc811033e4e5a9ccc17b254242ea9cbc30b1f754e5602081c8a4930fe42f892489c8b05ec085816b01160cc40b24d4d902616bc9148d4d1c894e4e34788c50d193fce6af92571fe54b4696891369bdb37b46cac97b12fa365404b8806a7234bdc5a24ef3901a1b441e18ef2a71f0c2c1238d1710c2400290dc65924354e3632f8d16a717178c2f48d5ea71321d47744ded9bda37ac8fb89a6a70f20343638d38a5bb475c96e51c58bce47129c2c8bf0f214e0e3d786ef0f214e06977855320514dfe830900ea6fb3a8c45c8fe8a12315d4848537b870e4de61fc907ea6ef37e454b8aa8a6eb20441208f4ca6271b24989537389221d1a987cf69261d4dc60708fd2993f3fd464f8fc8a6270f0c33c4dfb81e240526fcd0271bf136c6813902d150e36c454c9031155a40dc6fd8d1325ee40f45a2929d16ae412c5b3931320893cd68138f34a6df409c6fd502fa04e40ba9b6d0271b614dae408830b04823eea9b4c4791dbd4d9e116880ca6cb3dd49b1c2bd056d4d867fe8f970846338c73a535f8bde203a9aec80b0dc241e2879c3091af940e65978b471e4a40cc5b3903916ee40f45c3929d172e412c96990f320893c965a38f24a6b7201c02a9114a617333466483892615474637c92bea28f2a647ac8f63228d48660ae8eb124313c5e7118f1706de434291ad23523a2358295cc381257148269048808a2871f8c1e99316a28b451444a9142a6b316ac34d8ec0a6af2f545ec5225a3a2)))) (q (q (q (ReplayFast.packedGroup 6 0x494471480911b414c5604980952542038498a541b89263fa2a0cc2a31f7544a68948be8a77b0fdc1fc93bca57f142c95f51ff9016375c2d991fea82f1d4c8d050cfa19e109290ad2111bda439c4c8527fa7aa49fc90a54159682502a985c48b261541465cb8b7325a62e0c6e78e4320a1504e556936ea823291c9e8540f820a37eaa06c3bb239d502e5a993d49b7336e483353ada03e34ca6fcd2f71bf24eb28e7c50d239d502687d8bf2a80f12243a784790a8e3f12810d021275950169698ceea47f2ddc8258b87247d500e6998a6ea80334cc81153ff969a2d3c84b864110413cd679a8dcca7fb2cc45a053fba04640729fccb8327ef2d4c9ea8b72a3bb47749ea523fa47e41129facaa91bf14fce6998a6f15013b1606c881e99df412c91e90f1a1e2411287dc2a3054a35829e2c6ef1dfd48d65f8923517e54afe24792bea0bb013c044905ca703204c244875f1fe134fe23a900aa63b0de498e4ef98fa21f34410531f9022168c3cc87d31d954d267b28b289eab3cdc6e653eb8b2e488273bc16f046235f2687c8090782343c6d252b790261f8c95b9300a7b7142c2868d5ea78f333c70983cb1c7d4f9e34f9202a46348c44034f2b90121f4c795531ba6364f9c1fd880ea7cf4f9c16a82d3101620241e1931b25ea0ab49e382b127b6205473b82ab054e4bcc40786c90c9217bc36c93eb1eaa475c9a4931f26b2438a7aac811095e202497981591eaa3d047788ef924b64d147a58e14a63f12bc40592b911423be2717c8a109d13ee66d08158a7cf4f9c324880ea7cf0a9c15593c7263639dc9f584af102620241e192f327ce475c9a48fb90fc612449a790e327921dc498085b5101e0fdc1fc8e2ea7cf4c6c97a82ad05624f6c40a880902b23d0440783f927cd4d3e40985af269d4fae9f58808a7b71fcc40751559d2645527d4c48b1f514aee8258d1325753e5e1b8879f1a3d4c0e257879b26054c6e98d87f3101d3bbe6de8d6306fa3bba7dccfbb1f72423c7cb534f8eba3fc297eccc325f94c6e98d880ea32f13c423a84d0a7d712bc1b890eaa3f71a7c8fd531ba6361584404531b8c924f1c98d91d710120f0c15382ab1bb23d842a482ab054e0abc15882ad25e612bc9f584af0db24d646b1877527914fae40591c9102612443f187750f0a4f249f5531ba6360ac42ac82ad25de40a48f48806a637192498d52719e82494298dd31b0d9249c49e38809078633a44089197095e1b2440a934f211e0c2c7788e051fba11d491d86990d3a44849ed93c8a69f1f8c9e38809078633a425782ab054e3f4c9a28ef11e361f443e687751b0e36ec9a7527190260b4c9ef880aa7b715ac2bb90fc99d333a4404519785560a9c15782b1055a4bcc8cb82db1016204c2dc93daa6374f1c15582a7055e0ac415692f30f0e1e3c3bb85ef0bee202c8e488132792124498d85f50bee49c298dc80907864a8c6dd8f931b26143497693492636358c2978d40a4e319244049271259533a63e9925588f63bc29e4c4f506d6132a9e3c80f0fe6203c32493c6a57740f494e53c7a78e204440792bb07ee0fe477393c9101617bc404905b25954ef69658808a577203c9e4880b0bde1b249ef53c990124f1c408880f05560a9c15782b1055a472440993c907ee0fe496585f525754f269e3881110124f2440a82b1055a0aac15782a72392204c3778491277a203c36491e90fc649c44039301220616d496585f71f7e1fbc34492550ad6476a751c3fb07e2440c40353c9901e192497a880f0d924f2440585ef27bd4f2697a880f0d924f1c40882ab054e0abc15882ad25e6472440984910dde4f2475188470116202467492ef0aba159492a931e9d47203c8f4880699d320243e983c310261b247b593a7084a33a498790670b423a8c69f9312a7934f1c40882b1055a0aac15782a72392204c97a880f23ae4f24045938110120f0c9d387ef0fe23b249e253c9901e47a4403525585620ab415582af054e472440993c50daa1b6c7544cb9945632e2850c6e11f7d433e67484289b231f4c6c84ef99df2433a9f7d3ef1025474625c848b23a146fe2dc91be997337c465c53d79c260efc767505b8b36416a9e6c3c3279932e67bb8d32a3bb2cf44058b3116824772690d0a31ac5452659d8b311e4a2d049e7921516ee45227c4c59b1d993b8676f8ee106fa224c7c45149970e4f545cb8b7322914fbe3f18dc0a78f4f1c3f9880ea68f15942ae8820a78732349e153c7a78e204c40a93bd268e04f440491d727de3b9440782b1055a34843f1878519724bbc9eb880f23d2201c9e3881527de4d1c178814123ae3b942f286d125ea4284950880b1ad607fc92a53d7a7ae05747a093011aae431c2da8dd7256d32e64098809101e34843c287e307861b4415582a7055a4bcc6ec8cb90a92151c9eb8491260235049e485b521c6375c87d8f4122f233bc21153c7902a4d1c9f78ee5101e0b4c405937b10120f0c2f286d105620ab49e390d50db24f7c9778ec526b210247a090e31aae384c6b190c51fc94d1e40a93ef1dca203c36893bd05620ab49a38f3f2176056c7a0880925de0f0c9f693e70da2203c15693bd268e20241e182b11e7e056c97793ed27de3b949e353e79026203c15882ad25e647a469087e3100e3b0c881910d09224c048ed85b5079a375c8a892b6a78f0b4c40588090786) (ReplayFast.packedGroup 6 0x1a42899c6d122654fc69f88bf0a1632ca485854f990120eec67454a58dba52927c8c3d7086a3e42a7bd1cd1ac5457e164915ea9eb05ec89d90baa9e70b048e554f1900e1b7440387e707aa469aa77d38b250e357a990d3211021444e889863b1b5953b60628e0d22ea06947d24e47863a391aa75ced729d306947d854e786e2132a8bac1fb22e951167049444995332a47e94eb98bba3ae2a72ce3521c5538e0448fc0a9c3344c81e51a7a34e432a795c3bb1e555326a648d08a9bf536c6af54dd89ea1332a69c69d29a54c863e993209a4b202423a84cf1a4a402a948d2911f414c8640887a526413a2e36883711d15534e34c8e1306de534a9fcd21327f22e4aa6dc5e71e89536614c94a89bf340c46fc54d787ae36a28b3c81317ca3a448b3546b9cd6384ca354fe187823f82a6ac5031ea13f1e0658fc6a46f03ac91b54d39c9a132a94bd29717e153461ea8e130b5e1f8c34b4d299a522042a67cf471dcd47060e781d9169a4702694c4771a523e52a66d1e51abd34a668e8d290a71532e1e8868aa993230c32a8d931d3a3d126dcc7490e9636e2a63c21104163e3a932ca6d24ca4fd2a62cdf51eee5042998c807018a4cc2a61c81301d60a2c6cd545fa8be2fc2a60c3710f3e4e2c3054df794c629b46fb88089ee7201c0628f72a97f2a5c9b75461937a26ec06a928d28c23b12a3fd2f728fd52e66f694b8a97b475c85d4ef391823bcaa5dcb57279d4c4680e8f6310113736a348dcd16ea4c42a5ccdf5282152de2d1860aa96b4bbc0b583c327d934064098491223e14dc680853ea9673d048bc54b1879a14eaa57c08b22f152b60a18093217542c64058b3b1eae3d52680cd01216152ae31893d8a95336246b78ed0a22f445c8dc54a794da499a988cbd7102240fc5c49310a94b0f5434854a390162cf47b294149ba70a349b55311a53a4c427c3c7f3101d42c67f48d412162358aa3bca7928ed35666ac8f86a4bf203c045925ea6234c446e954a19ea2527e34888b50d1d4a7e1eb929e9a73203c3648ea327bd3b1676289bc9cab202c3718e54a7cf0f049f34d099a123cc469c4ee199a23b826c0cb931b01527697c8b44a84350847684db194da36c2763c13f1d8d523e2428547291d432634f90c8a937202c7119101070244daa4cc8950a81525e8358d5ea87f0efca1f54958922447c276948b1ac5524e3d082c11e4544ce1df869f0cf1497e978925ea1430fc4850525fa4be3efa6fbcdf72265399623c8e649bfb12446a04e879d0e37f2a48c4871fe1523e2a088952165523693393f4a91713ec27e8820a9130f04a43c3cd1fc9521643b8f8ea907414c9298da0a0b71bdc82d54819bd6407aa3fcb4528fb2d5c9e9547b96fe415a8fac10123e951e68f489a6a0a32d145ab93cf207a41427fdd0e31ff545f640383890aea45f2828cb4127a6502c5c39050a8ef20245318f6327f551d6594946ca8e745ac9a9547197122e5aa37d16b1ccd47068e0940aa8db3ccca0593d51eae2cf479b53878d8e4e1ca35c8911fc548ee66a8ccf247540ee9358e28a44b2fc49128bf29bcf11e47e2537f828231bc9bf530d8bc2333498653e58bbe0fbc9f2502fa05e379a9b6d36d1bcd40c681790309be74db48184e879d0e37ca9e7d3cf207551a69e78b78a7a74f3c5bb4d979b2e4f4a6d9cdb327a54dbe557936ea7a329249e85437a86e20426a1cd4310194ab6a1292aca8ab515440a4d0f9a1e20326efcddf102946ee7c991baa0b7192c82d5039a072203a751d2f11d454bf666292fc9c8b04f47224cbd997a202a968ccc325a14e3e9c78814a68733649a15355a6aa202a781ccc31e054a1e6639286a59331b496451d9999633348ec5467a0ea1c12a06c65528194afe37992bea3a3142c8e84d959b2a203a9e6d3cd10194de62f39378a6fb4df44094dc99c3a37226e2d3451b89372e8b58dcaa0a7042482954459d865112a32d2a928a9518e31d8639222537e65568aa926de37e2913c807018e489a85ac3792169454640987e322a1408697b902320414fc69f88bf29fbf068c7ef4d919b2220229f7c813091e4fba866c3d3219940667099018a8c30a7c14e8d60a81350245f8545f8eaa2fca8dfd1bf102551765bf8b82a8b70f5c7134ee1900e334c770523fa79e48faa2cc80f0d8e515e36e9430a8ab0c2c70093c0a8a7123c285853aa8a34aa47c7544f8db243baa26c3f707f2357a725c80b1bfe35840d18e4aa56f07fc7c75151a2a24adaa25c62d07021892a24cdd71c520f4c97554478dde20441858e01259d43c682590f0a88b4e2c9f58d5ea8874aa49e054419c264b6aa1bc81506164f04a1b8fd2a87f1a7c7f14d339a6637daa1ec6d926a950ee9358f3ca78f33549e353138fa64c4aa1cc17b027a42eaa1bc0e11c0150d640786dd236e50c2a19d0e30a7550c6a18880ea603204c3f185b50dfa4c02a18c8bf1f7d50be1e88cfaa85b1f8c1ea85750922476a8f4d1e9101d3c067808706a7ab2d549ea542ba47a374a899cf63152d48469088ded226626428c5c80b0dc2462a985c575261550a64de80d51375509e2fb85f5259550964088fbb109e3eda829c09520a53b36847830b1d993b164dd80d71d8939d6847830b1ce94c6698c8808a8473d0427654219ae23622a0fc7990dde4e1278fcbf117e6394c15282a31e3d4e0e3cc9382a83b)) (q (ReplayFast.packedGroup 6 0xe0cae0c48524ae53c2a0ac80b16763d5ca0a55bf902a0cc408c811b02ae380468b55bd902a04f4ad155bb902a55ccad192669bb7201c2ba8ddaab731b742ba83d51dbe0df422154f1900e15d4a7855b7901e4bc43249340a5871b341b88f9721724b0a7f4c8130dde1ebc7f455b58d920f0c21753738f5e4dcaad9c6c5286140865318df72041569ead38812ab631f9c34555278fea203a6bacb8f172208846ba9526ab5f202c0d3932cab5b203c3668e50a92f495c1e98689292d56ae6738fd69c6b0f5436e8e34ab53358c87183cd0a85569e24488130e9e1bbc7f655a58fea203a95bc8151f423bdc84792b71019532e32e94caab47205418e8eacab335664409511f9abe3a7488f55a1971e08845c8559f8f521e4c9c24fa3900e112c36b8f8c9f3f3e7c44f8fa2ab3b11ec269559baa4e2e42accc7af277d565e20e8ff8a6a7204ca48848726a63eea720c6d11c8156563d2847b23dd4e364078d950d9a20349c69038a0434dbc8105593857a4722ac8c2bd05b60adaac7c2bd26360adaac6c3710991562e3f387df2009535671894d4a5cf0d9c97355899d2613b2ac3c489234d3d361858f4d033e1d441364f818bee369aab1c2512ac550666618cc5273e1b647f34f4b9d364d1438b8f4b102143ee408830b21f6506472e80e31ac15066408819d283137f66fe8812995732ac7c08cf11ac5437e86f8fa8ab0b2dcca10940aa30704340df9182ab071f9c3ee9388ab03358c8b88ce709d555fe1b89192a4e313d41bc84ea9c1f0df427a8e0ea76b4ed48a554918ebe5242a85d50b24e2476a848d1d7027a4242a44d0e31c2652246b153eb8dfa4faa878cc2128d22e1c5cb904721e248f45cf92d2aafb3d040be9120aaf70f3434f8696a42b36cc6cb8def1b5e28ac90a8a1898db024401e8c6caa270f543f19512aaf33d0c7619384aaef205418d8815065e04f480255758f5a3b6c3c85573827a202453194a69cbf397c4054d7d82de35f2643c7a1190d55c66af85b11fe555be3da933ea29712bc8b8914aaadb3dec6b690eca523204423d879b1a8e3d0c948556b9e8215c40ae55699c2616ac3249518a29305049dd52bb96762d1481992bb2291559e8638e22aac70b04ab155658fce1f7c756511fa4ae54828a2d0e310113a1674283cd0fc612448a2911f1ac6419c2d78746aac706e48e44d018fc63402ab0c8151b42345a7e1c06500d63f0aaa1cd152a85557e3f388c71cf1557640a8da129093f3e45886109eeb35747ba93baa96f1b1ca5b4da3833a368c7e74d47902211ec3cd8d469c8f205418582411c8d49ce409831d048249ca8aec79b22b9556e3d78dbcaab349ac79f555786c20dec6d3504596e654ce5c49043253a412ca999044a1033d040be9080aaab4bbc0b58d1ea8f7484ca3d8b94aaa7475c9284ee987aa46a282dc5ed20b5521640a94851dd1554640882412a8720446b08ed72a85553e2579506aa9b4ca49f8553baa76184aa1ed43d1015400e40383f10dba33ea6cbcd97147a36cc6f78a1910b628fa966c8130fca0c82a64d4c9101953b6a76880aa8d751ac40651239992448a636cc6d259952d636394b4a99f232ca67553d999a54f28fec24720ea09048fe939ca7371ed49cd55218de25482a2bd457101d54260859508a5bb143c96e50cd8c9e4332850d0a1101d50fea1f880ca7cf4f9c406523b99ae48ea9f5c64b27d53ab640a8ead20053b1e1008ec6a02706dc8095499a93214fa7c8cf411f2146b60e191aca6ff31ac9bf530d998e4c32876d0ed171d49de93b880aaa9712bc782542b90222f5ca155387a70e203278ac7e71e2954fea9f880caa9335c47bd554788ee361aaa2c8131f6221547d6553d9e861e7ca9e5543833a5092aa0ce9b1fe943b65c8928f21d94cd666b8cd310261ebc99a4f85900e3b7c6b183cb1f093ad675a8812aa7f06547fa5539aa722022875c56121d554f623791eea247120c891553b9106183aa9cc3bd1ed154de0cc8fb6a64741d4123824126463ce2a31c80b05c20154a31932caa6b3684950910ca5b34b646ae4ec780ce3b1a809c1a7202554ce5fb8be9247a4b4ca98d45d17313cae7958808aa5f423c3e293c0aa5b3ddca0853ad945628647bb93acaa572e445c7855b0ac6549a691cd271a46361aa94c3330fe63e3a75ac6ff0f5e3ad2a93c6a50d5a2082a83c6ef2a0d54962b09196a69b331c6618cc5269a203aa91c7e70fbe400aa90c599244153a636691a49eff38347bf94e8aa3f0eec6d24f9b90160b4c0d38f9aaa3b3d7c5b754eb902653ac6b0535390261edc9a9551b902235840cd8e36aa331b6476052379026358476b9236a45f48bc6474e5f8db2397aa8bcb95242554566829170aa271b7471555119d36066476587a51021543e70e8fe6a48349047d5550d90220afc9b8d3711021542e2b991da9c8f391c40a546390da3e926d6c5a31d4f1e647534f178bb63c5a889d1130c7236b27fec8091ffa518c9875509897a541e3d79384a0773b5485d814320753f366ae8e39259932762858fa8a59b483c966514794da2a1c8a3503b82d640ea650cc951c9e328464e8fcc992b325464d8fcca4ab20242b09254aa0b0f0c3648428aa07202c36c85ef0b723f9aa80c80f101a1b2432493a50cfe50c29dbc4b1276d515e1f89456a9ff067c10f54fd86e21e9426954fb87ae) (ReplayFast.packedGroup 6 0x29c481688091ec629e45428a991542504c8178b7f0616067c16592171d2236bc61083870702138c26c91b914562f5c9ba9425258e28cc9a2828d28c254b47e28cb92ae655b46b1947727ea55a497c8b6f25753f567f386872b594b4693a85490a8e526a863c81506164a948eb901310161ed42f78d6b048249b40cf82cb242e355c3f890c725a23f541c383811abe358c24590ff29323c1c3f793d89fab202c36c85ef0f6a375c7ea8fe70d0e16aca188d630d9e1b246b68ced193e369c95752d190161b643da926d1bae14dc93a848b1abe0e1c9688f81236a0d7c87155158d924f7a957d1b92aa133c640586d907120f542ba9279088649d48da8cf121c5571eae388069b6309c413655c986662052ae3d5c30916393a8c0c8150666460440a880f0cbe202440995c704823a94ade87e72b92122c6d88813102a571c12088092b9247448c0880f0cb249b46eb830b0cbe3e3c0a086cd0bca4bd404592a103324abc23783710ac2134c8c495149b63201c727c57507aa476aae4c79f1026460440a880f0cbe571c752824106163e3c0a095bd25ea2024ae192a10332196404587e724ae4dec40592d52b9250941378bd717fe4b240d3899124da375c9bc8e1d241a269c59e931d06ce3d8c3248b6f23ae2dfc748926f1b5e1b342f28b9f165248545318a7117ca37846108aa12312393c87180ad039649d44dd8b4d0cfa36145c8952d1b61571e40791812b8e022c8108809077a204436691d124ae15849f65021a5ea20443cc880f0bca1b3440491812b8e022c86091d1204220247538810a043358c2cf8f2324ad571e408880923a2201c90692569d4f11e4257856109e253f2639ca851531460640786cd0bca4bd47df86d925ea1b342f28fbf102a204c8c0825704aa4a8436e8806a30312bc2f286cd2072201c045881523020c2c408879917aa0c24182908f0fe21fbc19992f51f7e31cc9508ea70f0a571a753c813102a0ccc2f286cd2072201c04a9181211e0c14184830b10222f546398da11d5a024c935902902ce2dfc95093b325ea1e64404808b218226444d392151bc2298c538902d15422ca46f995bd1ec629e45428a9910163efc78987f10fde2e7c9378be518422ffc753880924da3d8c6d78e1d00aa01340559379145648d487689bb25963b9c5198cb90b32486ca96867f20424b6c5b74ea79d4e09dc0938fd09d4f204c40a8ead06322024936879910161b342f28ea706ce4b2c7738599270a184c979927d1f493a9e3cc85e510123a9c6d691890c1a2dbc871927a98e74bd43cc85e50d9a202481c8807011643044c889a71026205419995bd24da3efc36a8f63242a298c5388a79150a2a644058f130fe21fbc5cf926f1bc240b45508d6b18e6069c96595c506ce4de47918dad2312183470e8b6f21c649ec8eb95c91e1a1f6c6b183bd2a7210ac7fd959f1a5949ee5ff88091ec629e44058daf165237cc5318be51026308440a8ead16fe0c6493d8fa525e60b44170826f270a3b1465c8bf10e121c446c2952d20423dec6ba848509fa3f1293dcdaf165249ec32281fb1d8a35d491a8d851bf254b4a535181902a48546f08a6314e240b45508b291be6202440983332b7a3d8c53c8a851532504c97b8b3d168a40cc40592f50d9a17947df8f13173e49bc6d78c212302204c40a83332b7a1fc43f792f50d9a17947df8b9f24de20246b48c6f18d631cc0a081051d5a1f9cae1914520a22ffc3c687850eea571c40880e11eea0afca4b5051902a0504082902914c620240938813102a05047568319020a40a40b3831502da4a0cade926d16fe4ecc6b492151bc229c48168aa1165237cc7b18a79150a2a64a0992f7167a2d14819880b1e2636bc610900f1fa228ac138827504ee28cca968a6d2b764fd459790510d9a531c1e194b529de5092828cb6f20a22e3c5c890ed0442013496b881ea30340e493695c5100e269c5ff808b012a4a844c88e011ad6069c8038f8f2362375cae488110332418ca12826f051646048eb880b1e261b342f2836726f24c7470e8fa50f3e45d28c0cd5f255e393c02a804d01560734515918113762d345198cb916ae54b46fb9477279e4fd48ee8f371b99393e40490c11022204c14591d710163e941b89174a55f1e843b792aea2eb462430690e322ea49d465083d70786393c94a842aab93475c404926d1bae1b342f28799259643041b393791e4646248719275079a358c6ab8f0d09c21c349c255c58f1a202c97a86cd0bca3efc789903924da201c04a8093254238047bc8d6b1f36069c8318e1d10224de4965549784e23ed2ae3c809102656f440a81411d5a0c6408292f51ad2570c8148167062a05b42f286cd2182202c16992ef24da1f9c78995c7077a525c1b393790c1a387493e8fa504ee049c7e854978daa179496594970b32486c30985a92226358c93a848508f2146c8ed95c50e51571e36692f506e21092ae2c56b280b1d843b28820aa632d145ab93cf1682502ca348b8720864a745f2905116e655b4a98915928094b5e0fb8fa4a9df53bc33f92d6a9cf1e7ca7355c3900e15d43f3831d2b85570640383d52b814cbe242932ea7f732e49fd4ffb9012167c3888ffaab830c743f388070dba376c1c1857523b64744ae05145a5e2022c928880729e23d041ea8e3519a212148a28538ab871b741ea8ddb23b6))) (q (q (ReplayFast.packedGroup 6 0x17bcadd52fd94563ddca624c93a28e504aae3ca63228d39663cc85991cb154ce3f98814a06b349c68e84ea997332e481154198b6a3fcaaa4d54921d94d5640585b90f6e4d52acdd59b171d336e4058cdb283148b62dc922caa8b204c0d282892a8943ce0b6832b059a43ca819d033206a4ec45a252c9a592442c40986ef27d1570e5319146ab27202c37085b3273e3f9a984c7b72611407e6f6901ea3c7322c7f1507990160e242ba86e10bde420c83c54779d363f4a645ce9b22593226408859f0e9a3e7a9fad2572b5955ce550957327e956ee405918b0f6a34f493c54c5946650429b7d57326dd3e7e7cf8810a4df2fc474f825f102148562b78e96a6d331f463f8c7910220c2caa851f5827a47d27f6c8131fda23347f852e986e24ba288bc8150666204c4049117102a15849b482412afe20429b4c813222e203c40a93691542298c40a921514e2445c50c88131012203c93794c5228e504c53695bb27ea4be4ade8b9f1bc240b48178561095e4bd46108d651912322c04a8091100e2694861899123ee47a44058b3d27462dbc5a294772066478c8ee93cf27a62dccac991d10fde201c1ea86dd19f611242ba8fa30ac212bc40a95c324ae3ab43f8943123ae105468d87db22a9564e8788be5102620445eb8e912b262ffca995369a6d2571c408814319260c2ca4255c79542298c40a921514e2445c50c88131012203c93794c5228e504c53695bb27ea4be4ade926d16fe2e7c6f0902d205e158425792f526d21794ae38cc525fa331c4058b3d01162d14961903323c6494c9e78da11aba4eb482155c7902a445c404880f24da571c6d08d6b2a7a357aae3c813102a4bd488b8809101e56f49b4881106162a84531921514e2286493794c5228e504c53695bb27ea4be45bf8b9f1bc240b48178561095e3ab4ab294852b8e197c700808b275a4b0c7928b4720664f3cad69042a1e31794961c79f2585410e405881310223a445eb8be51842528ca348b87208643c47af8b6f16e656fca9950f1902620447488bd717ca202ca5195bf21e14eb6404856115422cc4a3b8e3b275a4d1480751818db216c434555bf97fe56fcae4c1b92b254da6404926d0ac212bc9819201258247443cd847b284e3b9c6af92571b0e1fbc6b5959709e613dc6d08d632aca0ef41e68ef10f964cf434887f11d11445e4078815222e197c0ff9369102657248c08815222e07fc649926b1922558c5ff8f6516fe21c432f916324de36bc90a8de114c629c4816880925ea3084550814104ae4ecc80295bd0fce0c6418a8a79228a571c7b18a8520522a64a09902f24ce197cad65267967a40dc9338b3d02da059c8f38991101249b440894271eca2e7c5ea92f510262a8497c953102da059c8f392ef1eca2e7c25d931d296a2dba98ecb4516ae4f3c5ea8be527a62e1c82186cd26f20d9c98e93ed253a3874213923f171e2e4487682210086035492055319dce4b2ca9886c9250e166c9898fbeaa632dbca988b3128ee1b3483594571f7e45ac4d38f1328c632e44dd8ec501560b447d25369a542201c3669456a62719fc9894cdd8f6a4924773954a9923445c32f92f52b5a202a933d26727e9445e8b18811230220544048813222e35ac929880b23a249b49bd8d5ea22f445c6489163102257244048813102a4744936942719ba56f483a82572732201c66383d52596495c801959726d23b8a66ec80922c6204493691d119ba331c04992a124d6548c8b188111d4e2022a91c367222e204c40a8d6522c6204440491d124da331c04990612b92211c0b092ef1922548c045908f102249b4a1392f50976369c1bc87ef0d9a1e649f687f11a0a358c2cf8615222618e431d8d491a9635ec7ca901b1042145c7e8856b22c948fe5ea8811077a0f0c8f68b6f247d331e66388070aea46ec36e8ee899bb20248b1881124da324484792cb1dce33748b1881110124744936942725963b9cacb8c91211e54b48b1881110124744936942725963b9cacb91172b924bd4adc88070116024c423926b02c24bbca1e552d9ac60ef492a5267a4ce29b4a9681271466403c5154cdd90221e6466e4ee3a5ea205440386dd07aa400c7718fbea87b1b343cc859906da423430a51179922423c8b188112302202497a8813102a05049369117101204f4936942723ae3c3497a8d6b24a646e46eb880b070e3e043da86d906be50f42d590e31ac60f34a9c927508421a147df51179b424a8488b8d650dee53c2648d163102257248c0881510124bd4409948502823244ae0907504aa41849508d6529e3201c2ba91d124da1b746ab8ee1284e445c8518d632b2f16a42ca8ff2ab83205409e814123ae202497a90070fce570493692a1284e35ac9298dd72372202c1c38f810f6a1b647f3835f0b56438c93a83cd0d0e358ca1884790842565a8b1d26f2b92460440a880925ea2f9440982410616067c16595bd22c64bd440a865f03fe53c40a092a1100e1b34a2b54f1902a07fc649926b0cbe0904ade830b1d5a5594a78824101c236c48a454f1a542201cae194f10aea142c8595163a00e4a947c791d7028205548b195c701164a844c88d6b2026202c3da85ef0db2431c9688809102a0904ade830b254a3e3c8eb880b0f6a17bc67889a70db249b45cf90072b8e0c647ea8815048256f429583cd1142202c90a8de114c6) (ReplayFast.packedGroup 6 0x41164058f5716764e44a5d8be510223a445eb8c21165e50549d890451ebe2dfc8875551a51a50a4aa84d7d85760c441178d7cabdf3a6c7db55ed8f3e3c5aa3fcb2910162cec7ab947e9e2f1b1c78b54f7965e50528f2c79f23ca53da6fec7af1bf94ec681993b128d157ae4de8461137557a659d880b293a578aa51cb311682528a904ca8f24122a32af3cccf19a23b42af2ccd719b23b4263acc7518ee3622af1cf5728f957868428f911b19570e6fa95c326dd577e9698cef984233baa27d44f101557763f183d31f29575e92b95d6abb741d437a8eacabb31f4c2d190bd0d8e192485590c920e151063249440abaf4bb46af55d59a6642ca9fad3f5101d574e366880eaba34f545b954f1946653c2842c7e3210937063d184ca9a3b1fd44074fef902616e43d68fef1a3a3702787d0e31e1d4b5e6b892d6ab9f4d3ca124f0f9e1e358aae6c59728d5572ea059468a52b07048c64f9f9f3e423caa05443902a0c2ca2154eba98653aa6e6d34526e937de3d09396a94f529c7bd5175833e0c2c64f52d784463582a77ccf1298f203411680671ff54786a4e91e0a92f2cbc7ea50519eee500a635d5971ac531bea018d32a94f140cacd4fd59dc63f526fcc475269541165b790449aeb11ecac654fd88f653f2696c24f26e141ae936906aab3f384415b4fc9901a067c1858fc89ff720340cf830b1fe957160a181411ef14f4e403806d018a323a9f8c81125523eea909d21317b14ca6994928b08be4fc2728d2af1ca14786a3e91e127a549ee1b78f7ca4fb0c6418a881ea043067c0e451b5a94651d2957c65f101d540e3d6950299db555c6b153d9a85629948a34f078f3e4f22835cd5f24ae16d48355591848e564287fce9b25594aee6ab95a89f8b108c67f9274a8c3050c9054f3396623cca963cda124a136c66d8880a9f67204c7d988771f59341e0458d069eab3d543579420a0e7423c839528197e21d9c5f94d899b124a0290bd4bb27624f3a7ead47d27a64ec69d88b409b87201c03780551c1a021c6e14cf198da3572968d2ef0aaa056a863ce9d1c82357aa8dc11b23854c963669038a7a30cc412382b6a7c304f4a995491a68a11ec408830b1b3956363d2958c9fe3204c7f8949127c137b66f6941127a24c9480f4e5b9cb6546a859c8091ec64dda6d8c6d91a05570680e8f772801484e909956d172553c6a0891571bd550f67118b3cab73384c9c9552d902a0cc4ade4d7b9af61aac3538d629dd31584abf519386d2464a8ddd01f280152aea5590e2a2cb168c3638612a0371b6432e86969f2b1974916549b90161b64a4d4d4990120f0c3e992549d4f0dc4366860c996b4e5c6548cb4a97f2a04a5f4deb9bd650449e893252901548e91f92fc9de73bcc40654b994323ddca5c4c9386d23b9a779c5a30fa63bcc9e64de39bc6324a920d0231bea40b4a1592409eff3dfc4094d85a47e36129e9cb5927a551a65ac9468a79f2d649e7503396ae51a297cd2f920653b8e97c8b46a5ef4bdc8194d979b2e29c2ac9cd9714e537866cb8de09b6736cc5384df59b6629ca811cdb31bc14e8e9d190229bdb37b46fa4daf9bda36ba6f5cdeb1be9518e3d29462a50f33549435597ab2e357a83cc3f120f134066808812a27749ac89d50dfa7b6437a666cccd2b2556460dc95909b47368c4065571a73e55c2841c3f1210556cead9880eaa2b545440751818cb246028a4c24f229155a666c9568a92352444094c6d837631b2643c2bd190d448e6669122a02b03fc80a5163879a458a879c22b21e5532e36e94caa7d7178c9f5553d999254f2866c50d2199482666892089f4b0dbc303860528d5518e23d90670b461f4c39455218bc21964a9053139c1639aa943d17108ea134a63fc7f3101d49e640587b524f1324e8168c929d6305ac7585211a4222a8463f8a7326da504c5319146a483504c9b64c9399264db277fc7b51dfd3c0e2f98f02a47f37ac6d74f03870a3c0aa15ca791ec631ca988c0c500d2029a9a8c3d50fc64d4263ccdb318ff3784539902c98fb31f463f8c790fce1f8ca75501581de40526eecddd2621443e5eb903f253a443ca15531d8d3e33fca4f4ce386e24ab2670cce119c5340ead58d02a67f1edc99f8dbd1ac548be6da8f13245d54c666a8ccf26753d7694694291eba3c9a7bac60f0c1a3a6c90e507da0fa3dd2a9bd5371021499e403808b02f64cc28a2cca91ac13fde2af8ff6a44f201c0459226a7670dd402284c8a75b4eb440a4fe787aa1b7434555abab563f9aa4dc80b0bb6526a8b1c3c10a921a7c7f24ce990120f04674527f86e23412a51d4a324fe502a86bd38b21ad493e92788129e6f4bc41fd8158a1bf357c23790dea7ab502c9ea93b11e6d558e11a8d7f85be35faa9fc36f21b14d9e6c183bb26ce54fa719c813034e38ca6acc80707fe0f3c6ac4c91900e1b746ed55b38daa56ca782c6ef1e0941ce3e294849c4b202c7118e250f6e0e0483952119b66365c6f78daf1456484450c4dfb8372044cac8542fa85e201a89dd13b1bf635728d1d1a308554ae699f88a12571403e977855502bd56fe3f387dd1d593c9619a8e86a41333649044d878f36361a821c6d125d14eb612895a2a6932cf44059033206e4d2497b52c39d36182a841c57521053ac60858eb0a31736841989016a1070e243709082a40b48148c555bb9016)) (q (ReplayFast.packedGroup 6 0x31404c8d711b463582963cb8f17220884112912498db31b43fb880e98db203c3f98807102657fc045880d18da558c170805502fa4b1c1208bff18e22cf46838c71167a2034aff881304820c2c5bf8b6f134e201c8738a191bd648fc9638b292b7a31b43cf880f0bca2ffc08a810f02223804aae8d6b03322e7c2b083710d9a49b48c78d75255a42e41458f7b295240c2683cd0721324944977816f02822e7c80082f31c02530c7bf9293046643a473381d10146538a800cb292bfe2a844d3880721ce28646f58a6314da203440982412b7a52345978b4116fe2dbc908923f1bea451ca0992f71a26525c82095631d222f94800928328162dcc5c18f7325a6373c8258f2d1d0e3dbc7978bf7274255fc5eb5475965251d45b98b831ee64b4c6e7904b1e5a3a1c7b78f2f17ee44a4721951717224a3c7aa905698e3201c40995ff011631b4ab182e1048205f46388d07213249440b78ca105e6530c7944ca1abfe201c638880d1a0e0c2c963879f2a82203a794cf7f252608cc0ec8f28aa830294aa04c71901e1b6440695ff10260904ade830b100e022c63682e100aa439c963879f0bca043c0888e012aba52149528c71231a06640d391d703aa48ac650935b1d5e0f5c71e80c700e63b5c6ea8fb3092603ac29d8d611b8a35cc111953721c61a3470f86170e264eda636c80f0fe631b2aa0c0a12a823c82a95d59b2a5637e4282953e98db4b1caff8aa1134e201c8738a191bd648fc6fa8a63228e504c5b7947f24222ca497b8d130f3e29b440982411d222f944068bff2b7a2dfca469041165e50545b98b831ee631b440395ff21624b1caff8aa1134e201c8738a191bd648fc6fa8a63228e504c5948a6d101a204c12095bd291a484497b879f17fe04545cf9602a163341c873879f08f612bc9344c6d97ae411c8258f2d1d0e3dbc7978bf7274236045c78b910d5e1aa4b05c37122954b1eaff880702fa204c963880f0fe6582a963c80d18d2494cafe92c6ac172dbcaff8aa1134e201c8738a191bd648fc6fa8a63228e504c9088a6d101a204c12095bd291a4be46898b7f1d222f944078bff2bd241045cf960b173e2034aff881304820c2c5bf8b6f1542269c40390e7143237ac91f8df514c6451ca09921114da56f4a4692f91a2657a4820822d1d222f945ff8115021e04447008ffb1f9245d463695ff022a201c87390b098db2f5c94e904b1e5a3a1c7b78f2f17ee4e84969911118da2e42b05cd072c164bbcb03880aac172f5c94e904b1e5a3a1c7b78f2f17ee4e849699111171e2e4435786a906e258263cf914aac0f11ecac684b7096649b48724c6d8ac23e5c6365605a0965352858c79b08f647ba909cbe510262fdc5fc8bf117e645645f382992425543e5eb950eab832dbca8b90572b8242c2b01ca191bd648fc6fa914728262ca4409904508f647ba6e1cdc31c6553fe18594fe9cb720441658e5a9ea7204c18e8d6d1dae3d4c73392f322d656aa887d167221d58063da949aabff1fd440754ef98d2203470094eeabfb043c634880d24a63804a63920ea0e30f5c9ad514397c640aa930d3811a053e7e5eb881117063dcc9698f9f27422f648278e431e5a2e4474386af1ede488c93051d3a222344c969903f2742474c91e94d49d673cb475955859ede3a1a7fdc80d045a3fea8abcdeb22ae361264dc80700aa203403480c51d32326c75b4c6d9022083c6368c80a057525c597904116824a748258f2d1d0e3dbc7978bf727424b4c888902b17222e0c3579584a4673eb407592329df720440cf830b03da071465a54bf9eb6459c743910f9b163dbaa87cbd91f3d4f4e4068069044e3a62636cd6d06de331e76b92aca46735841119232abbf40f4888929d2bbd53567968bf71d673acc74354d3a9a611d4a6a934aa4c73cb496992631d0d3ace7978f6ea4c7498c7b74f9f97ae20447cf91691e5e3dbc7438eb3198b413c91e8e9117c533365ec8f9ea09b2cec4058f57206d4a7e8828e131e2622d494f868e9bf33deca538df8a47b48f48264f9fa47a2faa7b9cb89173141065c39040a0572e1c5cc5023a04640aa6f0cde1205540b6811902c9bd337848164f2d98423cb27adcc211eb53dbe6108f6e9d2b3a546f44f8b9b063e2a8f2c4b723c94cc69988f729def3bdc7cf5419a832357a943ccd9250d35de2f58d76a2eb45d440650519bd64142a7ec56129f9332e6658ccc9987330c6628cc6ab9308fcae4555fa55e557a6bec32d1af9546e0e1951aa29304148a4556999a655a2634cc6918d947868f095e89ee73dcc9e98f132a1d3ce63d68f38a16f1e7c85b503198423d8c53c9023205637d4a159031206e344c887947d272252fc5318a6ca823201c063804b245d53ae40982e129d557863f195e0a0130f4c9554ca7994e4022a43ce89290d36166c294109db716e476d8efb228542f685e9070abf7344c81f4f8d88363e32810c2cb204157e636c880ea94f3dec28094a6a9ef2ca4a7b4efb8db2203aab3cceb211634946b15503aa06202a842c7e3210a559a6bbc6d90b621892ab1c319030e558a940c0b7134d4a5e94b92811aee3bea872d25721ca357a993c7db264d57de02a81170386538a719c81320c238cc6ae55f599024e4aaf9ce9b2ae13e7e7cf8fa0abe356fca654d2d9a5a2042994c141202952fe53c8f63297d5536aa684592651) (ReplayFast.packedGroup 6 0xc2c19987ef0fe249448eb8c951d363a644068c95101e57fc40390e718da4a8c7348d6524ae3f0c0be94ef0f3e55045cf87f10fde022c71480551e722dfc3f18b2916de269c1068c9b282235c463b953e9d333a6440395ff02fa022c0508e289d333a647e5809d0c26323c88983d724e954fea9f9409283e41c264ac80f2bfe201c8738c6d254639a46b292571f8605f4a779541101a2e7c0458e2900aa3ce45bf87e316520c2c5b789a7245632548d99411245e31dca04941e9cd357fc7e1880702fa31b440790e729de1e7c19992512a8220345cf91d70fe21fbc0458e2900aa3ce45bf87e302de4264594830b16de269c6d08199245632548d98db5191e08d411983d71cd23634a9f941f27253ce63f192a3101a0c2c403808b0b72577479c84b71e861e0c92b922f23b246ca79cd5dd0f3e3ce49918d651d855506aff880702fa022c7e18e2929de1e7c406830b101e55044054da39b4602749174fc3900e20340878111066638047e18ec728853f0e4068c6d101e53bc1998fc30d9e3d1ca778b292bfe2a844d3880721ce28646f5808b02fa31b4407879f0bca04541998a6314da52345978111101a043c70093c500aa4c8c59e8b41247e37d48a3941316de525c8168df325ee344c5bf9041173e4a8c3f887ef06162ffc9158d892bfe201c0be90e7101e31b4a778115022220340878e01278a01549918b7f1f862e7c36788390fc64a8c3cf85e50fe21fbc594830b16de022c4d38d7118ee31eca9f9409283e41c49c99257079a47341b48d6319e643626c4cc951b125044a0592570d762dcc1b49077170643647b98ce525a6529c6e791429e8f4a8c088810f1c021e7c2f2830b1d3606647a3920f1b42495c6b392cf24424aaa8a1ce432286543a64ac807018a32546475411abfe2a844d3880721ce28646f5808b02fa0ccc5318a6d291a2cbc59e8b41247e37d48a39413292e40b46f992f71a2641043f18bff1b12502c5b98b831ee64b4c6e791431f3e543c5f18e431d2243b4a0f941099e733cc7ba53238f3e0ccc406830b1e724c8c96791d71b420664676922a9f8753bc59495ff1542269c40390e7143237ac045817d18da203c08a833314c629b4a468b2f247e37d48a3941316de525c3f193c500aa40b46f992f71a262034088810f1c020c2c5ff8fc323ae050c6d092a903322e7c9158c9f16fe41046768b3d16825784aff880702fa439c406880f18da53bc08a879f0bca04440878e01278a01540458bff06662a844d38a191bd648fc6fa8a63228e504c5b7902d165237cc97b8d1314da52349518fc323ae36840a192a9061606649158ced16fe327c5cf87e30fe21fbc6b88c772a7e5024a0f939320e20f3492b86b50d7647341b4860d250a41daaf0cd8928162dcc5c18f7325a6373c8a1950f1f3e390c5f18b9121da55b47488d8d283e19f4a085143abfe201c873879f08f647baa0fcb3d154228646f5923f1bea1e7c2f2833314c6451ca098a6d291a40b46f992f71a262ffc3d78791283e1cc45eb9142a0e31a549c98f1320e133b60458ced2bc207540ec906299db16e436c87e325461fc43f7879f0bca54fc76e868d24ae1ad435d83cd239a33b2a9fc6ad19021a94726953e9f871e7c594880d06162dbc4039529290a4c8c9548be3167a3f0c0338b7f1d323fd4130926f17ae2e7c81553c596de269c91f95ff100e439c50c8deb1bea40b455094ef165237cc045817d18da203c3cf85e5022a0ccc531914728264bdc68987f10fde2034088810f1c020c2c5ff880b289e51fc3d693c51e7218ac5eb92cf2a5655cc81f8b2f282a2dcca388b7f208e2e0c6c0950f173e390aa77c80f2bfe201c04594ef204a1fdc73e5025abfe201c0be808b29de38a481295fd18d20154406880f197607fc6d087f724a132ee406819f045a0c2c403808b1f92531c8ba8ddf236632ec6da8c8f046a38f49668dd1064953be40788bf101a0c2c8128c69021e3804a77824d101e1fdc9e0880f204a57fc403880d18da067c08a8c69021e38041168fc922ea531c6ef94ef1ad609340db906322164d6cafe80550f5e3c1477d8eeb046a0b94685535b8fce201c02a808b0db217bc3d681d926b63abc1eb922d1f2a1e7cabc86bb2aad57f602a880d21ce05f404582e12bfa494c71494ef25de03bc9bf84af025a4d1427c934aa04b20341168c6d0616203caff880702fa022c40595030bde1eb470e90250cbe07fc100920f1b4638a2812d02518da203ca818e1d101a067c116830b2bfe201c0be808b1f92531c8ba95a710161b643d685ef0b7256aca818e1d061604540888f051bbe4aa47578cc11dd604f4a9455a79c5246cc64783d725de203c40586d918da1eb42f785b92b56540c70e880d033e08b4185880702fa022c95187e31b463e549c9918124ae32047a18d6519b6569c9c092a925593abe3f3880702fa022c7579231018e0f5c34692d719013bae65d819f0616201c04592cd06463bac71e91151d6e32dc06380c925ca32d2812c80f10161b6463687ad0bde16e4ad5944f2a063874406822d061657fc403817d0116409432f81ff0402483c6d18e28a04b090418588070116401c3f3831d063209cc18a84af04821eb42f7830b100e3c149cb87a105860b1c9c287ef0fe254a481287332956475c9994da3901616e436c88070fc63b0491794111b62))))) (q (q (q (q (ReplayFast.packedGroup 6 0x416cab3523790263b5c91b8e6719663eda87ac80b2bfe201c873808b02fa582c88681131c524bbc8eb88131f8643d4408847b0fa64a7a704d05d2bd94a7ea7c905b2ace55a440755679e861e6cab350f5abfe201c0be808b022638a4977910d0286475c12882d51c423f0c82e85dd0f3e42bc87a8ccf22c63dac2a480cd1e2a402c94f846f1c12198c3328f44a1eb3c5c407560b9f8657fc403817d2c1649448eb90f51dca202c9af95f926b20f0c92e951508164354a4450f59f863d7c5bf880b134e57fc40390e7143237ac9088aa1247e37d4045817d14c6451ca09904d14da582c73d948d16765274aab903d102643d44088e9117ae2ffc5f28f53101657fc40390e7011605f487a960b24a2203c7e1881110263bf48eb8e291d4a1f9c88c8fc3101657fc4038efd21ce475c334949ea233458488c95ed045a527c35080a129fd3d4e5b695e92222411c8258f2d1d0e3dbc7978bf727422e7c9694e4d9eae40caa4fc6491016527c1e995190b623d0c3cf8e4cac173f0c7af8b7f102643d44088e9117ae2ffc5f289a72bfe201c8738a191bd64844550923f1bea298c8a39413209a29b459d880b021e0444b0591eb291a5274aab903d1ea638045cf8b6d253a57a49314f539f8657fc55089a7100e439c50c8deb247e37d40458a63228e504c5ff90f52c16403453691eb291a203c0888da123ae04547af8b7f102620447488bd717ca3d4caff8aa1134e201c8738a191bd648fc6fa8a63228e504c5ff90f52c1629b48f5948d1f863d7c5bf881310223a445eb8be526623f0c40990f510220904aff880721ce022cb05900d101e192478a880b1dfa04446d091d7022a19a4a4f879f07a6202c2b08d24a6632db4af49111208e412c7968e871ede3cbc5fb93a1173e4b4a7a9cf5310163bf4409881104823a9418581990fce4cc43d08fd307864d142b08ef0a663202c324856124da34927a9cb6d2bd24444823904b1e5a3a1c7b78f2f17ee4e845cf92d2aaaf3d5ca5d4d258db235ac6929105235e0fe4aab4e4d8ac20f4c40586d91a4a44148d783f92aad582eaff8111021e04547e18f5f16fe204c87a88111d2209045eb8bff17ca269c40390e7143237ac9088aa1247e37d4045817d14c6451ca09904d14da202c97781532c1638044078b9f16da17bcab486d91a2640f494e904b1e5a3a1c7b78f2f17ee4e8496991112bd2523418e8e0b0786545493687ef274a3bc4207840b07f21fc434e869908de11d4a448d5f1c9a3d4c2d890d90eda4cc2b05cf5f16fe204c748824117ca28646f5923f1bea451ca098a6d1016521470d908f061652345b68d132bd240f4888904720963cb47438f6f1e5e2fdc9d092d3174255a4324879f27ce582a87acd491f855816ac68e4317aa44a474896049f87203c3f98fc32bfe201c045817d022638a487a95c72bfe3f0c089880702fa022c1988e7b101a3884714910d02864dbc3f18f7900aa124440791d71b46197c0ff924b01364a6491783d70b5e50ca6d1d5ff26de336c40390e72b8e3f0c089817d01160cc473d910d028638847bc880d1c52368c40892a30f3e091c84e959106161f8c02a8491101e475c0b792ef213239e493e8fed048e1f8c198916b0b5e16d483190e32a6a14ec6b290089fdb3fb47f58dbb1e762034403808b06ea0da49259257033246cc9174f3b9e76438ca588d629fd71e243bf8fea99b7201c045823301964a4a6d1cfc32bfe0cc40898807011644340be95c7101e475c7148e7b0fc61244a0a83d30a7643d42a486ef0fc6438c83385af26e55056a908f4328294dbeae3936f1022202c2dc8fc32bfe201c045880d02fa0cc4886880f0db2044c3f195dd0bca0c2c71492a30f5a1e7c6d195ab255e196492b8f431aca336caaa8da1220206641e695f524554dbeae38fc326de201aa0ac7a5248a4afc1b4911ea6df202caff808b02fa203c08995dd1c524a8c3cd880b0f5a16e4a90911f1e86336c92255c79f86204c12882d517ca2dbc4d395ff100e439c50c8deb247e37d408983312b8e022c886936f242255cc97c8d1302fa20347108143101e38a4a0a8fc30f361e34aff880721ce11ec8f7541590222f5c748905d16fe2e7c5949497165e410494e904b282a3de4ab1909d258e444496993a117ee3d6c7928f6f1b16459c5ec8e4317062dcc04f80a32a7a49b436694c1252657dc74d91c126c950563cf88131d222f945b7941516e62e0c7b992d327422fdc7ad8f251ede362c8b38bd91c862e3c5c886af0d52582a9b2ce0125b1417682e9364a4c7412c88892629f873f0c3fb880e9f8757fc40390e7011605f47e188110f3611eca7795ff100e439c0be8c6d1f8620443cd847b101e179467895ff100e439c7e188110f3611ec08a91ee99e349440a0814324da1b349348f431ad633c497d54ef9c5204548f7558d96fe2f945c18f7325a64e8482792131d6531b64058fc31022203c63684b7096649b48724c6dabfe201c8738fc3102205f40458c6d1c524bbc23d958c98db57fc40390e7022a3f0c408879b08f647ba7e1c80f0fe6203caff880701163f0c63687f71cf931b67e1880f18da2034a7781ff2bfe201c0be833324a236846b285e50f5e4e749368ec29b471f8c40595030b721eb470e8da2a9df12bcaff880702fa203c63694ef01163f0c714954100aa1f8c3cf85e5101a) (ReplayFast.packedGroup 6 0x3d7c5bf89a7143237ac40395ff24222a8491f8df5228e504c97b939114da52345979217207a4a7408981152642192402a817d011648bc5f195d90ac2534a85bce2924a24bbc8eb8d3f0fc61794363879f27d619243f787f1216e3d0c1dd90cd07a61ae4a98933b1c4e4c5c69d90a92226199c6d250b78fe21fbc3f185e50f3e1924403808b216e534c83892930b5e0334a4450afa9d61f8caff960b101e201c8738cdb0f3e179408a87f10fde3f0c9f5864901164bbc85b94d320e24a4c2d780cd291242bcaaa836927b543263e986ef0b4642b4864946299b71e7cb058cdb2bfe201c045817d1c5249446348da1101e1fc43f794fb1ad649b47a14cdb8f3e53ac3f18cdb17c6558c5eb88112c16201caff8c69021e2e7c0898115101e22fc3f887ef0fe63d9455089a721ce28646f5923f1bea022c0be8a63228e504c5368fc30c9248447af8b7f00aa33bca7592a3022604544078fc30c925774aba8ec307f24d02677cb3d269253ec8f5900d291a050c6d0949d1c724aa40cb94bb207a4a7491792d32222269c50c8deb247e37d48a3941314da5234a4e810f022a3d94324947d16da3804885856129a641c2917cbff100e4e848278f2d1d0e3dbc7978bf717e22fcc15182a51c1a48bc677872d0f2153eeaff880721ce022ca7587e32c163f0c407864925de027ca699293900e05f494992991e2653ea66dc80f117e1fc43f794eb0fc61e7caff880721ce022cb0581151f86203c32494eb2bb21584a6955d9822a044caec90710e621e42ab1cd491f85576639a873720e138c67a8855b1c62133aa75c33329d6203c2f2879f1f865764aff88070116582c40995631f863d7c5bf90e729d61e7c4d3923f143237ac6fa8aa114c6378c8a3941316524bdc5368be519b605f41208e912132204c74882412bfe201c045960b1f863d7c5bf90e729d6269c91f8a191bd637d45508a631bc6451ca098b2925ee29b41708be500aa044c08a810f02222ffcaa2948d165e3b8c90b903d101e49cc3f98bd729da57fcb05880f0fde1fc49398bd70fe653ac2f28fc31ebe2dfc4d3923f100e439c50c8deb1bea2a845318de3228e504c59492f714da04440879545291a2cbc7719217207a044c5ff811510263a443cf8be5173e4a748258f2d1d0e3dbc7978bf727424b4c88895e316da559c8eb83c30ac23a2c75390b70cd63ff2a76cb3d16822e7c94e904b1e5a3a1c7b78f2f17ee4e84969911123c24ec45b6940b061638045a68b4f2aba46340cc81cb0ac2338c949828b29d9426684c8e291cf64944977816f291a475c0a08143215e43a45978ee3242e40f440786c70bca1fcc3f787f1173e399c32486d92bda333c34f91052a321f9ca374e67967a2d047338da120162f5c94e904b2512502c819911125a64e845fb8f5b1d0e3dbc7978bff0f0a1e347bc91c92bee32fc1ba90ff0c15576640895d90dee1e042d187d30f3e1b1c3f787f122ca536ca67911327b6547a944c81304824a24a54927d2985402e23d91652226402a733c813100e558c8748e9104823d7c5bf8be51ad6069c73387e7062a49f4941940b206644449698dcf2096370c32485e50d8e1e7c6748f2b2092459469e90709b872f5c9d08bf71eb63a1c7b78f2f17fe3de484e52739a923f0aaa2c81304820b84aa292731b8553ae40787f10fde1fcc1998fc329d6352440854eb9f86582caff94eb1a9257fcb05881304823f0c403880f0c92558c63490e719b605f4045925102be403c08a810f02de05a487495670f3e534c9c38e9b07864e9467154eb90260904403956318d20b8466d805502fa022c6d094eb034e404c06381ed00820bcc7d58e671ffe04cc143812b224a38a2a75c8130482201cab18c6905c2336c0be808b1b42069c80982f305e253ac7338fff018a0a1c1429299224a3264714812b1f4e43a49728e76a74b423c9d2556786163804a42560b8666582a795c47b0fa63cacab34edb8b721b64abd4cef8e621cac5f18bf319dd43f62b590fcac17582caff8807011605f47e18edb0226443471491d725de34fc3f1880b0b72203c32487ad0bde36c276dd60b101616e47e195ff100e022c0be87ad1db6202cb0587ad276e57fc08881151016582c3d68fc3100e439c0be808b21ea3b9440795030bde1b6470e944f195e403c3cf93eb26821fbc3f88cdf29a633e4abc53b790221bbc9db880e9db738a492892ef23ae1f8c9518edb1a7e53e44074d3f8a8e34fa67cccf91c4d32be40585b90db256ac7728807011636846578cad0fc65464882922f0d4235c4706862f1f7a0a2493050f5abfe0454405960b1f86201c873808b02fa43d4b058fc30fc6202c8eb87ad1dfa16e44079503289e55a43248ce71b62438c23a8561201543d680795830f3e203c32487ef0fe2534c76e54f98c9236c2b05d60b0fe6203ab05cfc32bfe201c0be808b2c16044c71492ef221a475c40590e729f2202caff8807011605f4b05910d1f86044c87a8d1105e63b9473d8e2925de050c8eb881304a20b54710905d0bba1e7c857905b2bfe201c7e1808b221a475c0be81131c524bbc8578e21028633a4704880ea0b7416c7b587cd0fa2202c403817d011635bc34f91630a92033498e900b0fc24d1491b804b1b6a3c4c760916b2472124ca4c8d2b1ce20dc4868505b9c12203aa7cc81108f61f4ca7c880f2ad2)) (q (ReplayFast.packedGroup 6 0x502415080d123c940fe6d9902caa1707b4a854f9f97063e7ca38903ea8bf2fc45f9945f0ebe1d6c3958e191cad46ae1e58cfaa83b2f8c5eb93b12082577c94e8f9e9b833a4c6e088209f3f2f8c4098b8f251e3d7c8988f9ea04f269c81354e7895e157c27994e6a3cb034c40f51bb945646eaa85c0432041508e2619423217550864de89bb251a116ca1051dfa976485c7b291dea7af4f5c6b1521d901e192436491e92862201c97894389f173ddca0051bb94323ddc8dd4f3599723cd2915c7b5095e4ae2740c8071ac63e141e592f5256a3a026eecf271bb9484e0ff8201241557aea1495eb2a913a7e5fb8e9f2425475622293a6a5373a4494d5079a0f2269a739c4910f6e0e242ba8e729ff71fcc4074f039b5e4bf2affd5ff102a1fcc4074ca7994e204aaabd49d2aad4e560f69394a9d71584a7355878fe6205276ccf7b1ada2e3c94782051db13ace3f988149db7192476d503fa5a64e8481f8e43253a2f648278be717f23acaa6acbff29a9576e8db95d6a3eb1ebc9ce4fc38b6a55ea9fccc7527f1534636e864929a13b6e3f18edaaa9f1e6caa754598c925162822d04510253cbe5ff8f2eabff57fc8f48fc29f1b2fdc6c55265a98a4992a89c6592a2551461859450abff57fc1998f8d02d647d47e1942d2bb53e36aff8f8d101a561c40787f30666023c048817929d65194408879b027a210c0b0811508f647baac3c80d06663e34ac395db25461f8c7e183d5011e0244781880f25e222fc7fd91d52bb6203ca90847b0f3e3e3404592f11f8648ac25b8f4327b63e2a915c79f08f647ba7fdc81106164aa4a9491d7028236846c68d6b03323fec915921d24da3d0a90ec3d50fc6363495188bf243a1ad492b950b23c9561e7e183d52bfe023c421808b101e4bc436e95db255e07fcac3920f28393e2e37783d5117e1fc436e865d1f1650c48d595871dee15b483751d59f860f54aff8f8d011e210c048808b1e06203440792f106661b74aed91d5021e055c9078e0120bd47568ea92af03fe561ca0ecf4128394756048808f25522034185880f2a424a8c3f183d525e222fc36e952923ae05046d08d8d033248ac7fd91d5096e3d0c92b8f8b23563fd28eac3d50fc63634a9092a3117e487435a925723ca12448ea521d87aa1b74a1894a5243a32047c594cc9ff720340cc8e391ff6473c7a14f8dabfe3f0caed880d1f1a04f41998e7d02f253ac806900f022204f419984af101e38043f994cb10221e7c95183d5066604f4a238e01117e1fcc36e847b2a42505467591b71ace197428692ed1f16419c8d594651ded532ea21938902a236a28e7d1cf29964d9c177910aa0bf0c2c12695289ff706dc40681951ad608b41ea8fc91ff609346c1910b239e417c9c9550b8922475282fd4cd19013e36aed942d1f85561e3f1958723b5576e19995da9fcf15b42bd88209c8f196c32f8e46abb7576c8f48fc2a257204437b912aa0572e3c947902aabb7203c40695db255e3f0c7f395ff040207fc907925107aa05f47a086dd07e23e34a2b55dbabfe3f9caed880d101e1fcc82f91171e7d417e40688131fce203c82f88110fe641ccaff95db24a205f47a08fc307aa1b74a85865d0cb246a488b815aab0b362cac251a99e8620443cd847b25de49148d493db1dce422aa85d05f10221e6c4098fe720e657fcaed925102fa05e47a08fc307aa203440786dd2a1620443cd847b02fa3d049778f832ba63c2aa85c15b25e20244047943120c25594a8591a71a3634a468c850d0c06437282fd5ff1fce576c928817502fe05e47e183d5101a203c36e8f0310260b84120830b20be55947c783152a16196c287916d092653948b58d6d1f6646c414291bcabb704044098fe7101e576c408879b08f604548f755db901a090418595289e17204478594e521c61f9caed8d46aba7143428592a70b323d0c6af836924893f9e7f391e91f853f9e40785e51f863f9c95793249fcf3f9c408813d101a0c2c9528fc3101e574c8e290e6aba7203c2f293251f85439e727848b24ad3d267bc8f48a7a74e848874fe7abfe203c7f38d6b27a6439cae9865d198646e2ae9c80f0bca574c7e153d39fce35ac3cc880f08f64f4c32e8f4323dd4f4e7e1880f0bca574a7f3c80f1b4235947f3865d0cb246e27f3cfc3101e1794ae951b1901a204c120830b23623f9ca52916b27a63b5c91955d3aba640e2953d2a71926380a8a0c5dd22813c0e407880b2bfe3c0c87395ad0d76430aad6c80b101e3f0c1f895ac9e07202c4078fc307e23c0ca9e93f4ab0b3d6cac2510f97ee2e0c7ad8e431d0e2f6488751098c9220847a887db2949448e8918d62ac0b2f944098b7f23c244449698dcf16e62e0cb024f839f06442426354e5a9ca4c1a845d08b2521473e32e91cea99b46dca66536385aa38449b1530f8cd64c3aa75c10f028249427e1c3331f8653acaff960b100e439c0be808b101e336c85b88072bfe42bc8f595ff100e022c857900d23ae336c5948aa1134e439c50c8deb247e37d4531914728263f0ca75960b101e04543cf85e50fde1fc486487e325461794363879f0c92577476e8edb1e2e511423a83691d0638c2864cb3d27221f8c3f986490d8e43245368f5f16fe52345978b4126424ec4a058b4d169e579caf290970c820f0c2b094e71f2e4c646979488a6432e7c88892d317ae) (ReplayFast.packedGroup 6 0x3b7e40883f129d21b3437787990bca322487194531abe0d9c8d1860d088a112c76f9087280e34643e587cf1aa63f9c8ed50cba4ae432a863c809218e3ea4a9e856106e21e7c40786cd1e4239fc9bd8e6f2735371e1b8856125d2371a7d4c80f218e20249368fa91012203c93690c70db21b3493f91f50bba0ccc1208eab2b4648744064eab9d561eb42dc87e32af60c2ca6c8ead290a4bd435d83f904e607fc85d8ec3202a3d04872849128964dcca128e571a4e47646eb84ec9d572f9493f82411012203c36691f5218e17741998eab0616521410081ff24d640a487294769d572a8459488091ec626446d78a79204637cc93f8e91101e1b348fa90c70bba2ffc199880d16da3aac7818df518e6504c97b8d13173e2dfc724948d14c629b27d4c8130f5a16e43f1937b26024f2aabdc7e30b721eb493686d90d9a177440683c30c9255ec9f58dd726f6512ca228ec327b642942368fa89d5704040be8f3727bd49fe8638811101e439440451f5a3ea204c93f8809100e203c1f894e90d9a431c19987e31d560c2c72892cf27de3fbc9fa88070dc617741b393e5070a1dcc8c48e809d573aac40651f5a4fe201c40790c70666177436683f129b24f7c40654d986163944a42527f9012203c86390e510213926594880d16da3bcc7af949717ae577a863c809101e1b3445f90c70ac20dc473f8e491012364440686cd0ac20dc473f8d7510220c2c45f83330482521475692af0fce58241de927f079a108c35c94d89c93204c72483f91d8647d2724c6cd0ac20dc473f88bf25d24b143cf90f124fe43047a187831c9153666868690a41f05f49078158a18f0ccc86394d9270640e4a1c809501264aa4a328ead020a053c9dd5039a18e4e0c18590391026203c3f887ef0d9a0ccc40394570cbe4b3cac187af241a495c2458eb51a824df4343941720054e0e81c881329b2203c45f86cd0666202440887990dde5484a848c891d464304acc93831ac612e425d95d6a073536419990c72b46095412b9399100e203c366880904822044a2b865d0cb2483496554d9a18e203c3f887ef173e2cf44058bff15420ccc4048b29132236bc53c8f63204637cca6c926d2072204c7b992db2a0e2024199880f117e431ca6c903910263dcc96d830b0d9a04040be9029217652b404a92a928ed541e7819301285a375c6fa89a72856504c97b939116fe541c10081ff24d640a49778a6314da523459791df16823e7ca0e940b284246d2a83c81309221ebc3f1830b06664b3c82f8f8f049e4a84a8390ba9f3f49b49808dd7102612443d787e307f23cdc76193db1e8255f46a0948f2b51541e7a09506a83b204c9d8941d1f3e5534a828b6ea5b750b44034f73a072204c404880f24da3dca88fc8130fc6167c95e8f23091e41aa81cd0c729b20c2c5508b2914f226446d788091ec6408c6f9880f117e1b345cf8b3d10160ccc7488241290a3ab453192af040207fc18a83191b6640e4935942b100e269c814941325de05b40b392f727224a0ca5d90151e0629b4a468b2f1682502c9d892e728ee2ca459793912762298c5bf926d1ec61b345ff899123a2447c5f292db16de58145c795eb27f651d296dc3c30fa642b496d8ef108f2384a80ad01521795366407880910225364409926d1ee54ad68b894fca9b32f544088aa1165229e44c88daf10123d8c8118df3101e22fc5cf8b3d10162ffc1998a631b6650aca0992f724da4e2c5b78d1329b22024863880f066649b440892b502fa3dcc88b90baa56b2024407926d10221b3440394570cb24ad2a6ccf0323a229b488f948d17ca2cbca4b8b4125ce4a745bf958d2a3a2dcc5f88bf322b25364a054f73a3a2447a95accc325954e2e324938aa18f203c1998809101a431c90e86b92135431e4078809101a0f0c3f887ef0d9a0ccc936856106e21e7c753909b27da431c720911327b6122ca4c92f525694cb6080880d0786203c3668241202a47a4324880702fa40a485d8f3725de52d499692a1219e54146b593db1ce9422677988089e9f2034120831d1e9e4c4a724c77b1a6239246b15507a5d60f348a8515f82da457aaeacf772ba9447e3cc911f0976541a94bd29723da115c844547b879a152493a4f358fc612442b895a89b2315841b886cd1cfe0f0c9f68fcea79b4bbc40693cd078652d43298d9327b6364285ed2a102fa42ea872d1d124da4dec8725133aa7a51129c5c6d110221f4c2d18799215a4e2c89990bc9fbb042c15f931b27a13be677c8fdc9f9f54f41b8879f218d34869438f26ac130dc497496089e873d0c87851a5a34a34827e2c3bd0a923f12846c36d218242347e74e59895e43c2a10d01d284232e26bac3710ac235d472c8f429cff0edc73f5477824e04a4a3b92c49b8f358c1de8dc6a0b326447818a6d15024ddc5978b4128162dcc72190592bd63cd282cd05928f55176a2e8f72a5cf2dfc820551da0565474aef502b9652525c81595dea7171b4437b86f91abe4e2c97350a3900e1b748515475a08251d2a66d2a1220532063f9880e9feb39646af4ef7a852396aa0bcedf0eb2505a8f2c1970492563aa0bd4171dbd57063ca8eb8a4134824ae0532d901e202c97a92a12862069ca948f1319624cb26c7c80b034e06dc6c74ea78bca1e7c7534f9f97ae410494e8be316e63e7a720c5e31c813c265f88bf31e12))) (q (q (ReplayFast.packedGroup 6 0x463402681d503a6075c7368f9101a249d43f392a51afe3ec4101915f21d131de9048809219620347fa92fb0fe649b42f28c7717ca1ebc6ef8d651d864e7263bd20915422024865813d132236bc5318db32856504c5b78b29207e37cc97b8d1316fe20347fa8bff25f61fcc5cf88111d2209041858bd70bca1b3463b8b2918f635bc94794a92bbe51f49c8943d1d4d31de7bb8c772bbe525c3cf94e9134e34826efc81104820c2c0a081431b4238046ef81992b0d31deab68f7b18ee0db4961518d902209041858143231a368493593c306e24b0e40895431dae1e849619424a5f720248e887990bca1b3440483710ac212bc97d9287289a4302863c8092196201c2ba8d5729d14f368e893cc9e871e7c7bb8d219012432c4c8957306e2158425792e91a423612ac3c27328494826904880e9feb3fd48659587028620344048f431fea203c4048561218e53a27a1c807101e49b47a18d6b2416203c404926d1e861b34a9e94c11d3635d498088090ac2432c40785e50d9a2044185824706e205040a18f79231a357495093c32c1212bc6b78cc69e872024a9e8561289a3d0a8c6c1ff231935d6404880f0d9a49b46ba4ff5ab0e432c0a081431ef204f4431880d1012475c0858ff5048e0afc6408f49213a4f4440992f305b21244a169301101e49b42f287f51bae38b44078f790f324b22716ce2d0ee234049f4937d22d63b4c9264e2d901e49b436682470282050c7bc87852602375c409849127d24df48b58ed30282050c6ae8d651abe0dc47168f4b0c153fd67fa880ea49b3d044038d5d2542014492693c3227255ac87d816d024a325c72e82331d753b4e0ff90629feb204440490cb2b0e050c9368ff504a23b4c4098d652a424b2a7fad587219605040a18f7910222024936880d0f324b2636691d1259235941b88ff4a59338046ae8d6b2592565496553cd9dce565aacace9b1e45320615f823f2395561eac3880ea4131fcc40a55eb93222e0c72195eb2ada37c490450cba196320440a4f1d8f4a166478e4dc78ea64cbaa74c3f129d21b342f28dc6a2ef0fc48bb8f36a1c30ef422290e0a197432c3fa880ea18346248605225a51a57ac91295de9df320347a88ef8a18f1e347cb50cb901e1fcc86550c19a0a43046b15325a64a203a6fecdfd102547561de91d4a197432c40490c706665654123880f279a0c2cac586cd06e2158473f87750f1a1e2ca9e92c51a3e43c485c83f90d723af46af53cda196203c4048d91101956568658809218e20443c69594a197432c19993cd287202548638da7048e042c7518ead28aa053c9dd4ea39012203c19990c702164f347518da70bca1b343ba90c10f0a432ca1c8093012a091c81492ef101a4224a828d39101644ec40993eb048e50e404a8093101a042c2f28d39101644ec4098649205252d41e182bf25de1b3495993db24da39d46ec8d691f1e32b49cc513b857e042c70d913b196247229e6d0c72196042c1999029101e369c2f286cd279a091c7cf830b28ed35a66b4950d1d363c8ca0c4f9fa18e1e143c68775101e17940858333219640a43668809101a0f0ca5a8f9f1012431c0858333219640a4407880d296a0f0c3ba85e525de1b349368649268644349f587e3288a4f6c958947b1a86358c1b690d0a21b2a848638a6310122db4886880f0216369c4068b7f279a2f5c7af864907861b349a18e910efa1e3484d8b29132236bc81f8df3101236cca15941325ee344c7818a6d291a525c8209111208e2f948258b2f1ec629e419983f11e6e2e7c4d38f4125a64e845fb958522ce2f647218b8316e651b480e8cb924b63c9a7cfc81324da19249a18f9f26021f8ca2290c127b64cac236947b1ac5443640490c702160ccc8659029101e2034a5a83c30efa1dd46d385e50d9a443497a90c128a62034adb932ca8a7204c936864927d61f8ca2293cb28624acc3449452a79b431c3c28775101e369c2f2824702160ccc865902925de1b3440493cd1a2e0c2c10081ff23a2447c872880b1d5a0afc366810b2392070c7bc907d01c209c41368e9b213d447e4098f9f223e5664835908d1ac60ef49f64da7a1960ccc6d390c7101e042c408902925de20243ba878d0f161e143f787f121124eb44088813257e468a6d3c809101e431c0858333219640a440893cd02ce05b49778a6315421dd43c6878b0f0a1fbc3f88da723a22dfc8d1881317ca445c12890bb1d5a55945cf8181062a4a0c4c88daf1b6650aca098b2924da4e2c5b78f0314da5234a4b881121ca2cf45978b4128162dcca2e92d3207e37cc97b8d1325ce2f548238b831ec629e436693a1209e3a7cac29297102249b436683f925f64b2a94bd0c1252e2fd45f38bd91c8641647bd9407134d468e40886cd19121244835836707f242d48d1860d1a0a438c7648d4f210e358c6f387cb2915501e2428e4e9b4f202440790c70f161e143c6877502160ccc8659029221a1b3497a90c110224f349779117257e322483583671b4e34146b184dd280d432e40790c70666201c86585e52719432e4048807101e0fc4a7486cd218e0ccc40886dd1de6432c9d688131022201c3ba87852b3232248d288871f09432e40788071022202493683d5219654843f18edea19720444048ef3101e201c36e83f129d2431c199881304a255942ba8ddb1c9e0e0c242848b2195) (ReplayFast.packedGroup 6 0x31ae40688090ac21ed41e18ef108ea11bc4078561101a0f0c364926d249248ec70a8d5f1a860e046bb537b901a4dec324880ea6f734744098f0d101a3524408824126f6423c77b89911b5e298c6d9880918d64bd4a1c942b207e2a84a09902f1eee15841e18b6d2ade475c0a181411ec2203c3648d852ae64be46898f6917fe042c9b18e112b1e48ac74d8cf69ed355bc68e88131e1a20346a4881104824dec8478ef718d62a844c88daf14c636cc40492f5287250aca098a7905963d8c5b68f692bd23f548298b311b4247a480e8197134e32e489681271a893da64068f5f1ff6352440988111d222f5c5f28b9f16fe577a6c2c9911b0a47a44d3556fa6f6423c4068c6b25ea3c344098d491022090425790bb2b163d040be956f1b7e441436c880ea6f720349bd8649101d4dee4048561101a0f0c77884c508de11d43da937b23ae3da440786c924da49247028d431abe4d846bb537b9012158440683c31de211d463592f5095e42ec7a0817d2ade3854364880eab3f042cacf4c6b8fea203a97ad2f5101e17bca8a524388ba3f6a783c80d0da23c1c7a753a3901a1e6c3e993a2a1473e4c851924318d540866ff9020ab3b1584ace4f0d902a1fcc40753a3901a0f0c6dd93c91c29432e8f08eff1679390690595c8a58315849604ef7a51a3bda7a1d2b9265e358a7c5cf8b2039455e8ab8f02a9e706e4a794d1590220b2c68a559d89ea0dacace555790162cecaab52c1896e4b026c8c3710f3e4a1a68ecd1d101236447a18e41101617746c890cb274604f440491d70f6a12146ab85770ad63c342dc87e31b1a0f4c40786cd0db24deca2793dd1d86196490d874720aa17f43ac87ef1d713d0e2b091869e1b432c8eb88091c824e8c09e8d911aae3c345eb88110aea269c405917d1ff617742a38b2916762a844c88daf14c636cca15941327223d5c81f8df3206e218c4098241101e2e7c366926d26f63d0c59794f7208a4ec45ff82bf02163344407926d1016355c3da84e309be397c6af846d0f0a3662668ca2b19a20f0cadb956b0f0a4bbc9584cd197ca364466a8cd1251635c4720880b1eae2cec5508b29132236bc86593a314c640fc6f99037101204f46d9942b28264e44a5d8a7910c62dbc9738b7316fe4a74a2e95eb20964b4c5ec912922d252fa786c56b0aee121440587b50bba151c78687990f9e1f2c73891372a76136438a8de6a5634ac4af98dd89c4712243f1874f0f5a1bbc8ca510f90262f94748904b27422dfc8874d919c82202c6c88e231d4e203a6c8ce4110161774865880923ae335c1de83cd1b221b4434f916308b2115c40795150fde1fc47b384092632356cae04d9199ae333c7bd8809077a36447fa8e4110163d5c59d8aa1165226446d790cb2746298c81f8df3206e04f46d9942b2826218c8eb93d317fe3fec4078b9f28f6420c3f189a724ba41129e9ce4110163d5c59d8aa1165226446d790cb2746298c81f8df3206e202409e8db32856504c9c894bb16de51fc97383bd19ae2f5c43191d71ff62e7c94e93d3101e1b341e68e411016177440490e121420fc43f886ab0cf61df48ea91911c0d4f4e4d3925d28f653dc3f18b7310262f94a2e8b7f1d22412c96993d29b232024720880b21ca203a7fac80f1c82202c40490e51021481e1de9206a10b15ac8425051a03e41429d1cffb10293d767ae93a29c8339047fa88091b22203a720cd1d2196390409e95329c83203c7fa8e4110123fd49c590cb1f32218c97181411026539c5ff8e9117ca2a844c88daf14c636cca1594130da20f0c6ca90a7134e17947a18b29165e3b8c53c8f63204637cc97b921706da36b45eb95e71ebe2dfc5cf90ad2bbe4ec4a058b4122822cf26cacd95101d49768eb89912ae63ddc92e92089b2b3fd47208ff51ebe432c4048b7f154226446d78f9914c636cca1594130da217949c58d95134e3d0c5948b2f1dc629e47b190231be64bdc90b91d720da2f5c0a0886325c6204c5f28e9129ce2ffc821880921963fd42f291d72589410e5b68fd50fe62e7caef52c587861b442b092c520864c3a6cac5e51b29429e1f890a6a9cf3de4640544186e215843cf84af250d42b63f9880e9c8320241b8909b0f3e4a8c720944ca0db0f0c36887d320da42b4a205533aa66203a9c5c5e524da4e2a7facff52196218c63f8814a4133c9c6c24ff59a3a3fd48659209027a539c97d880ea9cf203c40484af29d613dc2b0837129ce54f486591d70d9a179472c9609258a51341de8fc52a7234d42118d55273a11643d987ef10414bee5b78aa1165226446d790cb2412298c81f8df3101204f46d9942b28264bdc6898ff517fe475c9368b7f25f620445eb90c710262f8c98087e31bae1fcca3d8c7719a2355c9458b9f27ba4dec9bc8b3d09c640ac781957298ef432c8eb8809241204f486388130fc651ec93693011bae12443d7880d25f6204418585e5028631dc6b283f9216a36849548d630332573a9eecdd71d864f746af4c77a6024aac40950c7a41220345b78ff517fe2a8486392fb10220c2c5bf8809219604f493685e50d9a2ca44c88daf14c640fc6f98db32856504c97b8d13173e1fcc63b8d711aae44bc2a395510aea269c6c29573292e54743d78ddf1aca3b0c9ce551d9e822044748824106162f5c09e91d717ca445ca8e95df167a2e3c94795a121da)) (q (ReplayFast.packedGroup 6 0x3bdca5c95731ec629e4811902f25f2555c2578bff173e3e5a6a2c80b167a4d247b292532906390450c94b9173e2ffcab9949d29763514aef91e120662dbc8ee8d3f23d2338c80e89a705163d726a2c8090ac212bc5c78b91251e1abc3548d6d1b22358a68ad56907861b2478d8d629def3e1c4098f0d205a20441208f612b7a20244c88daf241e298c6d9942b1ec629e48118d1d101e1fd45509413205e445c936814102862dfc748819f06162f5c5f28ef70596509468a948326ea0a3459d904d024e4cbc5cf8d452ada3c0c8419573134e555ca4e8cb9207a407494e94a31c9a577c8888bff25a6567c887931b2261420e2f786d9210615d48cc4f9790121584409881116fe3c341208e911a3a067c1858bd717ca577c5c78b91251e1aa43578d6d1f2e358a907cf871ec2204c816881116fe3c341208e911a3a067c185880917ae2f944c88daf290a568c10081ff14f2203c5cf8f630fea2a8488b920f14563c0c6fa93d92482504c8838f651bda390450c8bff095e3ddc2b0901f2806523497c90fd167a5274a5d8a63237640748ee90332bbe2e3c5c8928f0d521abc6b68d911ac543f681688111ec23e1c78688130482203c40495a30fea2a844c88daf061652140ff8201222e483c7818df527b2504c9208d1d220e37b47bb8a2b1432407ca01948d25f215842578e4117fe3d8c5cf8ead0fce29e49578b7f1d222f5c5f286d90f6a48ac3f88a63237640745988ee3242e43f45988ee30ac212bcaf18b6f1b22441287ed5df171e2e447bd86ad0d4a496c87e8dbaa20f3d8481688111f0e3c344098241101e2024ad187f5061652140ff8201222e483c75687e7255e347440585ef0f6a441c7c38f61102640b44088f0d0616521440787f503fe080468e82cb24d64dd40939028a20f492491584af0ac2441c9978dbb051a37da883c80b0db2441c6d88d630b624f6ca3d502da05a3ba4404502d9e1a34747c38f61205a202c5cf880f1026494c7b28b3d132236bc879948320a639945ff88091ec61fd4550911729ea489453c817d02ee06045158f031bea49049ec90372826298c536948d293a477c83982011c0249ac83090291d5a559418a91e71a9204a4093812316de3f448f0849304e209d49738e4f1af2269c40f8ec51be25684b028f8b23b941ce4098f0d1f0e3d84816880b1a3a520c829880f10121fd488b8aa124a653d44c8922502fa3c0c5318a6d291a3d9459e8daf248240dc6fa93d9282652748ef8a2b14f23d8c7328bff173e5214839830b17aa31ac7c38f0d10263d8468e902d1016520ca42830b17aa20248399053101e1fd488b8aa124a653d44c8922502fa3c0c5318a6d291a3d9459e8daf248240dc6fa93d9282652748ef8a2b14f23d8c7328bff173e3ddc6a4925516de360c1de91e125c24a04ac64c6ba4d641846ae90292aca3ddc6a49255024e2dbc1de8fd123c256342498e4f134d40b640790e51011565eacb8d5f1ac60f348c05225a22e42eaac6d2e716fe2f9468e8991253a56345b994a3203a50049128df09bdb20440cf830b059634b48298e00a51f20442b0928f2a923b5c1b592ac9ec30ccc786524787f2491a7c3cf87132236bc7b08a191bda37d481688090ac23d8c40683c318d63d7c5bf937b167a2db45f28813101e2e7c8f486c90c92269cad28aa11f1220445eb8e911bf628ac7bb901f20a23d64a09902f2692344c81e929d2096298c699937723c2444496993a117ee56148b38bd91c862e0c5b991dd2686461c6ee4dfb9e1a204c4048f61101e3e2440882411d222f5cad28aa1101a2e7c4c88daf143237b46fa8c6b1ebe2dfc68e937b10163d9459e8b6d17ca37ec5ff8a63228e378c7839413206e55cc8e94f07895e3a442b0880d1ebe2db453691471bc6504c81b8d132bbe4784a4691871e0d3e26936880d0c921b242b083c30fa64b043cd8f8923363b9c91d93db1abe46bc8914f619f0e203440483c318d63d7c5bf8d1d26f6202c7b28b3d16da3c345f28813132236bc7b08aa11cca2ffc4078b9f23d21b2432489a71de620348f489a7101e19243648b9f1a3a204c786937b101631ac7b08e6517fe414c55088091ebe2dfc59e8b6d17ca26446d782e100aa04040be94ad14c641846d9903f26523d847868c6b02fa52b4080880d101e19243648d1d26f6202c82988090786204c3e993e31d9e466c9de8ef1286205046d08f131c7256ba994c81117ae3a449948e331c723574a1595af034e363ca098f13194e37fc817934928624a34689917722ae577cab991e09de728ac7818df51de620445eb8e910482298c53691471bc6504c81b8d132bbe4784ab9948d2872575490e940f1c364e649a18df11e2632c4a1451d3a3c2474aa14cd1d13764a34a148f27015635c47254f618fea203a7c4c80d0fa63e22635c3331e193e061af83791f014f5e9eb880ca0a326448284e6584a253ca9f1c80d0fa6194c9f155058e361c3c3c8537b9e1a0ccc9bd4ef19e6e40a497786c910120f0c7789505219e39929bdc80d26f61924407537ba6f631ac4068809078615848eb8f61095e1ed440786c924da1b649248f1b1c263f8c7b088092ad243148718ebf226a3fe2635d37b10123c34409880d1a9220441208c6b211e562c25785610f6a0f0c40786c90db23c6c6c891049e37158478d838122fe433c2378d772899) (ReplayFast.packedGroup 6 0x12bc40786c90c9217bc36c8775289e36ec6a187e3224d4bd6406880b25ea3c342dc87af22fe0cc44048d1d0216203c36486492a061fd42f791ab0db21e343c294311c3a0e04a2783f723061f8c2488edb26e6352c6b18c9d1a4e357c2768d6b1e823ee27d0c80723d22032801cb3b293a400a8f2d17f23ca34726a3cd4b0e8d495678688110dde202423d92551a8e3e841de9064a99b096c12e82b3299937a6ac98de8a9e353c4ac9517fa2fe2022a6ace43225142ce3648649286131be63790b2a2534b4c89494d49ec34444a2e8f5f1ec13d669698f58a77f1bbc40687d3277e38527a6cd1d05963c3407091491e9a506a8bfc80f1e1a12443d78eb324da1f8c8bf8d1d26d641d437f86ef0df61bf476188111bae51346b291ab033e0c2c7c090070ac20d94a9292ad26e24d3c6b186cd1a094dae4078f0d0f5e49b49518f9327394dc67868d1d24a609cc6d083331d59401e407926d1e1a3b0c37e8dd70dfe51347c08d1d1d6645fc80391ab0dde2044185819f1aca1bec83a84910f5e1f8c16593711bda50949b587f72a5250dc8eb81431b4251ec71c910b1fe1374e40884910f5e1f8c8df8dd3232946ae40586d926a9400e4058f5720793e1e59d880b27fa3e1a803c80f100e3c34936951319864aaaaaed2532ab94dae185824126d609cc8034ddb9e1a1bbc40383d50dba49b43f187f107e2376c80191ab0b6a36e49b9523da47a33346815317879a4c5a6edc8071bb60e0c96552b5895e4ad2911d2231e121a7ca2d9298a137412c969909a9b7b2f5ca4b94bb22b62fc45f993f70ebe0a94a2e8b832ada36f2af8d0752be23b0a98bd3170d1a1abc7e4509ba742340e79690411ede560e3fb8e869c8f0904ad152afa55e391c92b95831d693fbe2dc95bd2b7e3fbc681505f83fe417a8d5c807088a46aaae8cf332ba13d668ad8f58a5ff47cc97f517f9e1a203c406917f0dfe1bf4a26909aa2ff203c78684af0f5e1e7c9c251e3a3c62032670c80d0c921fbc3648561078613d41b58ce122fe3f6c22f92430fe23be280cd0191c15478e70a8e1323c5490e1b58ce122fe490a6c3c47b1b0d3d669fb8f58a5771f8c24891d71e8255f495d4dbda5a636f29a3c749268d3d665c18dbd9c8633164088bd719893cbe364880e993b11b464e4cc5999a33147968e871ede41047978e9117c6453a78ccf19110e36f29e7c4c109d932163e98c851c1535466a88f50a7f3549c88b5235a5a64e848278f2d1d0e3dbc8208f2f246a4fe48a754bba722456cae594bb279e4a745b7904b1ebe3d629e7d3f7279e5174a6855478f36551a7c3cf572b9553566e794d49ec32dbc9fb4f0d901e1fcc7865547a2e2551c6b14f0d901e204c7868f6104a23e1cacb920f100e34741f886dd205a494ca9694051a3a565c4098f0d241e3e1c7b0825129e63242a02c81110120c2cae4946128093246404880707e232441c1857524da15848e88ee72606428a6c5cbf51b153d864078d1d2b2e204c7868f611f0e3d944c88daf241e201c8fb89a522ae37d45f283f10dba15d48be8ee1167a408c7d18808a04720445eb880906163a4412087f516fe56f455093d92482504c81b94051aae55cc7bd949d207a2e7c8f4929d16de412c8f08f58a80b201c2ba83d5290a55949578e4f090a469a7d1c80707aa400c22483f10aea3e8c3f88cc324da474477390a30fde501499753cf96fe4f3a816c80d241e47a440354d1a53a412ca684f61901a483c8f48806a8d351f4a3454d5a09e53527c3c3331e19565e405920f22f951a68258f59a222534679692d31d0e4e848208f6ea1473b848518806a107420c4054cd399a63364a6854f1aa4648fca784f2f97f23cba6c5cbf91b153d6e5fb8f5aa0832fdc7974ee396623b8a796cbff1e5952eea5d9040a79f4f3c8204d139a26410281ed4bb2079500ea018f58a7ab4f54a3455efa11e1c74af7539fa73e565a9e6d4272799508e25f94229db33b644084f358a123cd2953d2a710215146a288814aacf559c40a4e6586623992903d207101134fe69f8808a8b35164407520f9ff6483c8eb8f871ec2204c816881116fe3c341208e911a3a067c185880917ae2f944c88daf1ec612bc2b095bd0286203c53c8a630fea408c6d98aa12856504c8178d451f0e204c786902d102209047b095bd101226446d7920f14c636cca158f6314f2408c68e880f0fea2a84a09902f222e05040a185611eee475c0cf830b1dee2864a5c957325f2555c9298da1173e485c7e688090ac212bc78688131a3a38ec0e38dcc9f9b3f3451591bb203a2cc47718fd527622dbc8da95691a7e47a47939026a42f347440988111c822ffc3da88090fea2a842b084af1ec62dfc7488bd717ca264490b88090ac22dfc7868813102209047488bd717ca0dcc6469197255a4a3c76b95df1ade344c68a8b6ea42f3f348dd922b203a2cc477192172bbe36447bd55579e1a40b44048d1d1f0e483c40787f513223bdca5c957314323d8440988110db21ed455082412b7a36bc5318db32856504c53c85611eee12bc7b191d716765274aab95e91c9a2dbca519569078619243648d3f203a3c9c78d94011bca384c8628d6321c2269aaabc8091a3a3c347c38ef70ac212bcaab94911c75555e81688091e1a3e1c907880f0fea2a84409881104823d84ade89911b5e298c6d9942b2826)))) (q (q (q (ReplayFast.packedGroup 6 0x52047bb84af28024074ae8945d17064b4c6628dc11c8552ce4068811101e57fca59938f866a1fd43be87f30f1a1fbc3f88785102a4e3c1858247027a197c0ff82012b7a401490588130fce49447a0817b100e353440386dd1dde0f2c71f8e2b0d4634343558e9319f613b424791b6a96752cc59d880b1eae2ca4aff8a2b1ec629e46f0880f0fea2a846f990370f0a1fc43f7878d0efa176c8ca8815066a2dbc4068bd710222e7c86a8b7f2302445c932816b02163cfcab58a631aae365c7bd942b29c2504c94e947f22224b4c88793f722b655cca918cbd134d4996407833529661fd43c687ef0fe21e148ca95ff23022dfc5158a7915421df45b78b9f14323ddc6f794c51bea4f64a09947f197a269c5318b6f10163d5c5948b3b1ec634749bb915b27ee28ac5eb8de11be640dc689929d102249949698dc1221d32f640585db197a15d48e283891dda16c4aed935ca303202c36c85db2bfe1f8c8d585b921de3894313850b27b6495c8c091270a624cfaa59c811232a2054123880d061657fc5158f6314f2378419a8b6f17ae2ca45cf880f16fe17943fa877d0f1a1dd43c28aa11be652cc3f392a52abe55943f181ff0402050440993f928c2368453194e71ef20b4c8e18d97143250ac7bb8def2826531497b9573292e344c94e956d00a23f041ba8f7d2a9244449698ff7221d55b67bb88131022203440a830b1ec62dbc5eb8a2b100e26942ba948124b6500480e95d128ba4b4c8878ddb2ada3b646528faea967203440895ff296620544068811252a4544408880d252a2054a1688070116554c79e91ad1bbe3cfa79ed609101d45469fc91511902070c0e08f3ca2a32ca4aff8a2b1ec629e46f08aa11be6203c2f28b7f16de2f5c4088b9f14323ddc6f794c51bea4f64a0992f714c6436c9bb94971a264a748a8880f1c9e47142459257264945464d3948128024074ae8945d25a6443c5c78b910d5e1aa473893b4a967204c9f4942d22d6201c04590632aa637f4a5991509fef574480e94012902558699289a6a0c72054123811b02320ad470090632ac137f6aff8813285a201c0458dfd2aa63fdc8a84e71a27a55ac92d5553a85a201c2a483cd28f636acaa94ff7a76a44f4ab556098bca1b34b045295902a046c08c8e01252a55828cac7f3101d4216a5788069c4b51ec40584910f6e16e47129085232937065c88b8f0d5a1a9474983710ac254946e08f7b0a8a3fda842ce8d0eb242147384ff788ba15ac7fb4d1daa4628ac50c8f7729024fca759ca2b143252047bb8f6314f240745319400a75f203c04592f1275e201a932ca191bde3d848ad8f7724c9376e145828d265e55b28bfd17f1bb60cc4759880e9bb7376c759880e9bb745fc6ed8d1d25ea0c2c404938d101e49b4ae48fe9260236746eb93451c764bd46ed830b1a3a45fc40493531e1a4e34a168807101e57247f4926d2602375c0cf8247057a3eec0dc87af09221f8c8298ded25ba51ec3f9956122163ad49e58ff1289a3e0271dc5611c7557268bf8d1d25ea376c9a9880f048e0c2c92995c91c8251841009528a6a720244078f0d1016376c97a87e3235649b478685b91a3a067c8bf82bd1d864dcc6e9871923a255c29c6d2f5101234748bf938d292212bc2b08e3a9a2f202c123830b1a2e391c32f93531b614e3668e92f522fe04f46ed82471e1a1f8c9c6880f255e06e464087af20a63fec6f68e010dde3d327fdd17f048e0c2ca9452afa2fe347497a880f1bb604f4123819f06164abc8bf880f027a376c1238ffaa55f5094786880b0f6e16e48d587e31a3a067c8bf82bd0bde4abc6d884870ebe4d4c3a386fb2b794e3609e8ddb100e203c8bf87f30bca4e326edcf0d10221bbc6ed880f101249b43f18d1d22fe56aca1391d11fd23994960879b0ac212bc9659419240216d492a871526e53fa68e88f0d0f5e1fc424887ef0dde49b43f193011fd24af4a2692cb1bae1d247648f81249e438c1de83cd0a723f942b58e889bb745fc7868ddb092204f4407880924da1f8c40892f50dde1fcc3f793ad0fe21ebc8e893011fd251349658dd71d924b047c0810b249e3e841de93a6a6ab1d3c9974ddb901e204440487ef1bb5388e8eb947aab57204440788091e1a4a8c40586d90b7217bc3d695ab1c461bbc93687e326aa4e7a7fdc80b0bde3c34377917f0f5a4bd4adf86d90b7246ac7fd93ad1fde3ad492b4fa1a5de155c81452f5a5ea3acc40752f5901a45fc68e833125ea044c7d095911a9220427d0cfa125ea05f48bf81130662202440683c31e1a202c2dc85610f5a203c36486490db23b6c2f28fd71a8634fc8eb8f371f7d4bd640492f5279245fc2b084af101a3cbc4078649274620441238d1d057a0f0c67091e3268a38ea670c4af0ac245fc3ba8dbaa793203c257856127921e5c67052f5901a3e8497a8f2f1a3a45fc0dc8f0d0f5e0cc440483c30216414c732880f0c921f8c98087f524da1fc46eb8fdd1012203c98093bd1d9d3f764088fdd23ca3a6c8cf8da11fc650fc76687d10f9a1a6434d94951e823cdc85d90b30cfe45fc40882470216347416083312a4e4c5495081610926328c9778fb5219e3fc2767c80f101a42cc36d86492b660f0c78687d30dde3b3c9df95010d3a1a04867934724514efe78687af101a0f0c9df52f59e1a45fc404880d0786202c2dc92f50ac2) (ReplayFast.packedGroup 6 0x203c3248b2914563d8c53c8de1154237cc50c8def1eee53146fa93d928264bdc40a85e523fa12bc59e880b17ae2e7cb048d6f23f61f6cab29573297631d49ff8ed727523a5ab04d609101d562e5b6946b1cd653842ce908f0f9a4ed4a4491fb2b1655cc84b949728e32e0ca3894d4a3f7335ca3d91fb0a1634dc9d58f0128cd554eaa9880f0f1a1df43fa85e5066a52cc36395ff25c64214af6916308164f7a971d553021605ac40787f3102a1e143c6877d0fea179419a94b30d8e2044aff92e31015421624284f11b7e320c7a09084a0f341e4a9152e38c924ebc80b956b23ae4b8c0a094e71a01364e2f286c72b0216748e68d931e6156066b1958121a53cc67989386aaa7204440787f3102a091c3fa87850eea1e343be85e5066a52cc36395ff2aa619249d793df237e39c466a8cd9227a151c9978dbf206a32748a5956b051a3d041c3811b0552057c6d091d71ad6357c67a83d324b249d48478f15195a3eea738c80f0d8e17949ef95ed0816458aaa9d5ff0eea49ec40787f510221fcc40a82470f0a1fc43f7878d0efa179419a94b30d8e202caa9881305a619249d78e71056a3f4c66a8cd9227a1214278932f24b640d464e914b19060a347a08e1d06d2057c6e49461072235ac0d38f9b1d1e357c7d88f131b960f4cad84fd3a9660cd440787f50efa1fcc3c687750fde1fc43c295531022204c4058e71252a205412382a90c9249ec3638e6b28d6423c74d8fd3268a47ba738c80f29661b1c2f295ff066a1df43c68649275e39c440794b30d8e1794aff8b9f10222f5c3f987f5154228ac50c8def1eee53146fa93d928262ca47b18a791bc237cc97b880b066a1df43c687750fde1fc43c295530c924ebc7af88131d222f9493d8815048e384c5bf911b276a52241e09203079a35bc709864910260b4c40882471afa0c2ca5288110616204c16982470fce559463e92a50282082c700951b1ac23b5c6cd8ca51f6d5296a3d94a52b7247cc8eb92dd100e45ac78992510412081c97584931f5a3b5c7e3913ea407480c5b6908f0f9a3f3ca709111253a4b4c82593a11eb63c947b78f8d17ea453c7218b83212e4b44ac5947b23e6146499e934aa12f2cf45158a191bde3ddca628aa1165255cc8ad95d127ee3acc84b91a1134d3f1e0f98fc6a23719242f286c70b3a473488d8d3d261a3b0486f86b92199554e4088815048e203c2f286c72bfe12449518e970c924ebc3f195530b3a16bc6a3911aaaa7554c1548dab19aa4cbc8a587530eb20da47a88e19288a0f4c3484daba4f6438ca16880727d61f8c95193b5291251ec1e083cd23ae14349ed8dab06d2403c86b90d91cc2353c27b93450a32208477c8e5d0eb635eaaa9c7e32ab6554c9da555babfe44f4aad8f19267255aa74bc56b1d2d3f3e5948a191bde28ac7bb94c51bea4f64a09880f0c923d8c53c86c7292e4ddc68e89a7281a4d347e75571a4da4924a2685972ae136366c68e12a9672044407880d16de52cc3fb87f50fe61fbc3f8881506164da409e905f1c8e42ec04780911daa4aa49359149200a05249284e47abfe204440a813d1c8e204c3d78be306162dfc550880f0bca2f5c5948b9f145628647bb91fd273a37bca62957727824d5c3f18df518f2197c6f995f1100e269c04591eb29024254531816f280631bc9419413292e4bdc689929d1b7a2cf436c85b9224e58229b4c80f29661fcc40a87f515421fc43f787f716de20345eb881116522e7caff8a2b14f23d8c6f08df326d2202c59d8f57206e37049b4880f102239ccaff85e50fde1fc47888807011605ac405880d0fc646ac36c95dd1d8646fc71291d7290939ce9b4880b2bfe39cc4d3945c9b83204c5f291171d222dfc6e0816b290a535c4d3923f2a46570cab994baa177205485d95591b5208040a59388998720540b591eb100e1b7409e8e4710264c043f183d50aea330c9ed93510a8e4c1404792f10122469c32f9442a60b42ecaac814d1b5157c63cf84af0f5e1b7478c91c52be23b0c2d7872f07a24ed490a8c83260a1a42788c49110161ed42ba93090dc23c448ff83cf0a1a15029b4c811101a203ca5987f3102a0c2c3f887ef0fea1fdc5b78bd716522e7caff9369285a269ca2e880f296620343f988150fee1794967880f296650b440389a728ba1f8c0b587f52bfe022c24887f3102a1fc43f787f71e7e55ac71491d70a6e48641e9854b0f5e1794257879f273a13b495d8ec31d261b0c8e6536990262f949fc8e9116fe37040b59369290a475c0a08a6329ae201c4d38d971ae2151ca478e0d1e824a6481d83d703fe4a9493a4d97954228ac7b18a791bc237cc6cb942b28264bdc40a95232ae6525c689929d20963cb47438f6f20824e8496991111ef6579ca5d922b1679535e8eb880f0bca4c942ba91c51d4e495c889848b293152163f9881506161fd43fb948520be056c100926a9b832dfc55095ff173e298c5948a2b1ec629e46f08df3143237bc7bb94c51bea4f64a0992f7095e436c9bb94971a264a748258f2d1d0e3dbc82093a125a6370488854518116205485d945129ae4baa967c105021238043d7881106164e748fe811d023e4b3c7e981991b41517640794b30fea2a84aff87f30fe21fbc3fb8b6f173e2dfc5318bd7165228ac7b18a791bc237cca78952327b2504c97b8d1d26ee525c689929d1432)) (q (ReplayFast.packedGroup 6 0x3a9e25794b30f4a567475394b325d2203c96a87f323a2553c3fa8c7f173e42fca598f1d101d42fe85f8b29154257fc5158f6314f237846f989a729e2548c9ec941325ee3dec23d931f16de2f542578eff167a2f945bf94e1253a38bc8ad90cb246942fe40791c507aa46dc92b90df27b642fa91ad11124694ba625794b30f4a5674a59880f25aa553c3f985e523a2532475393f91ef64ba44078f1d29654ba685589a725d22ca440787f5154257fc5158f6314f237846f994f12a464f64a0992f72966553c40987f30bca4744a648b7f102a0c2c94d84af1dfe2cf45f287a518fe2e7c6b28369296e49145b78e2f29c2432c8ad91112252390c5c193f71da23ba4a4291d7028251ec70092a4a5d349b486f52d59d4e203c96a94b31e3a203a96ad2d525d23a9ca59880f0fea3c8c4038c7f0fe617948e894c9102a55f44098251095e3ba4085933703fe07048c291cb1d36524a96ad26d21bd55f604584af0f4a11ec66b8db71ac655f49da52e9901e1fd479188070efa52cc2f291d129923a9c3f98c7f25d23c7440752e9a5d257fc257927125aa204c9f48cd722994ba693690dea5ab205494a9337033207fc96a4f23a96642ae40785e523a2471492b9324a9931e9440687d30d8e168ca64557daafa45e299bc7a51aca0da46d093369d4f203ca5991d10f4a1bdc753880d0fa6168c32490aa9d4f203c93694b30dee1de440795ff095e1e9496592711d4e1c347914ea7a9661bdc965907523a2203c25787f10fde179423d8c7f0d9a3a9c2b092e9289a41fca7e9113256a3c3c26a84d9079a475cab285389c5f548c550937714c6436a938c4f524e20de471750aba156537a6abc16b0216405cab58d56a9bb0dbca6e50ab8d8e42ac35e90cd1d39537e3638e1329be1b1c1dd867899af0f3466b8ccf285a1244a9087e31e6a201c975947b011652bc8eb93db201e464a909d3772ae6405c68e52dda85a201c3f18491199e335ca3d83cd1e6a475c96e92eb24264942a59cc7f288252ca6dfc5751b7d554e25787af1e3145ce0bd813d2206403c258917298ff0ccc63f8814a96752cc40786492aa61b1c4088b292bfe28ac7bb93e10bca1fd43f987ef0fe212bc3cf93af2ac22a8440a95931bd237cc09e91fd212a534c40793e10bca57fc40887f3102a47f4aa9813d2966192436393af0f3e1b749a6945907fe55e43f98815027a1fd4756905f2b7a1f9c85d881324f6454aabcd57910260c74705911ca9a7201c0bd943923d6298c8078a1924f605bc8a394d328f2504c63792f72b46204440a813d26ae203c36386490bca4ebc7af8bd716522e7ca4b880702f6205409e9357101e19245cf8ead2b7a56fc18d8b7f17c63b74941880b167a499ca5d940924463c4c913549796da39aca4b908f2bf655dc3f1929d16fe4a0c76e9111167a3d62ad1c8132b463d3a852c80f0c921b1c85287f5101d429675885e5275d55e63cf93eb0f5e55e29f0d4b3101e1924aa986c7102257fc2f287f50fe61e343ba87ef0fe24e3c9d7881527c23ac4123927b1cd63d3ca3588910f9a204c74d87e3214a4f1c403817b2206403c154912d268a4d2c7308e93267a17f497f9010a627454c3f395bf2625406680c8e6aa23b1b1c2f2879f223a57b4257940d238a437c9ed8d5f0ef2343c2459580abdb1b1c2f085971a11554ea2095532966203c2f286c727be57b42059162aaa75104aa95479a8f25202aa9cb292bfe28ac7b18a791bc2203caa987f5154237cc2f294b30c925584ac993d928264bdc36393af1bea05ac9c887af101e52cc36385e50c924ebc6fa816b2bfe1fd43f988150fee1244a1687e327d6201ca5e94491b26203caa987f52bfe50b4a5987f71bea1b1c2f28649275e52f43f9881502d612443f193eb100e5124248879f259e5604ab593cf23114e4659e8b2927223d7c407864910161fcc40a87f70d8e2f5c4088b9f10262f941208e9116fe51f44088e91101e1fcc40a8241167a202c3f887ef0fea1fdc5eb8b29173e52148eb957329762d3c76894a922260f34a3d828b27524c9aa3ecb6d29c24a748258f2d1d0e3dbc82093a125a64444a3e95e72bca52a48498e6b01c60a2caf75561aac2548aa24c4bd2891364e248879f2546364aa5ed42d100e1f8c24883cd28f64baca5e528b97ae2044768928b28d1562ea068d9f1d8537d6a2094b32bfe20445eb8a792aa6203c3fb87f30bca28ac50c8def1eee53143fa8aa11bea4f64a098b291ec637846f992f72b164e743d78f5f0c92204c7488be50f522cf49c8879f24f61fc43f786c7173e384c5bf911b276a438ca448f33079a203c3d788131d2220542f291fd095e476c26b94eaa3b72dfcaff87af17ca2ca45158f6314f237845508df3143237bc7bb94c51bea4f64a0992f7095e2e7c993956523b6136ca754f3396da39aca7087cd22f6269c68e8eb326ee3ccc9ea95d128e14c9e8eb93270ad65262993cb3d102a2ca48eb9573264e4ffca5d558ba882203ca5986c72aa617943fb87f30fde1fc43fa8aa10ef219249d78f5f165257fc5158f6314f237846f98a191bde3ddca628df527b2504c97b879f24f6205440891fd173e2dfcac586490f3e49ec25785e50d8e1244a1687e32676201c78986b9219a3b0c8e69077276a522470e83cd019a39b48ed558b90262f94748958b1022204c7488be516fe) (ReplayFast.packedGroup 6 0x22caff87b50bde50e48f7907524b54816403857526164814add86e1071236fc93b8cab26ba33f477a91b70ca634c435b8fe2a0f331fc83c509ba53a426a83cd5ff101e29e425790791ec62a846f0937714c6436a6f0c80d101e19247af8aa12bfe28ac7b18a791bc2458c25790792b2650aca09936d209a3d045f2881310161ed491585ef16762db45cf91e12bf62dfc88892d31b9e552c748904b1e5a3a1c363939d1ede41049d08bd72a0a1c2c9978e6aaa9720344088bd52a961f4c9d0904f1e5a3a1c7b7904117e645648f687091c263f8283ad0750482552c408507990161ed483c4f41abfe203c76d880ca4b748ac3da880d0fde1fc425795690db2192492d8f41201e34fc8828d630fce14cc7058f6a9a7f15ac2578d3f1b7614c429987972941496e40695690db2192492d91051ac61f9c3ed83c11c1638548b086c10a6a562276dc80b0f6a17bc3f787f1095e55a436c86490fc63b6c24890ef1dba3d0c74b8d50a3df202c4099301235657749555163901e17948b1880d2bfe47bca969491271e204440986ef2b324eb2a48d163101a47bca968813102a04f468494910662203c4058d1710221e9472a86d90b72201c746808b02f63914300900f1cc14e3e9c7880e9a2f54b4409880b0f6e205409e8331057a091c0cf8ead0fce16e468b51ef902a342419891ef29e634248f781b922c6203440a8331101e0af40cf9295095e4e5440984910f5e38043cf955b235a1bbc66b87e32a124cd49da51ad90260cc41238d09057a12bc3d7955b0f3e1244406830b101e4e5c3f191ad25ba37f49a78ff0a9e72044a7988110f4a205440786ef19124d543d283312a12335c9da54f390260944a798ee89c03203440a830b033e091c15e822d0662046c08c8e01298e45d473c8fc925b232d43f39472a3df203c40591ef21ca20428f7c8151a12458c4069491095e1e7c8f79163101a205468494910662203c80b810b1a1201140b595ff095e202c198880f20d252bc81490810282050c70e83871c22492c6b595dd2555405e4099117202e475c6ab8549077a15847fc5163a2c6204423d87d30b461e943c28ecaa2c757fc4079163271e1e143ba878d0efa497c88188150662091c09e86490d8e34248e286dd214a516493d83ff1e32204c18e82d3190a3d3c9f38cd909e2452c6418605092612047f9921f236d3c6678c9312a20720541988247101e192468482bd0d8e201c04591031c8a47ac08d811925de51548b98fa50eea49ec730946b1cd64d14645525f902a0cc48b1880f0c921b1c68495ff1016497c75890d507121fbc3f895bb24f21df43c68775271e17fc300862b22de4e1c7b8914aa1ab202c40a8331048e458c407813d0c921b1c92f8eb1100e440c8b9811b0232515436c90d52031458e40786491a12458c0dc82bd101e1b1c40a95ff268250342ba93af285a4d344098c81252a1df43c687750f0a49ec92d95cd21bd4d0668491630372205415e880f0662201c4d384af26821df43ba878516fe4f6494a881327d21f8c8d6916b20c637f29ecc08b102a342412382bd095e203c36393d9190249ec1e1944123de4d148f153d99ebe2cf455095ff145653c4a9193d92826022c53c881506623d8c9098b6d23c24444a4e8d091eca48fc92092f9207a2e7c9698dcf037212bc40786c710262f8c9f487e322d616bc95d927b2a7a37f45eb82b127423e7482781ed1e3e3d6c7438f6f1b16453c7218b8327ee3acc9fe52bb81160cc480b92bb22f154f62d187a526aa43dca355341900e022c40a9163101e4d043c291bf190254f28b1c80f0c92205440786c71016497c9a08785237e54f44078d570816458aa9ed53d2ae13fc63cf927b102612447f893b50e564cba94ac815048e0cc494a91c8a1ef0dbc27a90f729b9550e06380c52a85355e1988c811aae580440551ad82d657fc3d7942d100e022c3f1849106160cc464091ad295e0afc80b8d572a124c048c58f4123ae050ca248199224256a49a793f0ab8b102ca444c8186623204ae29016aa5b2054128952ca0d3202c403906926121b8428691fea0d3202c3da88070aea41a41c48ccb1ab2471aa84c79902d61bbca849520aacf2054700830b2ace4a947115521abfe1ebc3778491285a54843f18807011640a4a24956b23ae3a12684d4411a12202c40790e52965484ea918aa12425342640785e529661e94684880f18fe52cc3f98ea7299220543fa84af0f4a11ec9d6954f27f249a485594b2a4d3201c8f5943924d1342640687d30d8e168c3248d08a75b203c3f98815027a57fc25787f10fde1fd43d2847b18fe4e3c9d688131b6e4ba4403808b02f653348f58e4522063b1c71095bf22ba49149da811b056a482c27984f71c024b7c95b906f1d523a24a978f6d0daa54442fe910b1fb233fc9c952e988f61e94aff880f271e31fc3f98815027a4eb44098db70efa12bc3fa92e9101e1b7463f87f3102a04f49d688132bfe4e3c3be84af0fe21fbc3fa87a5079650d4664848d26fa48543a4874b20de3aa4744917b1fb2389c32f86bb19f647c404594cd23d63914807952f248a17f495354358796203c36e91c5102a04f49d688132a4212bc8db943524ae357c3618e270d563434749942f22ba47aaa1ac80f238a495ca1a52e99dde4ed47a0810b24a153262f290750dde1be440995bd2991))) (q (q (ReplayFast.packedGroup 6 0x9047488be51456269ca918de91eee53c450c94812806504c9b68b3d1eca12bc185819f17ae40dc9cb8d6d251d50064088815048256f453c8a6328014ff64088e91167a12bc5eb881527fa4fdc7b08b8325a648f472190f9272d3a5e40788bf095e1ebc2488e97154228aca918de91eee53c450c94812806504c9b68f651eee08b4550939d14c631ba9cec7af16fe203c3f88bd7102220543cf939d24f61fbc7bd87e317e6517c729872b0cbe231498b4f7ba06e3dec6e3959a9a5b1794696522ba3de57fc4078d0922c6488440891e9100e269c40a8bd7154217bc9158d2d1a3a342440a9221101e17bcaee8c8724923b0a68ec81317ca3a4412093971a3a29e463f95bc9a3b28aca918de91eee53c450c94812806504c9b6880f16fe2dbc7b18b9f1a3a4ddc97c94e1253a412c79695831ede41049d092d32222578c771901d14c65002643c7b51022067c6434d2d81162044185819f045a05ac02282cb1a5a37b498891fd298e32a471c9020a3df57fc4078d0922c6488440891e916fe3ddc51589a72a4637a4a788b6f17ae3d8c5508815173e202c8f7922b1d2209048268811102a203c8b18d09244247bc120880b0f6a201c045830b033e08b40b5804521e60b2c6969543284a4c449ba8e37051a0474090932f1c5205ec89f81fd1f563a54a4d80472acd413650c94812806504c9b6904d23562f949cb94e1253a412c79695831ede41049d092d3222257a49bb93f314f231fcade5397902209042578ddb1ef64e5c99787a11a4546ae40587b50bde20440cf91ab2bba3b0c643cc871ba547a65eb88111a1248848b18aa1102a203caff8a2b23d228647bb8def298a564c6f494792806504c9b68edb2256334c748824117ca4ee44058b3d26923d9463f8b7f101e3d7c7bb8f63173e56f453c93f326ee527481e929d20963cb4ac18f6f20824e8453192d32802444480e93fd2b953b6e55095ff145647a450c8def1eee53146f4959322c651e4a01941326da3d7c9108815102234245eb8f63173e203c4d38c7f1db63d94a26881317ca3a4412095bd16fe29e468e937725f236fcaff91e9101e22fc25787b5257255a4a8a840b081e5494a444dbf967a527481e929d20963cb4ac18f6f20824e8496991112b964ff480e8a6328014ee62ba87f10fde12bc3da838927724ae4ab48dbf22de41ec8b8948908a24422a26cd091db6203c45f8c7f100e022caff91e9095e488440a8811033e5134929926d0ac2204440a8241061644cc6718d6504e63684756544d895e1ebc2488e9725461f8c403880f0c921fc43f7930124da1b241e18561289a4aac85995b324e20d949238f132a4a45542178e1d0a96385c0668e6d1ac6398c1e685389db7203c8b18c7f134e2a84aff8a2b23d228646f78f77298a37a4ac994792806504c9b68f5f244220544088bd71ec62e7c59d904d16fe47bc76d8e91048256f45f28a791a3a4ddc801949d253a412c79695831ede41049d092d322223e1c80e8a63280147a68f48c7f102a204468482cb24420c2c0cf8d2d008a05ac116808b262247ac6f69053254a5574409849128a2050c6d08e3925523f7ca859144a3d73424910822d008a05ac04593110786205463f91eb101e22fc40882cb0616067c4059503290a09048eb95691cb635b48719515082237628f4d1e9100d49469288105207540de5cf880f206e478468991112135540e40987e32602202c8d59503237e16e476193db07020f4c6c6901a99a71b743248575095e1ebc3f18cd3281a3f0c777512b90264c04a065221901a48848f48806a44348843cd847b101a1f4c4078649095e44ac40792210f3620343e98649095e1b24ace919b233a4f5c38c932ea25744ac2b0926d0d9256748cd92cb27ae0d94943522198fe48840bd8815027a2044045880f2872403c87b880d011657fc9f58f92a1ef204c257880d0f3e1b1c87b91871e9d50363d784af281a367c955522198fe48845f288111ab63a445bf8a7917ae3d8c4069163154257fc51591e9134e48fca9194f1248250aca098e8726ee298c86d4e87901a0f0c40786c90c923d7c5b68b9f25f2538494e904b1e5a3a1c7b7904127424b4c88891e1167a1794a209343245657149ef5221abfe458c6ad8d09244257fc2488815011648148b18d09101e414c7c987af095e35ac37e8da128464e127c9c80f254649b47c9880d07861b242b084af0f5e124474b86490fe21fbca2692ab216656cc92383651e263be470e95b509ee033473684ec9ab757fc257881326021ebc2488e971ab657fc4079163101a204cac58a7901163d8c55094bd25164ddc53190daa5172a84aff8a2b101e458c40688132b16564ca15941324224c045f18b7f17ae3d7c5b68b9f25f2538494e84af0f5e124474b92a3101a203c3248f5f0fe21fbc5b68b9f0ac249b436483c3289a3e4c95595b32a2a49c41b28ef9167a1e5ca4e92872515488625787af09223a5c3f192a310222054120880d101e19243f887ef24da0f0c7c98d5b0b6a1bf491093731d42321c74d828d1ea24e947dd4d5ba546203440786490fe21fbc257856124da1b241e1944d255656cc1b28ef91ab64552ac5c4910f5e12bc7bb8a2b2a4653144d38def2b16320c50c84c3270950ee045905328754816aff84af101a203c40585ef0f6a4814407916320f231fc4058815027a) (ReplayFast.packedGroup 4 0x358c87194869b53019c6d480b1014d475e93691d72906481c96093cd2a8d3dde63f95ff2442203c8b18f771a1220448f492a317ca20549808241145634b450c8def25fa564c9858b3d16fe47bc7b28b6f1ec62a84ade921114f250aca098e9126ee298c86d4e9190223a442578bd7102a40dc87c9396a54712bc2ba87af09221f8c95195132aa54c06257857510264c043d784910fc64a8caa9d5531c1e367c9ed92571c6a56a2696d30b167a57fc4078d0922c6488440891e916fe3ddc8f78f6516de2054185819f17ae2a84515816b1a5a26942f291fd2a4653c4a128a631bc6451ca098ddb102a50b4848833320be330a6edc81317ca445c7488ddb206e55cca42530babfe3ddc3da930b101e17bc8e29257264947beaff8f77101e49b48414f77abfe269ca91880723d22dbc91088151a12458c550880f14563ddc5bf91ef245634b450c94811ada204440a95ff1a12458c91091e916de201c4d3880f23de48ac59e8d2d154228aca918f771432520474b8be304823d8c6f4937727e629e463f95bc9bd32054aff8d0922c648848f48b6f100e269c40791ef24562cf46968aa11456548c6f48f7729e22864a40940328264db49a48e9717c63d945bf8bd71ec62e7c8f08d13253a4ff480e8c7f280135b66b68a6318dd35b640888151026)) (q (ReplayFast.packedGroup 2 0x509c7d1926d0ac25674960908318fe4ecc8eb816b20a647e491292531b523572a13cc7f100e48848b18f77101e553c88b88130f3611ec2578d09045a205493685612b3a509c66e93b31016494c8eb92c102d650ec6d49250a58312bc3cd959d0ac249b43f787f1258243ac6c39303279a105c20f84f709e6) (ReplayFast.packedGroup 1 0x20248bf8f770fe6203a7bbcf770fea203a7bbcf771a1248841169163102a203caff84af2a9e11ec3cd8813222e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8000800008020000080a0002000000000000000044000000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000800008020000080a0002000000000000000044000000810000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8000800008020000080a0002000000000000000044000000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 86, 90, 157, 173, 175, 183, 205, 215, 235, 251] 0x8000800008020000080a0002000000000000000044000000810000000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
