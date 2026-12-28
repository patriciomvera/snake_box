import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1422744a81d) (leaf 0x15587a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1035ff3fc)) (leaf 0x1ba3346588d))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xced96242)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x1376674cc)) (leaf 0x1ce38c53867)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ee3cc6b8d3)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xd619431843) (leaf 0x11a62d26e)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x129822)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x1546a128e)) (leaf 0x1ea3cc6a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x2023c440871)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x134838)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xdcdb224a)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x142e7e4fa)) (leaf 0x10e1ed)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xbfd782ee)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x129e4c276)) (leaf 0x3846f0dc1b034050060))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xf7de825a)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x16a2744a893) (leaf 0x168eca29a)) (leaf 0x20238460881))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 23 6 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 38 5 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(inc h 46 7 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(inc h 12 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(prev h 41 7 (by decide))⟩,(bitC h 53 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(prev h 4 4 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 34 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 20 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 74 [73, 78, 90] (by decide)),(inc h 52 6 (by decide))⟩,(up h 128 [112, 96, 64] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822844e821) (leaf 0x2b9))) (.fork (.fork (leaf 0xb615429843) (leaf 0x109e0c416)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xd5da4346)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0x1418d2)) (leaf 0x1e23a473869)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0xb6d66234)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x12263d272)) (leaf 0x1f23646a859))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x12b8a6)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x15eeb6294)) (leaf 0x1fe3dc738d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1de39c578a7)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x11462126a)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xe2dbe24e)) (leaf 0x1f62f45d8ab)) (.fork (.fork (leaf 0x15224444809) (leaf 0x149e8c516)) (leaf 0x1ee3cc718d3)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xc758723e)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x13e84c)) (leaf 0x1ca31452865))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0xfe5f525e)) (leaf 0x1b232463889)) (.fork (.fork (leaf 0x1722644b889) (leaf 0x1518f2)) (leaf 0x2402803004003004))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 25 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(prev h 10 6 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(inc h 1 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 32 5 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(inc h 49 7 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 28 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 14 4 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(prev h 43 7 (by decide))⟩,(up h 121 [123, 113, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 114 [98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 22 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 56 1 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x15a29416825)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15787e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x106605262)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xd259d338)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x13a66d280)) (leaf 0x3d8770e81ce38863066)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0xb2d5e2ba)) (leaf 0x17a2b45582d)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x11e635270)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x12a8a4)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0x19e2bc4788b) (leaf 0x15a6ad292)) (leaf 0x1f23dc798b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ba3544e895)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x11161b434)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xdfdb824c)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x20220438841) (leaf 0x146685508)) (leaf 0x1de33c5786f)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0xc357f2fc)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x12de54278)) (leaf 0x1e639c718c3))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0xfb5ef3dc)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0x1ae2644b893) (leaf 0x14f8ee)) (leaf 0x5d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 24 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 39 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(prev h 0 6 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 31 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 71 [69, 87, 103] (by decide)),(inc h 48 5 (by decide))⟩,(up h 123 [124, 121, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 27 6 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 13 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 64 [56, 32, 128] (by decide)),(prev h 42 7 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(prev h 5 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 35 7 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 21 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 54 1 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0xde1ac2784b)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x10ce12266)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0xd9dac248)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x1428d4)) (leaf 0x1e23b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xbbd702de)) (leaf 0x17e2c45788f)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x125e44274)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xf3de0258)) (leaf 0x1a632c61883)) (.fork (.fork (leaf 0x13625449883) (leaf 0x1626bd578)) (leaf 0x110a1f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1f63cc5d8b3)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x116e2626c)) (leaf 0x1ee3646b897))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xe5dc4250)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x1468dc)) (leaf 0x3e87b0f41e638869072)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xcad8e240)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x134e6227c)) (leaf 0x1de3a4738e3))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0x130830)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0x1762744d893) (leaf 0x153876)) (leaf 0x12222408809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(inc h 11 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(prev h 3 3 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 33 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 19 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨⟨(up h 73 [74, 77, 65] (by decide)),(prev h 50 7 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 29 3 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 15 3 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 37 7 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15687c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1318b2)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xd0d9a244)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x1386694d0)) (leaf 0x3d8770e81ce31853066)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xb0d5a2b2)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x11c63126e)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xea5cd252)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x19a2744680d) (leaf 0x1576a7290)) (leaf 0x1ea3945a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ba3344e88d)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x110619430)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x12681c)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x145683504)) (leaf 0x1de39c678af)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x11e80c)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x12be50278)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x12e82c)) (leaf 0x1ca33462845)) (.fork (.fork (leaf 0x1aa2744c895) (leaf 0x14e8ec)) (leaf 0x87))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 38 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 16 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 70 [78, 102, 6] (by decide)),(inc h 47 6 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 42 5 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 35 3 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 53 1 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0xea1942a845)) (.fork (leaf 0x16629451883) (leaf 0x63e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x10ae0e41a)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xd7da8248)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13e675282)) (leaf 0x1d239c64869)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0xb8d6a236)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x13a8c4)) (leaf 0x1fa3746a8cd))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xf1ddc256)) (leaf 0x17e2dc5783f)) (.fork (.fork (leaf 0x16228448889) (leaf 0x1616bb296)) (leaf 0x3e47b0f41d03605c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x17e2ec578ab)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x11562326a)) (leaf 0x1ee37c6c8d7))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0xe3dc037e)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x14ce92522)) (leaf 0x3e87a0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x120810)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x133e6027c)) (leaf 0x3b0740e51c431052064))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0xff5f73ec)) (leaf 0x1d232462889)) (.fork (.fork (leaf 0x1b22644a889) (leaf 0x152874)) (leaf 0x11620c05803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(finish h)⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 25 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 11 3 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 40 5 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(inc h 2 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 18 6 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(inc h 50 5 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 28 7 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(prev h 14 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(prev h 44 6 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 37 5 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 22 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1422744c821) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x108e0a264)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xd45a1246)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x13b66f280)) (leaf 0x1d239c728c9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0xb4d62234)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x139842)) (leaf 0x1c23646a859))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xee5d5254)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x11018f) (leaf 0x14a8e4)) (leaf 0x1ee3cc738d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17a2d4568a5)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1358ba)) (leaf 0x1ba3544a855))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xe0dba24c)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x148e8a512)) (leaf 0x1f63dc7a8f3)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x11f80e)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x12fe5827a)) (leaf 0x1ca38c52865))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0xfcdf225c)) (leaf 0x1ce35c638c3)) (.fork (.fork (leaf 0x111197) (leaf 0x1508f0)) (leaf 0x73066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 25 3 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 10 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 39 6 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(inc h 1 3 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 17 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(bitC h 6 1 1 (by decide)),(pinD h 49 1 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 13 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(prev h 43 5 (by decide))⟩,(up h 121 [122, 123, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 36 4 (by decide))⟩,(up h 114 [113, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 21 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨⟨(bitC h 10 1 2 (by decide)),(pinD h 55 1 (by decide))⟩,(filled h 50 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0xbe16c2b853)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x10de14266)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xdbdb024a)) (leaf 0x1ee2dc53837)) (.fork (.fork (leaf 0xfe1dc33857) (leaf 0x141e7c4f6)) (leaf 0x1da3945686d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xbdd742e6)) (leaf 0x1de2c45782f)) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x13b8c6)) (leaf 0x1121df))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xf5de4258)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0x1a626c49883) (leaf 0x1656c3584)) (leaf 0x3fc7d0f61dc3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1de39c678c7)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x11862926c)) (leaf 0x1ee37c6b857))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xe6dc638a)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x14785e)) (leaf 0x1fa3d4798b5)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x121892)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x13666527e)) (leaf 0x1ee3a4738c7))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1025fd3f8)) (leaf 0x1ba334658c5)) (.fork (.fork (leaf 0x1422744d88d) (leaf 0x154878)) (leaf 0x7a0b40e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 26 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 12 4 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨⟨(up h 59 [63, 51, 43] (by decide)),(prev h 41 5 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(prev h 3 7 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 34 1 (by decide))⟩,(bitC h 46 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 19 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(up h 73 [77, 65, 105] (by decide)),(prev h 51 6 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 29 6 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 15 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 38 3 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 23 4 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩,⟨⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0xee15c1b817)) (.fork (leaf 0x13a2544681d) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x103e003fe)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x122814)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x137e684ce)) (leaf 0x1ee39c63867)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ea3cc728e3)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x11b62f26e)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xe95cb252)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x1488e0)) (leaf 0x1fa3d46a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x2023f44087d)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x10fe18268)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0xdd5b324a)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x106a0b) (leaf 0x144e82286)) (leaf 0x1e23bc678af)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xc0d7a2f2)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x13c848)) (leaf 0x1ce394718c3))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xf8dea25a)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0x1aa2d44a893) (leaf 0x1696cb594)) (leaf 0x85))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 23 7 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(prev h 38 6 (by decide))⟩,(up h 115 [123, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 16 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(inc h 12 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(inc h 42 4 (by decide))⟩,(up h 119 [120, 103, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(prev h 4 6 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 20 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 74 [73, 90, 106] (by decide)),(prev h 52 7 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1722dc1c837)) (.fork (leaf 0x14e29451883) (leaf 0x2bd))) (.fork (.fork (leaf 0xb615429813) (leaf 0x10a60d418)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x124818)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x1021c437831) (leaf 0x13de74282)) (leaf 0x1f23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0xb7d68236)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12363f272)) (leaf 0x1c23746a8cd))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xf0dda256)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0x16224446889) (leaf 0x14b866)) (leaf 0x1ee39c5b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1622bc568ab)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x114e2226a)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xe35bf24e)) (leaf 0x1f62f45d83b)) (.fork (.fork (leaf 0x15226444809) (leaf 0x14c69128a)) (leaf 0x1f63cc69873)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xc7d8830e)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x13365f27c)) (leaf 0x3d0760e51c431052064))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0xfedf63ea)) (leaf 0x1a232462889)) (.fork (.fork (leaf 0x1422644a889) (leaf 0x1776e72a2)) (leaf 0x3f07c0f01c030040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 25 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(inc h 40 4 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(inc h 2 2 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 32 7 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 18 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 28 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 14 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 44 5 (by decide))⟩,(up h 121 [125, 105, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 37 4 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 22 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨⟨(up h 76 [74, 80, 68] (by decide)),(inc h 56 7 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0xee19c1b827)) (.fork (leaf 0x1822844e899) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xc214427811) (leaf 0x107607262)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x123816)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x13ae6e280)) (leaf 0x1e23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x11a804)) (leaf 0x1622b45282d)) (.fork (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x11f637270)) (leaf 0x1c23646a8c9))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xed5d3254)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x15b6af292)) (leaf 0x1fe3dc798d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ee35c5b897)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x111e1c436)) (leaf 0x1ba3646a895))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xe05b924c)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x1448d8)) (leaf 0x2023c4768e9)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0xc4581300)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x13d8ca)) (leaf 0x1da39471865))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0xfbdf03de)) (leaf 0x1ae33c638c3)) (.fork (.fork (leaf 0x1ae2dc4b893) (leaf 0x1706d929e)) (leaf 0x6a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 24 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 39 5 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩,⟨⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 31 6 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 17 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 48 7 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 27 7 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 13 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 120 [118, 116, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 21 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨⟨(up h 75 [73, 91, 107] (by decide)),(inc h 54 7 (by decide))⟩,(filled h 41 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0xb215c2a853)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x10d613266)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x12589a)) (leaf 0x1722dc4b837)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x14167b4f4)) (leaf 0x1da394668ad)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xbcd722e2)) (leaf 0x17e2c45782f)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x126e46274)) (leaf 0x1fe37c6b8cf))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xf4de2258)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x13625c49883) (leaf 0x14c8e8)) (leaf 0x3f47d0f41d83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1da394668c5)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x11762744c)) (leaf 0x1b235c4b857))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xe65c5388)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0x19626c45883) (leaf 0x15069928c)) (leaf 0x1f23d4798b5)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xcbd9031e)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x13f84e)) (leaf 0x1d239c718a7))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0x101dfc260)) (leaf 0x19e3346588b)) (.fork (.fork (leaf 0x1762744d81b) (leaf 0x17def42a6)) (leaf 0x15222414809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(prev h 41 4 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(prev h 3 5 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 33 7 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 19 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 51 1 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 29 4 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 15 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(up h 69 [65, 77, 101] (by decide)),(inc h 45 6 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(prev h 7 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 23 3 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩,⟨⟨(up h 77 [78, 93, 13] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1422741081d)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x105e04262)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xd1d9c244)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x1408d0)) (leaf 0x3b8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0xb1d5c2b6)) (leaf 0x10f1ab)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1388c0)) (leaf 0x1f23646b8c9))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xeb5cf252)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x19e2444788b) (leaf 0x149862)) (leaf 0x1f23dc798e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de33c5788f)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x110e1a432)) (leaf 0x1e635c69853))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0xdf5b724c)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x2022043e841) (leaf 0x145e84506)) (leaf 0x1de39c5786f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xc2d7e23c)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x12ce52278)) (leaf 0x1e6394718a3))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xfadee25c)) (leaf 0x1ce324638c3)) (.fork (.fork (leaf 0x1aa2d44e895) (leaf 0x16ced229c)) (leaf 0x5702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 24 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(prev h 0 4 (by decide))⟩,(bitC h 20 1 1 (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 16 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 123 [124, 121, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 64 [62, 32, 128] (by decide)),(prev h 42 6 (by decide))⟩,(up h 119 [115, 87, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(inc h 5 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 35 5 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 21 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨⟨(up h 74 [78, 90, 106] (by decide)),(inc h 53 7 (by decide))⟩,(filled h 22 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0xee19c2b847)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1338b6)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xd8daa248)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x13f677282)) (leaf 0x1d239464869)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xb9d6c236)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0xde1a433827) (leaf 0x125643274)) (leaf 0x1ba3546685d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x12c828)) (leaf 0x2023045c8b1)) (.fork (.fork (leaf 0x340580a012223846010) (leaf 0x161ebc576)) (leaf 0x1fe3ec798bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ea3cc5a8b3)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x13683c)) (leaf 0x1be3646b857))) (.fork (.fork (.fork (leaf 0x106131) (leaf 0x128820)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0x13623445883) (leaf 0x14d693524)) (leaf 0x3e87b0f41e634859072)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xc9d8c240)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x13466127c)) (leaf 0x3d0760e81ca38862064))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0xffdf83ee)) (leaf 0x1d234464889)) (.fork (.fork (leaf 0x1b22844c889) (leaf 0x17a6ed2a4)) (leaf 0x14620c11803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 11 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 40 7 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(inc h 2 6 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 33 4 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩,⟨⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 50 6 (by decide))⟩,(up h 125 [127, 121, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 2 (by decide)),(pinD h 15 0 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(prev h 44 7 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 37 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 22 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨⟨(up h 76 [80, 68, 108] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xde1ac1782b)) (.fork (leaf 0x1c22844e891) (leaf 0x2b5))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x10960b414)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xd55a3246)) (leaf 0x17a2e45a8a5)) (.fork (.fork (leaf 0x1de1bc3582f) (leaf 0x13be70280)) (leaf 0x1d239c72869)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0xb5d64234)) (leaf 0x1da2f45682d)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x12163b272)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0xeedd63aa)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x14224447889) (leaf 0x15e6b5294)) (leaf 0x1ee3cc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ea3945a8a5)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x113e2026a)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x12789e)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x14968b514)) (leaf 0x1f63dc798e3)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0xc658523e)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x130e5a27a)) (leaf 0x1d239452865))) (.fork (.fork (.fork (leaf 0x18e15c27847) (leaf 0x12f82e)) (leaf 0x1ce33c63847)) (.fork (.fork (leaf 0x13225c4a889) (leaf 0x173ee02a0)) (leaf 0x2102202402803004))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 25 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 10 5 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨⟨(up h 55 [53, 23, 119] (by decide)),(inc h 39 7 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(inc h 1 5 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 32 3 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(prev h 17 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(inc h 49 6 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 28 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(prev h 43 6 (by decide))⟩,(up h 121 [123, 125, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 36 6 (by decide))⟩,(up h 114 [116, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 99] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩,⟨⟨(up h 76 [75, 74, 68] (by decide)),(inc h 55 7 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0xda1ac32863)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x10e615266)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xdc5b124a)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x14267d4f8)) (leaf 0x1da3345686d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x11d88a)) (leaf 0x17e2bc5582f)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x128e4a276)) (leaf 0x2023846f8d9))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x12d8aa)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0x13a2644a893) (leaf 0x165ec4586)) (leaf 0x2023e460881))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b235c6a8d3)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0xce19431823) (leaf 0x13783e)) (leaf 0x1ee35c63857))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xe7dc8250)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x15369f28e)) (leaf 0x1ea3cc728b5)))) (.fork (.fork (.fork (.fork (leaf 0x105127) (leaf 0xcdd94242)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x136e664ca)) (leaf 0x1de39c71867))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0x102dfe3fa)) (leaf 0x19a32c6288d)) (.fork (.fork (leaf 0x13a26c4a81d) (leaf 0x1816fb2a8)) (leaf 0xbe13c0f80f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 26 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 12 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(prev h 41 6 (by decide))⟩,(up h 118 [102, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 34 4 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(up h 74 [73, 76, 78] (by decide)),(prev h 51 7 (by decide))⟩,(up h 128 [124, 96, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 15 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(inc h 46 5 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 2 (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 38 4 (by decide))⟩,(up h 115 [113, 119, 51] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 23 5 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩,⟨⟨(up h 78 [77, 74, 14] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [7, 15, 39, 47] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1558fa))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x103e00260)) (leaf 0x1da3346588d))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xcf597242)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x137e6827e)) (leaf 0x1ee39c638a7)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1d239c728e3)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xd619431823) (leaf 0x11ae2e26e)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1298a2)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x148860)) (leaf 0x1f23d46a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x2023e440879)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x1348b8)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0xdcdb2362)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1ee1dc2b837) (leaf 0x1438d6)) (leaf 0x1e23bc738cf)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xc05792f0)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12a64d276)) (leaf 0x1e639c728e3))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xf85e925a)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0x1aa2744a893) (leaf 0x1696cb29a)) (leaf 0x5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 23 7 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 38 6 (by decide))⟩,(up h 115 [123, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(prev h 12 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(prev h 4 5 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 34 7 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 20 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 74 [73, 78, 106] (by decide)),(inc h 52 7 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1c22844e821) (leaf 0x2bb))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x10a60d264)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xd65a5348)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x13d673282)) (leaf 0x1f23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x11b806)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x122e3e272)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xf05d9256)) (leaf 0x17e2ec5b83f)) (.fork (.fork (leaf 0x14224446889) (leaf 0x15eeb656a)) (leaf 0x1ee39c6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ee39c5b8a7)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x114621440)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xe2dbe37a)) (leaf 0x1f62f45d89b)) (.fork (.fork (leaf 0x19224444809) (leaf 0x1458da)) (leaf 0x1f63cc718d3)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xc758730c)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x132e5e27c)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0xfedf625e)) (leaf 0x1d232463889)) (.fork (.fork (leaf 0x1b22644b889) (leaf 0x176ee62a2)) (leaf 0x640a813024043084))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 25 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 10 7 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 40 3 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 32 6 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 18 3 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(prev h 49 7 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 28 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(prev h 14 4 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 121 [125, 113, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 37 3 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 22 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨⟨(up h 76 [75, 68, 108] (by decide)),(inc h 56 6 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0xde19c17827)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x106e06262)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xd2d9e33a)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x13a66d4d8)) (leaf 0x3d8770e81ce388630a6)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0xb355f2bc)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x11ee36270)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xecdd2254)) (leaf 0x17a2ec5a83d)) (.fork (.fork (leaf 0x19e2bc4780f) (leaf 0x15aeae292)) (leaf 0x1fe3dc798e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ea3545a895)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x111e1c268)) (leaf 0x1aa34c62855))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xdfdb836e)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x144858)) (leaf 0x2023c4778e9)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xc3d802fe)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x13d84a)) (leaf 0x1e639c718a3))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0xfbdf025c)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x1ae2dc4c897) (leaf 0x16fed829e)) (leaf 0x6704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 24 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 39 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(prev h 0 7 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 31 5 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 17 3 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨⟨(up h 71 [87, 103, 7] (by decide)),(inc h 48 6 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 27 7 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(prev h 13 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 120 [119, 116, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(prev h 5 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 21 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(up h 75 [76, 91, 107] (by decide)),(inc h 54 6 (by decide))⟩,(filled h 38 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1a233c2884f)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x10ce12422)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x12581a)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x14167b284)) (leaf 0x1e23b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xbc5712e0)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x126645274)) (leaf 0x1c237c6b8cf))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xf45e1258)) (leaf 0x1c632c61883)) (.fork (.fork (leaf 0x16625449883) (leaf 0x14c868)) (leaf 0x2023f47d8ed))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ba354668c5)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x11762726c)) (leaf 0x1ee3646b857))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xe65c5250)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x19623c45883) (leaf 0x14fe9828c)) (leaf 0x3e87b0f41e6388690b2)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xcb58f240)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x134e624c2)) (leaf 0x1d239c718c7))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0x1308b0)) (leaf 0x19e334658c3)) (.fork (.fork (leaf 0x1762744d88b) (leaf 0x1538f6)) (leaf 0x1322240c809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(inc h 41 4 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(prev h 3 4 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 33 6 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 19 4 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 126 [125, 128, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 29 4 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 15 4 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(inc h 45 5 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 37 7 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x105603262)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xd159b244)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x140850)) (leaf 0x3d8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0xb155b2b4)) (leaf 0x3543a8570ac1562884502a)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x138840)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xeadce252)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0x19a2b44680d) (leaf 0x157ea8290)) (leaf 0x1ea3545a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1da3345688d)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x110e1a268)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0xdedb624c)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x2022043f841) (leaf 0x145e84286)) (leaf 0x1de39c6786f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x11e88c)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x12c651278)) (leaf 0x1e6394718c3))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x12e8ac)) (leaf 0x19e324638c3)) (.fork (.fork (leaf 0x1aa2d44c895) (leaf 0x16c6d129c)) (leaf 0x5602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 24 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(prev h 0 3 (by decide))⟩,(low h 85 [86, 87, 81, 69, 117, 21] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 16 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(up h 70 [86, 102, 6] (by decide)),(inc h 47 7 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 64 [63, 32, 128] (by decide)),(inc h 42 6 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 35 4 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩,⟨⟨(up h 74 [76, 90, 106] (by decide)),(inc h 53 6 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0xde19c27847)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0xb615c29813) (leaf 0x133836)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xd85a9248)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x13ee76282)) (leaf 0x1d239c54869)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0xb956b236)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x124e42274)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xf25dd256)) (leaf 0x118a2f)) (.fork (.fork (leaf 0x1a228448889) (leaf 0x161ebc296)) (leaf 0x1fa3ec798bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1722dc5a8b3)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x115623444)) (leaf 0x1be3646b897))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0xe45c124e)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x14d69328a)) (leaf 0x3d87a0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x120890)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x133e604be)) (leaf 0x3d0760e81ca38852064))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0xffdf825e)) (leaf 0x1b234464889)) (.fork (.fork (leaf 0x1722844c889) (leaf 0x1528f4)) (leaf 0x12620c09803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(inc h 11 4 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 40 6 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(inc h 2 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 33 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 18 7 (by decide))⟩,(conC h 11 (by decide))⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(inc h 50 6 (by decide))⟩,(up h 125 [126, 121, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 28 7 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(inc h 14 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 44 7 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 37 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 22 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xda1ac1682b)) (.fork (leaf 0x1822844e891) (leaf 0x2b3))) (.fork (.fork (leaf 0xae15429843) (leaf 0x10960b264)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xd4da2246)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x13b66f4dc)) (leaf 0x1d239c728a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0xb5563234)) (leaf 0x17a2b44682d)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x1398c2)) (leaf 0x1f23646a8c9))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0xee5d53a8)) (leaf 0x17a2d44e83d)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x15deb4294)) (leaf 0x1ee3cc738b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1da394568a5)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x11361f26a)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xe0dba372)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x14968b288)) (leaf 0x1f63d4798e3)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x11f88e)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x13065927a)) (leaf 0x1da3a472865))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0xfcdf23e2)) (leaf 0x1ce35c678c7)) (.fork (.fork (leaf 0x117197) (leaf 0x1736df2a0)) (leaf 0x79072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 25 4 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 10 4 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(prev h 39 6 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(inc h 1 4 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(prev h 17 6 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(inc h 49 5 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 28 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 13 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 43 6 (by decide))⟩,(up h 121 [122, 125, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 36 5 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 21 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨⟨(bitC h 10 1 5 (by decide)),(inc h 55 6 (by decide))⟩,(filled h 56 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x20238440861)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x10de14426)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xdbdb035e)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x14267d284)) (leaf 0x1fa3b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x11d80a)) (leaf 0x17e2bc5588f)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x128649276)) (leaf 0x1181df))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x12d82a)) (leaf 0x1ca334628c3)) (.fork (.fork (leaf 0x3485909a12c25049812) (leaf 0x165ec4298)) (leaf 0x2023fc60881))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a233c668cb)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x118e2a26c)) (leaf 0x1be35c4b857))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xe75c738c)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x1478de)) (leaf 0x1ea3cc728d5)))) (.fork (.fork (.fork (.fork (leaf 0x104127) (leaf 0xcd593242)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x136e6627e)) (leaf 0x1ee3a473867))) (.fork (.fork (.fork (leaf 0x19616c2784b) (leaf 0x102dfe260)) (leaf 0x1da334658c5)) (.fork (.fork (leaf 0x1ba2844e89b) (leaf 0x1548f8)) (leaf 0x7e0bc0f80f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(prev h 26 6 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 12 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 41 6 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 34 3 (by decide))⟩,(bitC h 46 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 51 7 (by decide))⟩,(up h 128 [127, 96, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 29 7 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(prev h 15 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 1 (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 38 4 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 23 5 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩,⟨⟨(up h 78 [77, 80, 110] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [7, 15, 23, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x4207c0e81b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x131832)) (leaf 0x1da374668c5))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x122894)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x13866927e)) (leaf 0x3d8770e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ee3cc738e3)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xe619431823) (leaf 0x11be3026e)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xe9dcc252)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x15a2744680d) (leaf 0x156ea6290)) (leaf 0x1ea3946a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x2023fc4087f)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x110619268)) (leaf 0x1e635469853))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0xdd5b3364)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x104a07) (leaf 0x145683286)) (leaf 0x1fe3bc738af)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0xc157b2f4)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x13c8c8)) (leaf 0x1ce394718a3))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xf95eb25a)) (leaf 0x1aa33462845)) (.fork (.fork (leaf 0x16a2744c895) (leaf 0x14e86c)) (leaf 0x7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 38 7 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 16 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 70 [78, 86, 6] (by decide)),(inc h 47 5 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(prev h 12 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(inc h 42 5 (by decide))⟩,(up h 119 [115, 127, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(prev h 4 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 20 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 53 0 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x20230440841)) (.fork (leaf 0x15629451883) (leaf 0x2bf))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x10ae0e264)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x124898)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x13de744e6)) (leaf 0x1f23a473869)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0xb8569236)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x13a844)) (leaf 0x1c23746689d))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xf15db256)) (leaf 0x17e2ec5783f)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x14b8e6)) (leaf 0x112a23))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17a2ec568ab)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x114e22442)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xe3dc024e)) (leaf 0x17e2ec5983b)) (.fork (.fork (leaf 0x19226444809) (leaf 0x14ce9228a)) (leaf 0x3e87b0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xc8589310)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x13365f4bc)) (leaf 0x3d0740e51c431052064))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0xff5f725e)) (leaf 0x1b232462889)) (.fork (.fork (leaf 0x1722644a889) (leaf 0x1776e75cc)) (leaf 0x7f0fc1f03c0700c0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 25 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(prev h 40 4 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(inc h 2 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 18 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 50 1 (by decide))⟩,(conC h 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 28 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 14 6 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 44 6 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 37 4 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 22 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨⟨(up h 76 [74, 68, 92] (by decide)),(prev h 56 7 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x620bc1682b)) (.fork (leaf 0x1c22844e899) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x132834)) (leaf 0x1de33c6588f))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x123896)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x13ae6e4da)) (leaf 0x1f23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0xb4561234)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0x103163) (leaf 0x11fe38270)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xeddd4254)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0x10d18f) (leaf 0x14a864)) (leaf 0x1fe3dc798b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17a2ec4e89b)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x13583a)) (leaf 0x1b235462895))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xe05b9370)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x148e8a288)) (leaf 0x3c4770ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xc4d82302)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x12f65727a)) (leaf 0x1ca38c62865))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0xfc5f13e0)) (leaf 0x1ce33c638c3)) (.fork (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x150870)) (leaf 0x72064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(prev h 39 5 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(inc h 1 2 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(bitC h 48 0 1 (by decide)),(inc h 31 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 17 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(bitC h 6 1 0 (by decide)),(pinD h 49 0 (by decide))⟩,(up h 123 [121, 127, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(prev h 13 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 43 5 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 36 3 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 21 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(pinD h 55 0 (by decide))⟩,(filled h 49 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xba16c2a853)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x10d613424)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xdb5af24a)) (leaf 0x1ee2e45b837)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x141e7c284)) (leaf 0x1da3946686d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xbd5732e4)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x13b846)) (leaf 0x3bc3f8700df1b43584f05e))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xf55e3258)) (leaf 0x19a324628c3)) (.fork (.fork (leaf 0x16626c49883) (leaf 0x1656c3298)) (leaf 0x2023fc7d8df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1be35c678c7)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x117e2826c)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xe6dc6250)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x150e9a28c)) (leaf 0x1fa3d4798d5)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x121812)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x13f8ce)) (leaf 0x1d239c71867))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0x1025fd260)) (leaf 0x19e3346584b)) (.fork (.fork (leaf 0x1422744d895) (leaf 0x17e6f52a6)) (leaf 0x19222424809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 26 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 12 3 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 41 5 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(prev h 3 6 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 19 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨⟨(up h 73 [77, 65, 89] (by decide)),(inc h 51 6 (by decide))⟩,(up h 127 [128, 125, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 29 5 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 15 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 45 7 (by decide))⟩,(up h 122 [121, 126, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 115 [116, 113, 51] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 23 4 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨⟨(up h 78 [77, 80, 74] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0xda19416825)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x105e04406)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xd1d9c336)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x139e6c280)) (leaf 0x3d8770e81ce38853066)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0xb255d2b8)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x11de34270)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x12a824)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x19e2bc4888f) (leaf 0x1498e2)) (leaf 0x1f23dc798d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17a2d44e895)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x11161b268)) (leaf 0x1ba35469895))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xdf5b736c)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x2022043c841) (leaf 0x146685286)) (leaf 0x1fe3bc678af)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0xc357f23c)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x12d653278)) (leaf 0x1e639471863))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xfb5ef25c)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0x16a2744a815) (leaf 0x14f86e)) (leaf 0x5b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 24 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 39 3 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(prev h 0 5 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 31 3 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 27 6 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 64 [60, 32, 128] (by decide)),(inc h 42 7 (by decide))⟩,(up h 119 [127, 103, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(inc h 5 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 35 6 (by decide))⟩,(up h 113 [114, 121, 49] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 21 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 54 0 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0xda1ac2684b)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x10c611266)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xd95ab248)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x142854)) (leaf 0x1d239454869)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xba56d236)) (leaf 0x1622bc5382f)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x125643484)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x12c8a8)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x12e25449883) (leaf 0x1626bd296)) (leaf 0x10ea1b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ee3cc5b8b3)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1368bc)) (leaf 0x1b235c63897))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1288a0)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0x13623c45883) (leaf 0x14685c)) (leaf 0x3e87b0f41e638859072)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xca58d240)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x1346614c0)) (leaf 0x3d0760e81ca388620a4))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0x1005f93f0)) (leaf 0x1d236464889)) (.fork (.fork (leaf 0x1b22e44c889) (leaf 0x17aeee2a4)) (leaf 0x18620c21803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 11 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 2 7 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(prev h 33 4 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 73 [74, 75, 65] (by decide)),(inc h 50 7 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 37 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 22 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨⟨(up h 76 [68, 92, 108] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1622b41882d)) (.fork (leaf 0x14227448821) (leaf 0x2b7))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x109e0c264)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xd5da4246)) (leaf 0x17a2e45a895)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x13be704de)) (leaf 0x1e23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0xb6565234)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xea1a432825) (leaf 0x121e3c272)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x12b826)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0x16224447889) (leaf 0x15e6b5568)) (leaf 0x1ee3cc5b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17e2dc578a7)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x113e2043e)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xe25bd24e)) (leaf 0x1f62fc5e8bb)) (.fork (.fork (leaf 0x13224444809) (leaf 0x149e8c288)) (leaf 0x1f63dc798d3)))) (.fork (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0xc6d8623e)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x13165b27a)) (leaf 0x1da39452865))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x12f8ae)) (leaf 0x1a232463889)) (.fork (.fork (leaf 0x1422644b889) (leaf 0x151872)) (leaf 0x610a212422843084))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 25 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 10 6 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(prev h 39 7 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(inc h 1 6 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 32 4 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(prev h 49 6 (by decide))⟩,(up h 123 [121, 91, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 28 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 14 3 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 43 7 (by decide))⟩,(up h 121 [123, 125, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 36 7 (by decide))⟩,(up h 114 [118, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 56 0 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0xde1ac33863)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x10e615428)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xdc5b1360)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x142e7e284)) (leaf 0x3d83f0780ed1d43905606c)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xbf57723a)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x12964b276)) (leaf 0x2023846c8a1))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xf75e725a)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x1aa2644a893) (leaf 0x14d8ea)) (leaf 0x2023c460881))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea3cc6a8d3)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1378be)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xe7dc838e)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x153ea028e)) (leaf 0x1ea3cc6a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xce595242)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x13766727e)) (leaf 0x1ce38c63867))) (.fork (.fork (.fork (leaf 0xd616c25843) (leaf 0x1035ff260)) (leaf 0x1da374668cb)) (.fork (.fork (leaf 0x17a2744d88d) (leaf 0x181efc2a8)) (leaf 0x13a2540e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(prev h 26 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(prev h 12 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(inc h 41 7 (by decide))⟩,(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 4 3 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 34 5 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 20 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 128 [120, 96, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(prev h 15 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(inc h 46 6 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 38 5 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 23 6 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩,⟨⟨(up h 78 [77, 70, 94] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7941da46738fa60ef430185cf0c4919c63e680f10622053a0f7c1f503dd19661888313098d195e3e5838309b212a232ac7cf0f3a14ea328c3e10a1210e4219464f8f9a1154263463d8aa6180a311c62110f21892303c6d10da60eda301c6310c560ef22f6c7990fb508c634185ec845f08bc11883b48bdf177433085ed8d0e0ef20f7c1ef076917ae22a86d3086517a63e684d110c2132a2f3c0bd017e0ee22f2c63d0c820eda2f1c7cf031a20540c445e1850a1f5a2efc6230fa517763ea865d073619822e4c22504420ed22e1cc1918510fe61fc8aa48b830fe455145bd87f22a822ddc3f9153d16ce1fc8a9c83c7078c4dc45b183c626da2d6c1e3136913e60f189b28983078c4d840f581ea26aa256c0f51351126e07a89a688fb03d44d2447381ea268a07bc0f7131911c607b898a88df03dc4c4446d81ee261a235c0f7130911a6005897c88cf10dc4974465886e24b2231c4371255118621b892888bf0784486442d885a23f222ec42d11f510be21788ee887710bc476440591be10ec20288d088b710ec46643958f920e5207cc7c701f111263bf83cd0a6111163ec87990bb61c1a221c07704ea02c2220c1e905e110c63e684d1109a133a215c22b076910a622784ce884b1f4c18781db040d0ffe26a843f094d0fee55b8ab903bb17740ee87d287f32a640008a9a87eb263c2238990829f053c3e640498162012405b43cf920a0f3c48340f793020f844c140f5933e2684079c0f308b611743e780f70fb103ce3e680f301ea1f3c22f87d887df263c4088990824f26ec4de811b8236049c3e5847d0f99078e4d683e5135d02561fa80950fa102be4b7896d101a2522005c00b12ba25aa005c441015e10dc4988427124610c4489842d1206078c1fc83fb07fe10941f7800b184e3094449400b801622821f7c3ef115d109621488b887ff109446343fb87fe235a1fcc3f911cd078e21588f4815f10dc21381e1085a10bc4a28947126624d4497891f1242245448788fd11de02bc20283fb119e234446588bf03c622f2057c8df015e2362220c437084e07844ac895b129210f44a0892f1242243448287ff120d10f64a48933101624d221dc43b11760f7445e443b87f622fa21bc92507c6249a213c1e1086224420f0c4370876109c20283fb11c2238c46d88cf11a2232c45f81e1117910ee21788f0886f10b447f4431886210bc21588f2886310b4480442f91d2000c475442d91ee0f7c47c442b87f2109c47243f987fe0fe446a43ff884a0ffc46244258852109445b4429885210ac6128c23112110ae005889e88530fbc456442787f2101446943f987fe0fe446143ff884a0ffc45a4425884a109c6118c21111d109e005889c884b0fbc455440587f20fec46043f987fe0fe445943ff87fe10146108c1f11191016005889a87ff0fbc45443fb87f222c41fd83ff183a306c44443ff8016225a1fdc3ef11490fe61fc83fb183e307444543fb801622621fcc8a707df1f1c451400b8f862252004c009108e002a1f6c009108a002a1f5c0091086002a1f4c0091082002a1f3c0091076002a003c009104e002a002c0050fee001a1f2c0050fea001a1f1c0050fe6001a001c0050fe2001a000c0010fde000a1f0c0010fda000a1efc0010fd6000a1eec0010fd2000a1dec7c90f8a1f8a1dcc7c70f861f821dbc7c50f921f7a1dac7c30f8e1f721d9c00b0f7600221d8c7b700150ebe3d9800a87571d5400543a98ea6002a1d3c6bf00150e9635e800a874717bc00343a18bda001a1cfc5eb000d0e762f480068737179c00343798bca001a1bac5e3000d0dce2f0800686e3177c003436f8b66000a1b6c5b100050dae2d6800a86d311cc003436788e2001a1b2c46f000d0d8e236800686c311ac003435f88d2001a1aec467000d0d6e232800686b3118c003435788c2001a1aac43100050d4e217800286a310b4001434f8856000a1a6c42900050d2e2138002868f1094001433787de001a199c3ed000d0cae1f58006864b0f9c003430187ca001a17bc3e3000d0b961f0800685b70f7c00342d987ba001a16bc3b900050b561db800285a70ed400142d18766000a162c3af00050ac61d58006854b0ea400342a1874e001a14dc3a5000d0a661d18006852f0e840034295873e001a149c39d000d0a461cd8006851f0dd4001425b86e6000a10fc3710005080e1b7800283c70db400141e186d6000a0e9c00706d200120d0c00706ce00120c9c00706ca00120b5c00706c600120acc00706c200120aac00706be00120a9c00306ba00020a8c00306b60002082c00306b20002081c00306ae0002080c00306aa000207fc00306a6000207dc00906a2002a06ec009069e002a06bc009069a002a06ac0090696002a069c325001103460f18004819f0414002408b8206001203ec101000901ee07f800480d70354000406981a20002033c0cf0001019603e800480c701ec002406180d6000202fc06300090176030800480b7017c002405980ba001202bc05b0009015602c80048093015c002402b80aa0012014c02b0001009e0148000804b009c0004023804a0002010c0230001007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d00560028017000d004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x118e216895312a210f4217c405127110b62028127127d101623187f50fee10b421787f308091fde1e7890a8feb1f8c48d47f391b2014446d47f19516001c54647ef958a001456347ed95a61fb456981fb15a91fb63e985f715a91c665bd827916f1120e3eb8bc705fe2f22196c7d709062fac1968be889071c643ed446798120fb4605446598220024609445f824e250c23387e3084e247a093c465024e0f3c22f41278fc6247208fc9bb023e26ec09387d1090626f208fc7cb023e26f21fdcab907f61f640ef8ab68fd706143e747e98f9e11642d085428fc7245403c89168fc325b44b787df883e10641de47dd960a2c6458d8b0b161a2bfc4198af48f8f1f3c22c85a10d791f161f183b88f870dfc25447c1889e13323dfc5bf0c291ef62a6854b0c050b765d982dd1769196e32283c3077515562ab85550db1156e32d87d48aaf155c2ad86028f772d4c5aa820b0d421f523dbc7db0ece21fc3b7442b844e10aa0c6c18d0f9d11061878440865b0cb43eb47b383b60aea251c4a30f951e7e3e98275009a081a08dc11b09061f423c9c09304a91e36181811505d11e2607781848f031f343e9861d0e061322028c05300a21f3231dc2cb059a0ee231cc6390c760ef232ec65d0fa91df63a484c68ef7105c3f34765846209143b0c69d0d460ef2263c4c70f991d56177883105d10e4e3ec81d505960b0c40982bc80a7014c1c987d28ea7075412582448e9b178417441999482066452144f387861022278c4f309e21f9a39ccbf106862fca38ccbe917d61c643c087d48d2716542be468f8d261a3c1de47318fb2174439686e18e3e1c8c3f3402586561b8416c82db080d008e4fb8a0c8043015c0118021004a09bc05c45138fb2115c28946e58b7e0ef2371c7d108f2161236fc6e50f9d1b5e18782e68ccb19943ea46c78e9a127a2d4c5db0e92187a2d1c2890a8b0c44173432b86560c9420341a983521f4216fc2df0fc9144e3ec879b0c0e1c2c43c870e893f0b9c41e82ea87cf0c3c398434d97ae0fa45ec42d5904606a2123c5d90e0d082e5a9824716a900c65d98bb50e521cac1de4027839602ea012c02710060094011803084130ef42df866483d7200405a405b8ed621c43b84031879a1f54017c83704a90096013880300b60084105820900460084013802500ae00c43e58803016a20043e785a900f20f7401786df03d60b543ed402f80621f2c2cc8229005d0b563ec84590a2500d65968b3e80672e0c1f38b84805f1f6c1a680230042009c017803500ae00cc0188803016a20041ee800304121f440e482d4863b2fd439c42d58daa101c20487cf00f21c543e58255106e1f5418e86d70b7e191c16a86e10a821f5c37580f3089a1e443cf87970fb20e6c1de8661082e105411e87770fce1b641f484db0e8a1d5c167827b05790d360118021004e0094017803500ae00cc0188803016a082402d800307ba01e4400820b0f96095441b87d50daa165420483f10b4e0c7436f81eb0fb61f642d186bc841708f4105431d8f9e1b3c36b868b076e114c1a6854484130084013805b10061f34104831d0fb600c43e580250dbe008c010802f00620c743ed83dd0006009c01a80570066200c3e6849f079a088c3ea450d8a8a1f3a24fc6d50e2a1f2c05a8079038e073c40087d10f9e1654204840707e2088c3ea868b0b7e0edc23f850d09421b74371431d804600840128003004e00bc01a80330062200c1ee805b00ae1f3405a80791002071c0e787d104121f3418e85a30d7a1b1a18ec6d50f9616543e785110f9a127c39e81eb05d20bac3ec85e1063a1e6c35e845708a215041928603077a1744388839d0ea6184a104c7d3063208223a9c5f3076e08641e187d4893f1f3436387150f9e14443cd86bd0a82127c19283bd0b7e1b22363c7d906221b1a37dc6fb17fd1ce637d8bfc8e6f11dc22a86508e6b1e4c3c687e68e1b1c343ec41d183a21f5a398c27b05cd1cbe3e584a306be1282396c7d90e12221c386449f893e1f2a375c6eb0f9d1ba63d186e88e3b11e42cf84d7099d1c6e26b84db0fcd12ee5d982cf176912c63e584b10976128a38ccbe9065e2faa38bc627109a189238ac60d10f6182a37dcbf907d62fea377c4590e0d127e1ab8359093d1bb628c8517076d1bae3cd86e988b214ea324c64b0c9115fe2bf88710b091b9e31787330c1d1b961a686e3868e151235fc2d7076d168e36a87cf0f9616542d1840907e2095441b87d50dc61f3c28884570f36114435f85408dc71f640f5868b076e11fc1a384a08c9319241db46e18f9e1514437853c8dbf1cf43eb827f05d11b76195836107791b6e263886509911b5e20386cf06560d8430186d68db318b431787e68daf0ef42df860a8a271f3c3ec879b0e9214ec28a85130c0e0edc2eb870683bb07743ec46d58d620952367c7cb0942219424f439b8666180c1de839b0c151b361538829055107ae39e81eb107e0ba20c8ca410322290a30fc7d30c3e21ec30e41eb8e7a07ac3eb46cb8d561b2610c87d48d8f0b9c362c27b0fad06ae0d587d08bdf17bc3ea46c38fb2181c22241a7834e1f42360c2bf105a0b0235fc255106e1ac43ea8409080e0fc419583b70c0617cc2dc86128d7b1f3c288879b0a75082e10587d28d5f14443ed428584fe0a1422287da8d1717cc2dc860c83d709ec17641e583d6) (ReplayFast.packedGroup 6 0x2cb45a0487b960e2c7243ccb09163921d65848b1e90cf16b457843f994d20fe2432ca6b07f1218651f8a5290bb28f4529485b947e2952423ca15144d002e0058a04908b002c501484392c211aa202c843080a24ea421c937129d119660184648b63300423244ad9806301a231cc01180d10b621689ec88b710b44f5400b885a002c4f7442f88b6274a216c84308c616c4256842f085a266a421c45b13ad204e22d89d488cb301423246fb97ee1bea196cbe706591fd65f2832c8fe72f8c409434d978a0d3238ccbc3069917065e085c08b7b2ddc2de45bb96ea16ea019cb7300661c645be403380662e1a3f8caf90fdf0fec57145ad956a16b227ccab309f1126e558849a8fdb2ab423e43fb8b661fb43f78aab07f62aea3f7c7ef15911fb63f68ad687f329ec1fc446d94f211b2230ca7708c118ce539845c8b671f8c2d987f114e218cc54047f18fe22a3a3f1ca5b0f9329143e1ca2f0f8328643dcca0b0f5327d4260c9e108e7047c4e6446b92e610ea08fc5c3023e1304239899312e211aa08fc11f137d170e4af8483926e252a1e7c8cb079d119e46483ce88cb120c2328467181d11962328c168907170c24184671819120e2328c14869b0d345ea848317990d361a68bdc8b8317045e98483179517061a68bda8b7b16f438c8b808b7b00cc5c545bb8b761c645bf45bb80662e222d6c5ad0b760fec56145bb8fde2b422d6c7ed15bd13e627c85ad07f62b022d6c7ef159d13e63f68adc8937126c27c83fb157d13e63f78acc89371fb456d447d88fa126c1fd8abc89371fbc565447d8fda2b621fcc3f908fa18cc544447d8fe22a5a236c5c108da18cc543446d8fe22a52230c5bd08c218cc54244618fe22a4a22ec5bb08ba18cc541445d8fe22a4222dc45b0b5a10bc4cb849a88b7047c4e1443b887613e423e846d132910ee08f89c0879f11843f183cf08ba10ec22d87f28efb2f3c1898bd081b30f8409180eb01b111c65a98b550f7611c21dfc7d1023205f21ddc3df077e0eea3abc7cd09aa1f0239bc3e104fa036c06c471d8f9613643e1405380961f3402680530efa1f4a32dc3df0cb516a6049816f038a04b40d844f387e213ca1ffc5a90fa50a1613d828485730ffc3e541858f9e0ad415c81848bd70f842f5452f8a5e214c29641eb83d602e2366c6cd0fad1c5e36987368b6b1c5c3e945af8e3a1f322bfc57f0fa1132e26587cc89a313443e6432986521f6a15dc2bb0fb1150e2a187ce8a7f14fc3e745418a821f3a29ec53d0f9d001e00385ae899b13343e644cf899e1f32254c4a90f95000600085b487d30fa43ab47098e121f62388c7110fb11c2e38587d887d70fac3d445f1800a17c2383c7070fb11c3e38787d88c3b18743e945818b021f422bec57d0fa1198e33187d48cbf197c3ea40f981e603e21ebc0790f920f5a330c6610fa90eb600183ac8c47188c3e946278c4e1f4a312c6250fa5188631087d285470a8c3eb47b587c2036223ac3e508e91dc61ee802c85570aac3eb42a7854e1f5a154c2a90fad0b0e16187d885830b043ec42bf857e1f62083c3e5020d04f609e87ca826f04dc3e5413982721f2a09dc13b0f9510ce1f08432831306243e74187830e1f3a0c5c18b0f9d129625287ca894f129c3e544a189421f2a1f6c3ed0f69083610687d2840f081c3e9476b8ed61f6a3b7c76f0fb5002600487b88ecf1d9c3ed45838b061f423b6c7710fb51da63b687da8b0b1da43ed41ad835a1f420d7c1af0fa115ee1ef83ba88df16143e8438b8af61f421a4c009069100fe01f838b0f9510be23787f512ee02bc4bc895d12c2253421788419266025449a483b838a06c2347cb530d1e2d5241bc7d10afa21a42c04135826a1f2a0fbc1f703fa0ed23dbc7db0f3614443db41e18fb20cfc3ec80f103c120c6048808d076920be2c783cd081909861308254905b1f3409180eb029d20ae0e5804b016113764f884dd13e520a614183b486ef0f742fa839106ed209e3e684d50851205e34b869f0fcd1fce3f988dc865b0cb45f74813865a2fb21e7c3cf12111f8e3f189189023045408e842a901b1f3c03b81cb0fd5202e1e58802899313243e648038a9a14aa108cb0b04222c32400ca410aa2290a3ffc2fd062609ec17747f78a9610fc297468996a61a245aa47bf89d6059c1de87b3800a0ee2319ca7f039229f22d3ca4f14a229045218a35104a28b229dcb0b0c662c32238c6990fcd11a629d87ce863716342be431386361f4c3a583130fb1117e07882c0887b180c3df83bc886f024c0d8415782ae1f32213c7790eea1f9a1fbc2ef105e0b9a1f7c6850d021f9a15ec7cf00ee0cfc3f541cf8632043c17941c98392073c2d387cc839307243e8417d8fa206dc0d4417b82fa05ec1da42518f9a1164263421784a21a243ea41e3857a1f620f0c31f0f65049e1ee837681ef1f3c228854b0a7d03d605a8803017502b658582171619002e1f7847103c603d4216899d01ee117c093800b03c2109c21b897d12fe10f4056893512de0fdc48340ad921a2484234893312da02b448a4469925e2474496894312aa25744b34127824e24f423480af12a1117e23480af08be25544b4800b12fd11c608f89c687df276c4ec847113920fbc4e54471885a266425685b108c7047c4e2442d88e21fdc2318969085a117c4ab47f792f61fd6231895d12c9))) (q (ReplayFast.packedGroup 6 0x25e63218645076d053e18880ed029d25de04180b683db07b40f983b492eb1f3c3cd84590a8525ce3ea8b31041621620d7c7d1024a070c0d749718b3212824b5c3cf07ea0794011831b09ba277a4b4c3030232259e174883f05d5055e078815692cb2bdc3e98b191636258e1088aff15c22ba229ec53d10d611a24b0c5f30bea0eda4afc1f112b709744abc83904a9211613c802e80170fd4422895b13ba23f44ab800a92b7116c00548fd82be2722233cb8d0bc22e3a1fac7d7131e26441fa80e30f950f3e1e7838908cd0b2616488fd0fa925665b886b116dd255e217842c919f233c3ea472d8fa202040e3872c92ab046418782f292a713744e549518fb2076c44cc30f057517360ad88988b6f16dc2e6800086eb0dd438748f991f21f5246ac8d50f9d253e026894d806e1dc2427c84f081521463ea85c7079a19721cfc8510cc90de61cf83790cbd252e18882f2928f184c30a8389026a251617f87d69287045c3e549418fa2166c2cc81ab02161f2a1b0c52706c214aa46bc59911ad24fe01d877085430ac415084068db71b6c3e6493d89e20eb2383c63b0d810dd61ba870692771f440db8119035524e608c893785fa0ba249ac38f038e1f32499c7cd09aa113421848f78c0623da472cb29167a2d2c47249318f9e1e6c22848f591ea185239ec6310e79084e10983b885731f2c26a843f0572212c254492f85ea1f92474c7d1038623a2496c4d50779225e5d6889711be24ae5db8bb909762e945d4416393e2058c4f949298fb2039c16686c0924f15341e5843a90b32cdc5a38b56887714a442c852a880b180c31340af880a02bc21d492595d22bfa277c9f109de27ca491c5990891057e4f8815f13e524865a9824f16a9247e3e583b9108600f4407491d871e0ef248dc7cd089e1c3c1b384ce92332e6c5d4491780ee02c247dc7cd04a2116447d491593e213ac4f949138f9a1f3c22684cf06ca1432488c7cd0f9e11342a18365099d243e0e381aa921b2434286476196a61d845aa490d85ee0b643304325866e0c94330490b8b720002191c3230f9924260b781710769241e0df81aa920b1cf43e5890385fa1f5a310c7d30c4221dc2ef473d87061cf4307472d8fa206dc08581aa86d30d6c1b4872c8377152c0dd490193e2138c4f948ff8fb22e9c25d889117562edc46f48fd954e074455442c9954e171c55442c785920b1a47dc295099d239644487ed11162d9c44685bb11c923c62a488f091f316fc30a839f0cc923de1de843d0b7e23d6425861288a31f3c2a58450837706ec0db852d087e1f2a479c11b0f9523c62a787e691df2d2c5ad48ed96b62d9a461c1f9118523ae3e881c711d304940d345cf8fa6180c1de85cf0c4d239e42c84a291cb22445c988df11c72e74470cbab176d085e10b83b891bf1c642e086fb0fe6118c18e85b0858f0b1c3f248dd8a9a0ef246dc47708f60eda308ca1f1469183e30788730c2123661e2857a918b0c4446248d7887e149a46ac54d07a6150240cc3c10af506b63e881a7103206b2469c7cf089a152c2a148d186d20d742a142098faa17bc11883cb0411233e11883bd0b7e198a466c11911970bf43aa48c98d560e14463c3cd0b321022462c12505cd230e092831905cd0c2618482f505e123062ca88b6901b1f3c19f80f1101922fe049878b838a02c2197c78b065e1f5245ec527064a14b20f0c62303c122ee2c686e2917305e40bb87ee88a311442a148b788f2161a407c7cb026e203c09e48b5821e1512459c12d116304bc21548af8f9a1d24128412786f6049a456c487090a0eda455c89d0f9a22a624482e8914f04541da48a5890211fc1db48a386660cdc003462586fa049a0f0c7d901e20cfc0f086250c42077c19182ba91430ef430185d10c4d227e3ea83cb0a560cdc3304863824a043c3e5858d023611ba402c2fb11391fd628688630a811a4e04487f4831b049408787cb02361a4a0c5c7cf031620140c6489d85d220741784829850220a244dc79b0f9d2266070813a81d703ac3da484382b605741dc47f5838606dc08581b0865f0cbc3eb47f18e9a0bec3eb4039807204a43b8426384c61ab43ea47ef83fe08041da47ed96b62d741058b47165e2cda3f1c7d108f216342c1444185f609ec22047c98fb20b2419882c28f871f6419f80ef05751f065998b488f7f2ccc5a247b996222c921fdc3fb15f51ec65728afa8f5f2b9458046338c661fb23d4ca4714b91e9e5238a628e830d3451846b7943628c22e1ca1b146d0c6e18d8a0c8b67273c4f4411f823e278a2d5c9cf13c511f622e87f1162511761fd87ef15f90fee1fd845d08fa16cc55743fb87f62b9a22ec4c108ba1f8c53a44c188e61f2452f447388e61f0c5244473869a1f04519434d869a1ee450e434d86361ea4507431b83ca13044fc41e5823e11cc4f2411f869a047c4e8402d824a1f44087812b06361f2a006c00f001a0f7402681e50059144e13c86b68907138c0b287be88d70414080851287b716ac1ed43d98f4e0f621ccc7b107310d163d7874081fb0d1407e4405880a210a21dc40512c210ec2e18974869b1014235848312c50cb61a6832c8e331c643fa489797622ef244acbaf1779224e5d88bba91232ebc5dd488f972a2e8a446cb951741222e5b585bc91132d445b04885969e2d82441cb5116bd21fe5a78b5e90fb) (q (ReplayFast.packedGroup 6 0x115c1ba4935870a1f2a450c7d30c4624d44504a378d560e142044a338fb61dfc31f876a946307e418c849e83332c140cc4a2f8d122d0a513c801149d25660d582d512b128764908761000618ea50dc7db0a221eb43cb87689433180c21e83830c1d26be3e6838f135d283e3e6844f09be133a404c30302320ba20d7c7d1035e202447449138f9e244c42a891089eb27c427a89f28c6f2c2c31b8b0c941b293450b86b693eb11e44fa88aa94172e941578ba684272ecc5da872b132102b65858b0d015a084a502c4a91096129a501c0e3054528060b581a1119d27fe1e2850b0a4d27e61c784d9099526664cc87d4831300141de408b8f9e07140c4808b0fd526664cc85ee93ef166c293489991321f624fac3030f950aee3ec80f105750f461e883ba93df16242cf858289ab142428583b688eb2c2c31c8b0c863f10fc2a584d508e9081e3e9831f009e081a4f6c457086527ae116876693d316fc34a866293cb10741c08406882b105420d80308b5b29bc2cd8a6c885b16b4216882113cd10b621689fe904327c44f989df104227724f1c22d164126465d989911769049e1f9812693c314143bf83cd01c6163c29348a9930622a43e849db8b42024c3e849d9854a0ef24a7c11d129d275e3e9804f04e2081a2bdc3c30af52756137804893a71dfc2cc85091371127624c849d0a4d223e5a58bab16b626cc4ce42d58fa20b540d5488d86c20ef2430c7cf0f3613f422888dd0a85216e5ab8b590d122d0c3df48258112257a04cc28b051a02623b6c86110b629045218a39145a2094515430188160c0420446338fb61614437876c80b31f5c153813b026a016431d433b8c660cea2dec5bd067511ce2de888c88c31184239445b88b627fa2d6c42d14010cee19d888e89f30cec5cf42c989f20b242d68af293a313e4577475189f22bb22ddcb690b75026604b80988647082c3ea876109d21394238432186421f4c3a88322914322843e945f7820a17da4e7c21b0769246e48d87d88b9b17343e5494f80fe253a2ebc5f30bad053e091814e9283163c4a049438b1e1f442cd8599128606aa45dc8bb0fa100e60fa8038900b07c440249cd86260bc222fc7d9066a117a4d4c04b13510dde1be837693230b8c4c8497b92f61f522d9c3f50b65271e03680b68bc7178c3e7453d8392071429e87ce938b07143e749c38f321db24e0c77f0ed126fe145828d076926f6282858493770e0430949b98872149a4dbc5a10a2223024dac2fb05d126ce5b385ba813302641da49b186ea0ef24d7c4d90999178e0e285e2935b013405c44d1854a0a4c268477389fa1dca292c5250a4d1fee05b87fb017126ae319888c935301fc086894c934f079418d802302be27723fec0b70ffa02ea2e3cb570067171c5b280328487090c5a1492d89b224b24d2c96f019625b2476cb4b11da16ea4d1c4bb00621f624d0c53b0fa520ce58588331619215e3e884790b42160a1c5c7d10716215c2c149718a82217c29f486b838a02da2fbc5e511b11496435852483f707ec2fb87d292cb1f3c5158801125f28d452548e38f960e144b848698b820cec47141998fba25920c8c19903221f923fbc7cd089e1d24264886909991e262cc87f68dd31f3426a844d099d169e37487ce8a2b1f3c1ea85150ca9156617c892e88f729442d38a2b14690dde23d837685bf1f3c19f878885bb2ecc5da82dd05bd111e5208559148504de3e581b7026d038e07184470f95264616782e10fb20ee43948990933f2d6c5db8b67175616ec4cec33b173926661e483bc85771f6418882ba85831f6418882c0900f02c440380b28ee71e743b94103820603fc4cc87d09337163c1e6840893331634452857c932f000c12583b881bf037c06d87cb0b1a14144cac77f0a4d264e03c80770f8d264600183bc931f01e43e3435b86b613324c6c0b51179262e08d82ec93131d2422246bf8d7e1f424acc1c90a851afe2d087e28b27036c3eb436d8f96038c09c40b58b1a164c09b4063816a018c05840e381c61f5a147c28f06da1afa27fc7d30a762c520bac4ff02ea1f3a49dc0bd00de02da47fc7d1011224ea0b2c9f113e605940b383b891cb03cc22c81e28183030406187e491bf0f941de48978126025423748518faa1dfc428400183a22584000465f8fa61d143178620873f1f541cf865e8efb1f5c3be889688cf1df44ac846716362cac58a88e491171df447f48138efa237a319c959111500ce4ac803287eb0fd4409449b859218ca239c2c909350f3e1fa83cf08e6298a27cc2c909f1219e164886688b70fd422d442f87ea10ba216c3f5085911761fa82c9079e11721fdc3cf07ea0b241fd474187ea0f3c3a0447d879e0fd4164847d1649047e1e783f5023d13061fa83cf0981261e1e783f508e6297218dc3f5079e0c6a0f2c3f5079e0792057c3f5079e02ba1a6c3f5079e0d3451b48478016211a38cc77d0e310cb63be832c8b831df42e0488f88ce223a446c467111916ee4ac85ba8b7b25645b685bc8b8f119c5c8433b88ce2e4a186c3f107e60eda0e8c5c703a21f52139c33b061a09cc1a4c1cd0691261607787b49307046c08c87ca93031f541db89790b7219724bfc12d025e0ed24bec5a71217285c50f45598aba15641de474b8f9606dc08c813483bf1d2c17341dd83be07722ebc5d7121525ee32f88730cc1) (ReplayFast.packedGroup 6 0x23744f288f095f7200451647c597662ed401882e305c21f120cac2790f0902760ca809c82ef04240bb4af380ee072c403485989a62a5c42c8032906728b45258a0d1066111a0cbca411486111c0cb81950f652b2627c8baa872b01441ca41b3836606c239cc94913962bcc01180050e7120ce48a8022881b103420447e593961f2c3e689df02be2b9227fca97106613fa0bec7d1011205f2126caff15dd09265a98b55049209343f24a658fa62bd429d8ac88fbb2994236424f849e1f7257cc9fb14212bce4a489cb0f96008c42089010fc1044e08980ee95e3120c4f94aef962a2a5a576c1cb0885256e0f3895a923f247c2f3807e95cf10bc2168a13144a18e45108a5d15cb16ac0114ae38d46084a538c6ab14e107b611581ed08552af655e8bb495b726cc5ab8ada91c326cc4704ac7963221fc54a89ab167622445a58ac695bf008c5104add8b7a2b6e01984d295b3008c35b4ad796a62d5449087dd8d461f7256ac6ab0c060ef42df894695a71adc1c34ad1968e2b3e58a8a97166d2b364f889f302ca0f8c54d4acb968628e45138a6508da1d4451a8a4b10f22c0c5308b1908c22a54574887d15932bfc2334ac7933e204a562c0050fc12b0e53084609583008c5108a34811701dc04549b180ee20aa260c4c10935246e48d89b0957f023403a80b091c322444ce88e1102507b60f68166957b0b8417183b894e3180c53848778fa608c42e783bd0c0621dc55dc5bf0be127e63e685a11265278e041895e90b727e43e647f3871e132a2abcb39168e216c3f98b5680ff01bc3fd4039809601fc01c45298a5614a42cd89e282ef05dc07545558aae155255cc43f0a5d1e1603b88068f071e143c187e6956f18941db48cf919e214e4298208921b15344864ab58f621ee2559c3cb064a10ea132c68712f5095e1328256937b1f6c3bf89bc91f323e41de4ab1948229fc5214aaf8fb2174c55340098b4a00224e2c7d102ea13f44e281a6955b0a942034aab8b32235c554c89f0779215e3e8851110ad20e641c86d488fb071404981a685570aac153832f08f92a9e394870891d71f4404988ea953f143c54f4aa580f22362551c7cb09b20dfc2514aa1871a0ef24cbc9dd132e1f32206c29908192a7e1ea857a932f047c4cb409d94fe0ee204dc09d01352a7649083b904972d4c1258b54932f008c4a988408137026c09a47f796a62d5449089970ec1138e3e684e30fed2a6e27184eb07790d6e1b2835a953329045254a718c1e0e0421e4a2987c60ef2285c5dd064a0ef2284c6ab1301010e284850b13010086010804287f70fec3dc4a158526101a503c7210e4e1f9a4f1c0e30275228630188a08e1b10d41de437387460dcc38649a78e520ef20dec1bd0355241e3e881b3120d1fce1058b2e863b1fcc18e479384de1e4a39cca0714e1134e39c84d29083281c42089a68efb1ce43be446793c61ce4233496b940e21044b5488b8e72222a409c73910251ee64f187b8879f210450383ce90fb278c43e403593c600d21fdc841140e0fea3a0c841140e1d0208fc841023d13064208a070981261e4208a07130d0c6e4208a070635079642081e4815f21040574023940e008a1a6ca0710820d32423ca07108d002e503800b142a28a237dc7390df50c7639c831c952f278c5944a13940e284a508ca0714212a564f18b2a80db01b40c34a938d560e24204463d8bb61c422aac5550c7a1b62021c0430ee117be1b085ee9523177453d4a8f8bba29f246ec54b11b9003601d800c951b036c3da4a8b807602440064a89812a024c2c04a038a5614bc1978a0282cf00ec0b3447d81c6149a063c1c1018e271a22eca0713c6210422e87b9150e11f2349c9090d250aee19f82ba8f4f1e9c2304a8795ea20cc57b47398e722a1c3ec8bf10f4a2fca39cc7390f9d2a1e5f8834117e518e651d847a841b180c31c87d3061e07e40ed826d04192a1653d8411881a21242084a83812a2a06138802e94ff15440cb87ce94fb1484417840905321b7253dc5270dba14aa075c0db01d528263ea85bf0ab5281e5038175141125f63e78a2d147225f253cc7d30ba229d253bc82905d1229e4ce8baa8f53047445343878f52126a020c38700821f2a4bfc82912fe0ba253ac3910bbd29ce2e885de94e3210426e87cb02ca26944d34a6f94820654521492f832e285c5218a1f125d29b63e881c5012606b2535c84301c204e2534c27101060952531c27f100923a63e8809311d1297652e88408a0f288451a8a0c82eb05d428387d094bf1d44581455b8faa1aac1e6855a94bb25740574a5b82320bae18182ea8bf317e42fe8408845f048c094822e84cf099c12bc25704a9237e08e8115045d1f76125869d11bd18de3e8858f106d18d658c87dd16162c3431b8ae90c6a111c52ac4611496298241ac8350489294e4b98032911b200c4464a5181b60a8a2d6c7d5079a2922077c0ef0e6d11862d68460893716b424d446d8b5a11b2432c5ad10c90fe62d683f888bb16b422e43fb8b5a0fea23ec5ad08f929263ea877f0cb9291e16f816f0f9d237e46f83b8948b020406280b6947f14ac293840705261b724e9c07d00f604ea269c4f90efa2e6c5cc444b879a274a219c7d10386069a0b3c09100961dc209bc44b08660d7c269403d807a059c09b486b80ee21aa51ec27b05fa0bb222bc7d90f36)))) (q (q (ReplayFast.packedGroup 6 0x246c1de821906d6178436886d30eaa1f4c59084670e61042652b89cb16c61f3c3ed85110fb21e6c3e687e90b42116435e82e5177e2f7c21789dd13ce28ac216800b142e1dfc400893114461dac42e84750bc21bec3aa8af514ba16ac1a181090a0f0864597408592be07c4042808714ed119e162886487631f6c288879b138100fe3e587d10f9e08a43ed80590fb21e6c18984fd007e1dfc2338808807f2b843e587cf0fb21f6c3e88119011213f43eb82fd17321e6c3e68459036e256447f81c90dd60b940be8a59177e2e945ef8b43139610bc4ee89e7145610b40058a170efe20044988a230ed21dac42e8475147217843a686fb149e1d540fd82010fba1f4c57a88a10ea21ef443d83b116062d8c10c8b1908562cbc43e806702121d2c57c803f122a183c01883af13f5119e2f0876a853307fc14082e884a728ac55987ce80b31f2c02c87d1107e20243e5890300b2296457089cb085e10b400589dd13ce29742d58343144a1db437d8bbf0f961f4408c883f04520ba45b18201061e1f4c29d8a5915ea20fc5ef8b35085501663e6830f0fa6016441f87cb0fae0bf411487db13c20a9c10c8b2f14161dfc25d8b99177e2f7c5a1853b04a61f2c17e883f03e21642129cae105321aac3e787db0a22163c1e685ad04a617742dc8579061a18cc32c834f0a96112214cca5716c62bd44e5842f13ba279c52e85ab06861f3c515842d144a28e4513800b0eda1f74164887b006a1f343a88b0308ce2bfc5748ac31692141a129c6ab079a20bc4cd85dd053229ea02cc7cb107e1f5c129893904021f2c08c883f0fae0bf413780590855094e51589cb085e10b400587cf1002217411487cb107e2f7c4ee89e714ae297458a85ab15c20d0c37d8a250fae0bf45df883f169e204412982e8969f020c1378b630fae0bf418787d30a762bd441f825504562cd43f7405981121f2c0db87d701b6016259ac7d709762e643e788011456036c1538a0b1596242a2d6c6ab0b5920260f88808962b07c4181859190220ba22c1c1f113e912b63d585910b0511962568464940701bc05c417b83fe05ea4cfc891166e204c5a6899e8c531f4c3148b15165924763018b3491c31e84470490d879a163c5014659861e1f4c3e784f70b4212142298659121a24725a4c95d0e712d163e785a109ee14325a0c2650fa6180c310838f077a08c45044b3f83f60ba20bdc7d102f605f259ec391024d09961e582648b772d5c2dd4b1584622c5259dc9d116050f961f28474966b0e3c2ef4b33879a163c1b0450d8f9e11342a5850c96432c843e648a191421f4a596c7d30c06173c1c786208cc70f243314b2b8f9a116447d84cf09be0ef2594c04d0ee12c9e27b88dd0a5d2c962e18460964322b459083b696470d842b0855f08612c861c885a104a118f627b88dd0a6116c63ec87990c79118e23185b0963f0db42934b1d889e1c2254cc7d109ee1684237485587861972419c83315311436286885511a513864b28ac289bf137c27087e6962f1aac1bd899a95e302bc2d54add96062b4e58c87a49567285c4008ad295572b844974a9f93fa2d2a54ac05109912a3e5a68b5a94ff011431d4a0d80ee1fea415c831105524be3d78aef152e14ec57b87b080db29fc03687ce906728b43e78833125e2832533c19302aa2662509c3f1153d284657889f093d327c454d89f28a3b1f5428e8a8e90cb1f5435289e88593219416443f987f20b22433c86510cd1bee1fc8866895b1bec25644638df6118a43eca9510f927f654a8b3c8f4b2a5459d445b88b6284a216c42d142511b6533846c868727f4508434186821f643d283430f9d243648687ce94fb177455549c58a3a29f226ac4d50fb5252e55987d48a5310ec294485990b21f52360c50513890aee15d87d8807b00f43e545f781fe17da000c15102a60002143c27b021e0bf44a54177850e05da2abc6c10fb1053e0a787cc822f155c4b9400d822e003224dcadd09352b6e2c486d8957b05743e24a61966e2d345ad87c115b5030606089768a1f1f3c28783d50b42169a507c7cd0b3e283a500c051018a07aa3efc40714021f7a503ca07176904360f9810c930f0f5446c4167930e126a086c10d02cd1e8655e8bb28e431c845da40098f4200223bdca4b0f4d1c9e5d98bb50e4e2ed401884150e421dea230ca610a0d0f3e1e78460886f05cc0e2843691c32d6c4704b1587a619fa314c631071e18a2429c85314010d9e1b387088cc71a1c33140238046170a589c6b7159a008a56eca17130d135626a8a328e6f031407a42ad93662b7202cc059054e24ec156819f0e6d0a7e3e5829d053e1fe609d87f902712a5e58b8a969623179c3fd4afb933a222a554cae90499298657d8a4a808717740218361155127ee5818b19152a2cec5a5888908ce26ac57f889115d2204c2308bb714c22eac4b2899d143e26cc5088b5b13f60c8c4f9492f804600144978164961f25bc066896c961b0e3c266400d811e003242cc3cb0d4625ea084c87b006a28ac51c87cf1002293c5cc87d7174a1f645a18a1f12ca299c236875116062c6454a8b3b169622244d58acb14c22ecc5da84610e560b8c57487f715fe2d6c58a89b310b103ae08480ea8c2716fc3158612961715ec1db4b098efe1f6a583c53b15952c064ac859b0a552bf6152829309910f961f280ac93cb) (q (ReplayFast.packedGroup 6 0x28e4527800b10ba18d45708867007e0c6457a87d30a7621ec3e5815f0fb60c4c156851106221f643cd877f0ed6178440e87d705fa29742d98af9143e2594236875116062c6443e874d04022e645b18bbf17be018c34482530f9e1f6c28887d90f361dfc3b585e10fa62cfc2ed826f0fae1da43e585650af215bc1d880931016261c49881b70c06181c2e6891f0bbe0014550425394ae2b0c5748aff15de27f444189ab0a6608642158b2f01b6298415182a70a4a0a7c319825280c71f3c3ed8313055a144431a803f06221f6418c879b0efe1dac3e58ba5103a1f5c17e8a5d17322d8c5df8bdf168614a452b83130f9600fc0af82ad0c6a0c6418887d9174a1f3c3ed879b0efe14443b587d3103a1f5c17e874d04022e643b48b63100228ac4e5842f085a285c5118a39149e002c42e8ae110ce2bd429d887b177e2f7c2b2856f101624c452e826f0b662be450f896508da1d4458183b1036e022421580db0276051409f81410fca1adc3d3870f00c62642319c1450fc914ce36986d1061a284c58b86068a53178459f87cf100228ac4e5842f085a285c5118a39149e002c42e8ae110ce1f2c0af85b315f2287c3198bb3176a0b84395873907c60f2c2a688430a510ec63ed87d90f3614443bf87690af215943b586d30da22c5c1e689e10d560edc29583b10a66236239ccb430f9e200451589cb085e10b450b8a231472293c005885d15c2219c57a87d30a7621ec3ee875116062c6443e85b315f2287c3198965176a00c456186f315d2164439c877c8c6b1f3c3ed877f06260ab4288803f062220743ec879b03e21fc4116876a855b00fc18882ac82fb1f440db817d011205d44ac42ad84520ab20bdc20102f50ab611682ac87572c6443e42ad8f9600fc0af89cb0fa229742d98af90f9e28ac217842d144a28e4513800b0eda29643ee82c906322bd43e98bbf16c61f643ed879b17be285c27e877f143e1dac51a89650fae2e642f08ac3127220144e881fb15c22c0c29d8ae90c6a21d457f887d15de27f415686890756220c3f289ab04a614945308506855b29643e5815f13961f4452e85b315f21f3c515842f085a289451c8a270fba285c50f800b0eda0b2418c8b9910022d8c5d287d9055a18cc0a68bb3176a1bcc395872901260f344a088030b2222323becae1125e14944fe8117169600cc44487ed173626ac4d9899d0ef91d2e3a08801070d06660cc8b0510ea21f45a18a64855b29643e78a2b139610bc2168a251472289c3ee8a17143e259456189d100161db41648af5160621d43e98a3515c218d443e8ae916c60ab41298a5d0fc91ce63f282528e1f1f4c570853b15d22c6443e8a64855b2d0c57082ad125e2a7c44242ad95c224bc29289fd022e2d2c3f682ac8d7b16cc57c4659901e0db44fb463395ea1f4c51587cf15c22c1a314c27f1195164648e87d286eb11a41ba8542807f08b401f45258fa62bd429d8ab489d31f3c3ec879b0f9a1164375897511f60dd6172837488bb02b41f18474848f07244ed81ac8213287c4b2403f8f9a1f3c3e5803f02121f643d1845904520c4c3ed83ab0b42144435e850f0fd20b943eb82fd048e278422e42478fb2121c4568607048d11763e687cf0fb211643d188fb12260dd41de85e1155e0a9a1d5c7db06261f3c27e87cb0f9e1f4408c87d90fae0bf404987db08b21e8c22e877f079a17843a68769119620240fd87d30bb62c04384854b0a9a18a453886b50d660ebc1d588f086430e7c4cc42118fa62bdc108824c821300fc190830f02121f3c11487db0a221dfc3ce876b0f9a1f3c3e98a1316660f342c7852504320d3c4b08b40855708c427483ee82130c3c57a87d30a761f2c41f87d110122b8452c8a2b139610bc216800b0f9e1f5c17e81190f9a00fc04989391002217437d887b142e288c51c8a4f0fba1d445818b1910fa08a43ed879d0efe13f43b58b3f17be2efc5b183210d1227744f383cd02121f2c3e881190fa623fc0db817d0392235428680610c061fbc31080670b21042652e85ab0686287c4b28ac3021229640e481ab12ba166c39c86330555042632c83d512ba1bac39c81088cb32bd43e9853b1456272c217842d00161f3c400885d0df621ec43e879d11aa1434301862112ba0e4439c8607021118ce15781088b230e3c56a44678a221daa1cfc5bf073d11763ed84fd146504265cc87d715d22bfc57789fd110626ac445899d13662d6c5a68b390f72094c3d84059861a18da01fc22902121f2c02c803f062620443e687cf0fb211643ed879b0a221fa43e587d705fa1aac4f083b086eb1c3c1ba88d107790ec63ec87db0a221e6c3bf83cd0b1e1dac29285e10da21b4c3aa82a7061a1f4c4e285d1154d04263e5890304521f6c3e784fd00b208a401f87d71732272c21789dd13ce252452e85ab06861f3c515842d144a28e4513800b0eda29643ee82c90f961f4408c8bbf0fb61f643cd8ba517be2d0c3e68a170efe200450f876b12ca17845618755101227443e98af515c214ec5818ae910f22c6457f887d15de27f45a588850fda11cc5b18acb13662ecc5da84d30e560b843948033159a1f8408b895d08b900fe3e587d705fa20440428ae10f960c4c11487db00b200fc3e787d90fae0bf41d881090f561eb43e785110fb21e6c3e687e90b42116435e82e5023215dc47d8911099e) (ReplayFast.packedGroup 6 0x148c28e43218faa1aac190439d91ea251a18dc39d0fa1040608089ec83db0c6c0f644a7894e1f2a194c3290f95222e44587d08b2305642c8405980b21f42338c6710f991dde18887769103121c59e473983d21ce23a3c641130d198e33187d484cb09943ea44ad895a1f422d6c5ad0fa900263a380088edf068453345858fb61dbc44085848e7725c43e7405b80b61f6a230c48508c118360e4860c87db1cec1f645d78c86175a0fec1fd129d23863208a12842f085c5a948bd93861f6a454c019002a058200dc01f00360582416c33f0489063e2a8818e90371f5c5cc8afa902b072c3be480f85fa0bba3fcc7d9067e0e4a3f2c43907911f8e3a487ff0fb107564f787d081d3075407485e68efb01dc4ea475b85ce206c17846d785022012319c7db0c6616143ec85e10dad15163ed86330b0a1f642f0854489a313441de426b932e09aa388c92d08611bb637687da8e1718cc3ed42c383f615ea15fc7d90586205415f421796aa248410b46cd83f21f4a33fc7d303f219fa343c909107519fe18c89d68c2b1f2c21c88e2858f1f5c13d82c70d990dbe13d81f906dd0e760e28909034d0ab6156839d0c29119e3ed879b08cd18d611487da884b1f4c13684248bd71f3c47884f700c5165e5db8bab133a26cc1058b5a8af7251417444c1823212243e8447b91520ba2135c9dd0f9a1f2c4e484dd15c9030e061826b016d118628b85ea879f1f4428287e283db07b456143c98b1a2652073c7d9077218ec07343a196b200ca1b8c0f10396063a0fbc1f70b2d0d763eb82fd14a21f5a05ec0bd14050d362cf85a507dd0b663e68319009e20b2156c37107421c2a145ca1f12fa28ec51341ed94ba0fd44f38af914420d3423041d98fb2076414582ba8333043c17e8298832b1f2c23c82b882cf0b6417b897a8137026c3eb415d8c6226ea04dc09b04522f7a04dc09b1731029e16d806281371f2c3e6810f14621f4c29d82fd0a4a2e945df809b014e02145708b4315ea2d8c4e5842f085a002c3e587cd02be277c4f38af9144a1db44ae826f010602bc10c87e5165e288451d847b10ce21ec01a807f02ce1d445818b190f4a2d2c44489ab02ba2784051415d82b6057454e88e082cf18d4236407f817a01fa053c7cd0f9604ec3e587cd021e28c43e9853b15ea272c217842d02be277c4f38af9144a252452e87e5144228ec23d800b0eda18d423682c910f62b843a88b03163221f4438877f079a149c2958b33142e029c35589e101362d0c17e8525174a1f645b18bbf0f5a1eac4ae816704de0f3435587cb021e15e4049882f1526271409c8005108601bc06587fa82cf295c5618ae9055a1df45d98bb50e1e264439489e5134a28b40b3413f940e2eca09dc10f100a0a0c0f640a793961f2c3e6815f13be29743f2809b021e28c417e8525174a1f643bf8b63177e21c40c981a10fc20f240aa842f085a279c57c8a25144228ec23d894900161db450b8a85101618d422380950f9e28b4236895d03960f3c1648077098227544e88aeb0f8a066204dc7cd0f96043c17e85250fb228c43e9877f10e218fc3cc85d7080a0bbc04d81550342029c1e482290ed61b4c1868a8481371f2c17e87cd021e21c43bf863f0a4a1f643cc840505de026c1ae40a78fa618fc3cc85db0f96029c17e810f0146050409f868710160f2c3e7852b05ca065433f40a781c622f2051c7f90f95026e3e582fd021e278404d809f0146050409f80f4814704ec0538138813f027c051813486bb1f2c17e87cd021e21c43bf863f0a4a1f643cc85b10f961f340878a310fa621c43bf835d05fa18fc29287d90bae1b4c18687110d5613cc1e1857b070219ac33385bf15091c4614f86068b6308a43b5435d8f960bf43e6810f0c7e14943ec8799080a0bbc18987cb0f9a043c17e863f0a4a1f6451887d30bb60d742f08b3f0c4e2ccc30144058bc209fc3b5435d8fb21f4c2ed87990ed611142d8827f06ba2cfc20244f38d5613ca292c27b06220bba0b2cae10a49058e3ad87590e2105864f889f302ca1f2c26e87cd02c60582306c0790161061e1ee8828819f01f406781868943109c407445f83f22a0a1b7c2fd12a90cd63558385080d0ca63558385066a16e4194433587e21654452830d069e1282194c36f0c190a763ec845f066a0a7419449ed8c0e27b24edc43f0c791bb63768584938f00d443f4597929e0ed21f6c59707d9270627784f5077926e61e5863c905b072c4164999925a128a4b2c7d714622476094891b824610aa252c4d90949244e3bf82088f4f1a143d344a7887e129c1b2852e922310fc59348ff8fb614143bf863291a31aac1c287149117165444542c18fb203c416042f3824a0bca450c8030945222e186857c82c305841dc43ed8d520fb23d3c68104620e0c3d3483f896a128a40ec7db0a0a27023bbc10f14790fb63d5877707d919c60e58670901f0fac3f345018a0226e2401c94505e11af609486bc85db251417647f5809e072c39047b9977e1702073c0e705811e9e27884a285d7043c17547398606073a390c2750f091c3e3908bb28d7b048c1da4635942e287c59245d78da2175a319c769110e16122e6c0bd138d14ce525846c8a531d4456e43b1838e2afa156cb430e1d0a7e1f98b1684a7297435e40638fea1f3a01fc229045a1f3c4008a2b139610bc2168a171446))) (q (ReplayFast.packedGroup 6 0x2cc0e081cd05e1031e3b285f080e301c43ec830f03b609ec3e486cd03f209b413980c704da0324410842a818f0bc40638559844e20c2178c55905e1208604889ac8b672b7c4a987c28b231fbc49c4469820a054428c888a85a31f643848591134d0b1616882c508d10d0e2d98af9068620842d54a258fa2024c0e381a69353285c52a89a9100228b456c40b5816a2c7a182c7cb060a196235fc4f70d7d288e57c88fd015d21b6324886c94431f6418782be8d23165437142ab8d0a137c155468d902e24b222ec7e512f90fae1f586910d1a0ef200dc01b08b90d262d58ad884ef09dc1a444698f9e16842344a15946a14ca284c5090fa902be0578af90686208457848478f66279c1a185670e87272c57842538f96272426e82528a8b211c2a243f98f161f943b6897d07f10d961b287428f4b2c6c3d249fd963627f243ecb1b10f9274658c89fc90eb274443a4a0593a22c123a8c75110e927963a88b0488db293423649a9949a2b0a22dc45b1445220622d8a248017116c005442d885a288a3f2c42d14491e2e216800a8b871e2c2e146b78f161ada3e1c78b144116ce52e85b287eb29741fa40af815e16ca291c9451399148629187ca8a3b148428e471593ca1f6a0f9c1f30f85040e08187d08b1711e42cf858b0b0d14b6369852c8ca30bec38a45178a2e1f9223bc4770ca1178e3e780770bc5217e42f87cc8b2326a43ec43d182aa16420fac64107a1008604781f5025e0082102c31304091d1e2fa888089f713ec3a349d9879a1cfa081c3f3020526be1378af2931325e423345458eda151243cc1b710f10fe63ee83f88a8b15141fc47b3815e0fd2226c7cf14562004226447f956222a427a87b2820313dc082847f08720402476c3cd1329206e5cc8883135623b440d4935940a1f2a3a1c33506562762313c7cd0e9226ba296c4551311146e3e986d90fce1d0c31342a985222852068c0d10551037e2c680e301be14b428d852e84bb09740f88254904f0c4c3a4836d0f9917ae3e6874910b6209c1de41df83be1d2435e87cc89531f2c2c6843f0a5e0d94254459d8b3a17aa38ac94505fa24d438a4a7f883e106447b4a778ac6026a537c7cd0e922c82409c7a91025009e022802694cf175c1db498d8fb618fc3ce805a8cff024c04a857e8c3b1f2c49684790b1a0ae41de83830cae13fe25180e3128a0a8a1b6c2fd021e0bba180c36d13190a5e14b861c84230e1418041d7842213fc577404f8fa619fc0278aed03ae20c2532c48905dd1ec65778a97150e1ec2530c7d11506163c2be4a518faa18fc428415d8d560572465c8291195254630387da909f1f644df8950881f213c207485f90b6217c4d7496983e225a2527c26f016d1946229865094972d4c34c8b5494871f6c31f881c9483043c3a6890283cf09740f38a68947b1f543bf866090f3046416a45678f9a277426e8a388a8b0a2c3ee4325942e0a2a166c1250ade159c3ed877f045a1512165c5dd064a24b2102c051040a187a0dfc2cb059a179c13780f5127629fa0d9c1bf036509ae13586b690eb21d443c8a87160506060bf8181016116ae52e85aa94771d4443d8b03006a2b1a419c833158528e64f38af882131f74236810914ad022e04587ce94530c4c4ea48b78b4222da513c11901261b02509c31306221f3423c84ca90d709bc4354a0b83820302226ca39149d0c7e226831e849b1f4c57a853b0499281e10e87da89db27c44f984e709da1f9a4ccc4f51331104e1e684129407082c3ea42eb863207a417542df85be10aa436c86d0fb527de2c789f6852f0a5c31349fb861e07e41734547877a23741e985468a5b141429647b394de1ecc22349f7878e10424f7c9a509de2b140b049ed8f9611fc30a49e58c0e21b2479ca93146e04d239cc1e913ea1f3418c873911e50d7e1af83650a61275e1db8961110115764f989f11482290c558855d090527563ad88f391e60b9a4ddc387156226ea338c7cd0252012c33849c583f6255a2a1c1c90b42110c3e742e58a860b9423449c382321f8a2abc125146103b60768556937b20a440249bb9002111c3e7800314de0ee24d8c16b02aa1f2c4968383094526a63958b1c933313bc5148160821305cc50b8108932f1f5c06d827d054d085e3478003042d26463bf83cd0a55261e0e28784835707242d081aa92e325144b5c31305dd255646a86028ae31f5c2b887d905fa046429243938fb209ec18889290726039c2f3894f808a03d24a3c201135124fe0f882f2917b0bf429247a7840217222b8c2290fb615c436986d1061915c604a857104de26c445e83f30af2054c3d386c8917b0c34444c3e1085515c63ed85710af21f3c3cd89ea90270ed44148a8c840f1f4c13a81db040d1c1e3ec827b0e0d165e59b8b4d111226ac4488597102521b63cc88bd10da1d9a47ac03304162d5a420c5e1119a1f5a312c4810c49207e20a813e8f8700440078051106224fa146c28d05cd1b963ea866502ce1b922d1c22f0b45055e3e6831102ad056e3e580e102b6028a3d3c7db12f226f2366c7d903b61f0a212c6cd084909ae52e826a8f1725ac42087ca8e7f0e142ca8412891701443c541a98b36163c0d4445b88b627c4216842f1396272440f89f282231f343e5811109150bfe3eb82ff0e7d17f63d387ca853b0a743ed45238bf616fc2fe89988a3b) (q (ReplayFast.packedGroup 6 0x26ec0b240cd8c0629cc1de4045808a033407a439d89be0c8a1ccc58d02b2074c48840ad95ea1f4c056425595ea1f4c59d8398831708a412a409d813a062a13ec083111503b63ec827d01d9075e5758aff03ad030603a80c0815b14ec1fd401f93c20e7200ec01f003a02b2235c15502b211d222bc1a103a611d200ac015002e02b221ec27b10090ea63ea823102750e6629d8ad2872f0c4413d836c831306240b0435195b20d421cac7270c1a03da08bc03302ca045a1bac11700650d461c3816485ff00d412c88831356267a16dc11f0695096e0fd8260843f0f1409d86830c7904ee1e2864112f5044624d8164816705640e989da814f0574042c5b90619009e01383f107e6025436487d900a208a43ed877f0c0e1ac43e7864708cd018e3ed87991465015e0fd85f312c222744528439128a0bf447140278fae1b2411487db04de0bfc3e784f70fb2009c498877f10c61aac02b83cd0b1e014404281a1014e153416d863d0106018c3e580e300f20bf404f80b8810b0bfc3e787d904521f6c3cd84f7004e24c436483510efe218c3558057079a163c1de85bf0ca204442df877f0d5623241c28101010a184c10c80b282231f2c08887d90f3607ec12d8617167e1d34202845712f1044609d843d0c260e2458f81110bc2087c3db41118af60bbc08881450136161a1aac6bd0b2d087e10f809a816702cc4b040f5838e024c07a43518fa60bfc3e784f7004e218c51887d6868b1dfc31f866685ff08a436487db0a0a009c2c780510d6226bc5448897119212fc04d42ad9146205a10fc7d909861d241c78374822307ec3ec879b04de014410f84bf072a0e5c1cc8345091a04441f0835506a211ac22b87ef07520ab41d882ff0f561602384c1f9005d029e3e784f70a9a029c4fb4023804626a2358c26f0d610b6e3e788dd077a018c1e382db0e7d0d8e3d88b3686af0d8c1ab87088e6f279c511417782ee1fbc02e47278f9e1e8c22843678e66128a1acc35906cd1c8e28287da8e2b1f6c3bf863f0f32016c3eb85e110091ac60e58916869728b41a5468b88ba0fe43ee8a3a8c2b11b4400853288db2b7c2364027804e141431a41cf83f2073a2f3caef13f915f63ea863f122515a604a80930af911b65168a35052611b2262cb3b0f4911fe52a847f13510966574825888272b7c4f787c286972b7c51042ed95be008a166c7e10e950a864d1872713ed096650282a0810b0bec04241cd8c921c52094c7db12f223fa013c4c50b1e009c2b682290fb604a404d86c88253072402886c9070a1aac464841301061cda013c7d70452014401381290f96043c2c782fd0a4a1f640e680930afa087c36487db0b1e23fc4bc834b11d907363ec87cb05fa043c13781c900a203d448b87cf0d921f6c35e89e10b2e027c14f414f95b20732094c1c904de025448b87d70f96043c17e85250fb21f3c1f883f304521f6c2cb86c8804f13140e4805104de2afc01387ef029e01063ec802d84520962013c7d7004e014411484c5008200b409487d904b31b2412ac22d11fd04a6188849e8083072413780950ad2245c3e786c90d960fc41f987db070a25942cb87d30fb21ddc188814f04f600e41768129085500e634586150619009e3eb80270f960724028810d04de2afc4de402784aa010401c87d70b1e01440e481030452179c2be84c504de2afc01387d904b209bc55f8917012226f212cc7cf04b21af436442598f36181c4f542558fb6298c3eb404183e208a43c98259059a1f5201cc051039209bc55f856d007226f43eb403983e209bc01c809102521dc410c825500821f5435888c68d7b191447f45e784de2afc04a83f1122e08643e787d50b2e1f643eb82fb0a4a089c35e45978c0e1eda178ca2d146a1f3c299846d08fe0a4e50b8ad885231f545988596804f0bec13d8311004e262a0f7cae91366281417841eb8e460ef202ec27f126d015e14982910825009e0a781ee8033006400b85e70106009a02ac05500ba07aa015c02b00ae07aa2d9c9dd0f9a0bcc08f85b2882b10544d1841d027d1e9656989630f49288651a89a88f0b09bc3c249f983ae2aaa4f2c68916862d1a4c7c1eb131e02e24d6c9930161004e009800f022a232a489c9130fa9056e3e582fd02b5269e3ec83110e0d268657489e48827163c20946e381260254371490f880e0b6c39d48bf88320f1c203485585fa2152445c26f1621215608e8966832b06543e5484788f227e20cac58d03291f264a285248f5f1414476475595d61eba377c79b0ddd01f63e88505117501ee03e807b02711b363e88081121d130635b8ad9134a2842095c7d30e9229d208dc11b02561f2c26087cc8d231a443e841179686045a056c0ad1341081e3e981f9040d110e1d5821510f90dfe1a1856713950dee26e8af115b10bce4ee884685e32d6c5a582a195a61e9410aca8715fd012603b8048841f013422141cd8ef624920e0c7d5079a1dfc1c0837b008502ce3ea864510a9017e02f80b311661d52059c283016610aa064c3bd125a0dfc150841f075902ce1368077009a22fa038c1f906320bca02fc093116609b40fc802f008e09b403b88bf009a21ac17e87cb0c6a1f54116877f0d8209b40fc82550452089c385842b063616a42bc80a11191011e3ec81db04f62884038863b061e1f2413a804700ee07e4107805f042a) (ReplayFast.packedGroup 6 0x2a4c208840d016a00cc421800514f5012e3bf8b32808b0bd418582ee807300643eb8039008a024c0254045803201142bc802c808b006402287d900e20804462407180321f5c01c80450fb2076403880c10f960cfc07882bb038618d44848219085608f43ea82df01b2063c06f40c1850e08043494071808a051400c87d70fb2049445e87ca80971f6419f87f903b2205443586b100ee039c025806512120dc2022c63504321f5400c87d70126011401c805f0fa621ac4d78051009601c42c68227085624241f080d90b52038c0508067138a1892038c9af00961f2c113869280cf1dfc2eb89ff076d01162c780190fae18d4282812504321f543bf88c9079a1aac41787cb1526103417e8a85000a011201cc6c90f9e0064033803900de18d403380190fae024c3e7803912be0fb44b287d30b1a08a43bf8505024a1e6c08085d700e21f2446281fb0732249c3018a190c1e1a941be822d076e286c3b583c513fe1bf437b843b09260fa2038c7cf0c6a00640498067007209bc28281010f3625943e982290efe191c093876a80df1f5c09287d90622024c0e3826f037e01fc076839306620ce429288c505f20bd406087ee807325943e980190c6a1f5c09280710fb20c4403788c9070a1aac3e485710aea00e2038c1011192175c18640678fae1f2c3e7836d007e074400c812505fa01c43e980930196257c59f81b702b609bc48f815d00cd032e00c87cb0fae049406586350fae1f2c4f083cd0b1e006417e85710f9e08a43bf8505024a0a7c54988f306aa02d40cd81430135032e45e87d880df0bec49f40458f96024c02281c704de00cc53583b880cf0f342c784f7000a2c9c44688dd01c60cbc068890c806701bc06580b680330064362806703ca006419f82c100661f5c041814089a7251c2154141839606fa033c6c90c6a019c4b287d30bae079431a8033039601dc1378977018a0f34355844b061a1cfa020c00b0eda285c22d40198066278c5cc895d006618d43ec806703ca01dc0e58083149e031413782190faa1fd43e985d709a6288c3eb822917be006403f87a1177e0fb429d8ae1165e26bc0288b6315ea1ecc5d28a57168601040a081e500661fd43e9806700ee072c0418a4f018a08643ea86350fb2175c080839a82831eb40a0868a89a725743d989e713be1c5c1cdc6ab061a27620a0c7bb14962b5c1c186311279019e3e587d705fa00cc08781e5135e251c115842b105203ac03382ef0282028a106cae10fa62bd429d852883cb1b24019863504322cbc52b87cf100228ac4ae87b30f1621744f18ae10df6134c4b28af50fa614ec43d8035177e2d8c3bf81e506221f5c13d8397139202bc3f2844d0fba297c569822917be13bc48e84d312ca1f4c0f283110fae18d424f81fb0066278c292873d0f9208a41cb8219045a1f4c2eb87cf02021e6c3bf858d0a0a1dac10683c5016625ec1c286ab061a0e6c39f420d8e02175c3e7879b0efe16342828607114a0df4397860f0f7a08340b3853e89df1f5c3e7858d168624a440d87f7079a02ca269c1e50f960d9608788bd0fad081e2d0855f013507963eb87cf006618d43ec821904de020c3ea877f12ca1f4c0f28101045a08a423381278fb2175c28283cd061a1aac39f80c50ff601e432d88a50c0e2584013812683cb18d410c87d50fb2141411686ab0f961f543bf87cf0f3610141b6819790a200fa0afcae9049904de31585cb0bbd00ce3eb8033040e0c4431a85050b1e09ec09b815f087a0db41c282190faa0f343bf829f09e62324355850900ae15cc21c861308920d9449a415f82be0fc409b86350a0a040c2c782190faa0f343bf86ab0a0226020afc137028b2324364413780660e5c3e540338d9218d4019877f0fb21f5c4028a630dae1784141842b045a0fec23387ce80671f5c01987d90c6a1b24027c9650fa60e142c783cd053e175c2798517076d00ce52b84ef12920fd44e5834307f22b8422e87dd0ea21f943e5815f145a1f3c31a8b6316862574027853b039e2bd452f83ab0b2e2efc01987ab0f5a1f2c02781cb04de0bf408780270fb214142c783cd0efe1aac14f85d701361f8c0a1865907122a4c2798407012a15b42b9830d0c0e283422a813708321084211841f0e620ef2019c7d51662082c10e8ad310fe2f7c5a5858716b6079450b89b3161e123450f85bd09a6065c51a803314aa05122cbc4ef0f9e1f2c027853b14ae25241fa89cb06860fe4570845d0fba1d440e78af514be0eac4ae815f174a2d8c5a185970faa2cc41058ad310fe2d2c5ad89b30b7a2efc10e8bdf09a600cc4b98aef15fe2ba41a581e5134a2c3c3d0868b173105165548972828709bc17e810f028a050c24f82ef157e0804414459783161f620e7c10f1461013e17e87d3009e0a0c0e744ef89de1b222c3c7d504162cc45b18adf0c721f7452f8ad316962d6c4d985bd09a600cc4b98aef15fe2ba450b802287d30fa447844ef8fae18d43ec829f04520d543bf879b12ca1f4c2eb84ef0b030fc430384f5845a119a277c77f079a14142c788c915261f2c04d810f05fa2a6445686590c8a0514202836c819b03343e9418989de13d40c444c396861fb410a8b4a897f2d0c442887f1696082c5978258842b274410a89fc873b1eec525839c891b25bc20f896c814f1aac053840c87f701dc137882a81eb))))) (q (q (q (ReplayFast.packedGroup 6 0x2cbc10640c19686082c06041eb974e1f643eb8b9909760fa20decaf515c2297c07381ea8337220c57789ab033501fe137807e8337224459b82df151e066a0c7c1d701cd02c644a80b105be2ecc5da846305c6063c16041b5836a06f210fc7d102de10ca0f5cae9097e130c1fd40c190fe03020cdc465136607aa093cae116861f4c0738ae903be110c2618331024d050e0cd8a5480732bd452f87d30a760eac3ec87d709762e645d380390285019e0338342842f2b5c477414396762ba425f8aff13562bbc44884c3028507862a58ab883bf14ec4e840c1935603020c7c217028d056e21c8934824f11cc20940df91062a3c1fd406791fa28e202bcb4708d62b3a013c0270fea08a400c80570fb61e6436480670522020c06f82610c7e1dfc10c82650a0a28cc52087cb0b1a178444e89450da61b443e985db004e26bc115822700a2077c30f866d027622944b083951431037e11d8018816322541d940678032015c11487db0f3214143e985db004e072c04187d703f608040f082790b9a1b245198a430c7e1dfc2f0818f00ce1f2c1cb810f104e056c1dc8005040e0994058835704521f6c3eb80670f960e5c02b80190fa6176c28287990d9228cc2f088270106009c0e581fb03c209e4521863f0b9a063c087815b077200143bf8201040e099405883690f561acc35a852f0b12087c3cc862f07de1b6439284a0816314143e98603077a177c1c683d100a2181c53b8aa50161019e3eb808303c209e402b80190fa608a43ed87990d92141451986d300ce0e5c09340678b1a009c02b80190fa608a43ed87990d9218fc2828a330da61dfc10c826501be10fc03340df83961f4c2ed81f1040207ec301891b043e180c2f085db12d625c4378873d01be286210fc5df00a21e12103c235046e0d742e44067872a1204033420597360e4c19e892b05be0ec20f0c01900ae08a43ed87990a0a009c3648a33148618fc3bf85e10f5a1eac102858d043209940fd87d3135e01440f085551572180a102c2290fb6006402b87990d92141451985e10fa6176c01381cb0fae1f2c1b682050f0907ae453839882870aec4d9814308c5009e3e78019004e1b2411480d8828721a415540c191de104a013c08300ae00643e787a309ee1f5c48e8a310fa6176c3648027093e0c4c18886350c7e1dfc3d687ab080a201444e857b05fa03042eb87cb082a163408085fd0432255c132813b0d5a180c4b089050af903063e5858d0f9e13dc21f845106b215ac49a402780321b2402b87d7123a28c43e987cf0f4613dc0fd80c10f960e5c31a863f0efe081c20280d1104e009c31040c183f61b243eb891d14621f4c041805700321f3c3d184f70b1a086431a877f0f5a1eac2eb8101082a09bc0608159087e11440a1821f0ada014455b40c183e218fc3bf82650f9e13dc3d1840502021f4c2eb81fb0c060a5c359866d0cf604ec1db837d0c1e1ccc4b888f1018218843f384a1071a07aa14bc1f10fa607ec2ed86ab0fa6286447b8971052d10562b984fb11490cb61608462853b0cb40afc89506aa12ec5d241478b8e17045cd892a82832e6c19e40df84620ef443985f080df05043ed87d9028e037a02bc7d70fb20c4413d806f00ad052657a87d30a7621ea0a3c7d9062209ec3ed88b9053905063ec85a30fb501be494815e80af1f5c3ec827b00ae01bc52b405784321f5c3ec83970f961f544b289c9085e2574057827b100a1f3c00c8bbf028218fc3bf8265082a1f5c3ec801904321f541cb87cb12ca2724217895d015e09ec4028bbf028218fc3bf82650f9e051c4a28056828f048c04187d70fb209ec44e87ef04de01d403f87fb017e269c0a38149157d10563e4805792ca1f4c00c83cd11c2015c0598a70882722444d982df114e11941cccbb70731104647783fb935626cc1f4c891114e0ece16f8bb70763118c1ccc5c105810e563e584a7109612a21c9c4f911250dc627c8bac86ab2674449433d933a2eb219ccb4d16b90cc65a58884863b2d2c5ae430b8f162172005c00b10b90bfe3c5876c85eb002c3b642df97be1c62160cbdf06390aee5f0871885572f8418e40c187660302065c15501950a4638a8018850f1a0415541c190920702140c86d0fb501c62818070802300441fd4137826e1f4a13ec0af082502ce2c680b2827704ec3ea427788fa1f42126c4690fa108f637787d8845f211c3e641e5867a09da0ecc6bf0fa1066e0cd85c2838714b43ec41bf898a09520cdc3430f85050657a87d30a762b843c587cf100228ac42e86fb10f61f94570844d0fba05020c7c0bf129d057e03b87f904f9050e3e787a3072905063ec8b630072138448540f18e860d2a076c0351105039e570815e81bf08bc29240d98fb61e7452140d18f9e1e8c3938954819706844dc40c18b3a1f3a05ac7cf1456200450a407187e217da027c81f082e105201cc7d30a762bd452f83ab174e1f5c25d8b9917c22ba4126821505221a2417f8a07165d006601c86c50fae00e41418281018209bc02780710fa618d401c82190faa006411487d90bc202d43db83dd0bea15e4414862500a20ec2060c7cf07f610aa027c039009e1f2c14184d2809f013c3eb40b58efe04044c440718032155a027c63504321f543ec804f04de00640e38039107a024c10c87d5079a163c31a877f0a0a04943e585710d56) (q (ReplayFast.packedGroup 6 0x2ba407383b3097e130c4d589b303d60a74443837514a625740b286ab0e960f1c4d28b0f091a084c56b8297037a2d1c5d28b370dee2cbc18f8413005d025e3e88bbf07ca091c2f08b630fae296411487db15c20fd4466809702320bf43e98af504f22cfc29d89c30fca0bfc37d887b012629b451381ad0f9e113450b81c90fba13e452f84e107562ba4073821503521e7428688d50c0618841c783910d1e052c1de8883098a2cc459b84b3136616f40f585a707aa181a0d4c7d10fae091c2f088cd14da296408c82fd142e13e427080e715c22ba43e9853b15ea0fd41f2809704f21f9417f86fb10f611343ee8a5f07561f3c4008093145606a411487db144e2cfc5df8b63097e130c4d985bd053a257413544c58d560d12260c94916a62d544908ad70d46284427d41438286131401140c18faa2cc456980c085af0d2c49242478fa209dc16b85170fa614ec57a8a5915c20fd41f2824704a61f9417f86fb10f61f2c26e89c9177e2e645b182290fb61f3c515844d100213f43ee823b11d6297c3ea8b3113ba0eac10685ab08222b7c4d584e101ce2cdc239c4b313660a74260835d82ca0e1c50b834885af1f4413b8b430a2e1f4c29d8af514b22b844a483f507ca091c12987e505fe1bec43d87cb0b3227245df8b9916c608a43ed87cf089a13f423b87dd14be0eac4ae88eb13ba16ac13e84e115d2039c25f84c3135626cc14e81eb14a61e6c3bf85d711921dac16b828f11b60ae41e9424794da11cc3eb82fd0fa2046428b87d307ca270c5df853b15ea2e645b18a5904521f6c57083f50f9e28ac40084fd0f3a091c185850d0476066447586fb0faa2cc43018279142e21ec01a835d0fca13e414584bb04f613843ee8b3f01ce09545968b3705222e9c33d85a688e729b45a18bbf0a2e1f4c29d8af517322d8c52c82290fb62b841fa87cf1456200427e830b0df621ec4758279142e1f9427c828b09c21f7457480e70766297c22184c3066226cc239829d03d6294c3cd852284d7285c5a187d314a60dd4476816504d60e1a28bc7d70fa2017c3e8846904521f6c3e785170fb21e6c27e85258faa148e3bf85198c8e1daa28bc7d70fa207e445983e687cb23ac3e641179366045c14e40c18fb22e9c25d80c081d703ac2c8401b95de006c1f2419b95a6066a04dc58f1192026a274c5a111a5106e3ea814b079a1aac20643af87020aa420382a50bd10ac63ea83ef09d105363e583850b321f542d6814b04ca0f3435583350562106c1548aa30a4225ec1d7814c8a1f1f3c1de88dd02ce15021a2c3cd04620d120a1c02309ba15744e581428a0704943e4450189e6123e225898082b71f2c2c787d502960f34355829f0efe0cd44c082a502b5111628287cf0b4224c21aec7d30fb21d243e78459088a17843eb85db0fa2046412382fd0a2a2cfc095835c87a70e142cc87cf0f36116427e86ab0c260f1c1de8a710c4e123c476436d8fa61d245da89a30de60f420ccc7cf07a6153439d414d8fa61b9c310874f07dd052e3ea86ab0af9025e3e8836d033224e40a6814b040206b404b881289ff25c431044ef823213ba27dc48d03d909ae355894904d60da44b7896d087e29fa27cca1f11d609e2277c11b07150d162df834489d31e0c33044d3929209e42d98adf098b25bc4b689a5083228421e3c7cf078e153448743e592922bbc4fc83e5093513063e088f48967082c54744118416220a190c3210fa9077e3b0887f17321f5c4d184750821075e57581d703bd0f0e31f851907e20f0a254c5190c961d9a14bcb99052e1f5a253c1fb1189124e5988b3716c6037a09cc389070a0e0455e8138802b2d1c00a8ace841f09c4384408f811e083a240c7cf0a221f343e785a109d1108621682fe867b25bc4b687e108420cf2012c5231452128c23580251259084610883b688fb13fc49a446b8a4612cc251446983f2024c540446584e220c4017423d966e0dfa108c5d9047902162ca87d50cc602141084277916609da1b3c71b06ce1f9a219c27b061e07e43ad4429951610aa20bc5a50b3e11c21a4c9dd06921f321b4c9dd0f9a1f2c4e585ab06d10f964b7896d134a10641f244158f9a1d841ce842888232b4c20843b1803a2c4a0a3cb990fae2e944d988a70b7a225416f8463058217044958b9b0fb2051c50185c683bf077c1d843e9974a1f645a18b9907d21f5a1b4cad912a60da2155c7cb0d561f3415588f70a420b0c468441383f623da004c6b500110d263e589c909ba0d221e1c3c30cb619d451e440b8fde259a1f4c4c3166e2d1c0a3418f831e2cda1d9c2550a0d0ec65a184c306620fea1ccc7cd0e92193c53343958f9a1d2422c86da871b1234587824e851b04b41464147935626cc453889507f60b7c5d98bb508c60b8c39582c10fee051a102cb43097e1efc4d583a104090dfe1988b990fae2d1c19c837107f62d4c5aa892115c50df60e280930ef90dc64d98b991106171c239829c864308c4190436992922b6448086b7098206843f0435d8fb2181c3ec8749047904fe09f804f0d4e102a14ecb990fae2e6c1b8892b0b820b0414e846286b31e743a485db08b2181c389435784de00ba19ec4230dc10aee3e787d908b21d2428786c285571f2c3e6885b12e22a8a14bc8830b8e26ac10242918416037a13cc3f506fd08ee3ed879d146508de440897c846b) (ReplayFast.packedGroup 6 0x640488799001203641b281c305760a04368860701660162048c7d70fb20e5c11487db0002025c3e58479070a06543eb87d904f6006400d87d30a0a163c04880eb07e21e742d0809b10ad03ae40687d881b31f6c282858f0f960e1423c87170502192436886070e160c341e087790eea162c20486a706cd026e253850313da2a8c25189d7095e12dc25c81370a8d02463e58479070a063446087c9107d000611487db012e14143eb87cd0032000404883f107e60e5c3ec87990c0e28cc36440918452025c3e680190fb602443ec879901361b22059c7db07be12a42f080ea81231f341b2800181221f2c04b801b0fa608a43ed80010fb204040a2830d0bae1b22000c2290fb6025c3e6801901221e743e5838507ea277c03387e505fe006c3e9853b15ea14142c787d715c209ec06c87ad0f562efc0a283f107e615b42b985790222295c31c86fb0fba21ec52f83ab00021f3404b814501b215cc048867102461b22000c8d509c202cc5d385db0202181c0688727061a25843248467000216dc197877508fa0ef414a84f10d66188a059cae100362bd452f8ae901ce025c1f887d709761f2c00c82290fb62e640e6877f079a02cc0e7c21902b5073610a87d50416124a091c09707e21f5c3e5801904521f6c282877f079a08ec059832902b61f2409185c88223277c4a489c90b561f2c4ae827c81b3025c11480910f9a0064058c0d90d91024600d87d30a762bd4570894907ea1f344ef80670fca0bfc11b886710f627242d587cb12ba09f41788a5f075628b451a87cf012e006411487db0a0a2e643eb8b6301221f645d28bbf028a0fc41f9860700c61f54598820d082226ac0e687ad0f5615e452b847f01ce2cdc259829113662ecc5da804f114e0b84395872912de02c44cc81110f8107363ec87db0c0e1e644f541458f960512048c80d0f9900be49c88ab0afd006e11487db012e14142c787d703f2006c138809d0b42013417e843300261f643cd802f0faa1dfc3238811080a0ba2017c271005e119433f8489053101362d081f90a0a163c3e58195070a11e4371802f0daa1f54116877f079a0a7c4b284f312f6177419a85090666114c268401b83f2025c2c787d704521f6c3e7827100361aac3bf83cd053e027408182fd0122073c009826b0fb2017c03b821b039a1564323842b102219742ee804d104216e42a187710afe0ebc1c4830d117e1c3423040918f9e1f5c0c5804680371f5c3ea801b011b083c009808d0122273a0e6c0130d5615cc24284891526260414c83df10622ca446541638fb21f6c3eb89e105fa0a7c1e686ab0a0a163c31f80630f32178436986d10c0e1d344e6830d00e207d408e840d040e106c51e8851089e19bc16882a68207163c04e829f079a1f6c3bf87cb070a23242798095041e142438b8046813b1f344b2401b85b207e413887d503ca295c59882290fb6025c2828b990fae2d8c57083f50f962724129838509ba11e422e83f90fba1d4401a8bbf04421f645d281cd13ba16ac1a5825908220af4598894907ea07e413887d503ca295c16c825307f22b8422e87dd0ea200d43e584dd139208a404b87d7070a08843ec81cd13ba16ac1a5825915d21f6c38b8ba5177e257423c8195145a1f3c282858f17322d8c3cc81030f5a1eac107845f011a024437188290392167c235813f05222cdc555801b09362bfc4b7896d161e12343f0833d15ee108c00285d302c61cc41b380f3013a0faa15ecb43041623bc15e87ad0f56117c36583fb009e103a15ec1f904e2079453041cd8fb61f2c23c81f90a0a163c18c820f011a02443718829096a2282081c7db020609340e6422184521f6c04b81f90faa0b643e585050b1e1f5c110820f08ca0f9c371806903920af216cc7cf05b21f5410dc1f904361192135c30f04f61d6a123c35106e908464e589dd0b561f343e5895d09a50796049802e835b0c540f2409b8fb618fc04d881c835309ec4664099813222d20d3c6070421050e4a48142812f1f4413b8a5915c20fd41f2809704a61f9417f86fb17321f2c26e89c9177e2d8c11487cf1456113440087dd0ea206b43e98af50a76297c47583ab13ba16ac56f84e115d2039c10a835d15c229641f280970f96137412989c90f9e06a40d687d311d627742d58adf09c22ba41fa87e5089a1f7457a8a5f01ce085429d82ff0df61d441d582290fb61e7427e8801145616645df82470fae1a2413586d1034e03dc15c83d511b5069e3e783e504521f5c1238bbf012e1f2c26e8a2b100206b43e881a90fa6024c29d8a5915c20fd412987e505fe1bec22687dd0ea22bd452f83ab139223ac4ee85ab15be13840738ae9042a1a2413584590fb61b4c35584fd0f3a06641e9896107aa14f40d389830c4e0c7a1aec7d51662104459b89ab08e50c7e1a283bc84d72d8c5cc88eb14b21f645d384bb01be2ce41ae41eb83f227ec1878983114106a63e8827716862964570894907ea0f9404b82530fca0bfc37d8b990f9613741c2859913921f445df824716c61f5c11487db0f9e28ac22684fd0fba1d440d481ad87ca025c11487db0f9e13f43e585990fa2091c2f087d70aae07e4365809308d21f5411688b3079a1dfc19a86330bba27ec17381a70eba1f6418981c911a6143c22c8afc83531f4c57a853b14be0eac04988eb04de27742d58adf09c2))) (q (ReplayFast.packedGroup 6 0xe8c3894073812e08a400d8001005a0864038801904f227745a187db0fa61f542eb83cd0d562cbc032874900122efc3d587ad0a762bd42c78b6315c228b403982370082219c43d803500ea15b42b98579061a25741d7841514ae1c5c43f87dd139608342d588ef09a603640a3407596c61f5c5cc801b0002025c00482290fb61eb43d58bbf005a019410c8073174a03ac3e780710032264c13787d5079a1dfc35587d30e8e14142c780751192103441789cb016615bc2bb848b152219141cc40eb812e08a403880190faa1f4c04a809300ea23244e580b280e728b4114809700360004016821900e22d0c3ed87d30faa175c1e686ab165e01943a48009177e1eac3d6853b15ea163c3eb8b6307ea12ec1cb807313ba09e452b823707f21f744ae887b041a00d4060856d0ae60c341d784150e2e23bc4e589b30b560a5c26980d9968e28d459b883301cd03063e9853b15ea25241fa827907f221ec01a89dd046e1f741068ae114be28b45a183cd0d562e643eb88c9081a272c2d584d3146a20cc57480e709862cdc4d98b47040a0a5c0b28b5316aa248456b86a314222c3c24d40718fb61f4c3ea85d7079a1dfc35587470a0a163c2ed80630c7e1b4c303865d12f60c3402c80710bf2181433585b481730e0447d8afd0ae6103a03ac58f009e0a841c0838f0c620eb4272813e80e71f3c13d82fd0232044c0e282ef0b2201cc0c24065805a000400d87d3012e163c11487db0f960e1438b86c900b3175c27989d6805b08a43ed809700122efc3d587ad00361f4c000858f17321f5c5b187d9174e12ec01682190faa1aac02c839700ca1f541e687db0efe1aac2d087470a0a163c470823b0c7e26044bd848508a60d3c21880750891019604d89cb016615e44cd822d038101663ea83cd04521f6c3bf86ab012e16843e987470a0a163c3e58059070a11e400c8064816727744a485ab16860fd413c87e505fe2cbc3ea87d30a762bd41148ae114ae1bec4ae887b006a134c31c87dd041a06f419883fb11de2d4c5aa892109821a8c5088b0f03d9026e3ea83cd0efe1aac2d087470a0a163c1c2847900c9022e100842a80eb0dac143406589e626042298477087210c43b182cb089100b63eb87d909762e9c1148097177e006c3e9853b15ea2e645b18ae112921f3c10c87d5165e00b410c87d5079a08a43ed877f0d562cbc3eb87d909762e9c04b8009177e006c3e980010e8e14ec57a85050b1e2e645b18ae10d1218fc2ee826513d201641cb89dd04f208dc020886710f600d403a857900c901d652b87dd041a037c59b80e706960f0c2d589810896272a016cb43003200b44ee8279012208dc0208a5710ce1f744ae887b041a00d419881bd07f623bc5a98b551242092c0b0834b071a047a032c40d0bdd01663ea82290fb618fc3bf80970f96065423c814c805b006c3e9853b15ea2b8404b801913ba010413c823710ce21ec3e787d90fae12ec5d3800117322d8c11489c90b560192004c009012e00b2004c94907ea002413c87e505fe025c00d87d300021d1c29d8af504521f6c282858f17321f5c5b18ae10fb22e9c25d827b00b20bf40458b4304de026c3e7844d0b42219c54484ef10f608643ea8b2f01621aac3bf83cd006a270c59f895d177e0bbc03a80b30faa1f3c1f88645136e065a059c509090a114c263843100a20e3c1af80b90ec221fc1fd88ef041a02d42d9821114fe25ba03ac7d5079a1dfc355850500f201d42c883e1130225e41f8881881371f5c10c87d5079a1f6c3bf87d30e8e14142c780910c6e0fc42848153013502c63ea83cd0efe141431b838b07e21214284409b8a4e0d3c11686ec8123044c215820110a9022e1148097013601641fa800904f21f9417f89dd0002006c3e9853b15ea08a4570808b139616ac04887d90fae016417e827b012e006c3e98001045204644e18113167e02c4112859081631f6c28287d50d561dfc1e68a430c7e2ccc51e876f0cd22cb2048ca570df6257443d84d30c721f7452f83ab0122285c0a1409b8f9e02c2048cae115ea297c3eb87d909762e9c3e9853b17322d8c5748aff04321f545978689177e066a045c0590fb2025c00d87d300021d1c11487db0a0a163c23c856901160f3c0ea824d0432169423c83850b1e1f54355877f079a18fc1f68a3d13020d3414384390e6612aa045c38504e61f5c17e858f023206cc0e28113036206e4099808b0faa1aac3bf83cd0a01022e16382690f4e079202cc05900361f4c29d8af515c225241fa800904f21f9417f80010f9613744ee89c90b562b7c31c886710f608a43ed809712ba11e40ca87d70fb209ec25d8ba70b1e2e645b1808b00b2006c3e9853b15ea2b841fa800904f21f9417f80010f9613744ee89c90b562b7c31c886710f608a43ed80970a0a1f5c3ec84bb174e1d1c2c78b9916c6019445b83f104321f54355877f079a123a045c7cf145602d440085a110ae28d452f8bbf0756049c060877b079a1d0419a896d083222cc1554065867e01dc13787cb09ba1f4c29d8af50fb62b842368a5f07560244049886b06fa178c045821900ca0ee43ea87530d561dfc1e6822d0cc102463e584dd14ae0d2c5df81bc80b3000411487db0f96025c02c819508f2073a02cc2290fb6025c0ca858f07e2086420d4009812e006c3e980010e8e08a43ed85050fae) (q (ReplayFast.packedGroup 6 0x26cc14e837502ca0e1c50b88d70d6e25b42468a7f03f617d414781e50085013600487d30a762bd452c8ae107ea00cc03382530fca0bfc37d887b089a1f7452f83ab17321f5c4e48bbf0fb22e9c25d8b63004a0132033c7db0d921dfc1e686ab0fa2000408c808d104605bc0b887d705fa01dc049826f0fde0a6416a864703ca25fc2cd83dd00ce010c203841f149d02363e88119177e00cc3ed86c90efe0f3452c800102ea1f3c04684590f361f5c17e8b6301262c042a5854d01661f3c3ed86c90efe1f44019808d14b204643eb8b99000205d43cd8459079a024c580854b16c600243e9853b15ea2b8440083f514560c2c37d887b142e10b422687dd14be0eac17e8bbf12ce0e5c0fd827907a6287c4ae84e106d22ba407384bf070e130c4d58116816703640598b3e81b32e9400487d30a762bd457087cf10020fd4515830b0df621ec50b842d089a1f7452f83ab17321f5c3ed879b0efe0f34000817514e212744e58343143e138457480e7097e06f41f4836d00622cbc3b5865302b902ce3238404811b00243e9853b15ea296457087cf10020fd4515830b0df621ec5df87d9174e285c216844d0fba297c1d587d717320e5c25d8279143e13845b181bc80cf09bc32381e5038100ce00087d100ce05c40b786c90d5602343e5859902ea1f6c3bf83cd119202543e680090fa600cc19a81250fae1fbc24f83110fb2018c3a686510b7e29ec04ec41f10d5019e00487d3000205d43ed86c90efe0f3404687cb119202543e687d10d5600cc1c28599066a235c21d832b142e04945df853b15ea2964570894907ea277c03387e505fe1bec43d895d139216ac13e86390fba297c1d587d70f9e28ac270880104762ba407385e1042a025c3ec8ba501322cfc32885bf14f61f844e0841f015a2ce45b1826f0ff6090c1bf409980121f4c30183cd0d5600040ba861314e228fc27f40978fae140c2538a70811b1b2401987d1000205d404686c90fb600cc000817504761f3452081fb0bc21f44085877f079a1aac00487d3000205d40e3809312820d84295880b0f7a29c44b88621055201ca046c7cf104605bc0b887cd0fa2042c3f78a4100c61f640ab8967013204c416a4073868a2232019c7cd0fa20004019816f044e0044484404d89c206f2019c0090fa614ec57a8a5915c225241fa87cd13be019c3f282ff0df621ec22687dd14be0eac3e7880114561f6c364877f079a1f440008175173201cc5cc87d7009a1f443e6812500121f4c29d8af514b22b841fa89df00ce1f9417f86fb10f611343ee8a5f07561f3c3ed86c90efe0f34355800102ea0bf45b18bbf072e2e9404981c704de250450b89951016287c07184e1037a04e41098033080d01ce3e589c91192166419a85ab12ba02540e3827d16c6138450b892704de2ba407384bf177e00cc26189ab031226cc123829c809b1f3c3e687db0d921dfc1e686ab0fa200243e9800102ea1f6402687cd0fb20d92026c7cb0fae09ec2818789124e129c50c40258686242a004c2290d92002401287d70206009400087d100e500ae1138908804b1f6c00487cf004a0274138804c804b00243ed800102ea1f3c364802b0476178404687cd0f3a06643bf863f0fa21f2c2cc88c9070a0f3435581f908d2177432e892d0b7207ac3ec84590e2e009404b83d511b6069c10184cc812f1f6c00081750f9e1b24015823b0bc202343e680090f960e142cc87d10f3a06641e6863f0efe1aac46484690bba24b40f587d908b22e944a489c906860fd43f2844d14b21f74570895d13ba16ac13e84e1165e09645b18ae9140a0bfc4338751088613745df8a2b012a14f407b87e10fbe1d2c3fe8aab048608f2046c8c30fa100ae36480090f9609d4570894907ea27241a187e505fe11344338a590fba1d443e88bbf14561f3c3ed877f119202544ae8599070a0f34355800102ea07e432389650f9a277426e85ab0fae09f42708ae9140a110c25f802b0f3610145b1870911662cbc2ee89fb0af60fa4367892f087e0b32015c0010fa207e43eb87d907ce01ac458400980121f5c46f862880131b24004802b0fae25940fc87cd04d6058a004c2290d921f6c3bf81f90056006414f858f079a1aac00487d7008e08b404688ff0ae615b454183af0085023601587db0fae004c11686c90b1e1aac4cd821b0381002636487db0efe07e4046802b00321f3414f86ab000205d43e785a10fae002413587d9088a25d42c080918efe163c1e6840d1532142c2428978811b1b2401582290fb61dfc3eb88cd00be06a42f087cf0fb213d2015c0010fa200ac039c82302de023c2154065883a0ac2016c27101261832015c2290d9200040ba802b0fb21f443e787db0f361dfc420851880571f441b787d680372d0c10588ee80131f4413687cf009a0232000c09704521f6c5b187d71732141400d87d3000200243d687ab177e00b43a4806505fa08643ea86ab0efe01c41378993003201cc04d879b0b4211644e580b900ea00ac11487db012e006c3e98001001200b410c80730f36168422c874900e200643ea86ab017201d403287d70efe1d1c2c0858f0b420bf413d802f040227840488a9909122614215402b974a03ac01585a10aee122c457402b8166268c3e2802b00aa204418040758faa0f343bf86ab0e92141422287e910c2142c2e88a090ec6) (ReplayFast.packedGroup 6 0x163c00088b904fe021403787db0fae000403981790f9a043c0bb40858f960e1444e84f3128a02344f68a190bca021203aca0700df008c02780250b1e00243e9879904321f5420d829f0bae0fc4114860709a9008e039804f004a00243e9853b15ea000457083f50fb22efc03a81730512295c50b842d08421bec43d809900de1f344ee8279143e0a2c084809d0046000403a8073117200e63eb88df00b9008e3e589c909ba16ac5b18023007102763ea83cd0d56163c0ba832702962654528815502d6038c30e8903054501be000807300ea0094027809911721f5c3ec82890b1e0c44037839713aa106c1f8815a8133087403ac7d9009e00942c780090fa600040ba87db00ea1d1c10c87d50296106c35583cd0efe1f5c1c083f1080e2604152848502b60e5c4ca834f068e16142b68430812305bc0b8859080eb013c01287db0fb2163c3e682190faa106c31f87d707e216b41cb85b900ea1f2a046c1fb12c222744a289ec80e708a40394075914a056a039c7cf009e00942c7800102ea1f6c10c87d50d560f3411d829f11c21dfc4c0834f0f5d013e114802500321f3402787cb08f20e140ca80090fa61d1c2c7800102ea1f6c10c87d50d560f343bf84f3130210e438e8923045a142a027c229009d019e21a8460809f013c030c7db004a163c000817504321f541e6877f06c1013e01280190f9a00243e987db011a0864030806700ea14ec57a83f504f21f9417f8ae114ae1bec43d8b2f006a1f542eb8b6313ba0004027809507e20c34456871700e6272c1088a2d046e16ac51a87dd1066297c57480e7097e2efc1f4404f92ba002401280190f9a1f6c033808d04321f5c3ea86ab165e2d8c52b858f000205d441b882f0f5a1eac5df804f0121018600487d3004a1f6c000808d04321f5c3ea82fd0bae026418683e100c220442054099801200943ed8067003208643e687d709762cbc3ea8b6314ae163c5df895d012101ce0bf80728123026406040758faa1aac3e680090fa61d2401287470f9e168422c879b016202e403a408d974e1f6400487d30a762bd44a483f5004a006413c87e505fe2b840338a570df621ec3ed8b6313ba2d0c04682190faa2cbc01a87d7173212ec137809d000200243e980250fb21f5c3ea877f079a00643e687470b4202c405380250faa1aac00487d30e8e163c0008175012a0242053c09907e215cc0c0850900a2114c26388110ffd027611b87dd041a0cc44ae8bbf037a0fec47789210ec2092c0b0848d05b502663ea86ab004a00243e987470b1e00040ba809181222642046cba70fb200243e9853b15ea0fd4012801904f21f9417f8ae100ce295c37d887b0fb61f345b187470f9e11342d087dd177e297c1d5821901621f5c5cc809b097606f410884e080cf1f6c033808d004a00643e680090fa6019c000819f034a1f6c3a380730aee121409486c8811b1f3c0008025034606742c787d705fa0234000816f02e21fbc01281a506ad02363ea83cd13c223cc2bc818a80e71f3422c85a10e9209bc26380511359019e012800103461f6403987d9004a00040d1804d00ce00243e9853b15ea2b841fa8025003209e43f282ff089a219c43d8ba7177e00043ed8b430b1e05d404683e1142e287c05a8a5f07562d8c10c87d5165e0f343bf880b014e077a046c0250fb200040d18033011501ce3e7806782de05c43f78032809b07ec019402584521f4400080250d921f6c026877f079a05d403387cb1192166419a88d7087602544ca809d0d560d1436e406780021f44012817102de1b2402681750232240c03380010fa20094481811902e205bc20540678fb2018c3f7874c8067240c4b34025809a00cc3ed86c90efe0f3435587d100121f4c00081750f9e019c3a4808d0f9616640f080250236049442f8072804b02343e585990d921f3c000817500121f4c3ed8033009a1e740cc8067119202540f08a1715c22bd452c894907ea094c3f2844d0fba297c4e484dd0efe00942708ae901ce085429d880114560c2c37d887b07562d8c1c2895d0fae08ec36984590bc22efc34483cd0d561f4404c81fb12c22cfc16182d30a2a194429e84b10b7e14841ff826f01921f8425e8845016e27745978243015a2cdc47787c106e10236364800102ea013403387d700661f3c22c80090fa61d242ed823b0bc21f6c3ce877f079a1aac3e8811905fa2cfc04983d11602152c1a288dc80cf00243e9853b15ea296457087cf10020fd4515830b0df621ec0008175009a00cc3ed879d03321b2411d85e1177e1a243e887d9174e019c5d387d900121f4c29d8af514b22b843e7880107ea28ac18586fb10f601343648bbf0d122d8c50b842d089a1f7452f83ab0fae2e6425d839704f2287c2708ae901ce085406f8b370a0d019e3e589c904a616643eb8b990fca113425d87dd14be0eac5b1802509c22ba4073821501be2ce40b28387142e078404b8348809b00cc3ed86c90efe0f3435587d1000205d403387cb070a23242cc8095009a05bc0b8807711ae10ec195826f10d61fbc245864703ca1774064404d80121f4c29d8af514b22b844a483f50066019c12987e505fe1bec43d86c90f9623244ae8b990b320f3419a89c9177e1f6c3bf86ab0fa200040ba87cf1456113440087dd14be0eac026871716c609bc01284e115d2039c25f84c31356)))) (q (q (ReplayFast.packedGroup 6 0xc63e68213006224ec05e84d903922a52057c42f1472024e50b8610808b01143e78027024a022410f809280ff26ac0694045904a009c05780890fae08a43ed804509fa08643ea877f04f60a0c013812516c6285c493807f012706bc16a81710fde023e055895680ff009c03f80fc808b009c0578093024a1f5c0228027011206d45b185571732285c11487db09fa08643ea877f124e039c0fd8b3f12ae095c24f893905f20c5c4e4824905ba023c05582d481cf009c07380fd8e5a2722073cb630fae155c3e9808904521f6c27e82190faa1dfc092802700fe06bc16a821f02e206ec3f789570af6098c50c40af8e5a1f2a047caf50fa614ec570802714b210bc21086fb10f610b45d2880104322cbc1148a2b089a1f7410680ed1356034c4d98a8f159e023c492407f8fae155c57a87d30a762b840138a59085e108437d887b085a2e943ec80891732200410c8b2f0faa08a4515844d0fba083452f895d00fe02bc109861114aa2494059c071159e26ac06989b3012f2a3c4f2833880572e943ec80310ec200aa049c7d70aae0e5c3e58219004e08a43ed87d50efe13f449387d3024a1b340dd8096811f257452a80af0c2101ce1c183ac805723bc059400f8432003a00cc56f1039003e11487d5000207c404988b30fb6003403780010fe21b04031400d8432003c00c800c801f1f5411487db00de1f343eb802b0f36003428885a1001e039c3e586910c8e0fcc1f886070efe016a006c02b0fa208a43ed87d500de1e6c3bf84fd000200343e981e904521f6c4598072805700343e987cf0fae00ac11487d501ce040a015c00d0fa61f44047802a81cf003406487d2805700ac13b40d3914e0d5409040cf8c8a190c53740c980262044214800080c326cc5678060816722440594059806a2d1c47789ab0b8e16ec010c1410041003610c800d01921f2c3e880190f9a08a43ed806f0e2e16643ea806f070a0162064c219001d02ce04d89b300f7049c2314021814e00845d2806d89761f5a007c7d500da1f3400782290fb61dfc27e806f0f36049400081f100e71fc428c400f80da1f3400c800f0f9d01b611487db0faa1dfc1e6800d0f961664037800103e21e4c323809311661ab42ee86c10fe2252c53e876b01ce21ac44d4061968e171c2de80a6807702cc56783b1070d003600686c880430e4c090400d84521f6c091800d0fae13f4037879b0efe0f3410c80210fa2012c00c858f00f5008600081f106061f6c08c86470e9a1daa006c2290fb6048c01087d700260004175877f079a086401d800d085500ee3e8804b019d00863e780010fae008400c88e9021a1b5c48487d080431f5c11487db02461dfc1e680d30fae09bc3e780770246024c24582290fb6000418181f102321d34513877f0c8e1dac1a08219079a024c41c85dd10120a0c5978a5b12d21f3c0e28a17145a09e430883f5085a0a2c3e68b630856008401d894306c214ac44f850b17321034030857914b2241c03987dd00da032443540d38fa2012c10c80cf8b1e141403dc7af0a5620442c7800103e20f34181806f05d20a641418831085608b441c81f30a3a142c2b6857300c217a2036cba504f227743e687cf00ee08a43ed877f079a00041818b4300de272c18285ab01a6033c0b488330fee05b412a89c711de03f44d589b300f6229c036815f04260482053cac9112a026c23182c1014e2e6448c412380de04b411487db0efe048a096c18b0fa1049e07c82c082471f6c0378a270c8e1c2a090c09b013a0cb208fc5350045045e447809c81b3116406c4113936603e6453809c80f701ec07c411188b60bd2087c88105e9042e056888082130bb44d440eb91de0c745a98b5512422d1c3518a11029e2b3a073c1590552032206fca170841023e0e2808e81b3153446e85d105a10306515861081731d541b1408d85ae2b3a038c071145e0232007c7d1001e00ac3e8800f144a048421540b589da1a7c4f440b395ea063a00ec01d08ae26ea058c23109ca0a1a025c505009502b617987b30e6d029e5dc87b8813b2edc3dc409b977e0b7a04cc3ab0661023643e8330806b00d41984085875621fa038c87d1105004656f8638801301c4004400f801e004203ac2c9029101ce2a2814880df08a4004406185362ab2011c30d1615002600487db00461f6400081f104321f5403787d704f627d403080010fb21f5c13d81f110aa1e34215406f8fb200043e687d70879002603787db00461f6400087d7001201cc0f882fb04f611ec10c806080e71f5c3e887d900021f540f882fb12ce04bc09685c880df1f443ec8969000101863e585990efe18fc35582b904122a8c00086090b59013e29b8990804b135c26d868c8047009452b87d104322cbc364802316862e9c3ec800112920fd43eb8b99097600645b189dd04f225745df84410fa62bd403087d900021f5c01180250fb607c413d87d10b0611043e98505003208642d0804f0716026c3e54061945a08dc1fc80610fba1f2c4e4814909ba16ac01a834b04aa2cec0eb833109360fec2468b0f042d01860f8804f8606259c40840258fb200043eb81f105f622cc4b340238f9a0064004c7d10f9a1f6400087d70622049413d83f6800308a40308009004a013c011800100ea08a40384001809e01d43eb802500121f4c3ea829f0d5601bc3ed87cd00e6) (q (ReplayFast.packedGroup 6 0x2d8c096877b0525007e3ed804d00421f644b48119036e1f4c00c8089008a1f3410c87d50fae0bf44e1827b12720a6459f82ef040201cc3018687003e1f4c3e6847910be1aac47b401f807e0744355801e80e700843ec87d704f624e4100811905fa0bbc4b48b3f05321f6c10c87d50efe006402684f7008a1f3404481b703561f4c2a6868701221f541e587db0efe16341f6807301960e4421c8495092e12644bc860f143625ec31782ac812300fc0e8858f0e8e16b42ad844912f20bdc36f40738b1a284c24a80ca809b08a43e980210fb225a429d8af514b22b8402289dd0032200404488791456002c37d887b077e05d408c87cd036e06ac02689cb0fae285c22d844d0fba01cc480850d015e29545b1812c80e7086459780210fb225a452c808910f201144ee87d7009a285c22d844d0fba1f543ed89cb003220045158ba700e62d0c5b1895d006d01fe35284ec806f1f4c29d820d15c22bd452f89dd00161bec43d80990f9a0bcc578861101d629544d989250b7a029c0308acf16a62d544908b470d46284456c803680e709ec010811905fa2cfc3e980450f9a270c04483bf02ea21e400c81b703561e740cc8072809b022401083bf02ea006408c80450f9a06dc0d587d304321f54026843f0a9624cc248852e809b00843ec8119009a1f6c10c87d50efe1f4c01087d912d214ec57a8a5915c201144ee80191002022443c8a2b00161bec43d83bf02ea2e9c08c87cd036e06ac3eb89c304f612ec50b892708b62d8c22687dd14be01cc5cc80fd14aa184413c40738fa6180c3108b2d071e04bc120823f024a21da038c92500c31f4c29d89c7041a23bc030403781ea28bc2e3402184521f2c3e98019008a1f343ed84fd0042168423c803702021e6c22c8749072a23ec2d7843100a2136c1378219130e1f543f48861019e1dfc2eb83ed0a9e286c53787e7078a219201bc7cb003201143e98021045e1f3423c89dd139210bc26e8a39021e220457a880101121f645b188b312be2b8429d82190faa2cbc192886710f625740388533041a01cc45980450f9a1f2c00c87d30fb608643ea877f004208bc23c898d0c7e178401b832080e72d0c01a80730ec200dc362407391de26cc03f40378f961f3401b885e80e327744e48af1085e1f343e584dd1472015e50b82ec806f25c4093402180321f6c27e804513ba272421787cd0f96137451c810f15ea1f4c0448a5900e61f741648149006e1e6c22c895d15e2022c59d8b6311660ecc4af821915c21f54597853b124a1dfc0388acf1732039c4d580210112089c16a886b063602841008792804328ac02b87cb0faa2e6459789dd139225745788a590f9a13744008689151e26cc01085c70f8205941c3829280af2d0c5a380571366008407a8292811f04843ea40378f961f643eb88b304f600dc52c804513ba27243e684dd00e61f7410c8b6315ea2b8452f87d30a7612ec5d3842f1472043c164814912ba022c49280b31731022e4ee89c915e2296421787cd0f96137451c810880e710bc51c804391020c9201bc1f11369006611480190f9e017c3eb4019811e1f6c3e78089008a1f343e982190faa1dfc00c8073036e04641378077044e20ec245890907ba00dc11686ab031615942b785770bd20e641e289ff0086038c24a84eb027901ce04787db04321f5400c87d30bae01143e787cd0f961c5c0e2826f00ee29141cd40198f9e02243ec81430f9e00643ec87d3104a14ec5708af5008a27740208a2d01121f343e589c909ba10bc51c823710ce21ec3eb8b99038a09bc03b8a4712ba0df443580c31276034c57880e90c2a0c1c52f88b1142e2b6404587d904e614ec570896705f206443bd8b63024500663ed82190faa1dfc3e9808f0a0a1f3c04480450c7e01cc3cc80630e1600643eb85e10af215dc0a081b7023202420a0c7cd0e921f543bf87cb032a216c1bb814080e708643ed87cf01121f640398143836e04643eb827b0123024441d41418752181a039c7cf0fb21f4c04780730402071403b8a47085501ce3ea863f0efe099402287cd032a180c3e5808910d609bc03b80c504c2122c2be84d900e503d62e383a116a603d45aa408f8f9e0224459808f03fe080418d408f81121f3c45982d5011d03d612587bf0d3a03d209fc9010205005602b8159002902365a188ef063a24841258b4702c2023203fc07f0fb102ce5978ad30faa02ca03fcba700fd00ae3ec80450f9a11643a481b7023225640d580e70a9a1b6c1c7802a82731f2c4e4837a826f01a43f54133945a1f3c4ee87cb1392034c578847e80772b3c22b803a802b2d0c59787d511de0c7400a8ad68263060c3da40e98fb218ec13d870701d20afa097c67b0ca9005e3ec87cd12421fdc3b08323002e0e3c2188a1301e61c1a096cb990fb212ec5d38ae1134206a407e4057965e09644928b2f0faa23bc18e80570ec1049e3e5838309b2239c09387ca8213285c084407f8fae2e6425d807e81fb2b843e98af50a76249407e412787061292092c2cf11c9048e3ec8ba7008e12ec07e8af51249048627e877f124d04363e6839d161a1d82081c91510a627a207ecb430bce026403f89b300360c745978ad081031f3c02287cd08b202040d5839508a20b941c788f681cf152c0dd8958803b2b3c00e80b881a70bcc4ee87cd0f96272426e8af11581) (ReplayFast.packedGroup 6 0x4fc3ea403b81ae035401d400b800a0034005409b801a09e204bc0970452026a05ec2330c9a1f6a05ac14b0fb500de100803680fb001403e40b3800a0f3c3ed40af800a2a62056c5ad0fb5029e00288ba8143278c004409987760eda04bc46304520b0200fc01f0fb5012e02587da80cf019c3ed402f805e1f6a048c4450fb5023e24087da8117263c3ed407d80fa1f6a044c5090fb5021e4c987da810b12843ed408187da1f6a03fc5d70fb501ee4f087da80e729243ed40718f8e1f6a037c7170fb501b639a87da80d715fc3ed40698f1e1f6a030c6d10fb5017e32387da80bb1e543ed40578f561f6a029c7ad0fb5013e43887da809b1b4c3ed40498faa16fc37083a30d4a1992022c20304a100f638887cc807703ec06e8a0a807307240244037823a021c4a640218fa614ec57a8ae11686297c0428099041608d2007c021001e1a6c276400f804202d2002c005001d00a6307825b0c1500360068008803f0d043cd87d9003e1f4c0ed822b061e07e4212879f137e213c1738069005210aa00fc79b00de00143cd806f003e00343e6402d95ea2b8443d807080431a5434b89e8803f08643cd806f0a76285c00689dd0222295c3ce801f03b21f442d0807d012a257c57086fb045e11e43af875900422bd443d87ab0b1a2d8c22d880104522d0c5d3879710de1f5459787d7002e2574056828b0fba01844928a550c22013c51540218f3601bc4af800d0fb221bc1a081db043209b418781f90faa098449387d704f609ac44c8803004203cc30c861b0db5007e10c87d70fa2007c24284870faa25e43bf87cb0f361f6443782fd04f629942d683cd0b1e07442dc852b023e00fa00fca5710de285c3cd806f001a00ec3ee87d10b4212b44e5842f16c62774088853b100208a43ce8b43174e1e5c3c882190faa2cbc01681f903e22bd457086fb10f600e41068035006e26cc2de8891003e2e6201dc9dd08b60a2c13c40398f361f64036403793ba23bc04b8a4b073a2b3c2768431124a28e429c80c114a900ce10c8b2f0106095412c803192b62b82016c7cb0f361f64013c8110065003600280270fa1002600482190faa08a43ed86470efe00b4037800d0fb61e641f883f30c0e016a004c02d001a01bc01b87db0d921f5c31f80010f3214143bf8405100a00c410c80090f9900de00081f10072088c3ea83cd0b1e28dc3e54031845201bc00687db000207a413a802d0b1e141410c87d50c7e1dfc1e680630fae178436986d112ca1fc40648739061a1f3400787cb153215fc4c981c9079214ac11382410a3a1b54418806b026d00b600787d08017295c4ae8132800f00143e880270f9a11c420b839d001616242a984cb1402001a015c7cb126a1c6c34d8024803b277409c87cc803728b457a86111066249400e803b0aba2b6200ac01b0029007e04d807a802b24945a1801480331f5403f810280171f343b083230fe5001631a801f000a08643ea800b003213f43cd8841045a1dfc2d8401f8c6a01143e687cb0032002c00f87d70a96001410c87d508b207e404484fd0f361dfc0dd802b08f2260c4ac402b80561b1c459402b8f96007c00c800b0f3613f400280450dd21d5c0e480510e4200b407b401f8c6a08a400f4021824e23e200fc7cb000a08643ea877f03f208b400c800b0f3613f413680450f9a116404487d711661b1c130805f003e16843e3809107da286c3f482e5099e23ec2a7892d0e361a54372401f808a00140fc87cd001608643ea822d003213f43cd87d711661b1c22c87cb011209b43bf876b0fe2023c018847513ba27242178567110213744ae8af10022200402b853315c2022c4d08a5900be28ac08782c90ea20f9c5d28b99142e2b641c38b630eaa02ca005c00503f21f64187828d0fae127c45840058c6a09bc01081190fae0bf414c8019000a152c02287cd003e116404481b7035613f43cd893102fa10dc10c89870d0e1f540488052800b18d411480450f9a006427e8089004206dc08c87d705fa0a6402e82010d0e007c0fd88250f3606ac22c82e512ea1544026826f0fa61d2403986c9001600143bf80190042046402287cd011206dc0d584fd003e25d42a4879b08b20b943e987490db60fb438b808108f20e444bc86a50bd6286c3984005812223ec45784cf10c20364028803d000a02f41dc848301c2274c083400b811200643e9801f008a1f343eb882509fa013402e81fb004204640db81ab05fa0a6410086870f3609bc03986c9173208645978b630efe2e9429d8af515c227744008a2b0016257408582f3064a219c43d8b4314b21f7450b8a5f041a00dc04c89cb135600aa048c577090a121c094407389fa1bac03c87d312ea1ef43cd82fd0e92116413d82ef056e0ad415788350faa08b4215877f132e1dac0e886ff0dee0f44063886080bb006400f879b09fa00843eb82fd0232017410c874d0a49013600c801f0f3613f401081190fae0bf414c80450f9a1f4c3a48459011206dc0d585db050a0ba459f820107a21a1c2a389750dd60b9428a80d114f215242e783590c0e1acc35a86770e3e109c37087730ed61eac0bd401f8452006402687d300421f644b4853b15c2046402287cd011206dc57a880113ba007c480822f139610bc51c8881021e1f5c17e827b12720a64100895d064a1a1c578886714562d1402b887b0a66))) (q (ReplayFast.packedGroup 6 0x33a011c00d0f9a00143e8807104321f545848001000e23fc3e9807f0e46099442c83cb12f609bc0438337105a08ac15982b70eb607ec3f7852b02560f842b18098803700143e887d511fe015c0298b090e4618bc3018555079625ec40b85890a55003e3ea800d0f9a27c44f98901001e139c4bd83cb13d2180c0248aba802b00143e882190faa2c243918015079625ec19b858f0a55005610c87d5161200bc1e2897b04321f4c01187d704321f541e280050fa22c2400080070012020c47f805314ae00344ee87cd00f20b4c00a800104f60bf410c83df000a1f443e9800d0f9a1d2408d847908f61fbc2c98028802b257401c8051002a07242d080bb06960314578801b139500e600287d10fa600343e687490c3e19ac1d285130d720f641eb85a1115d008e3ea80ff020a00143e8807f0e46008a017c7d304321f5403f8b09000a295c3e8802f009a032c233834a805f1f4c10c87d500fe00343e6800513ae1f4200dc6ab0e7d005600287d10e46163c23740078e0a1bfc02d400184321f5458480050fa21c8c5b18a57001a27743e687d30fb22e943a4807f0002006c47f805300ae001c08d84790ad6160c45685730ac2272c1ef83c511b210bc4bd8167001e28e40878ae70fba01d401c87d717320bf40178b3f0fde0db42c9802904322cbc1068675002900e600689dd000a1f443e6800708f2272c21787d904321f5400d88ff00a6015c58487d300fe22b41e2897b001e28e40878a5715ce1f74000858315c21bec391857311b2059c1ef856b023600240418749174a2d8c597853b00c6016c2338b430f9e09bc06b80d907ae00e43eb834b07b61fbc17e80db005a1aec0518a4b073a144c02a8781071e2b5a01cc2e9120500a600480a3001a27744e5842f0f9a00143e887d511fe014c02b8b09078a25ec0078a3902ce020c52b895d15e20d2c22c80ad013e09bc2df808b153601440674007800a1f443ec82190faa006c00080090fa600343e68749174a2c243918b63165e295c29d89dd15ea00a400387d90fae0bf402680010fa600de59f896107be009611387a8800f1f6400287d104321f5400d88ff00ae014c0038005001a08643ea804d0fa601fc58487d10f9a03444eb4007801a27744ae82f3021e042c3ec8b990fae013400287d104321f5400d80010012020c3e9807f0f9a1d245d28b63165e295c29d8af51686278c1378227010e2b8437d887b004a1f4c29d8af5000a295c00689dd12ba0bcc0878ae10df621ec5a18b990fae1f4410c87d511fe015c02987cd0e922c24597885906da00dc1e2897b001e1a8434c869d019a08dc3ee820d004200544d58891018600344ae82f3000a295c4ee80090f9e0d2c0038af113961aac1c286e6806f1f4c002800d009a08643ea807f01a900965a989c7135600942d08a6f115e23ec1ef80510f52022c01b8807017e0ed43e280db1122025c04e88a7136623bc10687dd089a060409840259732086459787d30a762bd40028a57001a2774179810f15c21bec43d89c713561f5c3e887d511fe015c0298b090f9a1f3c11b87dd041a23bc4d988a702be025c04e8bb3176a0db439486f505c60b841f183cb077225ec01c8025086100a6031808f00b6119c1a0804113c609bc0438ae10df621ec06b802903ba174437c8245176a21644ae89e90f660bcc22e87dd041a03641a58015173100a63e9853b15ea001452b800d13ba010457086fb10f608643ea87d10fb209bc47f805700a60024041807f0f9a1d245d28b09165e25743d982f308ba1f74010820d07a22e644d580dd0fae01b4046834b136622a4453802881bb0864597820d0fa614ec57a887b168600343e687490faa002401680150e1e001a06cc0050fa21f5447f805700fe2c24036c0cb078a25ec4ae807f000a1f4400689dd0f9a032c578810513961aac186838500fa1cfc373859f074e01b2014c7c502be00a206bc811167e240a068c00d0f9a1f4c3a485db07a208643ea80050fa204ec1d4866d0d021a14507851a819b00143e8800d0f9a1684595401b8432017c3ea4001801208643ea80050fa21f6439185e100c6278c00687cd010609bc5a187d30e922e945848b63045a08ac0c5805b08ce014c02b801b020a03fc1e2897b12ba0004028803710521f5a000c0d1089e1c0c30f83a50a261ae41ec8001004a035c0aa83d711b215cc06640d7800a1f4c10c87d50fb201fc58487d10e460ef40b3802280371f643e982190faa01fc00d80050fa200343e680670fae061c1db401b965e001452b800d13ba1f4413c82370fba08343e688ad0a762bd457080410df621ec39185e100c62d0c3a48b630196035c22a8b99021a016450b801a81af001400687d301ab1f444eb87cc819b15b42f4400184321f543e9800d0f9a1d240b581a10bba0de42df80cd0c0217fc00040d1800a1f4402b80530fb21c8c10c87d500c62d0c3e9800d0f9a1d245d28373019e00960028a57001a0bcc3d9845d0fba1f3410c87d5001e2b844ee80410df62cbc3e9853b073a0094078802c819f00143e8800d099215ac26640cb92ba00143e8800d13ba1f3457889cb00de275a063cb990fae1f645d384bb018d03264e485aa8187045c04b401595ea2b8401080151356030a063c891018d030e44880c2818f03e404b40c38226025a014c09d012d000601480008183) (q (ReplayFast.packedGroup 6 0x964007801f0fb20c3c13588030022005c00acb430029009e3e8859508f2009a00fc2290e9207e44b2847900121f3c00f86af10be11642d08395045e09b4172861b0106097436a88f6801708a4005403584520132001c229000500ce114801e806308a4044402f84520202016c22900f500ae1148072805308a40374027845201aa012c22900c1008e1148b08804308a402f401d84521aba00dc2f312c9005e1178761002e1d3c42f4019801a20043e68a5509ba2b0200ac7d90fae2e6422089ab15c207bc06340118f9e13dc2d087cb014e02545a280bd0daa1f3c27b81270332233a005c22d001611e4037858d161202bc233801880172c24391822d0e1600244b289dd00821f3c1158227000a295c0fc8a6904be278c570808304ce06b40438a2d04322cbc136895d00761ecc179845d0fba004450b87d700261f2c005801d002a01f4037803300360c2441480a51041006e5cc87cf16c6013c1248191070e02e402c8b4300c60066030830c8027004c0fb401592ca1f340fc80090392020c0438a69014a1ff2008c2c90ea200c403a400f806a28bc0764007800a295c37d80a115c1000611682190faa0f3400087cb0452001c10c87d5000a1f440408b090e4600343e687d3001e004421c8747011100464bd80050fa21f2c2c6800d0f9a11e40ca87d50cae14c401586a50a15003e10c87d500021f2c00287d1001a1f34004810502a2020c00881c90b421f3c1378077016e03140074011845200143e880010f9600343e6872307e2029a007c0050fa20e6a003c0050fa200343e680530b4a02ca000c229045a00244f180010045000e00287d10e4600343e687cf003e13a2000c2190faa00042df80108003001c000800f0006009c3eb87d304321f5400287d104de000458483bd10b2007c46e800d0f9a1c8c0b3873b00ee20b40ee83cb12f61a7c408876900ae286c004808305fa1f8c00a80ef111a2b6c2ef80510301004610c80ac800f0864597800f16861f5400187610fa614ec0028a5715c200344ee80410df628b45b18007174e0044223809b046e1f740168a550125004610c87d50035000e5cc800116c6001c00787d304321f5400280270fae0bf429d8af514ae2b8400689dd0f9a026c08786fb10f618c41c7800316862cbc008800d13ba010a008c7dd041a00844d580c7136623bc5a98a1d153a004400ac8110456102a008c27b001a1f343e9811501ca1f8c2ef81dd0472078a007c00104321f5458487d3001a1f3413280230c06003c3e980050fa200343a387cc801f003c1ef83a9071e004410c87d51612099400a820110aa1f5a00ac7d3062608643ea8603137e1d6c0fd81ff0f520bbc48240118c4207ec3eb82fd12ce0092007c02304321f543e980050fa22c24132800d0f9a003c2f98961115a004400a89cb0b1a10e400c838309b212ac2fd80ac802300344ee809b1102001452b80110fba0c92008c005001e008c10c87d50fa2001c3918b63002228cc2f080d680331f541de8231073d004610c8b2f0fa614ec57a800514ae2b8400689dd0136043c37d887b0faa1a2410680ed1612099400f805d00d200441a58925159e2a3c4d9833b018d00463ea800d0f9a006435480c0801f008c0078679005d003e3e9800d0f9a00a44268313004608643ea8b0904ca180c34480050fa2001c570872316c62cbc52b853b13ba2bd451987690bc2015c3eb8b9905fa299400782190faa2c2433683cd12f5003e33985b5122a175404d83b7021e22041a986fb10f6003c0b5800d0f9a21343a2874f0faa2c2413280050fa2002400a89cb0706136401e83ad0b3e100c2008064801f00443ee820d01da26ac063800f136500be3e9800d04321f5458482650c061f3433e85b48053008c10c87d5161209943e98603001a1f34310838f0169008e10c80050fa2012c3ea4015801a27742d5400f951e2b3c0848924800f000400287d10fa600343e6800700ce1f5c17e827b001e005401b400f80021f5c13d82fd000a1f4400687cd0122019c0ac82190faa2c24004808311fe1f4c03f826f010e0cfc408896705de080415b82450856036c00780510722022c1db80bf078a093c4bd400f801a1f3422781d303261d2400287d10012033c271892d0145001e0008027000a1f4410c87d51612000400387d3001e059c00687cd0e920f441de801b8b7e02b200ac0050fa21c8c10c87d500c61bdc00687cd089e2c2400388ff00ae014c3e980150faa00143e8800d0f9a0f1409d86810d0a137c5914015800a1f4439182190faa018c2f687d300fe00343e68749115a254450783910256197c1ad862d07de0212007c7d30432000400d80050fa21f545848007165e14ec57a8ae111fe014c02b800f013600544928acf14ae00344ee810f0df621ec440807f0e461f3401787d30432000400287d10faa23fc01487d30432000400d8023001a1f3400287d100e22cbc29d8af515c21f5458488ff00a6015c003800f013600544928acf14ae277408786fb10f622043a48b4304de021c19f8a1705161f74106803916c62cbc3ea816b0ec21d9402c82b3056e20444078b9680730ef41e8802783f6009a017c97b078a032c00887dd041a00bc031804d12a22584095402f84322d545b18b2f168601645cc4029800a1f4402b8053001a1f343a4872300c608c40588701071e) (ReplayFast.packedGroup 4 0x1c22d04321f541e686ab0faa17143c3865c8003000400180050fa1000e10c80030012001c00583f107e60ff40e587cd001e004401487d50019004600180470fad003e00487cb03fa222400487d507fa0fcc1f8800d804600c2005c7d5000600243eb8007039207140e587cd004e1f2c17e802d03f229a405480ab102204d2003c0090006020c0fc8077149e02945344003800a1b2400480010106083c00480010fa209c4041802303f21f3c00687cd0b42000c3e5801d0066008436a85b10bc21d6c189830f007e1f640e887e908b2009401a802b058a22b41db851f008a02ba001c0030012001c3e987d7044e08ac0094003800e1f4c4b289dd12ba006c00187cf14ae28ac0648018800f00343e8800304321f5452b87cf000e1f344ae8a2b01a6000400f81f90fb209ac3eb400790022952001c7d704322cbc3ea895d0f66037c3e88a57000e1f4c57b801b0fca11343ee82c910ea06fc00787d512ca1f34138802100161f3c00e87d5004600cc20280030b1a25943e6847903f22cbc5b187d9061e09ac40189b100221d8400a40078012086459787d512ba1ecc06f87d116c61f3c00e8a5700660034000800700461f344ee8279005e07e413885a108f22204226802103ce1f742028ae110ea))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 0, ReplayFast.get4 done.1 1] = [0x41004002000002000006000000004000800088800000010000080000000, 0x2000002000002000002000000000000000088800000000000000000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x41004002000002000006000000004000800088800000010000080000000, 0x2000002000002000002000000000000000088800000000000000000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 6 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 0
  · exact hg 1
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) ↔ False) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x41004002000002000006000000004000800088800000010000080000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x41004002000002000006000000004000800088800000010000080000000 (by simp)
  refine peel_all [31, 52, 83, 87, 91, 107, 122, 157, 158, 181, 205, 218, 228, 234] 0x41004002000002000006000000004000800088800000010000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 41 ≠ false
    have hv : Q7.OrbitH7.ext p d 41 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j1.mp hpred)

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) ↔ True) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2000002000002000002000000000000000088800000000000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x2000002000002000002000000000000000088800000000000000000000 (by simp)
  refine peel_all [83, 87, 91, 157, 181, 205, 229] 0x2000002000002000002000000000000000088800000000000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 41 ≠ false
    have hv : Q7.OrbitH7.ext p d 41 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 (by simp only [e0, iff_true, iff_false])
