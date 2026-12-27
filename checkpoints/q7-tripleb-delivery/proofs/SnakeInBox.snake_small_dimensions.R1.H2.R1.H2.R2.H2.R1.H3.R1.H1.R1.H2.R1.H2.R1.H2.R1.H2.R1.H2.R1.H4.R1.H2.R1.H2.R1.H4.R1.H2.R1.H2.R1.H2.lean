import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f23646a859)) (.fork (leaf 0xde1ac3382f) (leaf 0x1348b8))) (.fork (.fork (leaf 0x10413f) (leaf 0x1da3345688d)) (.fork (leaf 0x1d22e454889) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f63dc79873)) (.fork (leaf 0x1a626c49883) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x10c15d) (leaf 0xdedb624c)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1e23a473869)) (.fork (leaf 0x1f61ec3585b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xc157b2f4)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x85)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf8dea25a)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1d639c718a3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f63cc758e3)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13e2744d88b) (leaf 0x14685c))) (.fork (.fork (leaf 0xe619431843) (leaf 0xe95cb252)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x13623c45883) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x122894)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1422741081d)) (.fork (leaf 0x15629451883) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x103e003fe)) (leaf 0x1b2354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 4 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 20 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 16 3 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(prev h 23 7 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1021c437851) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xae12423843) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x17a2c45688d) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ae27c4b893) (leaf 0x148689510))) (.fork (.fork (leaf 0x10aa13) (leaf 0xe3dc037e)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1da3ac7186b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xc8589310)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x11620c05803)) (.fork (leaf 0x1c22844f899) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xff5f725e)) (leaf 0x1e234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1d239c638a7)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x12363f272))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xb8569236)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xf0dda256)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e23bc758cf)) (.fork (leaf 0x11318d) (leaf 0x141852))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xd7da8248)) (leaf 0x10f1bd))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xba16c2684b)) (.fork (leaf 0x16e2a4538a3) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x109e0c416)) (leaf 0x1ee3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 14 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 2 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 18 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 11 3 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 25 5 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1fa3746689d)) (.fork (leaf 0xfe1bc2782f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x9611421803) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3542e8570ac1562884502a) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f63cc59873)) (.fork (leaf 0x1aa2d44c895) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xe0dba372)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1021f43d83d) (leaf 0x12d653278))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc4d82302)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x72064)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0xfc5f13e0)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xee1cc33857) (leaf 0x11f637270))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xb4561234)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17a2744d81d) (leaf 0x14785e))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xed5d3254)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19a2744688b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xd45a1246)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x7e0ec1782b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x107607262)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 69, 21] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 13 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 1 2 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 17 4 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 24 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ce39471863)) (.fork (leaf 0x1e61dc39863) (leaf 0x11762744c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1da3ac668cb)) (.fork (leaf 0x16e2d4598a3) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1422644a889) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe6dc6250)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d638c5586b)) (.fork (leaf 0x15224444809) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x121812)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1c22844e899) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x101dfc260)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfe1ec3585b) (leaf 0x126645274))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xbd5732e4)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023f47d8bd)) (.fork (leaf 0x14227c4b88f) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xf4de2258)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2023c4778d1)) (.fork (leaf 0x12223c46889) (leaf 0x142854))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xdbdb035e)) (leaf 0x2023045e8b9))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xea1cc32863)) (.fork (leaf 0x1111a7) (leaf 0x152874))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x10ce12422)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 15 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 19 5 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 12 4 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1c23746a8cd)) (.fork (leaf 0xfe1bc3384f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ea3545a895)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1aa2744a893) (leaf 0x144e82286))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xdfdb836e)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d239c54869)) (.fork (leaf 0x104a07) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc357f23c)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x4f01e)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xd219c31827) (leaf 0xfb5ef25c)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf21dc39857) (leaf 0x1388c0))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xb255d2b8)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x17627c4d893) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xeb5cf252)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xd259d338)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xde19c17827)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x105e04262)) (leaf 0x1ba3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 13 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 5 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 21 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 16 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 24 4 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1d639c728e3)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13683c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1be35c678c7)) (.fork (leaf 0x1da2b45282d) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13225c4a889) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x1288a0)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1de3ac7186b)) (.fork (leaf 0x14624c41803) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xca58d240)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x12222408809)) (.fork (leaf 0x14227c48821) (leaf 0x14c868))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x1005f925e)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1ce31c53867)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x125643274))) (.fork (.fork (leaf 0xa213425845) (leaf 0xba56d236)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f63cc7587b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x12c828)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1de3ac6786f)) (.fork (leaf 0x19e27c4788b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xd9dac248)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0xbe16c2b853)) (.fork (leaf 0x1ce2dc53827) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x10ae0e41a)) (leaf 0x1ee35c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 22 7 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(inc h 2 7 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 25 7 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1c237c6789f)) (.fork (leaf 0x108a0f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1da3ac568ab)) (.fork (leaf 0x15a2ac5282d) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16e27c4c897) (leaf 0x144858))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xe2dbe24e)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1021fc3d86f) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xc6d8623e)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0x2402803004003004)) (.fork (leaf 0x1822844f89d) (leaf 0x160eba296))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12f8ae)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfe1dc33837) (leaf 0x12163b272))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xb6565234)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1ba2844e81d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x10a163) (leaf 0xeedd63aa)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1da3ac6686d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xd5da4346)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ca2d452825) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x108e0a264)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 14 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 1 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(bitC h 48 0 4 (by decide)),(prev h 17 7 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 25 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e61ec39853) (leaf 0x13783e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ee3cc6b8d3)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b22844c889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xe7dc8250)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1d632c5586b)) (.fork (leaf 0x1922a444809) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xce595242)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x13a2540e815)) (.fork (leaf 0x14227448821) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x102dfe3fa)) (leaf 0x1e635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1d239c728c9)) (.fork (leaf 0xf61cc3583b) (leaf 0x13b846))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xbf57723a)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x13e26c4781f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12d8aa)) (leaf 0x1de33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1f63d479873)) (.fork (leaf 0x16224446889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xdcdb2362)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023f44087d)) (.fork (leaf 0x1d22a453889) (leaf 0x153876))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x10de14426)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 15 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 8 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(inc h 4 3 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 12 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xfe1bc3582f) (leaf 0x110619268))) (.fork (.fork (leaf 0x10ca17) (leaf 0x17a2d44e895)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1aa2644a893) (leaf 0x1438d6))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xdf5b736c)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f23a473869)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x11e88c)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x87)) (.fork (leaf 0x17e27c4781f) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xee1a433863) (leaf 0x12e8ac)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e639c718a3)) (.fork (leaf 0xfa1d439865) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xb155b2b4)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1762744d893) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xea5cd252)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x15626c45883) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xd159b244)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xda19416825)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x1318b2)) (leaf 0x1ba35469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 16 5 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x2023846c8d1)) (.fork (leaf 0x1021c428831) (leaf 0x11562326a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ba354668c5)) (.fork (leaf 0x17a2b45288d) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xe45c1380)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1f63b47586b)) (.fork (leaf 0x14622c41803) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x120890)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x14620c11803)) (.fork (leaf 0x1822844f891) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xffdf825e)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ce38c63867)) (.fork (leaf 0x1021e43a839) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x10114b) (leaf 0xb956b236)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xf1ddc256)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1de3ac7386f)) (.fork (leaf 0x19e2444788b) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xd8daa248)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x10a60d418)) (leaf 0x1be35c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 14 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(inc h 2 5 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 18 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 25 6 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x1358ba))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1121ab) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e634c59873)) (.fork (leaf 0x1aa2d44a815) (leaf 0x146685286))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x12789e)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d239464869)) (.fork (leaf 0x1021f42e83d) (leaf 0x13d84a))) (.fork (.fork (leaf 0xc214426849) (leaf 0x11f88e)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x2102202402803004)) (.fork (leaf 0x14227c4e899) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xfcdf23e2)) (leaf 0x1c2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xee1cc2b837) (leaf 0x139842))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xb5563234)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x112a23)) (.fork (leaf 0x1422744681d) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x2c43883906a0c818c21022) (leaf 0xee5d5254)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x19a2744888d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xd55a3246)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x16a2a452825) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x132834)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(bitC h 20 1 2 (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 21 7 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 1 4 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(low h 49 [50, 53, 57, 33, 17, 113] (by decide)),(inc h 17 6 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 25 0 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d6394718c3)) (.fork (leaf 0xf61cc31833) (leaf 0x11862926c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1b235c6a8d3)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1b22644a889) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xce19431843) (leaf 0xe75c7250)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f63ac6586b)) (.fork (leaf 0x15226444809) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xcd593242)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1822844e891) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x1025fd3f8)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e23a4738e5)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x11d80a)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1be27c4d897) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xf5de4258)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1a224447889) (leaf 0x14167b284))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xdc5b1360)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x2023c440871)) (.fork (leaf 0x1622a453889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x10d613424)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 15 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 19 7 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 12 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ba3546689d)) (.fork (leaf 0xde19c2782f) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1d62ec558a3) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f63cc698b3)) (.fork (leaf 0x16a2744c895) (leaf 0x145683286))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xe05b9370)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1021f43d86d) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc3d802fe)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x5a034)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xfbdf025c)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1da39452865)) (.fork (leaf 0xfe1dc39867) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd613425843) (leaf 0xb355f2bc)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x13a26c4a88d) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x12a8a4)) (leaf 0x19a32c6284d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x19a2444688b) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x123816)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x620bc1682b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x106605262)) (leaf 0x1ea3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 21 5 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 24 5 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ce394718c3)) (.fork (leaf 0x1e61d439863) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1da2f45682d) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1722644b889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xe65c5250)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f63bc7586b)) (.fork (leaf 0x18628c41803) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xcb58f240)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x15222414809)) (.fork (leaf 0x1c22844f821) (leaf 0x1646c1580))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x130830)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x125e44274))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xbc5712e0)) (leaf 0x1722dc53837))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x110a1f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x149862))) (.fork (.fork (leaf 0xd219422825) (leaf 0xf3de0258)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x114a27)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xdb5af24a)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xd219c32863)) (.fork (leaf 0x10d1a7) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x10c611266)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 15 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 19 3 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1be35c6789f)) (.fork (leaf 0x1021c43786d) (leaf 0x11462126a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x17a2b45582d) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xe35bf24e)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1021fc3785f) (leaf 0x13065927a))) (.fork (.fork (leaf 0x102151) (leaf 0xc758730c)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x10b133) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x14227c4e821) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xfedf625e)) (leaf 0x1c234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xee19c2b837) (leaf 0x12263d272))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x11b806)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x2023e4748d9)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xd219431825) (leaf 0x12b8a6)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1da394668ad)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13be70280))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x124818)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xde19c27847)) (.fork (leaf 0x10e1a5) (leaf 0x150870))) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0x10960b414)) (leaf 0x1be3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 14 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 5 (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(prev h 25 4 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1e61cc31833) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1de3ac738e3)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xd619431823) (leaf 0x129822)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x13623445883) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xcf597242)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x13e25c0f817)) (.fork (leaf 0x1c22844e821) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x1035ff3fc)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1d239c72869)) (.fork (leaf 0x1f61ec3985b) (leaf 0x128649276))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xc05792f0)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x2023e460881)) (.fork (leaf 0x1be27c4d81f) (leaf 0x14a864))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xf7de825a)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1a228448889) (leaf 0x14267d284))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x12681c)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1d22a452889) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x10e615428)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 8 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(prev h 4 5 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b23544c859)) (.fork (leaf 0x1de1bc35867) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1762b4558a3) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xdf5b724c)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1f61ec3583b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x11e80c)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x7)) (.fork (leaf 0x1be27c4b81f) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xf95eb25a)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e639c718c3)) (.fork (leaf 0xf21d439865) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb0d5a2b2)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x17627c4e89b) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe619431823) (leaf 0xe9dcc252)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x15623c45883) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xd0d9a244)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x14227c1081f)) (.fork (leaf 0x15629c51883) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x131832)) (leaf 0x1b235469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 20 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 16 4 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1021c437831) (leaf 0x114e22442))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1622b44682d) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xe45c124e)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1f63b4758ab)) (.fork (leaf 0x12622c41803) (leaf 0x13e84c))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x120810)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x12620c09803)) (.fork (leaf 0x14227c4c821) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xff5f73ec)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ee39c71867)) (.fork (leaf 0x1021e43a869) (leaf 0x13a844))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0xb8d6a236)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xf15db256)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1de3ac738cf)) (.fork (leaf 0x13e2444788b) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xd85a9248)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x10a60d264)) (leaf 0x1b235c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 14 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(inc h 2 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 18 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 25 6 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ba3344e85d)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x17a2d4568a5)) (.fork (leaf 0x10f1ab) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e638c69873)) (.fork (leaf 0x1aa2d44e895) (leaf 0x145e84506))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x12781e)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f23a472869)) (.fork (leaf 0x1021f43685d) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe214427811) (leaf 0x11f80e)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x73066)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14b866))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xfcdf225c)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xee1cc33837) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xb4d62234)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1422744a81d) (leaf 0x1478de))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xeddd4254)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x19a2b44688b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xd4da2246)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1622b41882d)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x10760740c)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 1 3 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 17 5 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 24 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1e61dc39833) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1de3ac678cb)) (.fork (leaf 0x16e2d459893) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1722644a889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xe6dc638a)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f63ac658ab)) (.fork (leaf 0x19224444809) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x121892)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0xf60f41d833) (leaf 0x13a2340e80d)) (.fork (leaf 0x1422744c821) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x1025fd260)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xfe1ec3583b) (leaf 0x126645488))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xbdd742e6)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13e26c4b88f) (leaf 0x159eac292))) (.fork (.fork (leaf 0xea19422825) (leaf 0xf55e3258)) (leaf 0x1de37c688cf)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x2023c4748d1)) (.fork (leaf 0x14224447889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xdc5b124a)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1d239434865)) (.fork (leaf 0x15229c52889) (leaf 0x1528f4))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x10d613266)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 15 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 61] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 33 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 19 6 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 12 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfe1bc3382f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1d62b45588b) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f63cc71873)) (.fork (leaf 0x1aa2d44a893) (leaf 0x144e82502))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xe05b924c)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1021f43d875) (leaf 0x12be50278))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc357f2fc)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x5702e)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xfb5ef3dc)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1e63ac71863)) (.fork (leaf 0xf21dc33857) (leaf 0x11de34270))) (.fork (.fork (leaf 0xb613425843) (leaf 0xb2d5e2ba)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17627c4d88b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x12a824)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x13a2444688b) (leaf 0x140850))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xd2d9e33a)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xee19c1b827)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x105e04406)) (leaf 0x1b235462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(prev h 21 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(prev h 24 4 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1368bc))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1de39c678c7)) (.fork (leaf 0x17a2b44682d) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1422644b889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xe5dc4250)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f63bc758ab)) (.fork (leaf 0x18624c41803) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xcad8e240)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1322240c809)) (.fork (leaf 0x1822844f821) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x1005f93f0)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xfa1ec3985b) (leaf 0x125643484))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xbbd702de)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x10ea1b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x12c8a8)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1de39c6786f)) (.fork (leaf 0x19e27c4780f) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x12581a)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x20238440861)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x133836)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 15 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x10c16f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x17a2b45588d) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1448d8))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xe2dbe37a)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1021fc3b86f) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x2a03403005109c13024010) (leaf 0xc758723e)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x640a813024043084)) (.fork (leaf 0x1c22844f89d) (leaf 0x160eba572))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xfe5f525e)) (leaf 0x1c234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfe1dc2b837) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xb6d66234)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x2023e47b8b9)) (.fork (leaf 0x17a2744a81d) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x10c163) (leaf 0x12b826)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19a2744680d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xd65a5348)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x20230440841)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x10960b264)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(prev h 14 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 8, 104] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 1 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(bitC h 48 0 5 (by decide)),(pinD h 18 0 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 25 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e6394718a3)) (.fork (leaf 0xe618c29833) (leaf 0x1378be))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1da3ac728e3)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ea3545a875)) (.fork (leaf 0x1b22e44c889) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xd619431843) (leaf 0xe7dc838e)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x11e23445883) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xced96242)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xbe15c0f817)) (.fork (leaf 0x1822844e821) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x1035ff260)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1d239c728a9)) (.fork (leaf 0xf61cc2d83b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xbfd782ee)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17e27c4d81f) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf75e725a)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1a224446889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xdd5b324a)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722a452889) (leaf 0x1538f6))) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x10e615266)) (leaf 0x1c23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 15 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 8 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 4 4 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 12 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1141d9)) (.fork (leaf 0xde1ac2782f) (leaf 0x110619430))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ba3544e895)) (.fork (leaf 0x1762b45588b) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ee3cc69873)) (.fork (leaf 0x16a2744a893) (leaf 0x144681286))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xdfdb824c)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d239c64869)) (.fork (leaf 0x102a03) (leaf 0x13c848))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xc2d7e23c)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x4e01c)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xfadee25c)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e63ac718c3)) (.fork (leaf 0xf21dc39867) (leaf 0x138840))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xb1d5c2b6)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1762744d88b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xeadce252)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1962ac45883) (leaf 0x13866927e))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xd1d9c244)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x15a29416825)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x105603262)) (leaf 0x1aa34c62895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 5 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 21 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 16 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 24 3 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x115623444))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1da394668c5)) (.fork (leaf 0x15a2944682d) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16e27c4b817) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x128820)) (leaf 0x1ce33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1da3ac5586b)) (.fork (leaf 0x18622c41803) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xc9d8c240)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x18620c21803)) (.fork (leaf 0x1c22844f891) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xffdf83ee)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ee39c63867)) (.fork (leaf 0x1021e434859) (leaf 0x124e42274))) (.fork (.fork (leaf 0x10914b) (leaf 0xb9d6c236)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xf25dd256)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x19e27c4888f) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xd95ab248)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x151872))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x10ae0e264)) (leaf 0x1be35c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(inc h 2 6 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 18 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 25 7 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1c237c6b89f)) (.fork (leaf 0x10716f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13e2644b893) (leaf 0x146685508))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xe25bd24e)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1d239454869)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xc658523e)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x101133) (leaf 0x610a212422843084)) (.fork (leaf 0x14227c4e891) (leaf 0x1606b9296))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x12f82e)) (leaf 0x1e2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfe1dc33857) (leaf 0x1398c2))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xb5d64234)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17a2844e81d) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x107163) (leaf 0xee5d53a8)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19a2b44888d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xd5da4246)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xf61cc1d833)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x1328b4)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 14 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 0 (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 1 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(bitC h 48 0 3 (by decide)),(prev h 17 6 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d6394718a3)) (.fork (leaf 0x1e61ec39863) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3cc6a8d3)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1722844c889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xce19431823) (leaf 0xe75c738c)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1f63ac5586b)) (.fork (leaf 0x19226444809) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xcdd94242)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xde13c1780f)) (.fork (leaf 0x1c22844e891) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x102dfe260)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1f23a4738e5)) (.fork (leaf 0xf61cc3585b) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x11d88a)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x2023fc7b8df)) (.fork (leaf 0x13e26c4b81f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12d82a)) (leaf 0x1de3446784f)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ee3d479873)) (.fork (leaf 0x14224446889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xdcdb224a)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023e440879)) (.fork (leaf 0x1722a453889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x10de14266)) (leaf 0x1c23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 15 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 12 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ba3546685d)) (.fork (leaf 0x1de1bc3382f) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x14227c4e89b)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f63cc69873)) (.fork (leaf 0x1aa2744c895) (leaf 0x145683504))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe0dba24c)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e23a472869)) (.fork (leaf 0x1021f43d85d) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xe214427849) (leaf 0xc4581300)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x6d05a)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xfbdf03de)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ca31452865)) (.fork (leaf 0xfe1dc39857) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x11a804)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ba2744d895) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xecdd2254)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1da3ac728cd)) (.fork (leaf 0x15a2744688b) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x123896)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x106e06262)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(filled h 44 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 17 3 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 24 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ce394718a3)) (.fork (leaf 0x1e61d439833) (leaf 0x11762726c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1a233c668cb)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b22644b889) (leaf 0x1458da))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xe65c5388)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f63ac7186b)) (.fork (leaf 0x13224444809) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xcbd9031e)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x19222424809)) (.fork (leaf 0x1822844e899) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x1308b0)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfe1ec3985b) (leaf 0x125e44486))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xbcd722e2)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023f47d8dd)) (.fork (leaf 0x14227c4d88f) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xf45e1258)) (leaf 0x1de344678c7)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x2023c4778e9)) (.fork (leaf 0x11018f) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xdbdb024a)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xda1ac32863)) (.fork (leaf 0x1101a7) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x10ce12266)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 15 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 19 4 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021c437869) (leaf 0x114621440))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1622b45288d) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16e27c4b893) (leaf 0x148689288))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xe35bf37c)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1de3b47586b)) (.fork (leaf 0x1021fc3783f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xc7d8830e)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822844f899) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xfedf63ea)) (leaf 0x1e234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ee3a473867)) (.fork (leaf 0x1ee1dc33857) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xb7d68236)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023e4748b9)) (.fork (leaf 0x17a2744681d) (leaf 0x148860))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xf05d9256)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x10f18d) (leaf 0x13be704de))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x124898)) (leaf 0x3783f0600bd1742b04e03c))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xee19c2b847)) (.fork (leaf 0x10f1a5) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x109e0c264)) (leaf 0x1b235c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 14 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 2 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 18 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 94 [93, 96, 86, 78, 126, 30] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 25 5 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1d639c718c3)) (.fork (leaf 0x1e61cc29833) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee3cc738e3)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23dc798b7)) (.fork (leaf 0x13e2744d893) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x1298a2)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x15623445883) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x122814)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xee15c1b817)) (.fork (leaf 0x14e29451883) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x103e00260)) (leaf 0x1ba3646a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1e23a4738c9)) (.fork (leaf 0xf61ac2d83b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xc0d7a2f2)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x5)) (.fork (leaf 0x13e25c4781f) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf85e925a)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f63dc798d3)) (.fork (leaf 0x13625c49883) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x10215d) (leaf 0x12689c)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1d22c454889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x134838)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 23 7 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(prev h 4 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 20 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(pinD h 13 1 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f1462c4fbd9f7a2dd2802cfbd16e5400e7de8b70a0033ef45b74fff9f7a2db27d3cfa716cd3ff67d38b649ff73e9c5b14ff99f4e2d827fbcfa716bd3eae7d58b489feb3eac5a34ff39f562d127f8cfab16853fbe7d58b409fdb3efc59c4fad9f5a2b9a7f5cfad15c93fa67d68ae29fcf3eb45704fb99f722b1a7d9cfb3156d3f967d98ab49f6b3ed45544fa99f6a2a9a7d2ca991f4a3ea45454fe39f4a2a1a7f0c9850bd53f7e4c085da9fbb26142764fdb930213727ecc97f00d53f5e49785130cc53f56392886a9fa7262403f8fd1863202ea7e7c7b9131e0c341714fcd85463dea7e5c5a50b4e267a7e4c0bd13113f1e63c872718f53f1662a8f8918ad3f0e345868d0d1e1a447c087a90f56267a7cfc2fb05d13e860af898a9cab262405d8e55017d3ebe42388491ef93eae59e8f87167d3e9e5ad8b5d1f47262c08385e913253ec65a589c716993ede5bb812716f13ef65b48f8f16d53f065948b2715fa270457f4fbf95d63efc7dd8fad16463f0456b8ae715ee3efc7d68fb916463f045928b0b161a2bf457f8af315ca3ef456a4fc1962a2c4c56689bd159d3efe7df8fc11f5a2ba47dd8adb1f6e2b2c7d98abd1f623e8c7d38fab1f5e3e847cf8e311c5e29327cfcf9f14b53e867d08a689f5f3ebc5394fab9f562a027d3cfa715213e8e7d18aa09f633ec45574fc195d62bea7dfcfad1f763ee45878b1115fa2bfc5758af715ce2b647decac7157e26e45604fa59f4a29d47c18a769f4b3e9453c4fad95ba3e3456f4fbb9f723edc5644fb99f723eec7d68fa91f4a2a6c54e8a9515122a2c5428a791dee29da7ddcfb515553ee67d98ab89f6f3edc7da8fb115593ede7d98aba9f6b2a8c7c58aa49f672ac47c28ab29f633e8c7d68a9e9f473e9c7d18a8e9f4f3eac7d38a7e9f573ebc7d58a709f5f3ebc7d88e2f1c5a292a7d8cf9f14b13ebe7d08a669f5b3e8c7d48a8c9f473e9c7d18a7c9f4f3eac7d38a6e9f573eac7d68e2d1c5629227d6cf9f14ad3eae7d08a649f533e8c7d28a7a9f473e9c7d18a6c9f4f3e9c7d48e2b1c52291a7d4cf9f14a93e9e7d08a629f4b3e8c5358fa51f4e389c7128a429f4f3e7c5284fa59f42297a7d1cfa31f4a38a47138a449f4b3e7c5294fa394c23e864c18a5c9f3f25fc5274f9d801227ec0054f9b801227e40054f99801227dc0054f97801227d40054f95801227ac0054f938012276c0054f91800a26bc0034f8f800a26b40034f8d800a26ac0034f8b800a26a40034f898002269c0014f87800226940014f858002268c0014f83800226840014f81930a26044cd4f7f930625fc4cc4f7d930226144cb4f7b92fe260c4ca4f79801625f40044f7792f2002a7bac97700153dce4ba800a9ee325c40054f6f92de002a7b6c95f00153dae4ae800a9ed3256c0054f6792b2002a7b2c95700153d8e479800a9ec323c40054f5f91de002a7aec82500153d6e39c80069eb31cdc0034f578e6a001a7aac733000d3d4e39880069ea31cbc0034f4f8e5a001a7a6c72b000d3d2e39480069e931be40014f478dee000a7a2c6f500053d0e379800a9e831bc40054f3f8c02001a79ec5ff000d3cee2fe80069e7317ec0034f378bf2001a79ac5f7000d3cce2fa80069e6317cc0034f2f8b86000a796c5c100053cae2df80029e5314ec0034f278a72001a792c537000d3c8e29a80069e4314cc0034f1f8a62001a78ec52f000d3c6e29680069e3314ac0034f178a52001a78ac50100053c4e27f80029e2313f40034f0f89f6001a786c4f9000d3c2e27b80069e1313d40034f0789e6001a782c4f1000d3c0e26380029e0313140014eff8986000a77ec4c100053bee25f80029df312f40014ef78976000a77ac00709720012779c007096e0012778c007096a0012777c00709660012776c00709620012775c007095e0012774c003095a0002773c00309560002772c00309520002771c003094e0002770c003094a000276fc0030946000276ec49f00113b6e24e80089db3126c0044ed78932002276ac49500113b4e24980089da312440044ecf891e0022766c48d00113b2e24580089d93119c0044ec788ca0022762c46300113b0e21280089d83108c0044ebf8842002275ec41f00113aee20e80089d730cbc0044eb7865a002275ac32b00113ace19480089d630c9c0044eaf864a0022756c32300113aae12180049d5309040024ea7847e0012752c23d00093a8e11d80049d4308e40024e9f846e001274ec23500093a6e11980049d3308540004e978426000274ac21100013a4e10680089d23082c0044e8f84120022746c20700113a2e08980049d1304440024e87821e0012742c10d00093a0e08580049d0304240024e7f81de000273ec0ed000139ee07580009cf3024c0024e778122001273ac08f000939ce04680049ce3022c0024e6f81120012736c087000939ae04280049cd3020c0024e6780c60002732c0610001398e02f80009cc3016c0024e5f80b2001272ec0570009396e02a80049cb3014c0024e5780a2001272ac04f0009394e02680049ca300a40004e4f804e0002726c0250001392e0028023000d39260028021000d391e002801f000d3916002801d000d390e002801b000d39060028019000d38fe0008017000538f60008015000538ee0008013000538e60008011000538de000800f000538d6000800d0005) (ReplayFast.packedGroup 6 0x46963fd899ea347428403e867ea3430b8c4c7519f915222b448c519d91d6100c4c9519b845e0e8a8ccc105074143de87b84eb1311465e4689134a32b263448e86690cb9464e288880f232340b48a58f80a31f11ec0e9518d82ce262a8c5d1790dce262c4c4840d00923e828c4c1011315461e17489e105c546163f887ed133d460e4c8821d07560df28c0c525208d45fe203811d07c145f63a384d30ec145ee302860b1ef945e60fa86ef131145de0ec81c8a2eb06440c78f7aa2e70c3c18889890a4a161a8b8c60d0c1e3df27d2c39d1325441620691049f7f3e0c2644fed8e7e233c3b44feb931a198450a865c9f5b26344968fab8b9e19627d3ce7f1d323dea7dec5e50d1a1a0a7d8c9891f9226ec061516da2da3ec47de8fa71fea2d647d58fad15d63fac5798fed1f822c1a7d6cfed1f823eb45858b211f7e2cea7d8cfb7170545b65ca8b9322da3ec45c2516d9fea2d547fe90051f6b3edc5c04ff59fea3ed47d98b2122da3eb45864fb5966e3ecc58e8b13162a2cd459489c3164d3ece8b68b0915d645be7f48aeea2db3fa47f58af49fd33fa48b6916f1f663ed48b58fa4a2df457c562516da2ae2b4a8b5d16b13122a4c2758a94a2d72a4c87b8a94a2d3311c7c98c48a2cf321c7c88c88a2cb32543a18c96a2c7458c4c48d53063a35428b1cd511046354a7dccdc911b2372a8b0ce131f3638527ddce1b1f3a38727d6cfeb15f23eb48ab8fbb15ad3fae7f5916122be3ee28b0d15715a9457e55f898d0a2a2b027e3cc7b1f8e264c1188c78a2bb263449685d70cb1456e07e816d02cd45664c58171007e40e28abcacd21422b3a8aacb27165216e42d98f80a2a7331466c8cdb1996333465f89e7196d45467c0914f9f1a3dfa8a6c92d0c6a247a8a5c7090ed145264058809133d451e347868d205944e67c4824b227145163cf899ea2871dfc3c484e7225a3e043cb899ea2833d647c0513f8f121e0c7a784e71f0144b63ca912ca27b258446a88bca277238446688c0a273086c10b5137931a175c4c6892d0db2197a89ac8c3146622f2899c65f131944c64438872a25f36a41e08daaa25b1e6c7c0512b9182242c45f51298a82133c26451278f6e14242815125931243fc891c53f0a823df2890c73f223f233c460511d931214642c48f250d09446e4c6892f0cb5445e6d483b51b553d2e7a68f4b222d44664c68f351e62196a88bc7cf146e1f5a88ac9891e3a3c9c2c45113a21a1a6c83351118cae2632887c98d0cbe196c50286dea21b1a74350902ca21701dc7bf51099a32200468d5107922e28dc48f4fcd853e3f3274fc2b91d3e0afa882c22f0731440e41a88371ef94406157898ea1ff26242c58f1921fb165c7c050fb8ad2261a87cc7490e963df287bc04b131543d61d583ad1efd43ce1f183e9133943c641189889e3326242c58f190b0d43be4298990a1db16d42db899ea1d721ec43b887510f23e042d785b1133d43a66d4887d1b55439e3fe88031f0143964c883ad01ee0df2871c991075a03dc1bf50e183de046481d50df9326089c1d590dd874627241ce50db844e0b3415d50d98b7616f44cf50d78a12158a86acdf1126237ca869cdf908be37ea868c745108e22f2867c76f1e8a1d92866c87f1106267a865c841107e3df2864cbb31791431e2cc859b2125431628c8684a187280c2c850c18a26263285fc0c1131141ee49f907aa17b0f0c4ce50bb931641bc4e49038a173264c4a5902f216f21b45158870a16b419c3b150b39e9e3e02858c5cd0b8942be6ee8f971bbd42b64ea81c8a15707ac83950a99b5236ac44388891f01429e7c090a58e121f62851c93f128e419a850c0810a4e262284fccef1a0142766af8f951ac142566fe9094a1371c3c4c85099931207bc05e5097931e0a841715081a102381a84ad0811c09424e4a2893d133d42464378992a11f064c4c6908d8d1a1a22845c53f0a054226172898ea10f230452088bea10b36a41d78daaa1071d84517875ea10338047cc8e02a0fb41f44c45075931641bc81c89c911d2264c46b873f20e941c63de9070a0ff25944bd507d8b0e283c2c44f69a0da19fc7b4907b928e267a83cc64b0c923df2832d065130d41de4f482e4a0eb25a441e88c4a0e706240e350718f763df2837c169131541b63448a230d0141ae7928f391f0141a6171898ea0cf1e343c7899ea0cb158c5078560a0c71c9c4c9506185ce263a82fc781145e1dfa82ec70f1256214a82dc39f13be0e8282cc647129619fa82bc73f117d41567cc8468a0a707bc0e850518c8e411a827c73d0e061d82826cf81205a1c643c3504b93220de41c08e8907563dfa824c98b020a10047d0501b84a6406a823c94d0cfd41167c3863f0b961712821c1050731410631f892f123140fe2f38f7ca07b3e1c2e586050b8940ee0e889d7039540e60b1898aa06f1a648165035931a172c32c90338da21b5c4cf50318f0628ac3c3502f908621147be502d8f221e2c7c0502b89ae1e443b2502986661102813c567130d407e3f7901ea04b263c17b82e520470aac1568f7aa0433d4c3ea901f8fe63e0280ec56b130d406e1268f7aa033145428989870166405e06380c91efd40563d687b11ef9404e15482a71ef53d4e3e88f530fa94046144828b1efd403e7118e329f8b3f14630500d9f8a317a805cfc518b940267e28c5aa00f)) (q (ReplayFast.packedGroup 6 0x4b6668a8d2aa5af33bc68152d5998e3372969ccc919b94b466638cdea59f332466f52cd9fe232ca94bd29719654b2e94b8cb49f8b30947e252c9984e3f12963cbfd18214b165fd8c10a5872ff460952c197a22f9a95fcbd317d13ed67da8bc0a57b3ed45df516d977e45b45d44fe996323ffa95dd2bb1fd22bc295dcaed1609403e705900e9feb38248074ff39c16383a7fece091c1d4ae695c8ba6a00b4ae45d24fb5a57245b45d55001a0022e3295cd2b91f6a40147fe8ff31fea2d5a95cd00117214ade8008b8ea01f383480750819bfe420286acdef21a94ad66f690d4a38737ac8e152b39bd2470a857cdc7215d4ac66e290aea2d7370c8b552af9b8245aa7f1cdbf1fc54ab66de8fe2a55736048b1d2a91ae13ea66a78fa89fcb35347f2509d9a9642748b18d58a13b42746b352a9a54e4aa46a291631aa94aa684e8d62a54f34c4952cd1d2547341c950ccf3253f339494ecccf253732e494cd16519493fc663a8ff0a52f31dc7f84ff998e63fe28d5cc711ff13fee6378ffa9f8f31b47fd516798d2400a8b2d00722ca459c6338fc718f9459e8b38c8aa2cb459464c4fc5986e3f12806cc352019402e619900aa2d330bc8045007a52a401c8b48c2d235630f28b4d16918954a5660b929398064a465f6928f97b24a365e3928b97623fbe5cd8ff79f6e2e1a7ffcb2d22ad3ede7dc8fb71ffe3fdc5a78b2b1fdd3ede7db8b7a9f732c5c8b0caed16013f9e5428fe69f772a0c7f3500fa01e3eec8b08e189f773eec710500fa01e3ee48b08e169f733eec70f50afa15e376c7dc8dd0a15f42bc6f2516ba2d637647dc8dcea2d742bc6f14fe39fc6375c7dc8dcc9fc742bc6f04fa99f52458c6ae4fa9a13a35aa7f2cfe522c6356a7f2d09d1ad1457e8af91631aad457e84e8d649fe33fc48af8fc71909457e8b38c929fe345946504ff99ff23fc47e38c829fe3459c6484ff9a2ca327a7fdcffb1ff23f1c6404ff9a2ce323a7fdd1651939400e8018ffb1f8e31fa7fdd1671919400e8b28c9a9f8b3f1480191ab1889400e8b48c52a01b403480191ab1885400e8b48c50a017402c80191ab1881400e8b48c4ea013402480191ab187d400e8b48c4ca00340048018ff316a63fea800cfb716fd455e8ab90011ff23fc45a851579f6e2df27f3cfe722ae457c7f28fa91fc645aa944c5d913194a1e1a58993067e20c44c852859076173c31f91fea28b208c18e8988a2871a2c34786910d1a450c38d8f8109ce1e0c8969144a2971a2c34786910d1a3e048a4914aa25345ec87c8f7d09d244a28d2cf87025603fc07851099a32346c88491a4a263264c38d9130a50704948bb5281925646e293fcf850a0a140a93ec98f054a0c348c3527b9f3625844b9527991ae415a8cdc99308a2466a878c2e9062a43c293bcf87066e03cc07852759f0a01e403251279f0a449a939cf850a7e449a875cf83225142c67c390b0a1db21d443b90ed21d541fe7ca87f9104d433e7c38129020203c27a3cf47219d3e767ce907ea1af261c2a290d6a4e3208c84b526f9f0a422a847c189211d49b68bc81fea4d70fe47cb83b1051e109a934c2bf13be0b02933ce731cd20af2932ce6b1cee0af2931c2c313760af2930c1c913a2073292fc98d0cc2282432f525d9f1e0eb407e816d01ee045292dc5111f1a1a843ff853ca4b33e3404a52578732264a92ac65d1319494e32d898ca4a319844c6524f9f121bea926cf9711e9492e42a8990a49321cc4c952479f221cea922c86b1325490e4388992a4833e6c24b523f815e261a91ec2ed131d48ee175898ea4730ba44c752378ac6261a91ac561130d48ce2b28986a4633e3429e4fe19f463f82917cf89042d48b67ca8826a4570de44c852299f0e03c2913cf8500c948960598986a44702ac4c35221815a261a90fc0b1130d48767c1802aa43705944c552199f22091290bc381132148561bb8990a4270df44c8521186f62642907c37f132148361cd8992a4170e8c4c952098742264a903c39f132548167cb8426a40705844c552019f1601728ffcf870b8947f67c9820ea3f7215c4c851f990b226428fbcf9b12e547d632c898ca3e721444c851f1817626228f7c58d131147b67c28502a3d716444c451e98b0e26228f3c58f131147962c48988a3c7162c4c451e19f3a12828efc99101f23cc47958fdea3bb0ec41db899c9f671a348364ff39fe63ecc5988b3316522c9c7e091dd1f662cc47e08b2716522ccc2ce8b1516322c0c575916ea3bb261c0678b1316322c0c575916e9f673ecc8ee91df1f662bac8b78b0515da3f9c8ab915f1fca3ea48b58fe3150626cc54251df9f662bfc5818aeb22dd477657e8b0315d645ba8edc25704ba3dea8ecc94b0c8e441a8ebc99308ba264c0829104a3ab261c3638513204d474e17d9060a3a326240fb80430175417682e8990a39f0cf47bd51cd9f3a11cc25051cb817e26228e4c987019a02b28e3c7f90ffe267a8e2c8c3146222ea8b5d16b152d435686a8df6a38743546fa4fb39f662c7a8afd15f1585455e8ab8ad0a3831c3c40787d0a37f263428891bd931a1a3c32e51bb88120fe44ce51b985f61c3c3ec51b79ba623946ea51b599960a3466651b397fe1a4c60051b1931a1a343308f310d0d46be68c87f51a3546b672a8f7ea35730ec8bc8c38a35330345ff89d91801469e66587931999) (q (ReplayFast.packedGroup 6 0x494c2eb92892663046499853f9931a3bc47c793f9211e179488c81d90ab614542859435247e508c7268e5921be50fe8ba8f7f1d2e4992a1ec50b1ef950ee7c091911ea61c2446b85150a261d9c3ec803b0ffa076408c9371244a49a4735932ea873238c9a5935a9e873d0c7b8899ea86f00d47bf54358a2a144c91154338a2a488aa18cb29164e038c0748f7ea85f1c3c88185d3249e50b68ff8f7ca84726344c893a92846233c38785d313263e0c8f99175112e50ae11690dca8533cec8995417a82e2622a13c1f108164782a12c1310ec2493c01d917b03b205cc9b854239322233c38791030ba643baa10cf7d0b9247faa0fc6d722655076342868f0d1a506e7c0901f0e321faaa0cc22d22e9505e0f791f0a82b1a444cf541399da34e467e94119a22349aa07c067244d50366938d38a8172d3407c8b4aa8133f946bc54079f0a3deaa02c1ef280704bc0e35401808e4d029ffcf0b1e0a47927b7c98f05ee4224128824b22e93f2e3c8898909ce47943c18fcb0b4a169c4708f6f133d3af675e899ca7fb40b47c087190f114fee2e78f7ca7f32634346908f1e6244ca9fbd17b11794fd69738d7927da362c6d08db2a7e70c3c8d053f18e4a238c3c453ef9ba6103c6ea53eda5de4abc84092b31ffa42547fa53eba3ba3dfa9f4c3a713394f9e7848f1123c93f2e4c491e51e161d8c4658fcaa7cb076487053e38f22262c0ec90e11312139c8f287831e16169c2d288e1133e45244698762a7c31a3c7c053018c224c0430a53df8d1e48c29e1d3c313254f76470924ca7b707c44ce53d984b609548ba53d7931e48e44f19088a7ab135c9e9c8d727a31d8c5128764a79f142c8f653cd9312139c8f453cb83b243829e4c68f0d094f1e8168f810e163fb29e2c5d123e94f0e1d383fb24114f06347851d0d094efe38587a70ec94ef628391eca77743bc79d91f8a773071c4e781cca76f13347df4fcb91a63f2a9dac68d0d0d4ece79f8f370d0d4ec646793af8e1e429e3b08f0f0ed14086810901f0a22429a9d6c4d50b2e43ea9d5d01f1f021c243eb53a99322233c4149390a74f0f9c8bf53a58e1e24e43e853a389b223743b053a1930e203426c939ca73f165c835539d930e144c36a9236a737075c0f2903aa73326240f791caa72f47d47909132a72b1e843ce899ea727261c2ca850d204d4e464c8934726b14d868189360a71f068c0d28fa0a71b24e48e0538b8d8a4da435f538991c223244625387831a062c99053858ba6225c8f9538388a2117c48b538192964d2c8a3902d26ff1794343537d908e3ebc8b88fbea6f7495c15c8fa3214241b29bcc18926514dde850807b23d14dd611887e905714dce47088cb11893d967b2899ea6e305044e28146a6df13447df536d8e021c4c927536b861a0bba85bd0b713254da630386031ef94d9e2698fbea6cb0cdc19a8f7aa6c7040491453619326041422e91d70f0e1e0c118840f24ad4d7e4c889390e1e492a9aec9870a1e1654813519da33a101c9ad508d8bca42329adcf81205a1c6c3c45359932247e48fd870b0ba63e027aad1fb1eaa43ba9abc5d324a54d56416882f1ef94d4e382924ea6a31b149a7c6090d7d4d3628892551e521f529a5c5190d1e4d263448a170d094d1e43c887b1f0149fe28b927ea50f4a1c198834513224d164968918a39f0cec8e75343806a43d29a0c02f0236487299fc22d245d4cf607b8144a677262c0b983fb240a0e2490d53398dce1afa99bc0ff24514cd61a7834d1ef54cce09e89cd027d4cc60a3932f82da05c47bf532d861a0bba995c60911ae44d2994c1eb03b204640e950dda1ba264a993c03702e2050a8cbc609232d4c96495883312314c8e2a491eca643097c1308f7aa63f20e441d8f7ca63b18d44c6531b8e3e493a98ccd291a1a4c5e6788cf8a62b264c1d4844b24154c4e6c18d9ea623360c6cc515f9ae6351c8af530f9a3e34ca94ed29d1a1d4c3667a8d0ea61733d4684530999a2339a983d16519754a4e6538cba9ff7329c6605169a2d23fea8b3d16922cd4a566028c18a00f301460f5003a51a2fba804cbdb17dd4a7e5ed8bf49fdf3fbc5e44fb79f6e2e8a951cb8917454a9e7db8b9ca5532e245ce52aba54a36b49558d96a54b458c9558d9aa2c7458c95292a91ae9458e8b18d84a54b4a948af92a71a914a9695092a51a694a8695092a31a414a8694e92a11a154a7694e929f19ed4a7694d929d19d14a6e94c929b19a54a668b29299197945968b290092006401c6355165a2ca32a2804d29120124a546185291a5224a4c60d5291a51e4a44603528fa51a4a3c5f8528da5164a345ee528b9fde4a2c5e54fef9fee3fbc5da4ff79f6e3fdc5cf4fb79ffe3edc5c5515185321e643d1829722a1422e3de85071f0a1904290908aa60b1b5c7cd880b11be24dc4b9530391da1382980c9550be14bfe4b685eea5fb25b427752fb92d6177297cc20504054bde102819ca5eb081403752f38642099a978c419082d435620c8356a2c312241004fb9890e0bfa8b7c48705393fa67f4916f16054aee95d8fe8a2af4aec58c91571f722cba7ffd2bb1ffe458458d50afa15e4352958d2b121a94ad685792b4a5df4ac495a52ed9b4e36e2975cda51b714ba66d38db6a5cf36946db52e59af63642971cd7b1b1d4b8669e8fa8a5bf345c69652dd9a2a34b296dcd171a55) (ReplayFast.packedGroup 6 0x203c17c82f328fe0c3418582d513125254a22892f131951164a5899308be263c186898905aa0bdc407947f17d6511485085192892262c83f90a1131e0c344c4851f0a3219e433792591732252c4c9840f11c20bdc4078947127e0764614948917aa2634600845f21a60b541859463234e51946788ca305f20bcc6828cb71ada2f146978ce3182a06e40f293e921ba50ac90482b10462052c0ad8d19175a45b496092c51f8a4b3496a909f25b24b84a4082f7101e1c3c4678fed0ec21e3401d942f22fa4dc2a40cd7f25c652042e893032266446c36b907b20ce1e1c2b8922d11ae413aa40cb9913264fbc4c7946305ee51946788ca3178a34bc6718c15170a502c9a09001200a45d45d08bbb1bce467c5db8bcf1b762f345f1946717be2fdc6c58bf3181a35e46048c211fca30748068d39201646ac6938fc7195e34446558cfd22a633b2a22d47f1a0a262c4c6894b1326117c49f8947131e0c34589898906160bdc4078cf105f20bcc69794451296264c9f7898d23662f5422f90d328c6469ca328ca317d632dc5758d6d178a338c60a8f8f28b607647d990df18523e8c2f08f331e624464a188b99175e2d34285851322da401457f92c117763fa49628bcf256e3f145f18ba1259a2fdc5db92d5181a2f3484f8c2117be40345f991ab181232bc60e8cc3201633647e38ced195633f465f8d1119aa4b7c67592e119f24c646868d391fca35e49728e4f081e495c90482b1045a4fa468c81e51a46072c69b812f025a42746dd91751aee379ca40544583b251148368fa329062644a4b840f24124fa40f2907ea92f26447d1898d1296264c22f830b0232072c0f293e91f4a08c4a428788a92b5254497898ca92b3e74a2a8433131a5244a1c899329261a14850851928913cd63428f350cfd524e34894449f3b239c7ce5491a8aa26349bf94890d1a262c4c986850d0e147c2f0948f27d2079483f548f932610cc86e942b046245d47c19456a91b40b483394138b3e14648f2541991ae22f2a24d02d1f02464438494490fb21d9c3c487870ffa00ec44c889b21ee262c08c82bd243a506448c504f8f961da292cc94b13264fbc4c782f7101e24fc0ec8c2929122f544c68c0108be434c186898905aa0c2ca3191a728ca33c465182f905e6341465b8d6d178a34bc6718c15023251840f293e921ba50ac15882311a321e243bf878d21ee13a45cc942f1afe49640a58bad22da4b049628fc5259a4b5484f92d925c24b8c827934122e9413e7d7878d0f1e52244c68c011296338c6f3891912c241ec981904f11b21d444518145249e1754a16504f975a30a45ea898d28c651946518bc5170a4dc4a059001007640145d0904f17762edc7be8bcf179a17245f18bdf23fe2fdc5f988b7181a30246dd8c21183a519c806900b1b1646ac7e38d79195e32ac7f291532825496618689891326117c17982f905ee5224185946103ca4fa486e82310efe13a47d790f7056250ac08c90df101e07647c7898d05aa4f0c9048e4f133a05442e4903d26e247fc051803b013600d49a08f7f22ea496448c8ec711461d8438892110272485a981c98d0ba21b44899542f9f5e3bd417b880f0e1e233c940938d26a650bc3b088050a2645ec01d880726063f6aa45c7d91e461f428e0c2f7101e4f1c9408f23238152264c888330e1e233c9dd5487845a495aa42d02d23bf46fc288911b14263cac8ef8fe125fe177aa41c8cf23264e32a40cd8d28cd393e4c6945b1326117ca3081e527d23e94118877f09d2515e7be8faf283b1c0c927547f929a51fc4a6898f228a0c344c48525283a2632a3fd23928fe1f9ca2b8e4f125e2632727ce4f131951fe407947f125e2632a3fc94d28aa10cc4c69021283a3e3c8c0937f28b642844c5898921be51daa3ec40f131551ee0f381f327d151e64c9844b07523e92a3bd017273150269718d3928ce50246c5547584b609547bd5473929a263c9eb945527b226348d08e4f061e46044c45471830a061c7bd546f83ce072aa36c78314521e12a35c4e70f0551a62e58f7ca0ff076408c81ca9e4b2634288939722363c947a09113133e452483f54679326365484292e71b4236cc9f654659a82203c6a1546398c61c44632545da8ba22fa9f4c3a927d1393e40790209ca3264c20792571d2e3dec7288e4f1f41518608c81d90395517e387885aa8bb23f4460545b932220cc46785d320b951660ee81d71339411e2e391fea8af515c8235181929a14948c094579e6a1a12a2ac91d1482246aa29d145061a40c42738988a7eb4b7c98c92e11a724b8c7f293f4a8a3264c11882b905864284737867f21ea3e8c7d254158d165052a15d42b1325513e7c091910e12513650087669eeb1a3c7c08691228e203ca2294491eea1e2278ed0a11e3a0afc7c090a58ffa4292a25d4491f02144478e87d50d12200c50b82c30462264aa24c7091e9a1f62a23c98f13120c348348e9f0572405c74b90bf1c9e45d29e5c98d0d22511441093cb131150ee810868f228e50eaa22c68f0d163e048c8870911a6232c3ec87f7133d3c762888f1d0fa94dfe346937ea88706244c68f8f0d1a076434391190bca437ca1f4fed8e1e3fb2a1fc98d0a2a144ca1a923f1c9a3964a1f54418e123d4c3e9880b10123d343c488e111ce267aa11c8e111ce452a847c98d03b2488ca1a92211ce2)))) (q (q (ReplayFast.packedGroup 6 0x2e849608bbd258a2f3c7e28be3259a2fdc96a8c0d184240348d58caf1986336467692d7290a496496c92e125c6519c6c58d791fca34e46938d1119fe33ac66a8cbf19563f1c8058c1d18122fcc5ef8bcd22de2edaa1dc8a511422462799d06700764f4280cc03b016945be5d68175175d496668c82d31a3552167bf932f289700d49b854219f5e5082a28c9931f4a27749044f759eea51444ea81d9039604644c54f7583b249844c553cb9b0e3672a39c98900fe47c2a28d451125e2632a28d451131e0bdc40794731f164ec44c893cb1eea262a727cffd1fe93dd60ec9260a797263c184906927b251544a6894b132608bc22f82b90586399c737947521ea39f47d25473a8e60764930898a9e3b117c2289454a8c32f5c5ef5473a8a2263ca39830920d24f64a2a894b132608bc22f82b91cce51d473e9257081a262aa28d451125e2632a28c98f05ee203c17c82f328a2238c4c58993081e51849d8879113224f540ec907f023249840f881ef03ca26249f484e71e3a263c17982f911c6264c4c581f103ca4fa408c81d9081e0bdc407845f292a50ac9048787029645149b89069007639343b1917528ed3c76a2a8433285648248ba814b1e1951864c5946103b24982786c02f26e151464c6898b03b249844c782f7101e0be417994611f164ec43c8899120fe07c40f781e51312139c3c1946d0f0a45144108819292a51542199451107a1c9c49182b912c24284342867f0d161a44430899f11963c343b154478f224f52786cf0d249952564a5899327d208c422f90dca8c35184497898ca8c35184a4a9145131e0bdc407947f28aa511c219898d1e3a1a149e5898aa38307bc0e55461a8c224bc4c654619296264c22f898f292a451417b82f905e651fca3091c113223dd44c590df1c9d3dd64c7947f292a51844c5894b1326117c8a282f702324704407898d1eea3c740ec944b20da072c0f78989140652143c25461931e451483482f7101e0be417994611296264c4c5840f08be522486f9145284e1dcc4708f8f131a076492c868d1f664dec8508e9724d245bc46b93030ba21d8c899911b00761b5c80c907b10322622823d17b208d51864c5898d0d1a46cc4c782f7128e24fc0ec8dd529123e3c4a5899308be45148348cf105f20bcc6828beb1a5e0464a1390df28c207bc0f2898916264fa4501881921ba08c43c287930f1e3ccc850851f24d250ec1eb92090296507ca22543b931e0bcc17c82f7101e264ca44845f21be51840f2879328764fa486e823103b2328c697945d05ee203c17c82f310661c3c467928122420b44a12899ca8bb35fc6dd899308be52240f293e921ba08c4a1b87932856437c08c8c2917aa3754a3191a728ca33c465b8d6d178a338c60a945d29261e4ca44899327d2117c86f8f8f1f0639347d79449118a27240a58961288a4c0c8335493a2f645d45cc8de713264fa48698b85281640048028ba11f6a2ef49608bcf258a2f8c7e28bf7259a303496a8c21213e40348d58caf198633646768cfd1a224b7c97092e328ce362c6bc8fe51a72349c68d82d105a6267499783ed29253cce7c7894b1326117ca4490df28620764614898d0d1a46cc5ea90d328c6469ca328ca317d632dc5758d6d178a338c60a868917323cdc2f08f331e62446492c8baf169a142c28983d7257a4014a478aff1b764b045dd8de71fd24b145e792b71f8a45b2a0fd3030ba2507c83d543ba7d223643a887d905a20b4c4ce932f292550de423941ca9270fec9025495a8fe5254a499437125e2632a1bc98b131e51fca4a9437238226444a5899308be0bdc17c82f321be393c4a5899308be263ca3f9495286e47044c890df05ee203c4c8894b1326117c4c68f1d2876512c836878923be40b2a49cf9d292624bc4c6548193be481aa48cbff0d2e3002a49c98f05ee203ca2a8433131a511c78e94930d09511ea2a898d0866263c17c82f31f1e4dfc79a89932142262ca2394272921439e68c90e71a35393e4c68993081e509c4078f1d287641b47d1920927d2079483f54779132226c48c4e519326103c9048e5103ca4fa2790cf291e421f52a1bc98b131e41a4a1b894b1326103c470845f05ee522486f94271f1e203c17c82f3131a0764346937b1d2e08c492c868921420afc8b79477131a1a3449f89470ba24c0c89986d720f6419c3fd922d0ae21e1aa3bd477131150de4c782f905e604644a5899308be522486f94271f1e24fc4a3898d28c2076434681ef03ca26249f490dd04621e243c9943728c207bc4c4898d12963e8c2f091190a16393aa1bc6892142147c15f94371392052ca2285d1260644cc36b9066a86f51840f789891326117ca4481e527d24374118877f09d23ebc4c6811921be3e3c9e18e4f2412267481e8151059e50dc9b8516da59a2f8c5d092d517ee2edc84f8c0d179a30845ef900d17e646ac6048caf183a330c8058cd91f8e33b46558cfd197e344466a92df19d64b8498c8d391fca35e497294671b1635fc419870f119e216a858d35321623df28b7c993081e437c83f811903ca4fa4904814b26e2511472680350f2645d414d919f22de0994131525993263e8c90493e903ca41faa24c99327d2117c9e19209133a054416893710fb2235c381917b28b9502696f931925c25022a22d371006a3dfc167899d07da4812a4ac98f05ee) (ReplayFast.packedGroup 6 0x515449184331ede25840ec898b228a26347ce8991119e20cc387905d233e47e494485d70076423c471934b270244fa847d07f0232051c0a8814b13221c3c4c688cf1326524c904908f1322451c34386851f46146490493852059423e4708893077a3fb48a4880d0d16423aa1cc30d13124514a1c938128a54efe9df8764a33f4f449dfc791205a1e3428c86850d1e1a34348868b1f024efc4cf4f43807613649115421931607644c78f7521122644467883320ba4a244c685d70232508483f91b30b9e2f5438791f91296264c22f894d1a0a251c49f8e5124720c3458989891afa4f5c65b91451a822bac6978ce3182a2e647a1840f233e252c4c9840f20fe26344a3893f119e20cc7ba93d7247245147b794330cde451c9f19422a86704644a5899308be263c91c830d131242247b794332412495c1de822d046245d49a98f831c9a3df4945908ea33f379c48c919f1b764b2c33791471f96508a965d1a718522fac5e2916f16962e1480092b917762f3c5f18bf7181a308480692bd25824b147e2946323564b2c96a8ba1176e2f345ef8bf3181230748058fc71962330c66c8ced25ae264c9f790d31b2a51246b68ca3286632ac9049257197e0efc1de82b119aa50c468c8ceb25764b6467f92a925c2344486492e31a4e402469c92951fca459c6bc92931b164c246d08cfb25d634349f68d231b6a34dc6ce909d1aee361a7a1c98b023226344a5899308be24fc4a389891fd22464a498145028e09b41e7803b210e4f44816878f0f1a451c28c91bf1e8641b48f791e51fc23bf4980548d93121dd4a46542184da09bc09f4e5193225224496898ca8933eec01d8fe6a517147c93954339f46052c34481470a3200ec81693d0a927264c0b68171029605449049257077a08c47bf87891f1a40b27f4c18f0322240499088c4a887262c4c78f7524720c344c490892302510c4a5899308be3dd47f49489131e4f5c49f894724720c344c4918116260c2c1818cb7211234bc4c590df1a0a07647c78beb1ada30544c691b30d1a524c4c6868d11ae50cc2e8930304de00ec9459132a92741fc08c9493289238d471b8e4d287e4dc488d814b0baa39441f7813ea927262c0e581e521be264c6b68c15289210bc79e5443a8aa10cca219488a813264c8698cff1a22502279ed17528564fa41f79240a89351246718de7233e36ec79e4fe983b2262c7ba908902323fa4136826f131a5224a19868d027e03e4a494fe99fd2262c0ec898f1eea4f5c08c81cb03ca252c4c9845f24720c344c491811a0a2c4c1858303196e42246b68d2f19c63054a4490df2842262c4a5899308be437c91c898f061a26248c08b1306160c0c9eb8cb7211235b4697825f285636ec9f494571bce5172a10d4211c9a0984a448dbb1316252c4c9845f21be076408c81cb03ca46046828eed1ada338c60a898d20321a34a1a8de724a64fe4a2b8f2d0a3e4fa4a475421927e251c4a581d917d6338c60a9175131a379c8d9868d1e6636eca104fe983b2263c7ba93d7131604640e5894b1326117c91c914521123fa4127826f210e233c46b875913224dc43c4814b02a250ea7f4c98f1eea422491c83030616262c0ec894b1326117c9eb8119039607947f489931c9a098484388cf11ae26449b888d90296054409f920906d249049f44fe9861a26246978c151fd2252c4c9845f131648e44c7830d13120c2c181914527ae4224697825f2856421c467899127d22364920842f283d3fa64c581d90232072c0f29145182a45d4a0f4f3182325212a24c3f1131a00e4a1a813f01f2446aa49d435223550ce4c6868d0ba244cc92986d5286550962e892818daa3f5aa2ecd052031396691f922324ca39647bf5019927e251c4a58beb131a46cc3469420a8af10bc4828901248223644625421931a3cf446b85d1260644cc30d928b8dae419c9e84f3da8c62f547c794311946469c4c5899327de434c6148b991a822f145c29485281645bc8009259200a2eec5d08f3d179e2edc6bc8be3179a3f945fb8bdf1a7230345f98d2718423024688900d183a46ac8058caf1f8e330c6558cd9197e33b466a8ceb19fd3cf66a091a728c6328c6148bd5178a40147da92c1258a3f1496692d520022e845de8bcf17c62fdc6068c21201a46ac6578cc319b233b496b92d925c24b94a338d8b1afe233c6a091a728c6328c6148bd5178a40147da92c1258a3f1496692d520022e845de8bcf17c62fdc6068c21201a46ac6578cc319b233b496b92d925c2263457588330e1e174c42d911b1e7a50d42898baf00762bfc5db8fe725162f345f08cf117e633f46048d11183a349c8058d391f8e3f946558d79197e4b9466a946719d6363467c8d771a1a42746918d369e6722dc4588918a88b36a444b8daaa87708c492b541f931a46cc6f38bd51946469c4a5899308be46046828f8f13162fac65b8d411ada2f1467194632912437ca0f8401079e50ec4c6868d127e251ca2285d1260644cc88d86d71e6650d2a22c94b1326117ca4490df1f1e5214a22898d0d1a252c4c9845f230213a4a10898d1296264c22f8fa32232178492b850b0462515aa10c6890a3e5084381943704621dc4933926520321d92a22c77f292a08c492090dd24ae0da40a58144a83f262c4c993ef21a630a45cc8dbb210e233c46b8d7f170a502c80290011f6a)) (q (ReplayFast.packedGroup 6 0x40b4a2753f599d633fc68893f4a91b40b47c0870b0ed14936415891a9e4b252c9bf544da89a1da2a3fc45308814f8e038940ea80707aca0154779e7e1a1a7bac1d91ee93d1615982b121b9524e6d192ed27da467e6d98db5210a364c6ce544384a2092ca384f178dfe493a7bacf7524c2262a78fcf1f1e2e47927bacf7513aa41fc4c54f759eea24bc4c654419b3a36ba7bcc99301fa0eb482d4e5197fe1a546004f759316263c7ba923906160c0c72893d7228a42247bc8f6f28aa5104a2188d904de235c8cf542182a24dc2a20cf791ede51544c78f752112093c91c830d13120c2c1818e5127ae4514136826f2886467ca2088e1127e251c4c69435287e1a3c345866f229250847c087090fb61fdca49907aa883467c4c6908728821454288850b1e86488c816917b0aba1e247a2876aa88324fc4c6943f0d1e1a2c8a3878309ce51047c053bf931a1a3c288943ea8732634368868b24bd524e4b09304a8432624273907d2841467e4a5899308be41fc08c81e5233e103ca494f79931a263c7bc88d720fe079408c8e5111b23dd491c830d13120c2c181914527ae4224a21943913264efca3b840f085e10cca4992411c9a4fa49f153bf932607948cf9455218a10bc2198789248208c4a4ad3e921b9467e4c981e50232117c86f919f028a03dc7988f8d205a1e241189495277e43727bcc98f1eea48e41868989228a2634a218f7928fe3c944c78f751ef248e4186947f2886451449f924c9e4b43144c6924d27a21a44792542399f23434691524d931a493426b8f25228e508a926c8e727a249344b0948c9e4b00eca1a943f931a494c5099254a8ff26347bc898f1eea48e418693d7288650e44c989891ca24514844947f131a3de47ba9239288645144a3893f287e00ec9e8924d205a1e3c4b091bf14263c92a1fc98f1eea4f5c91c9145061a26244c69443128e3de4a1a943f12c24f32a1fc947131a2624a1a9305279951fea2a818f032210cc99090df210e43143c1878909ce08c4a3f90dd075a4f4430b861b287e47d2926c98d27a24c1481690670da246fa9e6d3cd142646fc92a902d227e4f449ea861f249a452a9e6c98d286a24fc4a38989279a517c8fa92531dde3bcc3c58621229644fc9264f799ef2263c7ba923927ae2634a219439132646cc5ea91a719462fac1868b1306160c0c6148e51196e4224a248aeb178a34bc6718c15170a502c83f811922de400495d81e5257a4ae495192c117762edc9628bcf179a3f145f18bdf17ee2fcc6068c0918423074806900b252e3fe496a8caf1986336467692d72162103c5cc92a92192402494a9169195632fc66a8ceb1e7a264c20788e703ca04646bf93ef228a35046b6894d127e117c6829493007639347cd89051152379ca044f9b9f3652349e84f3da8aa10bc21994931c9a3cf2858cce3131e3dd49eb898d1ca248e4186811920fe3de46bf9443287226248a290b12892263c91c830d16262baca0592bb20fe264c9eb8cb7228a4224697894d08be341486f919f1f823fa46f34fc182324dc401d91a7194630546148beb131a46cc5ea8bc5281645bc95e92c1258a3f145c2900125722eec5e78be317ee3034610900d252e4b549518bb7179a2f7c5f98c09183a402c7fc8caf1986336467692d713264fbc6a08d6d131a469c651946327a23f1c8169147195614449298cbf01f233540a28ceb07ce5022858d4550866437c8cf9371007643149e8549393264dc40a5920927d20fbc09f93bf86d24902862d02d228e43127f4c9051fd150266dd9408a33f264c0a58151265e495c7c68231205a1e227bcc98f1eea48e49eb898d288650e44c9830d131239444198f79233e239c20793bf131e3dd48cf88e7131a3de42eb88332472510c1869145127e1c3ca49803b28be202c84153bfa8aa248c219896111561c3c2eb8993277e216c26989f321ba48241188fa32162147c33f519f931a3de44c78f7524720c34419944313124514844919f131e3dd491c830d131a3de42eb88332886451484489471fd224fc48c896128be00eca49519fa8aa3e74491818f032225849909087233e00ec4c6919f286a186c8ae52bba5763f048ab5493928e26342eb870f286a4f3442d902b24a61e2c445914a9ef320cc4c6898f1eea48e4186898906160c0c72893d7211241fc08c94432872264c7bc88e7081e524c4c9840f11ce079408c8833228a24fc22f9385007639347cd948d2866213c3b25493a8aa248c2198961270a00ec8cf4f79931a50e408c8833061a26248a28f79131a50e44c9811910660c344c49145128e3fa449f845f1232437c4b09493109e4a242e7908f00761d94816914720ce3e3428c859f265e41b48f281451fc213a41f392ff210e184c3084f79a8aa3e74491818f032210cc4b09321210e3de44279289277e00ec8474f79931a524c7bc8691221e1a1c3708f2f27013e6e4c98f9b12c24fa448c93e3a85645d2a19d14528bd4e169b8908f02960dbc9045381a5fe3f82847d371027e052c0a883672411524e08c914529264dc401d945fa7a240b43c78f24a927524ca2f4e5183b23944930898aa79b26344c49435223647d4347866f1f024f342738551284347942d492209ca339444ea94210232262aa10c1d9039539464c88e51125a2632728ce511322263c7ba9239061a262441993d72842) (q (ReplayFast.packedGroup 6 0x42f61dd899ca25f36a46d5912f217953de5ff94f7180156060ec8140aaff05f40c0899caafb01ec9135555875e0f144c98f7f110e5552abdcd271b6634e46d095112af354346c555778d92236c8fb55759326100492b5573932610049045571877a21f44c9556fa14247b2ab6c6472ad725344914f959f2a267aab4c6e70cfd559e03f82beaacb1b1cab1c513246d5586a5b8f8b1efd557e31e892f12455576323894b1245556e7c582cd1efd55660809256aaaf24bc8fa55559f163e02aa9c723249d55467de8f80aa9f262c90d89b52319553646b88c6aa9745e4343553faa7e2632aa4c1f71f4155164c680f501e65512aa3c9870d9600d49105545a3ea24b44c85543a512050aaa0c6c50d960502a9fc63d22b954f67e48e6b23e14a2607c9289132154eea988e551d3e3dfaa9cd1a719a954de2298461123d54d63b490a71eae3e02a99c94b122d54c64c480c700ea472aa97d2231ce24882a96c47f216154ae5d68baf02f6060c7bf55298632549e03f82b8a1fb165487e4e85827e3a140a055259312478c50591e6aa47032c066899caa433aac7bf551f9b2a4b9c97790812a3636846d992af256642544b494c2aa3b048c09f4fe5a5763ffca558b12a8cf152c30384e926cd4b8e23d93249d1b3a447469038a927262c07e816d24354fae7c78f809d03264c92b920b1d024faa8b6c92f22d9507ea0f87d2a7db4fb48db9492a7db26448db8da325da53849f652e1a36e5194a248cc5259e427c96c92e125c6519c6c58d791fca34e46938d1119fa454c67653f5a36e5194a248cdb19da33549fa5001a7de2e644c58b8522de40045d08bb6aa3746dca335519a36e4fb2958d1b725614a96a3294491fce518c9f792a4aa2f5194970515fa89251948af52ada36e4ab28b1d3ef289251947f3946322c6367a84ed46521394ade9f792b6a2cf518c8b35165a7de518c7f3916519813f1ea318fc6a357518c8d552cda8c64b32802d3ef200954569f790009f6f3f9c9f78fb6a5734fbc95c5299a7de518c7f39298a60f3f9c9f79463260d400e9f78fe720054a3e9f78fe7251d4a6e7f393ef28c64a6c67352a79fce4fbc9535291a7de3f9c9484fefa7de3f9c7f74ff7a7de3f9c7fb4fffa7de3f9c7ff52bba7de3f9c95d528da7de3f9c9468bf4a5834af496052bfa57a4afa94ed3ef28c63f9c94e52efa36e4bba857d1b7215d4ad68db92b4a2d746dc8b552afa36e4aba972d44925c9544ea2492e2aa2351947f24fa9a8ca34fc7d4550fa89235daa86d4491af1542e2a285471ef9542640891f6aa0f11641fe831303f611c48f055058a8a151c7d75503820648a2a80cf7b1f9a08b415c54ff827e396c0a254fd825204b47bd54fb9efa53b438187d0a9f32f545ef54f78d461a7c7c054f5861241a2a79c1d9024a04fa831c23120c5487e90f89b1247d53c6390941ca9df1f4c51287d4a9db1ed43db8f7ca49b252c495924ca2a3332c8a88ccca9d70b1c167899ca9d314544c654e7849609447bd54e5824245da8c3d187131d538e594859d164d53866d98db521d236546ce54df931607aca6ec1052319536e84092b3212a530aa6cc681143a19faa6bd1711175535639e87411ef9534e31b898ca9a3235c9fb54cf8d1e146434154cd890a11ec88354cb8e7e2302a64c87d077e264aa63c98f049e3eee17b9077a0ee41827dac8cf11894af69f792bd1f6a45bc5cb4fb5a00a3ed2a24cd6d109635ba9f7cb4b27de2d2c07c8b4ca7df26449448b4ca36f46dc4c993ef13153f9e7f39449130e136c7dd54c59026261aa61ce11201d53060f7907ea97f264c92b8fa51dba4fa2a52c12d03b2529483f54a182465282a5ec12507fe0f82a5dc123293d52e628888030f9d44168828992a96f225c44a8f80a96b103c20088bea67b05b499e54b39312146488e867f09d240fa932d26724ca4892a58c94b107a248aa57c40f08022312a56c6fd0e2e493aa55cb29019e2c9a7cdcf9b248552a64c885d30e0a43baa53c22f06120b0aa52d49f005e053c9b854a39efa432c2f3903ca9430114a4fc02f2439527677c8ef723d1526e8f78f0723d152664c88f8126b21c2c7ac8768a92f2534a2a5483929a117c161504f930e165c26a93ad2467281491953c98a324f22a17c5990b36267a9d6d3ad130d477e4c485950a3247aa8b6c7110a261f42a0fca070fb150ee4c9883d11c6252c38d92491eb21e229abd28b140a4d5a87fc9891f02139c87f548f9312165428c91eea7f30c248a2902d28a64d6a80cc40107c151760ae815b241151de4c9883d1296238c2f294772485515e3b3876909b6236409f5301932248449158ed327d149be28f926ea1a72644a4488cf276252327e5c9870daa136483252cb928e3e729abc98d0d1a4d5a945c98d0d1a174c899535391b21d8a9c0c9870b321b4c80e510f931604143c3878921ee103c7d052ff8da61b6c833527b91a649ea836c7631ea21d82847c98b008e262c2068105025a3e82a19c6dd0232072a9c2d1f51e7249529e2c98d0daa4f128abc22b245d3f064c484e71f813fa6019921ca76b263488c93b49e1f3c4478792349f832624292907ca81301cca074f9b9e9e491279ec449088611028b4c5a10b3e267a858c1d9024a072a7fcc98f04b24a5e18491a0a817139c4c581ef1311517e92b9209044e4f367458f7ea89f) (ReplayFast.packedGroup 6 0x4faab4ad0791e395a4e01d80390ecd549e22e9526ad234a2488854f799b2454c6658ccd2cb232ac3cc94f72d1f402c6048c1cad1b0b4c934568b887e10e40e45689aa1e361ab43ce751efd59f6b3e8916ad0b4a2409f5603a37a580ab41c5132cfd5a060819276a01758c48055167ac62459a806d63120194b26b1892c89f8b58c47e25299ac624a62983d631260d4a6eb18929aacff24bc3e8567d943e2482b3dc45d00ee0af29f5d3eb1efd59e6110922eacef20f447188c4aceb364c4c98ff11b424fb49768d872a3235fc8748db2aba3263428995d0ace707ac0e3567180864872741c993045e466c7419256acdf01fcac8566d820a0e92b35c2c31cde0ae2b34c45108be247aa05d03128164d6ab33c987101a136491b5665925e1ebc48d566393120124a0b56618a861b1c35f565f906e570aa61ccf91a264b7cad992e725de4204a61909525664abc6d98da12af2573c6939319235e3412a30cc0d235246cca30565d931a451c92f554b839642b4aa5565ba05a464426b93d09e473c8c3e587c92a6955c6ab894c91efd596666587a31999595e6058bd5201159566be8d86aac35324ab056538f9a1f2c8f956519b260e3c6ca564fac62364c4c9929f181230748058cab197e33546758cf91a1a348ca878ff11b424bb4804929522ce4a4c984930b261e36246ce8db5255e42bc8408e4f212a470c956964d9b5e36c48748d7f2621592e944922aac932634285864123e95586ab89560ac8f3a0c9055645a2ae47d2afbc7ef2bed38e64c981052ae938fe71f8e392025590e7d1903cac8318fc3208f7cac7f179c8ff563d8c6a52c2b1dd47d0792230ab1ccfa30bce262c4c9840d24ad58de03f830d057158d64c385b709aa48d2b19c9410d221a0ab18cc2b22ae30a295cd2b917322e82b17cce32bf23382aaacda92aaa36aab16d217138a4842a3ed47d2c57238c4c95629931a24b48fa56278a8e4dbaa16d31f285958964c6863d125e144c94486c723e9588e2d185a91f0158864198990ac3f13a47be561d85de586e17c82f31339492e4c8924b144e47eab0cc5490a963df2b0bc17302de2672b0ac50923d9584e4628a191175584623f812f03a5583e4c6892f0c6a50fab06c989061a3952b05c993220a103411789ed241957464c6892f0daa18fcae856098c5218b48fa5607970a4a8c5db8bb922de2e5c954560583b242b685681caac074e147c056018d1e1a349fc55ffa2f207ac342534f92ce1b9c2a1934eabfb259c8b886e70a861afaafdcd231a4a46bc682930aabf30a944c755f78e1a507a875cee321d557d6a7695a0abe7261c287859521f557c66d7916aa1d745ec87552c3925657b29fbc8d127ed4b1e96392c317fe30045fb89d917d557be4c8892d21dd57b648c8a2312414b962a4854b1f5d3f1e5898aeb257554364c7829f29e946b64c48fcd061a3a7c8d64e5b9322484c0a2813f1cb643d2a8bd5172a193ea67d4950caa273ea4a89500ba0163f1a802d00517754ae695c8bbcaa1b54349724ff1aa1a36328d5d1ab28c63fc465a55eba35632c2754d1ab195d544669d9510a2af263436e81e3130d517ea2f8992ab8b3bb4ae24e3d9c7a455aad0cee72b414d369a6898caba72034ae9556b8f5e55aa7eacfd51325551e3639546a5c7121497154f18e7a53c2a2ec98f0612091c91d5357a6ae2632a40c99302b60574a40945ca8671b1ca1950bd8d8e1b7409181caa86f1d14a1b54538612514a7b7c9d71edd4dd622f9374a6f311ec9bc53238c76142c99151999326114c8cc54a39dd2528aa4fc043293d445e6d48dab222e42f2aaac3c72aa944e619a829f045a44e274ec9931d3a3aa41cd55e98c72172c30191feabcf534c09386b7038d5796a74897f00d13f66a748fd8a5474adc951503ba2f21b9c81d55e391ae41b2af0c70f119e1d82aefd14524715776497891cabb70d1c1a48f7aabb318f448c55d7a45e3deaae9c5132ba5575626a8766aba71c3c49c87daaba3172c8fa515d931a144c36a915cab9f34e4a88504190924102ae2d5c51321573609680472439572e1f99240a2af4cd48ab55c991ae13643b055c78f5e24bc31a9496ab7b1ebcade55c5a68e174c92555c38b9e47faae0c83d299956fe49b91f6ab7b3ebcab5547f831251faab5c92f0c6a55aaaddd4a31ef956e61a083431ef544464c6911123e956de18782eea9473b94770863129454e8e38793a2ab6b26248e589b5217d56cea8b9512a93f046ca4f55b1a1d2264aad7cff71fde43248b78b96a13b348ca87d50f1a6e4272ad6c88f1b5542664c48049213156ae4c3902713fa43eaad4c6e70d7d569e7248e4716522c9ca1880d3130e538c4c454e1a9c24abaa06cd11281a5442ad2d0852152264aad1cccb0f263332ad0d1030e0e493aacfcccb13ce3332987d30f22bd56766bf8d86ab3711f44c755998c1a210445d55978e7e2364462559592762632ac9c6330a464ef2ac8c98903da472a7eac8e31fa9563e09081231ef5487e90f8986a2232874888558da7d2038407390f4ab173a9c7bf558997d646cc5f98c08ab0f264c200920713be55ca7f2c98715fe3f928add15b1315561673b9268ab0700d40b881489d43495c7509208a3172634346943ea31346248c551dd819603348ee9016a353303c8d48beb17e552461c283870571394672894911f01))))) (q (q (q (ReplayFast.packedGroup 6 0x546ca6983d307920f64a3e964b1316263480c96011325593eb27898a9e9b1c248af8f4d0fb5593e4c6892f2c9e0f4c1e483d707b20f5480c973113255cceb99840113155cce39f9145132651dc4a594b327f1546e98383d907aa07244c68513125e455c9dc91770792546c31a898caa3747d4406951b131550ee40c8782ae5f3f3483454f5abf253d2790cf531e423e02b98c63512965152a7dc80d29f556aead590fb09b604fab27d64f131d5cb64c6892f2961593e98383d707aa593cb9694d3087e5cc44c9894b131a144c49783d307920f5c1ec83d528fa5cbc3db87b51f9e5aac8a283090e7e5804a1d9732ae5f264c4a5898d0a2624bc41e83d307920f5c1ec83d528fa52c4a9f88b520d25c0c8a283092c0250ecb2594f12e5d5cceb25972fa2ae5cbcaa55731ae062622b97c5e72232448c7be90fd09d25492b96d30707920f641ea9177277207244c69157125e144c40691112a36262ab8ad7151f015cae31f864129f54e964c693a50faa3d4c91592172d1a4a2487a92531f164f82b94d72526115c9e07994f29fc734641648d1aa5573c1c91a52a182a205129f7c881110a267ab89c9932e263df27f3d2890289502e816940aa7571a3c34693aaa8c74dfc862515f8f0a280c3c4564f8802262ab2accfb1a19546e0e49157280a05444c48fcb20ca136caa1519583aa07940e7529b89d24dbaa9fc63324dd41ae3cc8f809d7b07540f281caa8df0754a375395931a332c6669151272a1a344999252ac6333c4b184edb8d1e1a34a0a87971f013ab684090951c9d59364c98d931b3a5932959d2b321293c6e221844513394c1e1e483d32c4a4c1c1eb8f1b07aa150c4c48fcf2a0a259c75689192e075c0c4c74ead8d723c6a983d595125648aa78dd62507a60f241eb83d5131a18f43638513101a3c6cafc930703b607540ec908920d248dc7568edb09a23af47d694eca60f3c6cafc86c70c7a0f241e985132c9624bc9c291f5131e0f5c1ec83d528fa4c1c7fc8fcf2112262405382f90e7e41ac09f953f25353c6e363863d12ce0f241e985132c9624bc9c28f1b0d7e263c1eb83d5232a425c99c96c4a9870a847fc53078a264e84b8c813e9e3724bc4c7863d07a60f241eb83d907aa51f445c88b10c1e18344c594ed20323ccc4c982a129e245c48938f1b27f24682b64d6c915d62bf44c389891626538c9834fe595d63f92b6bd6d7298559d6b6b9674a7db5b5c7f893ed2a365952b17d6d72c5e593aad7d6c915d656bab18d62f15d65b24b18915f28c63f9c9f792a11a65547eb6b951ea8cb5b5c9f653f5ac5e5b5c9fa52e1ac5e5b5c9705449adae546aa8cd6d72a314a96b648aeb2c5e58c495251b7ac5e5b245759631236e4fbca24946528c63f9c9558fe2a2c758bcb648aeb2c62458a984d62f26114596b648aeb2c62459296bd62f25ad427eb17909e9f6f2bac7db572595d65b24983500395d65b24801528f95d65b2494752a795d64a9a948caeb2d924a427f7caeb2d923fba7fbcaeb1fed4aee57592baa1935b24864528dad922bac94652c1ad924b0295ed6c9257a2f445f4529dac5e5b24575963125394206b6b9080a12b5b5c84a5723ac5e33aab90d6c9179d5c7eb648bccae3b58bc676571ba2e2231ab8cc80d09b648dab8bc80d27495c5638d971526b541ae406898b203210144c9906b1dde3bcc3c5871b2e2a4672835c98f0a261b1c835970f234200ec31383032c2e550ab8aca030f09430e86191eeae27432c2f39244ae232074274877ea06f264c26a84d11f02432c7cd564b9fd6592a889d113206e419ab87c54321fa15b2b86cf532d9d5c2e7a9906aae130c3c83453e18d1a4f82914c0f32451592e92a925f2b2a592ab83c0332ce15c1694491f4ae070c3484b4ebda4263af494dd22b1d8a484a94cd6c92c5e2bac94c93092b3e4a6aa6dd6d7256a536ab80c84b107a40644c956ffa8e24ca2a5bd5711f1a52dab7ecf9313395bee6058bd720115be62af8760adef23640a04e3988ba38e2b7ac5cf2bdd5bceb648aeb254e45bc86456f189c64edab77d009200f401c80556e780725b9ab76c83d23b15bae46c88bcadd324b4aec56e781e65b961f8813eadc7233c41988bcadc303cc09f56df845a0af2b6ec6e70c5e4d42ac5ce771cbe562ab6dc31723c13a264198fb49d173a2c7448146adb3076446788d913224cf4798559fab3e32dab6bd6d7132637e44a98dfaadaf37e422f8dfaa57f5b245e792bea3532fe48d456d592ce5b4e41e891ea03b409c4ff901ca8533cfca14506b8ca6475491b8f0b20d55b4608f898aa8d3133ca3456cfa3ea41ac92a56cd81e64cdab65c7092d4d5b265e194d317895b1e4c782f72111397672e8f7ead8b0c344c456c3890a11ec49056c1aaf23682b5fc99110f247e2b5ed29522cd5aee985930ead730b044df82c2ad6f07b49dc56b5931e48ec4f29238ad674cbc07b8142ad63263c1879060ad5f2bac4c48b1529563fdab56d0f928d95aae88090689fff2bac7ff8fe4acaf2f845f99656ad533aa466156a7901a144c3e756a5a2921da2b51c7450e8e3df2b50cf7b00fa0ae2b4fc991119e47e27ffcfff2576538c58a569d8a4a1faaaacc993266a08bcaac50cfa66a433ab4dc60d23fd42468488a2d24855a661799060ad1b01d4b46551d805e5472b4bc92f0c6a3c729f5c2cd0ffa) (ReplayFast.packedGroup 6 0x3d469b88147251243ba7a7c9930e363d3c9244f578e36457c7ab8f510fb5611e57e8987170a262458994e32b5d5b3608b96ccb08b0c3491d5843861a559ac20c07f03ee47c2c1fd6752e46508ea11950eb07b3994911583b861a48e2bc6c16f2f1960e67f88da0b06f5b444c5937102a2074abc0c309048e5e02c1ac5432d8a461a7eed0f71fb95f1ebe3898eb06700e483f81512b0160c6665879d199960be870898ab05b5f2c94a579d8322063c8ba95b92f3960ae8ab9110ab8718c4ae15215a42627c490a58299b5236ac44483c722a141ae6658ccd2cb241aabced0132f3954962739524b04f455c8324f0b9e1648da97cc15125f160967e38fff27ca2bf2bf2cb8513162e648b797e4b0473cb4929582183b25b92c0fd5392e45607665f97ecafdf5c7465f97eeb0371cfc94d980caebb5d744c4581992ce51f4419873f1f69605e0178f7ab02b4cbcb0b83032cd55f7e18697deb027346468d981185920b444ce57b5996e469cbda56e580725b927a7cf591e9d603e072958ca943096ca50580d908e41e49378faeb017349cad995cf2af2547ac04c38d07160eb4a905807824604847e697f52b1d60166938cf92b9e34347d4909d27d9600e610900cb00319cc33e9454afff263c24297fd861a3f348c357fb9b5255c46d557f9976e5c7abfbc8bf147622eab10c8d907e2588446157f5a9ce4cfab50cfcd2d414b0e41992c2afe7556c9874e3da02638f47bd57f186060bcc91c57efa5ae5eccbf6ccd52e455fae497864112315fa601c95809fa707dc7e94fbb848e3eeabf3c989290a405cbb857e5a5524322bf1c98f05424a5e94b898eafc300ec01c8760aaff346468d974305a20b24abf57df80f60ae2b27c80d2c9d5f76322926eafb7230450d88c4af231cfcbc85795af2a36aabecc30d230d5f5e68291512ab655ee66c92d92e3a56cc67e92e71a2255eabead78f13115f4e8648be0afa33ed446288d924555f3e4c48b1329c64a32be6cfa92a1e59d2be5d0c920115f266ce90951b5e4ab48e153eb9a32346c92c93eaaf8f0c348c350b78bca222485b57398a325ce2be2ce4f2f874ab4be0d1c321294fae40193eaaf7f4024b5e57bda5ae5c8cbd9573d92565cf2bddc70f2d3d4be676e947d25f15ee61af8144af6f34145fb9461184240347548bf318124b4c6618c1d19b2402cb8e8cab25ae5ed665f93f4adf72f84b7d557baaf6546297ccec11d1e105493692f908355bee5f5958917e65beabd9cd0519fe536abd8cd9d19f25ebe6c397ad9a1a4272885c2c3057e088c88557ab9256248abd4cc1d20155e9e8648be117e55486161966b2a415e9611482b8af472bf44c389891626538c80154db9a224b7c98c95b32b9e4b9cabc8da11b664abca6d57a181ba2672bcfc07f23a15e76114922eaf3753ac03982c09d93112476482c2af3320a47da5291a522459abcbc07b23e15e561e283c71efd593e816964eaf2713543b1579190525e444718a1b1f695e464719120a48f407c9fe8f81205a28a43849246a0ef41dc4c7519d9b5252dc6d555fb99f6343467895faaf1b077c0a055c38bce570abb8c0752b695a2e4c5968b2ee2264c1eb83d5131e1cfc15091a1228a0c344c4978d0dce263431e934b28ee4672bc7d6191efa13a47df578d9316263ca8d898726f25dc2bc5c83f29e15e2692a925322ae3f9abc3c6092a995dde38788cf2eed4ea69d48990ad3717242f1969aaf0b1e4480f56cd83165b32886d10d22254ea649c93a8a5fb4bf426f5783925e58f2bc0c2a105ee0bba791c2f7119e24e49c691b90a165a8c791577f8a424c8abbec9912ef71c3c467893921dd5c96b929299261246d46515779907a259c4a4955eaea35d444c857778ba6216abbad2932611554e3819552aee70a8417b932ca33b101c8ce84e7205a40c2b96c7f329dd5a2ebb889932a36261cb45972d2a36261c1ec83d529a645dab45c1d907a60f641ea88b51222263ca96968b22f23dd2b4cc3032d315dc64c9898d125e5cc2aecc92f2bb15dbe87c9710a83f407c37f941eaedb2ffc3498c00a78b263436a93c52ed74d347c057699f5e441ab5dccf12d755d36ba989e92e995d9e49294549e2f1c5c78b536b85420bdc9b5554d8e7e55329a7c647269d5d967c19128ae0b485c90995952e095d8e38787ceac2b1914b0a5761a1424f3abadd75b13195d7e150898eaebb548c7d8575b92725d662eb91109e173c2c8135757931a144c7d657558a263eae49c8faaae6b5cd44c9575390264222ba8d3b1275158562919614ae9f40b43b5548fa28a0c34a47574d9026418298dc707263557c697395792be15d2e8b594daae2f144cb8b574989b65d1e406870f0ec15d168a292689d5b42bc8e18eacae8749647bf97419a320b3468d573f919e1cfc46350ff901a40b47f6548fa91e43faaf8cda11b0e36cc6ce95f129b5556e68c8d1b24b2556c873526f8a1249bab9ec70f0fa15cee8ab81cead7f264438696be9e9f3d3c8af57399de63bc487e91eb1406523ab9bc993268e492485b871b0bca3e02b56d02d2d595cce4c88829119e1c3c9d690ef2722193c9c9573592a23f52a8dd51b131d593e9e884d523214c1e497898caa37546ca69930707ae0f641ea947d2c9e57e43db87b51f9e41a4b9a9157215a072c8bc9732ae6b1cfc1eb964f07aa57e4834898d0a26)) (q (ReplayFast.packedGroup 6 0x5edc82e96d119464a2401c96c704da04faa3dc281252d3b4e9fa8cbf1956402c60e958917be5c7cb0393a59f8e3ffca608afc9e9b361c9578d9d215e36bcbe2d0812f89471e4c7847b05423d5c4c6873f238e261c0ec898b0232498483f94d3032245e40a88f752727212c1999335132200bc467870f12723d428e3cf57131e0a8423d91c7272626241868f4d29a620344c685130e7e51f4497842f274a0e3490b88cf2ba620cc9ab97c71f6a593c7f6896112ca61a29d2c98d125e2034289873f08a2498cb3597171322485c87a8f8b24723ac47a993a52c0623647699157225651ecc2758698ffe444ac27d6d103953d369dc81ef13154e4e7ab898f2726471c4c685130e7e51f4a9f8f4d29a6063c0c8984f20c60e34116915f1ef6451c7c1842f286e446c9fd9216b09f51f44c68f5708a2263c1509393309e471c7a6898b0232102c4e483fb29a62034289873f08f6437475e892f085e61a4a3c971726024514181899d07de48ac944911b1ea6451cc335301931a24bc91c82c330123ac47c58f5326024f84c315869931a5c5c4c85867a8d64f827a6c98d0a26203439f847b28fa24bc31a898b023245dc930915720ca495426a91471e9a4f82c31d2892235471e4c683332e2e2642b99c30d01720ae283ed14520f94e4e206898aa12b3c6c90b4e4f90663ed2be4d7c91c9d470e85792ad2102470c7f99095201d47ee94491fab09f613c9c993e513154e4e7ab839508a2263c150984f08f6498c1c78393131a261c289880d2726261cb8b898ca727264490b95950faa0b244c583fb0816046475e8f1ab09f263c23d82a11eae0e541c7839313121cfc4c583fb08160464c2781d922ee40eca698f74b09f2634150847b1316046422889870a262034c27898d2e2e261ac27c991242e110c22295950faa10bc8ca899d06060b241615217a42e2642bd7cd052ab645446938cd52b9e5c8cabc8cf92f5e5192c15c1412a8660aa90bd217138a4842b0fd14527f23b64b4d961f20613b663ab902d2d365e3ab16d06322bd3d5e7ab89672c5960fe96a909f17d62fdc8d98c0d1afe26446c989931a0a2f7cac48c23201a3aa46618cd92e3a33f468892df2b665edc60e8da91b56402c44483c71956556c65f8d2719aa573cc1f543b89ce50eaab7c989061a42f415081d90d7607bcab791ed231e054c02190a126e245d49cc809b2a464cb476c8e97057142f61f78445217955bea0b86bb2add617e0f781d2a17b0be40f09240ac5b264cbc1898cae6f03240b892009f3f147c9914f57932620f44c686351eae07644c78993131a51f481f898b02325304930907f02a258144c491792696616c15081910e7e613497c95b91ee9613639f81d913224ea4467870f1dda61349fc8f9eaea3264449c9750a5f30764091802f26e24be40e554ad8e121e2c3b35633964e5e8606d97a0b0bb469c66a58598c1a45c4b51941cae1b5654b864f9ba7c219a43328f9a9eaf264c41e8f57131a61644c9585792ce5762c2cc92f12ce55727abc993107a261c4c6898f132651f47ab9859131a263c4c9947d30ae617449796330312616ac2ed47d131a615c9dc985d03d6262ac2ec987277245e4289880d1326252cc2e86350e7e52b48764f579eae11ecc2d4f57931a24bc7ab94d313120c34289880d1326616c150873f0322063cb81842f086610f48c39737131207bc4c55737ae6e3bac7c584d527621e4486993532c5a48ac94480f72222548485e985eae6f26344c98513129624bc4c59433237a580c9d49737226258b2c2fce971ef53d5e4c493b903de262a889c98d22264bfc92a5633a9a6261c406898d30b60a8439f98652f16448c2f39633131a144c7ab898d27c2580c92985c91f02617c4c55633930e144c4068eed1dd613543c884e727f2419481891870db61b4c2ba88191042593cb19984ea1db4d2c9bf8f80b0bb261c26a906522ae49844c554ad93263e6ca5685e7224561664c9883d131e51f4c2c898930ba263449794d3207e261c289899330b65e0c150873f085e10f44b289612f8e43b49c991bd2e6650cc4c55393931a261c28989931296490c406902d2c9e3fb446c88cb2c5a48ac89892891f02446c26a94150b6e43eac2ec989131a264cc2e93b903de262a81fc48508f624bc48c573383de262ac2ec47b30b5490e4c6892f2232490c79d8f3f223543b64c888cf21d96166a3e898d1326263cc2b8987101a413c289953f30b2616c4c5985d29a606244a5842f087a5ccc81f8993129626344c3880d209e574cb9b8f29272614648e3503fac5a5e2c81f9862b0cb0c249ec9096b0c7264c4a591311f0251dcc30ca0b1f7940fe4c3880d2be6533c268903eae6726444679732b0bf4d2c7b9d17928655cce4c3880d209e144cb9998511ee6407436d90ecb0bb263c4c5898d30ae26344c3880d209e046431a892f0a2607248ab970d20395cde4c9894b2e6d616e4979730b0b32634bc18992b0af121423d892f0c6a2462c2acf2d1ef9508608c81b12841471eaff9432a1db261c289880d13221c3c49c95d323f221d4876901d21f61b4c26a91c72751614e9f08686ae67261c406904f0a2626449d489392e664d2a7e9cfd3131161464c893a91e4e574ac16d82d22cd453e6d48dab21520f1c1e2914eb09f232c4cf584dafc2612e9b88f5112722642c24cf912c45) (q (ReplayFast.packedGroup 6 0xa8c14f958f22ee33c47e38ca31956454c662898b2fca5c74967840d20124b5c67e8cb7252a34448d38cbf22ce4b7c66a92932e464c2498c95fb2b9e543c7d493ec9f8f263c17b803920ee09b4a738e7b027d3eee7dd898eb09f076439f8f75210e45e4c2751bba94a51ec5c2951525724afcb908bd517c64b1c60a8fc5131a46cc5f58bf7181a308480691ab238e616c6ca8635125e379c7ab8dbb0a26263c8dd82a3053e33c4b8b958f132235fc8428fc7196e469c96a909f1a5e262c800971f17be5624bdb8c1d1946402c1f895eb21ca330cbeb868d270a5e248ab815103953f1e7ab840d131546eea528b852a2a4ae495f972117aa2f8c9638c151f8a26348d98beb17ee3034610900d2356471cc2d8d951bce3d5c6828dbb237626446bf90851f8e328c75497b3294a263c184828120d15ece65b91a719864b4c66c971d25ae34bc9fa8cbf1956402c60e958917be4004b8f501192c2234c36d95089f8f3d5c8e394a5237626448428d7f131a263c5c2951525724afcb908bd517c64b1c60a8fc523662fac5fb8c0d184240348d5985b1b2a379c6828dbb1f8e0c248c34fc7996e469c96a8d2f2f8e3f1cb03971f17be562460e900b2bd6330c66c971d25ae4fd465f8cad22ce4a54bf29008a3775c5c4c654a5a8f62e14a8a92b9257e5c845ea8be3258e30547e2898d23662fac5fb8c0d184240348d591c730b6365431a8f572d2e379c6dd8ed7131e4b8c24289911afe4214a528fe52c0e5c7c5ef9589183a402caf591a725a646ec15182e105b634bc678909f2022328c65591532e3a5eccb918cd5197e32dc206898aa3772f5460a898d23662faca528fe52c0e5c7c5ef9589183a402c4c38f57238e18d44c792e308da1214a3d985b2d2e379c6dd91bb196e2e14a8a92b9257e5c845f192c71f8a46cc5f58bf7181a308480691ab1fca581cb8f8bdf2b12307480595eb234e4b4c6618cd92e3a4b5c31a92e3132242146bf8d951a5e5eccb918cd5197e32b48b392952fca4022808c98703b22644a3e83f100724394a97922304f64044c2e8fd91d7e01b49788412b0bb076408c90df290946ee5c2951525724afcb908be3258e3f145fb8c0d184240348d595eb234e4b4c4c890851afe36546dd822f081a0c24a53966b172e40449548ca31956454cb8e92d723764324804929522ce3fecc2e97231a5e5eca8ddcbad175e54ac0bf82c5059646ea808c99107e20bdc01c824721ca404413d54a59eae471c4c68635131e4b8c4c890851afe11b42428ed728f62e14a8a92b9257e5c845ea8be3258e30547e291b317d62fdc6068c21201a46acc2d8d95125e379c6828dbb0a264004b8f8bdf2b12307480595eb294a0a8c14f8d2f19e2563c8d392d3213e5fbc7ab840d13155fbe65b8cc319b25c74bd98cfd2e46344466a92df197e56cc655951f194655e41f895cf21ca349caad957f0d1a5e22a52cc15131a46cc5c2951525725c845ea8be317d62fdc6068c21201a471c31a898f20025c7c5ef9589183a402caf58f5725c626448428d7f090a4afc9638fc52356616c6ca8de71b765294bf78f57081a262abf7d1a7194634bc65b92d31956454cbf754a5a34e1cfc4c685131eae471c31a898f25c626448428d7f08da121476b947b170a545495c92bf2e422f545f192c7182a3f148d98beb17ee3034610900d235624bca2a8947127e616c6ca96971bce51f41f8913921ca529465b92d51a5e54e4186898b139204640f78edd20c60e34909970501e64bfc8af878521ee5e5c8b05539970a545495c972117c62fac5fb8c0d184240346dd8fc72c0e5f94b8f90092df64a5460e9167201632b4af59153197e5c74a9c97bca2c33deca738fe8a1ab089c93154a59eae10344c55807a772072c73298069da743f489190fab0174b64688980a9dbb437c1f8966b28f260547bf9327006e4a24b228140a8f7471c4c6863530b6379c7ab947d1096263c81f947b05460a7cac78edd2b1e33c44c686351096263c81f8d2f070636a45c2951525724afcb908bd517c64b1c60a8fc523662fac5fb8c0d184240348d58d951a0a36ec289880d2e2e5a0c4c88d7f066e4d948d38ed3081a262a769ccb725aa427c4c58ed30eb6539cb838fe9294a26240ae93009da7328c7548cc31da53b764c381d922ee072c73f81951dba3f340cd8199005e4354978916106aa4dc4a108ec11d1e104ca50926ca8f726348e386351096263c81f8d2f1eae0e0c6d48b852a2a4ae495f972117aa2f8c9638c151f8a46cc5f58bf7181a308480691ab30b636546f3947d1b7651ec4c691c70c6a212c4978919131e40fc69789611eae0e0c6d48b852a2a4ae495f972117aa2f8c9638c151f8a46cc5f58bf7181a308480691ab28aa251c49f985b1b2a379c6828dbb0a262034890898f06120a048345121996e469c88992d5131644845c2951525724afcb908be3258e3f148d98beb17ee3034610900d23564b546978d052f8e3f1cb0397e52e3e4024b7d9295183a459c80595eb195a330c8a98cbf2e3a4b5c9fa97171afd44866518fed1d5235fc6618cd92e3a4b5c769547b930e3f940ec96072e3e2f7ca3d8cb7234e44844c5811920fe4984a1081510072328cbdb8d7f06c25ee2980d43320c944868d381d91a5e2e14a8a92b9257e4b1c7e28bf7181a308480691ab1b7626446be88cf2242) (ReplayFast.packedGroup 6 0x5adab6cc0cf1f615f36ae797ccb02b36ccb3fcdaf1d5b4abc9568eaca9cb55e46c38da11b3a36cc6d792bfa55e470ab5bc1892d6d3d5ea3e898d1eae4afc4c794e52cfe615cc0c892f0c7a259c78e884b108e20f44c8981513d2262c1fd840b21be1cfcb6c8f571316263cc0a829f05464afcb3f981913222634c2b94e50e7e26347cf811903b2212442389671f5e45c4bc78f83296a00ec7bd88d92dc15b664c881d902325b64bf383ad242d60567ab92bf2cfe60644c8898d30ae20f44248847109618f44978f1d12ce53944c7947d13160fec20590df0e7e6054831838d242e3b1c206873f131a51f48af8f9f1f493b1e4c4830d2db326244c881d9023207bcbf3953121ca4974b6c83ef1d8e22fca9191710d765d84ada540783b204640e081c32fce54c493b80f702da5b640a388bf005e501c8b84fa58e7e45c4bc78757296960567ab898b2cfe263495f9857107a212cc0c89910c7a24bc78e90df29ca263c86e98151eae4afcb3f98191322262c4c69857107a18f44978f1d109643741d690df29ca263c7d2898d30ae20f442589910c7a24bc78e884712ce43741d690df03b26174933966b05ae3e7c37397d11cb13e964c48fa5061a405c7668ed11d9e3b2cc04922b006a58949105815b02a2634c2b883d131a18f44978f1d109643741d6884703b26174c0d898d1f3e45c2c0dd2e50e7e21244238f9f3036396cbc7581593123e9418683ef05f20784b35980924824cbc01a83690279396e01d9264afa345c4b30567fa57e263431e898f29ca59fc4c8898d1eae4afc15097d11cb6259c4c5981513220a84228846b0856485cbc1838d1f49605685e873f08160fec4c4830d08a25e0c7d29063071a50dc90b84432a4656d403a98152da245c4285956eb02b52d446c90e530b93e9686f840b13920fec4c4830d24c651e47d298152a46602401a803f24023ec475b81e9297d396ea72898f13164de472d4fe39fc65bf48844ed986c60da4895c1451362050aa31d15726e1396e7ab898b081a396c4c782a129ca1cfcb3f8991257e5f44228898d28fa3e7c373946312ce44ac8e2966111b2211c42490e503b25e3cc2e803b0eae58b49325001a0025c7aa31c6e71f3e51f41ca978b28c61b9c9a597db1db2587c434915ea8c72194431946322bd587e37382a108a25f6cb0f8ed90572457c850886729b150ee01d93d0ac0f581cb8f4e5ba57e3d5c4c5840d0816272430796d11436263ca72967f1322396c85e82a12fa211444c6947d1f3e45c4a1d94e90a263d5c95f898b29ca263c15097d12cfe264422891712f16437c381840b1392183cb688a1b217a1cfca3e8faf286e565c83190e528f260540ec86a72b02051472c983700764a24407965d0ecd50ee4c589910e7e5e2c86f898d1f3e24bc7d794372fb64dccacb892320c61c4c469894728f26054bc49147282a50ec9f04e5b88f6263ab91ccd72e4559fec0c92bea5c30a0494b57d1a8fa212c1998991119e1cfcbed54e5a57e26344c385130d8e2034a72898d257e18f44c782a11eae11444c692bf30322644bf58987101a1b1c289947d2fa22624186892f2c4a47d492a92e124262364b3f970b0e06151439f950522e22302a72d857125e18f4a8291f52e164952970c38d3012498c7c596030e121ff43ed57d1930e20344c686c70a26150c83293ad1f3e4074268970d12ce5894afe980d0e8a5f4299fc247252d5ede4c3803903b248828ddd0172b6960de01c82a103b211ec7b79836af0311ecbc0584f854211ecbe34fe59f5e615aa24d579289142569f49094afd7212c1999856af9342bc6ca90812f91471e06691c6adcf076409096e6a38f26441998f1b2095402e655981ca57f4afc8058987238e581408c898aa38f402c4c3898f03b23d5c95f845d238e2634a3e84852fd626444c5811903d618d40e8903f030e0614425883d21be3f94c2794712a023f348dd584f8232261c0ec802f26e2054c99794bb05ba54baa3dd1b31811402e4c5898d238e402c95f81eb125e144ca19947aaed73ca43ed572b931a3d4cb9593852ed5402e4c685131eae4afc22e91c7125e262c08c898f201651f44c691c71eae262c4c784852fd6264495f81eb02321174497984f29a6061c0c281b3207e212c41e90df1fca5edc4f482df267e3dec7c194a4af6f117424295011f065292c27c98d03d60464289892f03a2455ca3d500b931201fc18691d1201607ac0e8915728f5402e0c381852a013f964c58077033e4cbc92e93712176394c7bf51bb845a0b7c91754a5b01a57b2bf5d04110663ed4bf596a2a8f7263431a94550ce24952c2dc98b173245bc94c52bfa38e379c5c2951525724afcb908bd517c64b1c60a8fc51eae26346828dbb17d646ccc2d96970c6a2fdc6ca8c0d184240348d5947b294a46ec4c38fe503b2581cb8f8bdf2b12307480595eb309e26446bf9085131e34bc39f91a72f6e263c6978d7f1322076411782831f760a041428ca32a1a468483b9699297633c465582a31f9a0be4970958f29ca39ec73e92590396396ca2894bf06c63a3c4c8833701e648449a18146af6f32dcbdb8ca322720bdc01c907724460944c0391791eea0a8c7e6958f2dcd613e60a91b3170a545495c972117c62fdc6068c21201a57ac0ec92bf258e3f148d5863530b6379c682947d1b76233c4c78d2f309e)))) (q (q (ReplayFast.packedGroup 6 0x4cf4a42586fa2ea45dab19d63316515cb649c972cb0db46cc8035567861a559ac35d4e92235618e4c4938d30995cb6288972ca917522ca9a87d8b0cf06440c79320aafb55f499057b9a05a4d6c2739030a2431b0c813526d824a5812a50d5eb19853b066929510af7b144c3639384a2c328343445685ad0a47fa86ccb2921b22c9a76ec50f0fe61f6aab3c4552acd54e68ba81d903a55fbe31793e124bd4bc628986c722213afe94f947aad2302a428986c72d2204fa7ecc62f27c2198a7fecffd1fe95eceaa191f4a2a345440b69788afaf14243e85167b032459a949d5892f514e4e5949623164d60166569804a93b2624292881d293a5e3ab68c987101a1344ab25167a3de55644c7916703b25b44a698191131a4e4c9f2898aa727262439f898b023241fc0a8903b27260a847ba56d1a2ce233ca3e955922ee5b4439f9086a463144428e9230a2cf261cb8b898caeab263431c86c72ea94c6e41a931ab0bf076408c985ea52b4aec9544fc79986601e66c9720adfb36246ce8db5255e42bc7fe96fd1fe960166618cd92e3a4b64c02534380720bdc9115211a2ea463ab2ed3e124a560de4c686391f55587e3179660b00b32fcb9097ed1a226012bdfc98d17aa46ccbdf56fdaf824ab46d78db1210a35f498854bf99464e0275bd79d1a2155be6918da12a1e3fc2b56d225244253a49c654dbaf3a536a84ad0951321598e38f9436a48b344c69353ab807e43d2aebd49f2bad602683190dca7033fec8d397eca38736bc8e151c7818e032c06491c6aaa7199433156158a8a5852aacc47b131d425e4c78309212d5c2e328970a9c7738ec71b9558b0cb263c4eb9864ae735ce44c450cf831e38ec86755f59dc63ba4afa534f8d9a4d3ab4dc8410c725a6a94dc7410a824a6a8d5c98f08fe531a964d2c923553f167e291aaa59b4b2496652d79f8a4b327f9d0811fe53ff68408ffcae3b5c7496b579dae3a33fab90d71d19f940168029720a5734ae4b90500d98464032b8fcbb92e3d614622f895313253d962d685a30b5216ac7b29358ab5756ac4c353c59ea64f12769ced3130d60d615098349cb339644c757d9afb2263abb9c47b2ee55e26a1f9788a673534c99c533fa67e263ac1dd83b131d5e5ebcb8988ad335a644c7531b8f5a4c6a71cce3913255c66b8c8986b0370fac46c83e72136420a875cedf21d5571677895c4ab433b8cad05301866204741f39018a06f1d0c13157d1a9a60652928c84b06a9613ec27898ead9b0d0cb6650bd88d642f2ae1c82f2b8554fe283953ea03b40744c3563b91b258ea82dd05b1325519e3a09466a86f1ed4a1b4fdfa5123f7a8f7d1ef1319424678c902ca42b48544c851ef9eae264cbbc91eea19b1e9c3d29414af0b45c4b5188be9e272624a9191caaad3179cab4584996522c9cc249430a7df4fbc6d555698a4a55a2917c21f245d5c1e12897069f573eac4c657359326179cb9a53cf8a464f3a72dc11b022e3deab83c11b2e0d5e56bca8da8ab7322046d553e78c5e1afac26c98f054260ea97ccc09200d3b2e0c481ed231d4ea634d8f80aacb55944c351ef93263d5c4c5811923de07649d481eb129220f4765898ea7533d5c9d495c713194ea64c98f5712a247bc0ec898b023251f49f28989131e11ec8bb907f2076534c0c7898d02a24f049d4899310524be44c853a9a7524be45128991119e612c017902330994ea67ab898b23de4f944c48993023207644c7847b22ee41fc40e852520762544a69898d2782054497c89912752233c38793e727fe612c01c875ea5f306440c794d308f64be4adc90230e7e3dd2ac9c991119e1c3c87751ef93263d5c8f7898b2b2604644c7847b215547be4a4883d131a18d4b3255939eae564c4c9883d23dd564eae3898ca3df263c23d8987131604644c98f5728fa263428991ef03de071ca1994d32b26396c78997850a3a433434685e5212249428f7c9870a2611ec4c98951101a2624292953f23de1504be885e70c62533ca6c8fbd22f240dc98051ef930e144c4c4953f0a4a264c4a8880d209e47bc8bc8f9b30365f447c184d12ede419487d915730a207449ec979ca3df261c4068989209e144ca9f852513262544a6c91ef0bce179440f88172d465f44aa984d120ca4e0476986db3011424679d9090a19b433439f902d27e15e16a6989511f7a433439f872527e25e143f550cd88f66192789d4d3131a264c4a88f13219a4eac4c989510cea49129d5cfbd131a534c4c38513275624bc92a52458fca4912866d14529a6264c4a8937f2782433485087e5282e598c92290f70bce5ab2866c99312a2534c9bf93ab0d093c4ea698987131a144c4c989511e263ef49d5892f24a94eae8a289870a26264c4a8880d0d164eac26a901f27c21c7438492490fb624dc40d90cca757261c289880d246a4eac7888f070b724264ab750cd902a4332ab7c73f28d9396e28989510a4a54fc2bd854129b2179cbe85593930e26342898993101a564c91b84d12fa2179cb9a581b8bce18c434158098e3a433492451ef931214944a894d923de179487e901f0e3a1faa765d60503a2534ca66576f8e4a5dba767cd1319e233e2768c75d0e9e421a766c51b2461396623d818f27b2408c8d057d1ad46554c7be4ec7901a234c7635761a1924a7aa11ccf128453b1e36d95beadc345148c356b788f6) (q (ReplayFast.packedGroup 6 0x379c6979823116625844b28f3311fe30544c6898b22de2e14a8a8b9917425fe45ea8bdf2b125ea49d297e52f7e32b4ae097cd081a32dc65f84011b762fac95c8be517ee5184c0195eb22a64af496392c9198a4b3cb8e863523661ebc68295f9146e379c69781192f8e0fc4c1989872d92144cb91979d1a224b7c98c95cf1f523b6c98495fb2a1e4fb41c9898d0c6a28dc4c393570a2657e4be383f10f6a1edc4c79187228a58049fc94b31ee6592ac11cca30e1e4e04c4e979d2bf63444a8792df2632573c7d493ed22a2261c28993573122593ca76868f30455ebe6be97af2f8e5194b63826d30655196b6497232f3a344496f93192b66573cabc94651b0e543cc5795faaf6b1cfc7da51518c6a0464a60917720fe26248bc94211e4a4314a1d4edb931a3334b2c98311db64542be6cc1522de2e14a8a8b9917425fe45f592b917ca2fdca309803131a2f545ef95892f5257ac9d297e52f7e32b48a992bd258e4b2466292cf2e3a20cc3d78d052bf2379c69789931b26252c874914d116e36ecbe697b5131a46cc5ea8c1522de2e141f897c730662624589898715fa538c8b29674af6b35f499f97b4af9b1ebc60a93a52fca5efc4c6916f170a54545cc8ba12ff22f545ef95892f5232b46978beb25722f945fb9461300657ac8a992bd258e4b2466292cf2e3a5f344c7828129e959d6be3898f07e260cc6978c1522de2e148d397ed2f3a344496f93192b9e3ea4b3a950f2bf64c24b648cb70612461aae0cc15131645bc5c295151e662e645d097f917d64ae45f28bf728c2600c4c68bd517be5624bd495eb17e618d495e92c725921ebc68295f9146e379c697898f132235fcae0840d0802421465b8dbb19864b3cb69848508da62246ca98b12f7e5f947ff8afd3022328c8d38cab29ee60a2ae0c98d0c6a379c4c9894b107a441c4b28961116e22cc4518dbb131a18d44c9894b131e570441e8d931afe264460a916f170a54545cc8ba12ff22fac95c8be517ee5184c018bd517be5624bd495eb23664af496392c90f5e3414afc8a371a5e04648d392d31d9e328c6559153198a5c74970898715fa144c4068fff24865f94c4297bf1dd646fc3478ffb22ae494c9fa92891e5a36a46d5914f29da2214a7f8efb22264d4ac58ccad22a632fcb8e98b129b560461f88c1522de2e14a8a8b9917425fe45f592b917ca2fdca309803131a2f545ef95892f5257ac95e92c72592103465b8cc3259e10046dd908508160fec31a8d050232076401c82f730426044a1a928922361a3c346906b19b25c7496c95b32a3e55e4ae78d271a2233c4b9056d3982a262c8b78b852a2a2e645d097f917d64ae45f28bf728c2600c4c68bd517be5624bd495eb257a4b1c964840d196e330c96784011b7626448428d7f0c6a46cc6f38d2f274a5f94bdf8cad22a632fcb8e97af07e25f1cb69896112ca30544c5916f170a54545d097f917d64ae45f28bf728c2600c4c68bd517be5624bd495eb257a4b1c964840d196e330c96784011b7626448428d7f0c6a46cc69783f12f8e60ccc2396c9130e5efc2898cad22a632fcb8e97232f3a344496f93192b66573cabc951f28ca0e4c1c78d8721ca484cb82950f25121b4c9ca56d3b0665b24b9194db1b2a252cb6957af99464e04c4e979d2bf63444a8792df2632361cad995cf2af25192970cc1522de2e14a8a8b9917425fe45f592b917ca2fdca309803131a2f545ef95892f5257ac6518cab22a634bc97094c12f9a2c4cbdf92bb2fc93b3e6c98d7f13222f544c68d051a5e30548b78b8507e25f1cc1989891626261c57e851329c64a449218cad22a633148b2971d2fda4fd4bce8da91b563b3c1e392df2f5d3cce799898ca3df3f347ba568bad1647ba799d5c70c6a24bc7998f56a6bb2634801935cb163469cbf65463a09e518ac2ad15721c155661ea95592b8e3d5a9aed1b32d79518e8a790a902e200dca31935ca2a34d5c8a857b5a2a63314967971d1a0a5ed2a8ccd7f1322364c4c997232f3a344496f93192a315e2e4c8898d2b8e0ccc1c7872527e25e2c90b877f228e565477f985524a562be8d39308b0670464c1955e783de579ac56c1ef28164d2c4c44eb79946469c6558cd92e3a5ed2be6cd0519465f349c08eb725b95f366519381313a5e74afd8d1126325f32b22d3712a865912ab1d1572ac562ae4c391570a2647d2c54c47f131d629e3878760b14b1c3c3b55563aac6261abd7d5b319e25ebac51d865277162864c7847b1ede45dac4fc1912771627665b91a72ee94dae127936ab137399c15c589987ae4682c4bc98f05e60c1491c5895931e4c84b814fe39a360b447f1589385e64fa2c48c80d09a2420ac47c2f728b960a665f971d30516236bd4988b97be5622c44c94b2b81621ebcb8f7ab10b1cfcb27511fad46447a8c2c7ed131a144c8c294150da64952c41c30d2d6960a6bf694daaa3356ccae795792cea3684a8792ed2bf6546498498291b655efe5f597bea72b57ec9ca9308ad072034b4158818a321a227f9cff3201d42fe03a90beb0ff262c200968ab0fb261c83284d52e2961ee8ba985eb0f3097cc3758778d265e22c3ac98d0d1a18c42e49252af7b5ef44c658738a261b1cb255691931a029cb48544bae8655fca255167a2ce262c200968ab0e3174c8f955678542559ac08cd191a364964ba0981103be) (ReplayFast.packedGroup 6 0x36846d992af215e3ff4be092ad1b5e36746c3950f1a4633c49865185931610044c68f572b8e459c39f851313220ccc1c792172b2a53bc4c686352022421ca5888cb12ca4612b89c98f05425c4ac56c1d922ee534caa555e7abce62b423d898eb15b62b4af3968b2f9a447ac1fc913121e22ea88fc913121e4712b91ce432e4562b6af3968b220226344c9898b080e546c4c3898f313254b48a2873f3159454651a96a6b0f30984c3c57239c823914a4255e7931e264c4c6863531122634b4587b72bf2264c4a597cd1316579c4c6898b0c6a5a2c3db8a371326252c6f397cd107a247cb91894b1316546c45288b5130e46ac8a85723ae46570c88f5723931e5c8c6dd8c15131a46cc5f58b852a2a4ae45ea8be317ee3034c01916f274a4a8cbfc8bdf2b125ea495e92c525921ebc68295f91a5e32dcc1f8c15131a46cc5f58b852a2a4ae45ea8be317ee3034c01916f274a4a8cbfc8bdf2b125ea4af592bd258a4b2465b8cc3259e18d44c98119298245dc83f898922f250849a58f25007241acae092e0b07f60fc60a898d23662fac5c2951525722f545f18bf7181a600caf592bd258a4b2465b8cc3259e36ec69797c7308e5efc6569153197e5c74a8c8b992d9160fe65191a719e260faaf3c99110564534ae1911f131e101ca8d9899116a261c8a298ad2a595c8e14094f4ab833364b8e58ad8c6a45e479298acaf9b262cbe684012b825c8caf389910e7e393aaf3d5e72f9a5704b91898b08021cfc72757f199e24c2a727c90f1c9d579eb9187af13165f342068beb22de2e14ae0982525465fe45ea8bdf17e630544c6951525722f945fb946130065624bd495eb196e330cb9195e7194653dc65592bd258e4b24967971d1afe0ccc842898f055e100420583fb08f634bc08c8d0508a25fc4c0a81ef21c20c3475e93b903b648e484a8eb105860e342179216b02b2bf44c391a7196e32fcbf6979d1a224b7cad993192b9e55e49748ca3131a46cc5ea8dbb17d62e144c48b13308e538cbdf989d2bf6543c5cc8d872c62368c9899814afe30ccc4c7847b023242f49cd97f12129579e4c782af13165c4e20583fb131e11ec08c8ebd230e0c0cb895723931657044c697cd081a10044c7847b22ce3d5c4c883332542261cb9181ef2bce50cc39f8987101a2634289898d125e4d349c294ef205a1f74aef5723931a262cae097cd081a459c4c883332542261c2898afd08023d5c8d78d7f182a45bc5c2982525465fe45f5951525722f945fb946130062f545ef95892f5257ac95e92c7259232dc66192cf2366263c23d8d2f13122c4cc23881d2a7e538cbdf8b99195a5b248a98cbf2e4662bcb8e979d19f64b6c68995b31a4e573cabc929d05425c4294ec991210a4ba44c584011eae46bc6bf898d23662f546dd840d196e45bc5f58b8519461cfc8d3929d1a46543c6c38da31b6618d4957978b2f91577e3ef8788ae23262c8b3840b07f6263c23d81191d7a461c181971393220fc4199847b1e36425417a81db24814a864c7847b02320764a60917720fe2624a69818f20765084017873f20463dd2be6d7cd1322263449c899310525a2cae0898f131604644879593119e1cfc94488c52a360f244c381d9254254b2be6d5c1131e5a2c157847b2f9a0a0c1409068af9b1cfc4c6898f2b825a2c157899308f6262cbe687ad0f62254439297131e023bec77f97110efe2624aef94c121c2203cab157cd93165704b4597cd121e469c60a898d22de2e14c1292a32ff22f545ef95892f52328c6558cb7197e5fb46828beb2a2a4ae45f28bf728c2600caf591532f3a344498c92bd258e4b2466292cf2e3a4b7c69795cf1f521cfc4c7899308f65f94bdf989d2bf6543cb17894b0e7e262ca8d88a722a2261ab17cdbb2c5e5e64ace562f9a5e469c60a898d2b125ea46558cb7197e5fb4bdf989d2bf6543c7f88d931b424bb48d98bd513262fac6ce919f255e42bc7fe97c1255a36bc6d48dab078e2224aad8cf12c5d5f36be6968b121e5702be6d5c1131e5a2c157898b023262844c3951b08f65f341419186af9b263c157847b2f9a5ed46bf8c1522de2e14c1292a32ff22faca8a92b917ca2fdca309803131a2f545ef95892f5257ac95e92c7259232dc66192cf131e0abc08c98a1309e611cbdf8cad22a65c7465f8987131234146dd85132366364c4c9847b1a5e24544a5883d0f6a490c5cc96c9315e5c8c67d95fb2f3a344ca8792df2632361cad995cf1b3a55e46d092ed233e4abc8578ffd2f824ab46d7873f28c623148918759230e3cbca2994cf2e295f364c987ad0f62254439297131e063bfc3bf9145230d518e4c3880d28c55e8ebd18f32af6b1cfc727574f930e264441987b5146e5224ac9870f101a3cb4a7691231df657ccba74f33ad7a46cc4c655c1931e57044198f3307aa1214bda4f33ab8220cc4c58f332f9a1004bda8c15131a262c8b78b852a2a3ccc5cc8ba12ff22f545ef95892f524e94bf297bf195a5704be6840d196e32fc2008dbb17d64ae45f28bf728c2600caf59153257a4b1c9648cc5259e5c748d987af1a0a57e46f38d2f2f5e228c4598f3311fe262cae097cd080236ec2068c1522de2e14a8a8b9917425fe45f592b917ca2fdca309803131a2f545ef95892f5257ac9d297e52f7e32b48a992bd258e4b2466292cf2e3a18d43d78d05146e))) (q (ReplayFast.packedGroup 6 0x365484294409daf3e8c7d05407a2de5fe2741c99308a23a0abc2c0fd2ae562c63408a210d0556b6ad68da8a7e7263c12c93f2a04b0d4c812520181ce4802a72c44f2db545fe1f5917e9c77264c2288e3aa8a3264c07e83ad28a1544668295fb2632543ca8894e4ab7356e46d4556d906655b27a4d5f9252d55663c89452ae371cfc46788292e353afe5ea8bdf1d7e2632a78c84329e161fe48e8a3f123139464c481f700fe0c34a9d4f039e063cb4a7652f1a5e22632b2cc82b23b14b4665b92d525a2332c666965919861e647548e51254330248065247a48e4a8423d898eaaa724e42e795532cbd4a86a3e92a130fe55647a4898b0f6e259ca3e98b122e228c4bc288c2b16310044c991d9108a5352b7cc80d2df15fd6bfa8f7a9da30c0c9f4587fb0fe491c23d898ea9b74f443c8919caadf3434ab7587faab251f4950898b146e61fc20695e7132561fea3e92a112ce491c1ea95590f6e1ed48b888bb1f5e61fc8d3947d2542556451b95e71326259c92383d50f6e1ed48b897f7132242146bf8d951b7632dc3d78d051a5e263c6f3898b22de2fac5c2951525724af44c68bd523662f8c9628bf7181a536c4c691b317d62e14a8a92b917aa2f8c5fb8c0d257a4b148b88967234e51f41ea97f7132242146bf89c9117621246dd916f22723b44bc78989162a0c34a5592bb25465fe45ef9589201a4b2496a98b112ce5fdc4c888bf11b222ec42596252306501ac58caff2b5e402480395eb3161536e65192cd25aa536ca3e92a12ab21edc3da9171131e259c323924707aa22fc46588d32fee264446c898b1326272445d8faf1092212c76b8fa509d24a6cbc7915f023207643c1846d0076418c09f814110422064a3c92892c2e5054c3582f32445536e58a92bb25465fe45ef9589201a3aa46618cd92e3a536cbf68cbf1956401cbf29008b0ff5b444c658b1b1622e649485559a48e55644c652478e7e491aab4c9512ad1491e923947d30fe236495097db1316611c206883d1325611ec2387af2c42263c150968aaf0b259c42388492f093f1e7548fc6ad1761fcb45962128fa4a84923984722ce262c2058ebb131a526ca8c8991131e0fbc46c97db109660ec179909502de077c06581e923fa1a4c9e75519930e5b44b0a8eb6a937491c4c6947d254261fc46c984729365f6a9e7c62f2fb6259c4a69087108e2124bc28523279e1abc34258478e7e51f4950962130fe4d0c7ab52e1ae726212c02ccf12f7e6012c08c6ab0d4e22eab89ceed0ba63f628c2c8cf0e7e5f6a923c73f248d5f363db95fcafd326240f79796a48f5884a3e92a130fe4d0c92356d1930e151cb68549da2e220dc88189890dce5272bf3c03905ee48829a1c7b70f6a45c4c1f51c78f6e1ed48b8911ea48f491c4c3962122ce26444c790bd30fe262cb45840d066643944c6840b07f63d5ca3e92a112ce2534ab597792936471c9a1862f132205bc0ef81e923fa1a4cbf386e72fd14d0e84a9897087e617abf4c5250d095f9e0f481df066611441868fb121be0564bf3549b929a1cfc31789890dce149440e918125ca4f24a4d93fca48f61fc4c5968b081a1cfcb109167131a51f4950862f13220ccc7ab98732c2a1b1c289868d0d1e451cb82946d075e491c2728eb792ce56f2c4cc2f306065ad2c39d873131961feb10987f131e51f4950898d0c5e44044c5840113261cfcc4c830d13121b9c9a5947727f15a46c4894ecac4351f4950898b131a5884b48898d125e51f4950898b0802579c4c95691ab8e263c7ab82a50f6e1ed4a3e9171131a24bcaf38993081a1cfc84388d923662fac5c2951525722f545f18bf7181a4af49628ca3259a32dc8d392d5303226448428d7f1b2a571c6828d2f1b76379c8b781192d224a8cbfc8bdf2b1240347548cc31d6e401cbf29008adab1a3c9979788ac432634a3e92a1131658844c6892f28fa4a84323898b0802264c4a596d4ac43571c4c78f57054a1edc3da91713032259ca3e9621023226344c889670c8e263cbe389890dce59844c381d92d8e5b9cbf4934329ce054473281d2abcf191c4a596d4ad234aec7ff8b1315fe2bf4b48983aa5434a84af3847b131d5abe4c38aff2d5d579e4c6898b2bce100495095592f9a379cae386350f6e263c242988908da5ed46ca8d2f1a0a26348d98beb170a545495c8bd517c62fdc60692bd258a3054c0192c9080236ec2068cb722de26446bf9085230a26448428d7f1b2a34bc4c78d05131a46cc5f58b852a2a4ae45ea8be317ee303495e92c5182a600c96484011b76103465b916f2e2635fcc088990ae272bf47ff92a32ff22f7cac497a92bd6330c96798b12fca5efa8c2cca3234e471475492d31f5e330c66c971d29b65fb465f8cab2f5256245ef97f925464aec7ff8b1525362bfab69c26f04f248ea950c98b2bce1004be692a1223e262caf384010e7e4a844c697cd2b8e24bcafc90871a0a233cb6952a1982a26344c593a52bce1004be68f572b8e459c4c883332542261c8c2898b080226347ab95c722ce5c4a8c2cca3131610044c68f572b8e459c4c890851afe34bc8d791b317d62e14a8a92b917aa2f8c5fb8c0d300645bc95197f917be5624bd495eb257a4b14964840d196e330c9678bf329ee5c748d38cab197e5fb4bce92db2b6646146ca92e71b765f94bdf989d19f6344c69395cf2af2) (q (ReplayFast.packedGroup 6 0x261c2a18547306a63ec4c4970304be09844c691752422557c0ed94ed1f0e4c24abe8eb51ce25792c33c98f08f25c0cc33985ea45320f491455e5a08e579497a8300a4531af48ec51cf9ef6473c91451ad9cee46b27f3c16d01ee0522822d1ff208a3f9aa35c79128d53d564c885d711a23d52c86c98703b248faa0ed4d52839642e41e88e311753b7e7718edf321320f447194d6b17b62f44c859078c0e4d9ac82c83322995eae4a697aaa6371d2498d57ab8f5e20ccbd559039f46041433f590192ce3ebca0c58ff908e3ebc2749626b1fb150cc4c8986a92743dca4958f988e263e2a6ec98b08025372c70d8e10ed163ee2a196c52d6963e618591e0a217115488558f781ee05b489558f5a9da5762941c11d20315f664c78fcd2fb163cec79986b0f6a1edc487833913220d144c9843d2e364a0ac79c33913220d144c9843d109661ac94198f3087a61ac4b39282b1e724acaae5829a2ae1b1c0e45005a00a2eb495c9515170a274c5d75047901e0bf27edc98700763f6aa81c1852a0547e685391f8a3230bdc8c8574f8e7e5d3aa4ec83529395f3632397ccaaa718c4aa9570b8caa5c2ac36d86d131956de12395b6afeb3f34bfa55fd8c8e57f2a2bd44d28ad62ce8b898b29dcb3b94823502f9dc240ba7f7cfef30513b6e7768edab12b11e4c4a57139dea5c4abf7d7ef13195dde49c9776a24344844c3576f9dbe5dbab13cedf2c4d51961f39464af5f5ebc4c958bbb176262a909c25924254a76afc929ca2c33cdc8b0566d881a59b2bf3d7e7130d6266c4c898ea2ff09248bf561f8dce587abbcc7af2ef163c648f8a391231433e1548191281139768bc8e5ca3ef237c8fb5167a2ce2622a00c25b280153c63da94f0a02324a480856158f625852bbfc7b12efd38de71b90cea1e3531487858ef9c96391ca955331930e4a242eb81d92a5e4cc2c76c759194563ae4c5811929bd44862cc9120ab57409c8ab95aaaf3f5e7c4c45449932235fca245043a8fa238c4c9845d2085500ea389402b1d326240fb960cb1cf238cb9f56879326117486f571b91c65c6ac65c5cb3195540e4c981330692040ca8181ab1d423a1cb4353cda41e4f340a2560d931201fcb0658e590665ba29c8c991105624b49c852079326482c4e59206a4db11fc93653a786724e9a9e6d4ff27994d5e4c6892d26ad6376c6e898ca073010481c580f931607bc8ac558dab1a603c06f90f4b1c7262418780492a7952f6198847f04b252f2823c5e1208d63864ff8764b1bf4c044c858dd8a1a46f2b13c74722e2589ac6dc1ed28e2071abb7c8e32edd39be73c8e6f03556366831920cb1af463472b8fa09f873f0c45f58d59dae634e4e69202b1a350543179348a8331824a0c5709ae12263ac67c30d131d633621e9176ac8f591c92b586b88ee263aaefc9932bbe3dfa825c9911efe087482555119a0a4c64ae78d95132635fcabc8da113224bb48429510a8f751ec4c65829b0525ea295fd7c1257e4c4cc3592acb1971b14aab58c9a5ce5442c63d4e923e95e164c98f7f21ea5e12c62cd252a1d555eaab898cb1874564c60c98b265e3dfc07e954eb17f04140fb81aab17b175caf758b7823a62dac5dc16d01f6463285fc989018e42fa767c99302da05c499782271d9d536637394d8a57f364c6c48d9d2c9a36d495f5429a72e50a47c04e6b931a24e4b24931e9f8728f445e572787ce5c9ac57d8af0f4a3f0a866c98d24aa4334b015237a2ae076491b4e699ce639a415f4e779cee39ac15f551993160464a8c5407a56e262c5cc8ba1280d62e65ef8bf928c15d664c686d52eb162de1f3933cb16b259c4c8883331521ed43db9171119e44d2c59d0f92f1d4e56184822f2cd55eeebdd8990a4271d0cb715353a512455c01d8625027d453ebb88fc8a7eb553c90d898921ee20643c34ecfaa424372c14cfff256e2e84bfc8be1251a51ec4c65675932608b41a38e38a8cb236482e564b845a549a7b9c98f2bf20bdc94e51ed8c7647b28c0c6e7230161c64c8898d285261c276ec80d1db95806a04932ea7db05c401a8f50a323203ca454fe39fc6346279dcfcd234150f62e7943ca3f343bc8fc8f3b23214c264c4830d264201ecada55d58f22575276dceef09aa5c3ac36d28f30d95dc64c480c72ee14fbe9f78da8b067027404f813ea1af261c40690d6b047328cc4e54c585f65312bd7c3452ae93976850858123e154ce32395329d0b4dc47428e5cab3b1cfc471959ca8c751c4b39559d8e4a20743bf562f93264d9486e556388da11d44ce57c98e7e23641f39676af1726344969252ae2307b4a3893b89f93262487a93e9007e07a406a8fc8a53b263c18696b4a97b0f9ca5e55a1ad4656847be58afa82a1e9c7e155dfa1ea08949055815930e203426c9234ad930c2402080471f9a54829e7c92b263e2462817d02f2c7d48460f79210a16b1cfc85a4ed7a2f23b5a9f3c6e727cd56de17b90232b6d42560fe91e0aa33585c8c651619e7e45849d951f78d9e47daa72c1f929c94f6e0f293daa93750543435021925e40829d1c80d27455166a2c81d29d771744bf75689a2d6348cb449440acdb1174b365167a3ce28448f2566d845e59b2b45c99111ba173441d905cac4304bc23f83e0a3ef202c8fb584787760ed44ce55dd8c7a57728fbc963124e47dac35d0851b5d51e68b594419326) (ReplayFast.packedGroup 6 0x1c3c46e85d713164c7c269874121064f443e291472f1547064c393a10daa144c5079814a63f264c38788dd0f6e175c49694ed263e5a2c42d8331075e590cac35231a46262a44c795f9061a5f1c83487432746261c4c581d9025e4702918d8a9131e57e42eb892d0c7a1b144199231200e2624c1d8f731f9e53143a188dd0e1e40aca26885b0f1650a2803c8330f6e1ed49b4863d1326175c49688dd0e1e519c82e885b285a0cc41d78fa32b0e262a918d231130d3ece4c393a30e8641a2918c63d22b9407e9f0901f24623e028f6d1710d76142c3d8852323d954669a5937f218a5c52837c98b231a26dc83758f9931e0a847b755a98c8e56a28d6d175088157a647188c0b06f0624c45c98d17aa622a920c1dd2481406e419901ab1fb2634497851324a93c564c68bd52ddd3b1e9f0898ca34b1434a8456ef97d646ccb7753cf8f6a4f3aa84c98d1fd6443449a88db2a11406e49698f0a0ab1a4c82a5103a2065cfa8e7c26104be473c990522991c2239ca0a5329a65248a44c9901b26021d0c0928331234a100435c86a90d661af4763898f049e096412f826119463c542a1854b130e2bfc0ec82a51ef263f43d78a3725ca53b468296691f0e4c844c691bf306e45d486781d3088261740f281f12bd246b478d58379bce441cc1b914f162661740f785770af215f4186983b00f663e49ba82bf05f21e1c1679519205a3e8c7d95837a366469c65b8fff256e4ae495e86b913261af4b3490df2862501c5f292c717d62fdca3092cd25aa34bc8428d950d521aec5ea8bdf2b1240347548cc319b25c74c1b8d7f229e2e14c2e95af24b2402496c90072b6632ac9738cbf2fda5e746888d272b9e55e46d08db32e9651046c3950f1a4634346788cf8a29f57a42e5866b24bd46b67d193c29e2b4ca4914899320364c0476391a5131207bc4c78261049e3c543a189930662100435c86b30d7a0a947bc830d0f5e28dc3da929d235a26244c7830d03de264c19898992ee20be44c68eaf30a2115cb34914f11423ebcac38ef91f464e0a8d6c9872a0a542cb348f8726424c2403d91aca7074f448a386869d5f264c19884011ef23abc4c44ec7931e4ca41f381252452264c80d93010662100435c86bb0d7a097c1308ec70a8615249728987270607644c69857054245d485e8f3d088262640e981e503e23c6c9f496172786482c7d19063208a5074b0c4ec7a65248a44c9901b2602093c7638989061a07bc4c9833108023de4bb8898d2d2e3aba763c98d0d721af44c39505101a151c354892f0a263b1caaf91bd270a4954b958947310a58d446594149d5f437cbc2901721df00fc7d851cf8202473a80dc47f131d4ca6994847f131d4ca699489910d7a4b0c4c782a1203561c6130949ea03748a44c9932913221ae4354901b13221c3c467898d127261c42e7883721dd61c635c86a91322263449c91bf024a48a44c98543130e4404467870f30e207641a29329080258647c4873f205a46443b29239211200ec13096ad286a45d475791f52eb6074c944933103ca07c409f814721e6052ca9b501b9312263449c928b237e26341a297170e1e261cc2f818f0322406ca095507849e5882a9bc4471d414ca64c893292a6e26242a588cf122653b482e85cf131944064c7824f2d8d54dea9b8987265244049148993068a62a44c886b90d52617c4c6818f032224e480d928b237e1c3ca09c98f2642233c844873f205a53143b455379322151cbaa94eca65326443da93292eaa542a994c6b90d7a4ca4883899112561aa435986bb130e46aca9b941323561c3cc5487b512563c547e78743251646fcc1b902d1efa3be43b3541393121cfcb9f927b1fda434c3b987752826428aa9bc991315257e435c86bd2652441c4c787b50d521aeca62983b131260dcb0c5329906626428ccc8dd317960de4c6892d0b9e60dc942501b87d6406c94158378cd644ca8d2d1a5131a06240e192291326061c0c286bd0d521ae44c793212602264449693252bf23f3c3da908913125864a628543306e261c28896c70e7e434a8d2d1a508fe263a8d2d1a5233207ac914899308021ae435486bd265226344c385430a8e15144c4898f2a6e48a44c99329130e150c4c4898f2a0e04940f581d303aa076c8d2810524ee0cc4980932100f24e5c9f49586aa6f2644496931f123e54dc03f960d061a41a4ac886712a063faca74957ca34b466435e95f9234a11fc4c751a5a65226344c395052bb1466691489930d721aa423c8345265226344c3898f23320ab4289892f23ea4a248d2932120b2637a8ccd229132611e499489870a862624092898f2a0e07ac0e981db08020d148cc947f1d8a60d403f9396b06b04140f584012a3148a635c86a9024a48a423c983503d606240e9932903b6261c2a18989131e3ce43a18261049e4d54990902300f2489c9cb898f130e150c4c4898d2ef2559cc7d8e732bc94e5e4c78989060a5ad475a9590a6ab15142a3898d1f0e0d4c8d296cd2a164a244c8870526aa24b49cb95c523ea40b42a6854f0ecd3ce69148479306a062499489870a865c0c4c45059855e5c5ab1fc7912061619e4c78259212d60d641e894b245211e435e8125131e0a84c1a9229131e0a8441e894b08f21ae435986bb1ff253c4c3389892c32179cb1f90590d0e15cc2ba85191e7240b439f9030b06b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x263c44d82ab1ede46c4c429051b1ba23dc9e451b1931a1b1c37397bd0a2623dc8d84f739ee6010c4c54f7391c63dcc80096f92dde5f9495d8b151ffe2bf482884512ebe633c0de898b21763b3c8c6c0c7212701d4062549fa05a5e4ebc9948ca0a35be429286e728fa4e3c0de8fa11f4641427b9c84b1cfe10d421d8f731c6a262c80096ef2df25f9495d8fff162a2c4c57f8afd293e1d0c849898f2642463440e91851ee638d473f898b20025bbcbf292bb16263ffc57e949f131e51d458a96f9086a10ec849918d103a1d0ca698333132656749f885850afe26348a38189269146164c891851f661494836554993160414aa4506d919e150ca6986e70b26165c2aa85530aae15648368ec71fd53ece46787750e1e63828c6ce351cfe4aec5898fff15fa527c4c79475234e32dc9908dbb1a5e328c3a1802f15fe2e14a8a92b9257a2f94963811b087610d48c6884b1a0a60ec67880a91f660ccc9b897231326364c0b6974311c65e44bed8d7f11b204fc1ae8bd51b5262e489b92cd2af53ece4c7830d1f6555ee75492d51986427cabd50939c6a60127d9c9910e1e3eca7b6d5d50f2213547b64f739ee6424c1a89174a12745d41a6834113265e444c84f73a0025be660a98372f513ece4c689910876534c7b78fb30a1a1a3c46796f91fd53ece4c68991087610d4425898f1ede48e4a6288cf127247e27aac98f2642468274dce9b1d460b0ac86cba12ff160164c794e705ee422289bd8372019487e8868feaaddf26345ea8ebf03125bba8c6c43d1bcd635ec6b945f231958ae113962aa9cb11bca725883b106263ac63c47f1f9d624e17c9892acdf2624186966e9d0b4884a978e84aa8f551cc63921eabc71364af14e3b9326103471d558997ee3032a21c88d1122267a73cccb7234e6072736ce6d1cf20afac07d80f318157a637186be9e53144c2b65231932224acbdd542d8c8e59a2b4fc99110524d1c7c0870b2d3d40d615082a512ce4b0aa27d85108aa247a837c0fb02da41ba89ec73f2f714fde9449332ac7f139cb1f4f5d9eba262a7afcf090f1155b64b3956ca63f1b1cafe5033931601244c581011ebb10347d04f4392ce5b8a899c98d0c7a44cab75c84b079a5baa766c50f1d993dc620891e0a9d343dca3e8fa0aed743e4c8550c7930e203480890c723a9394e4c5817126e2394c85d4f418c1e4a6a81cc98b02e240e2a8dc3e52a360f82917c219245d3b362ca87f31d9948f6184923caccf5c64b33813eaa471344af05679843259e28eed1dd07660ee4a91513fa2f21b9c83f5359a79251ac9ac93b3218a44fa7b5cf7f265e00d4ac04f6d944e1d8a79fc787206260227accf1923c63c447c05487a90e264a7b0c77f1ec21e1a7b1c45d2a013c7e4c98f7f21be089c4c8920b125620ccab897baa22b445478f87cea4f75a4c3b488d9266540a62289028a087238c4c9898b045a410a9d4c68912121a02c53c6350e7e24b49d18987314e203c40588092752629c49696c524f61c3c419902b0e1e175c42d8f631eb23cfc7b685d70a22494a7b6cf8111224c0c8a453a9a7a24f549d4892d2d8a261c93d870f0bae20cc42d8f6d1ed600ec2eb8f4103b250d4b144f6b933e222c9f053a98076175c0ec943524a53cfe7b18f591eda3cfc9d49148b14f24b4b6293a324f61c3c2eb883310b64ec4c53944d1eb23dac79f8f810a225daa7b5c70f125a175c419885b2d8a3daca7489871ee23d0c7ae91b9131d3d0e0ec8f429ee324b47b8870f0bae20cc42d8f592d8a3dac2888f8111223d8c4cf870f125a175c419885b1eb24c0c7c0527b906625944a389229ee34c147b8927a9ed73d8c3ed86631ed63d7481956c5ad8a1ed43db917b1066234439f88c1125a175c98f870f10b63d7c9fb8965121a44f4a278f6d221a4f44a2684d310121f1481a94eca89f5b143da87b710661cfc49685d727ee2434a27851124a5513e3da96c50f6e20cc39f93f722f62344486892d263e1c3c81585d710b6513c2eb87c524a5513ea27917d1e6e50b298fd5f90f5e5b1498f873f0f6a1edc8bd883311a223049fb890d131e1214918915d15fe3ffc95b92b9257a243c6f3947d12ca44f460a8dbb1a0a34bc2eb892d2d8e5f1c99f82f71e5220f43db95f90f6a45ecb6387432bd13ca64c48b13196e44ec4c58b99280e2f949638f2928862f549df943917be62e4884958930065ea496495eb19864b3c89b944304a2264c57f88d10bae1a34a0a906b300a169c2d693e1321a1c347aa8e6510b6539c9b283af200d601659496f3300944debc5913704de50d2794c1d924c1401e080905aa4635b143da87b710661cfc9fb890d22ba261a98fd6c51066259c8cb56c5b15257e4b6288dd263e20ac49685d70e1e216c4c79231298a1ed417b90070f9e420c26984d72c824d1c794978aad8b47044c4927d2d8948c698f882b131e57e42eb892d24622374387885b10ea3ecc8ab86c50dae1b44c1d907724721d0c130825f228a40ac9a38f730f6a1edc4049093131604bca01931d039645e4a594f73a106134c30d95c329d93ece98f923111ba20ac49685d70e1e216c8038fb2ad8b5b144c750078e1e237428887c5268e135c8414fb38bae4c74b1456c5a3825b147d95231abf2263c1279088a63f4c7c8d58987246226248ae91ab130e1ed43db96410c7e3e0c894531f8c6a) (ReplayFast.packedGroup 6 0x241c4898915121e28dc3db87b52bf2264ca2f898f08f6619aa2fd45f024a11ec46c97c92f12261ca6a81d930f2238c938898d20764d62a2fc4e9132604947c1898f08f6238ca2f9179141654b44c3898d2246144c7de91e708f6097c8ba93b8a3cf5c0c87c8f4f21fa479c72394c5246656ac26592891f36494a8f3d0fd2246479aa2fc125131e11eca2f824f30f2261c94d880d09a2448caf99477114e6212a2fc98f08f6264c47184e92e0643e4a3b8f4f28be263c23d952d24e24474a05545f930e448ca479068a6d30d1423d936907d64a0c4c55369a9aa4da2c0dc12508f61d0c1279879130e203426894ad2fab261c4c68513276a3b4a9b4c80d21a548de40684d1246d4e2e4c7847b13160464855554d931a5a2e2899556af130fac46c97c92137426cc484e659cca5e24ae88986af1339944898915121e1edc3da97892d16263c23d812531e60f9caa68125131e11ec0ec8f87264261e40c8906d22f226349c59329131555361f0917b2a995e2639f94d09ccb244c48a890f131e28dc3db87b529da3e0c23d8e650e865e240ec84d329a2049412f987926d25f544c557898e86263ca68898708f63e0c12f91752f12261c7c19128af132624bc4950b280a262abc4c987101a5e22732d4ed0c16263c23d9703131253b4489890f0f6e1ed4afc8e65130e4224a6294d509a6534409298f330360f84aa6d47d2a9939967c191289e671f143e3917ca51f4a3c79957d5a2ea4844bea9260af13261c4c686d50a264e74a3491f4a89332dc65f981ea81b35fc96d95b3281a51229e6d47d07ae421ab58c98f04b25ac2955cf05255563564c591791f466352752cea5241d3dc60fe831f1ee157be4c888cf2bdd623ec47898ea3c307f4227846f23c149ee3288686a57f26446bf8d87233e4abc85792bf1fe547be8f789670e7e1aecc8552a5b1ee405a8b1d163254a36c2a26d44d24f5634e407984ca43f61ac4b3921f079e5c6c90798d3279947be994898a9fa726240248fd2b1a73a9491558cbb1962632aa4c98b081a0414aa481f70092634abb1c9392ec557161509028a7232644496882b27223e0451395c4abd318bc36095e89ebf3d7c3bf53a38c5e1b9c9a55223a2de262aa45d3bb291550a6127870f079e0f7c45788a5116a12044c689392852455c911942922ae263449c824f079e0f7c45288b509021e443c593a32852455c4c68939049e1c3c1e783df07ae0f6c130825f115e229445a848112ce072485681cb29a645d48bc98a723de26343c587910902455c85693e1039645e40e494d3114a22d47788f8d0a225e24929928926a653fc841880f1cca61444a588ff28be39f47ba4e65a8aa431494e8988a3df40b4792977728ee225c9d9905b131623fc08091eea747261c9d197470a261b1c26d813f25120724a69965ca4474f443b498e1101e261c9a9803b2b26259c4c383df049e07249118e652642629cb934e7d9cfa3f32a14c98d049e1c3c1e783df114a22d42408967314e50a44c6896712ca25841ef8481221a5d2c4c6893922ee534c8df928b20595d2e4c3863531f950a69e8876931c2203c4c381d9007650d48bb94f329a64a24b145749a2565d240a154b3b0a2114448d531d931201d473b95b4a80761ac1a28440aa93262c024840d2a9155eeb7a96a2a26f1ebc8b64ec78b9e2642836c47b03a549be325926ead3b2544b4e55d5901a575287dc24f08ee0f82723d145247538e683187211c71392e08e8e4b1c8e390c20098c0ad0351c4b408f7aa46748cc87d535f9322173c9af4fb39ffa120c7f95349909a62d29f8c989061a472abd2d5d122515a6ea3e84012fed63463d795dcae2b01d4a7580c505760344225899ca11b5c1c7bd4fa1b1a63e8290fc3db2e055d964238faf10925d92b80c11d2e020f9c4198990aaef11fca6050b1861a0a7c8345307a60e1f5278cc11920a55d9e49f97669df362e4c0151f98e82262427489910e1e0764092908323f21da477c8f1922f2074c858898d29a61ad435286eb2aee144490f506f931604648375749ae92261a996c98f298a4f5a82fd0f7050a417a71fc98907560eb480b830d1f6254c49d556f987ee0ff44ce56efa0de262a969d521241554364c782552a195bd6b7a8990a987530c4c752cfa59e4b4cacf8cc29cb3396458992bb2c0e5f94b774e599cb22c5495d96072fca5bba72cce5915fe3ffcb0397e52ddd396672c90012dde5f94b7c86e7131638fc4c994d3131e26344eb932d2e061d0c4718f4103124d2c846902d2e2a1354c6888133099423647186e7211a5a6c28f857f0b063df4390877eb1a3238c816913d0ec6160c40c88211196234cc684e59a0025bbcbf28fff15fa262c4c7830f28023962809cf7b20265e928d8cfff255138fe71f8119131538fe71f898cab3b149440e8592b04b1c449154e3f9c7e275c7ff8aff304a455c36390e1131560964c58e3f131e1cfcc128fff15fe4aec58a959d031e06447a09895309a53142898edb125e4d0cb95532d9ffe2bf417b970722ea0aac125932ca0a31b1c28989392e2538feb0397e52ddd46160508fb09ee711ac237899caf271a348a39792ab3b56747b990012dde45d4bf292bb1ffe2c5457f8afd29a61b9c0c4898d0d8e461471f9051113a3dbc8d89884ab3b4004b7c5051a0a226328c2c98d0d8e062437394d32c3e)) (q (ReplayFast.packedGroup 6 0x5dacc3588e321f247bc4c786e71316587cc33898726f25bc4a8c502f931a1edc48794f70f6a45c481787b7121e245448394f70f6a47bc8b8927b131e4de44c5502fac3e261a822cfa3208949ee37395a90bce49ec81754f7a9ee263c23d90972eae2634a7b8ec7131604649c58907122a57e4471911f1e5e238c4c7847b215641a4a679298aeaf30547328b852a2a4ae495e898f08f6262c9d2960717ca4b1cbab8ca325ae2634a7b8ec71b7604649c58907121e34bc3d78d05146e264c6ca90ab212e41dc39f8beb311632dc5ea94c52f52469cc5c8b992fca32ac96a98032f7e3aa4c11938122a633ecafd979d2e3a3434a878d111a524b7cae78fa91fe254446d085cf2dc63fb497696fd1e5e451cc569854aeaf2634a7b898b271639944898915146e57e4bab898f08f6262ca7b95f9131a04649c58907122a238c855909720d2179ca679298aeaf263c23d96c7130e046475e906920ee0c0c18582f504ea264c28981191f0e11ecbab9157305250cc0c8843d2fea00cc7f4814f290260ac9b88147308e0fd48fd5757aeae47d44c8928907e24fa490a58aba2ae63f2a7bc98d1cca2e14a8a92b9131e11ec4c593a52c0e2f945ea98b9257a4b1c60a980325921d0c7638dbb02324e2c7c38913122a34bc3d78d05146e42ac5f5988b2f5257ac96794f70b9e62ac5cc97e5032210cc21e98652f7e539c65b8cad2892608c65191a722a65e74afd8e4f0e1e233cac9971d1a22543ca3e88e310b64b7c98c89931b2a0ebcae79085285648247d48ff125d245d46d08e4d2dfa61540ec987920fd53de7328b852a2a4ae44c7847b13164e94b038be517aa62e495e92c7182a600c96481192156622cbd495eb259e2f7c5f58bf31d8e36ec9c58f87120e24544878d2f0f5e341451b89911afe53dc4c8898b0e863b1c9c58e651226245448787af2bf23cb42e4983f28fa4afc19988e313254afe3a188bd11b226444c7847b02323af495f91873142094412583030616261c8ba990b0a2660a49dc81c91e7a264c0ed93db2c2e4fa490282692e094afe4c7847b023242ac9d28c151d7a2e14a8a92b92c0e2f945ea98b9257a4b1cc0192c931165ea4af592cf194632ac8a9971d1afe26443a18dbb131e11ec6978d0532165f944c98f792f7e1144aad938125b25e74ad98d112a22608c184825b04aa4f5c8cd94a7284e46b41d38eb11e3553dec55819130ca539c65b8ca3234e330c65594f717325f9465f971d2f7e5fb4c11979d2bf63444a8792df2632361cad995cf2a2255e4be48da325da4afcc2a913f31ee4dfcaad96bab0f3052c9b85855a3662f548b78c15130e2bf4a7185132c624444c2a8b12b15745dcc5581c89d8f262c08c898f08f6241c48a8a371d8e1d0c130825f04b2093cc3c946322ea261c9dc81c9101a26348bc91570a264f249da9065205a593c26a889f2c063d2c8af4ec793164e2c4838913122a57e44c68ec7131e11ec08c90ab131a41a4c3398cd25060f844c9947d0bce533c94c4ec7a8ca0f9c76352998e7e4fe4aac945fb0c25462c66c47b131a0494c668339087a261c4c898292ead4e2e4c5938b1cca57e43d787b50f6e28dc48789151226241ca76945f253204644c996a32be604647c1898f08f645dcc37913f086610f42179865131a4f249bf84e911c640b4acb93f92f6a54643c291a113223e2c8318e9531ee5484c0d55f3930e203489184d12be6264c4c7847b131a51dc4c39123131e26342899237211151de289909720d248dc8a2903b039651dc471940aa533517c9c594ed1f06263c23d8e65120e245448787af146e1edc3da95f908a243e44c5811925324e6c4c7847b0f5e57e43da8a37121e24544838e6529da4e2ca2f87b721f2262c5cc8c1520022e149d292a922de4324b7d97a917d6545495c8be517ee518480695eb257a4b1c96492cf25325c0c58984e91a5e5f54afc87af0f6a28dc4878915120e3994a76938b28be1edc87c898b131e11ec94c811908a23e0cb63974f06660fc489c898d22ea46b42898f3d088a41a4ba9982906060c2c8fa90652c2e00f4aa1574f931e11ecafc87af0f6a28dc4878915120e3994a76938b28be1edc87c898b25325b1c4c8929b119e5d3abeacca3101a134465594ad22a65c744c697bf0a265f5489f9271276a44929cdc98722ee62840ec986f252e468483f939b227e49c421e898d045a0c2c9e4909b1f7a114485e97232b1a43d4c499267247d3ef6a1588e326fe502a94cd299023211447c1898f08f645dcc5081d930de41fc9cd913f087a10bc4c6822d1d2a07c49e4981b213642f4b9183ad27d20c0ca905299931e04644c39123131a144c91b9088afab261ca718afd1b762fac60a8d05194620342689381295a5784bce8d7f1a224b7c4c68bd52faa56cc8d9851314164a647698fbd2a2142264c3898d0a2611ec0e4903b0322063c9da94e7101a1344a568ed2a1372644a44870f119e5b8c8168efb0ec9606ea1592172f33238cbcc5277820249daa2fd38b29da241c48a8a370f6e1ed4afc945f131e606c1a281251f0611ec8bc952d1316261c4c691230a26426c12f9175246e074284dd01926020fac46c909ab03713a4092898f08f6606cb819089131e11ecc0d970309d2448c8ef93692602262a844c9873142422493894c5223a535486993011315517e9c594ed131e) (q (ReplayFast.packedGroup 6 0x55feabf817702f2604a732c98b2bf21ed43db8e6529ee2624b0396b5089e1124218902f30d6627c4878a37122650b44c9984f085204744c7830d120e2454b8d89912afa483cc4c98832a620be40ec9617243e605c9b8520fa2e2264c471873f118e2364b8d986b31a647bc4c396252456483c38890b7226257547c08f8d0a1e487cad591572d9d55f6b0394f71312631c4c7581781e6605ab5ac7af29ee2624817960730d6627c08e898f061a57e4c2798c72d6a4c7412f8261131a61ec90891752da2076ca768f87261255f475a95e4b13f627ca02818f3129581e8178e65170a545495c92bd29ee2c5495d960717ca4b1c3d7898f13120c3448a890f1a5e341451b95f91b765adc4c587b50f6e28dc48789132672243c3da87b7238e1cfcc8451c79226243c3da87b722e244d446791c6ad6f3054b5b98a308f6613c5f58cb727725c0c91c8ca317ee10cc21e842f1cb260dc3a194c5234e4b5ca308cab131a403496a8cbf1d52262cbf297ed22a641fc8708119263a5efcbce971d130e455cc118d1131fa144cc6e92df26321a348a395572c9e434cae78fed25122364aaa8fa91afe483c91598c92ca23a6cc618d92a67350b44c9873f3211471e4c98991066653dc81787af131e262418695f9238e51f47bc9339045a621c98e8f1ea673264c4c883331ef22624186966b1e3e04648ac588793120c348ac803f022e046cc4358a3931e11ecc51581781364c22817d4f7131207bc4c554f79cca244c48a890f131e28dc3db87b52bf253dc8179171302e53b4b0c90f931664ce48bc847b0d7e06f40df898b268607bc0df81bd132611444c794031e82261ca638e8f11b20f9c1e7927120ee53148fc4e8f8076455c747814b02814d0e89a934328fa3d0446c91571326261c01d9353266605040a58e8b085a416c467836913213a2eae29592a673263c23d981729ee1ed43db961922e2243c4c59339087a3a2a99cc98b0232605ca768f8329ee1ed43db98b32c3245c48178e65120e244c48a890f0f5e57e499c8e8a9d1f264c1a29157131e00ecc4c935329e60504ac98e8f06d242f422196f920b53a2e08c95a922ae074a99cc99308a24ce40da818922ea1a944c6942b045a4f24b0f898700763a2c932985d132255849185817b02e40bc4c98333132253dc3da87b722e2244c4878345119e44d2c0bd4f70f6a1edc8b88913122a243cc0b88d9226a51941f38f2b1322597c4c658179316263cc0b830d16260c2c18191452fc63f8c7c394f70f6a1edc8b8902f132611447328907122624544878a372bf21cfc7ce87b50f6e243ca7b97e31fc645c448a86e7316d3e7637395a902323e748ab950d08024a0c87d825f04c24c848d6917503a607949708443088a3c6c4c69617208a4f0a970c9912b26522446792891e564b84ba494ff2346261c0b6940f1e3d543673292bb2c0e2e14a8a92b917ca2fac5fb946129ee1ed43db9171121e3f8c8d3873f257a4b1c8b795f90f5e241c817950d196e3e1c4c98451122634bc6828dbb226a4dcc8e396e311a651f44c88d7f17325f9486f8f792cae26345ea8f15201a587caf491b32bd64b244c38aff22124b3c661985d2862336486792912e3a32b496c8cbf2b665fb4bce8d112a226014c1158b783d61afc08c91570312074ac0bd7e31fc653dc3da87b722e240bc4c98e65120e2454487898f146e57e48c39817250662dc9c381eb2b52455cb0858b7931e3e1c99095a922ae48e4a62898d0dce1cfc4c984512792587c8698987316e4a32c0bc73f2bf21ebc3da87b7121e3994a7b902f1fc63e1c8b8899308a2471cb71947d13223de4ad49157131a587c4c3985d219e39a4b358e77244a08b4c0b528da19e6172bf1c47b131d3f8e7f1847b131d3f8e48794f70f6a1edc8b8873f13164ca47f195f90f5e34144878e6529ee40bc3da87b722e2150c4c38aff122a244c4c58b991ffe5f948b78907265244d439f934328fa239c47097e31422264c228898f066642f4a86928d0a86261c5088993131e328cc7689e1230e451418597b72b1a416c7a28f3ea51b4a344c9833313163de422890df131e42f4186983b312e478480b85773206416c1d498932c2e077c0f491fd240639b49d5528d96265b8c7328b852a2a4ae4a7b854315fe3ffcb038be52bf21ebc3da87b7121e40bcbf28be123524af4963899308a2262c19990df130e1cfc4838b9926524d0ca3e8f79286245bc946947b201a4b24c3695eb259e543465591532e3a243c8d38d7f0f5e40bc4c984510666437c7bc8dbb1cca34bc4c78d05196e32fcbf6979d1a224b7cad99511313a261ca18916f15fe2e149bc8beb131a2f54bb64fe3adc626427a2c573320554368b8950d13195db6bb69290afc736ec5c2951525723ffcb038be517c246a439f92bd258e264c2288d951a5e263cbf190692e0641dc65b830b19e22c4c17b82f91946469cb7188d3259a26446bf92d5210a0ccc86f8f79213e50c4946947b201a3aa46618cd92e42344496f95b325ce61b46558cbf2fda33e498c8d0d2b9e55e46d08db3255e42bc7f997c1255a51046c3950f1a4634647a283a71fc561b65c28bd530d9484e0a5905aaa1b264c228898f061208bc15c90a11f0e264c117898f06121144a8690972426096c4c896a1066658e4a6c502fa9ee241c48a890f0f6e40bca76898d0c1e) (ReplayFast.packedGroup 6 0x4b6465595b3280e547cabc95cf1a4e3444b90d8072e42567eacf8cbe9d674024b5e4e55931201fc72a4e91931a144c49784d509a25caab5ac4d129f55f5e3db97d6ac4309642039620b16311e419c83e09daf1a1476b98b0a1df262406490eea8331d0ca0c4f5d92ce5bb2ae6c2a12b9a264c152898d125e5cc2ae6c2a1054a0a8c14f8049063208bc20695cd03de53f47ae8991106624acb5a94d3264a4b8c7488105020251d47e6828720ee3accb384e91ab9a07bc14f82a329fa3d744c882a5106624acb5a94d31e3a1034024816b02da103414f82a32b9a53f402481ef02d60a847ae8991125620cc15292e328aa071c0e5898d1d22096c7d397bb10be4412748ce911ee21034117804906320a1c83b8e611d863b54b988e9d1efe2534b8a56b5853e0a8ca7e81ef054a0a840e384852bd93d76ae682a1054a3d744c6892f2d6a03f4b4a56b5ae62582a7aecf5d053e0a8cae694fd03de0a8415298512d6a1214b3e898cad6b071ca69898d125e3c727aed5cd081a212c41e8f792d2a01240f7829f054653f47ae5695881a08bc151804906320404b4a9857a8ea0a1aae6d5cd05420a94c2b82a112ce0a94425883d220a6144aee898cb0af615c4c655cd85460404a3a81011f9a573401681ef1f060a9415096b50c8e03f44b3840d00920c649d295ed1e3a4d044258faf1e3e261cbee953cad2b04041508fcd28ea04140f795cd025a5a542428eb320ed5a560808fcd28ea573401681ef1f060a84152840d045e012418c9695125e2632b4ad5ed10963ebc423883d0c965a54aef949700ea0aecac580c49d6709c4759848520ee071c0e580a51daa5f448238fb9032d4e96497898c9fff3ffcb8f8b99236142de0f781c6a4034cbc9008f7ea09733c46ca96d6a1c7438c8254fa19f42262ac5ed8bd13193f0e944826d26654036be58b99252962f68d9968eaa835504bd94ee587e25912b15d62b24194fde8ab93f69d7f262458994e3254d54c68b797f8ade745bcbe550d183ee01fc062555d92563994aae568ba65e4354abed32f058a0b2cb0b57e5a3625f2a7e8c0491fa15d664c6851312725d62817c30d131d50b6a168992a5774aecb8f8b9925293be691197d2a2a31c3c49c91512e2d4b069608ef8a43f4a7cb4092c72b12487aaa3d54713195e4e34797929f6f483c7db572199b65c82bceccdb2f395c7666d971ca59f3364bce55ebabd64b3aa03d5eb19893aa675492cea00b40145f1576fa00a2f9295ed00525794ae695c8be2ad034ae45f2529fa5724af2ad7d5af253d4026ad79008a54756bc5f04fff9ffe4a8a95bcfff256d4aee95d92a2a29f190c8a74f6b82323daa8e7c11d239d5f363da97ccae17194cb85558fab1e5a02a0ecee92839478618d91e0b1971934c65506d832241b2858d0b1131d539620894e4a33346644c853cf9dce4f3ac73c82931cd49de08b9276a79b1d0c9e650c3a186262282fd47d20bd49be3db926e9c97392c4c54ee19dc25dbab13cee32c4d4dae23b936ab02f46ac5cc9005302e2bfc7ff9407205e5f945cc9005302e2bfc7ff9407205e55f4b4589671732605c57f898b21a252acb798b152a624b94b6e553192ce18f4a0c898f0e860bdca9850d1ad16259c46b860921a21b1431e981715fe2e644c5898916265bcc01c81d9023256a42a592e52c323afc772874d30923f9cc5e4ebf8c12259cc8085492b5155f6abe92c91d7e4032bf2d7e52afa4b2475f900ca40f53b481f4ecb92ce4b94ad4568b97324014c0b8aff1ffe501c5f2902f182a3f14c018bd53171622e242898eb02f18d4c0b988b2d16259c765898f1316605c17b988b03b20464b458967240e2644b1296e49d97587c4c45207adc620cc3a19530b1172e64802981720022f94817988b302e262c08f968b240e1834307898f03b23b2c7e189912c4a5b92c45d5892592622c80658e592ce63927e1c967106663d2903d81717324014800902f16264aecbf2957d25923afc806568b973240148008be5205e30547e2980317aa62e2c0bd8170daa1864b45581797324014c0b8c15240e1cfcc0b898b1f86263c24290b7274a501a7e1cfc311ae22f4a9f9764a40f2c5495d9407205e2f947e2980317aa62e2c20c30d30813f0ec0b88d71f8614fc2a0898f1f5e481c45e4fc3b02e235c4c792071f86264c4c788d7210e605c60a96e3117a264442491311732401495e898b28ba5d9450187790eea3e1489c8bd529fa2f8c9638fc5300656240f5910ea2634d9ca765207abf2481c85b940725760c345895207890a461a85bcc15173240148178be51f8a600c5ea98b8a8bb0bdcafc945cb02f4d3c5cc9005162a4aeca03902f302e2e648028b152576501c5f28bd53171605e964900d302e20f44c989671316235c4c4884b10661cfca5a8991162a4aeca0390b712ce20f44c9898b11ae212c419873f296a264c58a92bb280e089c4c889930756481cc4550b7a16e3de480b50b7931e59bcc45581792ce4caa77cd2c71df1487ec018fc49df33be47e25531931e41dc186923b2bf240fa875c74b21d5620e018812d04a259c2907d2bb256d55f65f28be12351465e4b38833232d43ae27490eaae370d14941542d820a582aac4cbeb23665622c4fc68f1d9940be95e8be5258d3f9e1f88fe6ad6b259c41e9532ac0f262458a94ab1f6d53de6be884d1afd)))) (q (q (ReplayFast.packedGroup 6 0x5fde4c791ef2fb6261c4c4984d0e7e5c0ca6282f72bc23fb477b803b228e259c3ba94d32fee440c1e7850b1fd547be8f797db023e1cfc46789390dce264c22884e71436183477f898f29a643dc732883326b63e7ca5795a122e24e3c83187132cfa52a4bd78f811f4662029adce652f6a3e7c3bc95a0a3df182477f8987131e2624c2694c505ee1cfcaf08fed0ea61d5c7ee58818d1e6202c6ac3752dc95fde3b687752fed3e8685090f728fa3e840d498d4a98707ac7d088bab0c710041a290faafb75f6c4c9979121ee618ca6184e73082263aa61d8632fb643dc4c794c33082280c4c798411326238c31e873f1cca47bc415935b24fe639a9add3472eee4d6ac31c70f130e618c7848f0509ce2624c69898f26d6482ac31c98730c65f6ca61862f13261b9c4a588e30e7e5462c31d85f1311482e39f8766a73f2e149cf4ed78c5e14743478ed6afb75f6c4c74efd9dfe3bf435f57159e125c52aa3d5471efd5f6e4c3873f2fb60a842288833119e259ca578e6520520dac19997832416418cc319859226a0ccc150902908a243041ba83712602047487d91cf314e5024ba457db90661c3c4b3892d119e5bd4ac98e650e7e5f6c419870f2462259c31e8451125a411c42f88cf2dea5224732873f295e0d1487d948b31a626243738f9f09d2139cad08f7d20c61c4c71c925727c24ea47c057dbadc65f6c77f87792bea5684a1e8f9f1312634cb9e58638a163e7cc315749a65e5d229d4cfa30a324ea287dc11d21f53f769d787611fba4bf47ed5349aeba2644317898f26921b1c15090292b2a259c2898e650d7e3bfc4068f072e553e8687b947d1f413a064a49664a6bf4d1c9af563b931207bc7d8575d93265d74bc18992aebb24bcaf3535f932220bc9af5841b0822622721c83d12ce390c76f98f4a3fb06b48fe57a192965462c16d295305956ae40992389ca75d84c5e4e5d93120c34a394fd5974254c2c73d8e729e245c279bc967203551ce4c481f728e549264c9872511c6492479b8fd4b03b1dd43be981cad6f46cc95053a784b211dc9d353498d5a4752aa9c989061e554ca3a58e792ce639a7a1c73f1e85554e73391f0a0431ebc8105451a8a2577a9c8c7750efa4e42c0ecccd3039642e80192f8a12b11341899094abcb32acaf25185afa65d828ead1d5131e46144b3990b31ca20cc496891f106624b44b386c70a261ed43db91710cd2554c33190f908fe4d2445e590ba30a11ec4c751d58dce1ac44c7918523aa259c39f847f321547564c9898f13120c344c8917921ee24bc8ea8eff0c1a047ca7690bb2fd63c7486f96b7265d47564c896250a264754363898f13262624186918512ce45e487b8fb11cba54f43599127036e11d40e2846d1ca642ec0b9816f265e089cad580cf2f42599c225965921bd56ae87b8fb10a26264c4c486c72b56407477b975d306603347d7844b2c76596474051d59326259c8bc90f70dc61ba48ea88d709b2404440690b52db150b64c9845d28593f264c490f501ae3f22b76d7832dd947564c78991227243dc8bc8989061a5e5c1f897071cb658949b290bb230654f49974f5d820a10347d0581d996e6072898d13125f146168c28f5d230a5e0e4b38e652f054616373918523aa24e428986c712ce20cc8238f77101a54247f65185a3aa233c4c4873f131e5c1c4c9917921ee259c41994af1f4204047e697c6a3ab43dc8bc898f13221acc4c4830d2f2e20348ea918513260ccc22890c113123ec4a9e80d9265e43d479490baa30b404449789670dc645e44c4830d2f2e3ec472e80cf0b7a449cb688faf1fca247cc7a8fcf20f63e1c30688cb264244d2794d42b1cb547564c78989061a45e487b91d51e524614aea8ef73076397415291271fc95ade03a91f0a16b24bca829047127e42d2af2d4072e4156ae4068f28adb313644c4880d27425b6479455d593124614c26545d931e11dcb81513197aa5f2a720c30d131d390e47195989e0f3c1c7828f28a723333465b8fc69de33bb47788ef527214fde8509416a87f264c2289335241556fe36495be9fd7263449c8feb287e4fdc9294e45861a263a7dcc0351f72262c01a8e451c863904a429333023a047c46c91349f732644467898b02e24ccc0a383d1023e44d2b2cc84b079a236489a505791b2415aaaec82b2aba5962823d1071cca248a825d2cf2095525e226844713395f766828d0ca74b0f9cc7b5753923a61fcc288eaea203056482d50c193260ccc86f4ed98c1a22f2b00d58917ae62e2794c6c71e5140ae23d90b69dcf437c7bf55758d921b04851567da9e2264c22882a12cfa1cf41a2986b1316437caba9595085e3b9c4c689870e0650dc831871321ba18d48159301023a473cb008ed8a057263446b93bf20563e049f085d124be455c3629260aaeb53c44c9898b30d657140c88993068a1144c35943720c655d40809321260146ee4c4830d23753ba699093009dcf3b8c7738ee92b2a4304a7d567db0d659f473282a122022634127975322d944068808986acfb59f48d58986acfb093ca788993068a61ac092951aad2b263431e954cae2b3c143b24e9da2f21b9c0e3573bae7663729cfd35d304546964c692ff234947d64c3925523ea4e7c80e4ec3901a5cf2c6ac68531aa1a0a730cda9112636aa87dc3eb21f53dc668295faae3b5704acf971cace3) (ReplayFast.packedGroup 6 0x442e31e955f23aa4fdc4b386c709ce263cb30860d1dfa24bc28994ed2216557c9fb81d90e86515c3a1898f04960944baf510ba91e5d34b95548f925e259c23d94a4a8af557c40686c70c7a259c8ea8efd27ee598430694ed02623e7cc06917130b21c0c3b8962528ad5d7e363863d12ce475477e96610c1a53b44978543131e3e7cc0694a522e2481cbaf9175230e4d24828936d291d404e8509012a9cb05bc0b98309054242f4a72555faabe259cb7654e5a9ca442ca1bd4eb2af9557e9fb89672abe1b1430488d70e7e3b2c45e5323a9da4c8aaafc9672abe26444199437119e44d2a1bc60f0c1a557c4c888330c7a5cfc903898eaabf4fdcaaf943709d260443db8faf12ce264c082873f29856046a1b93f7130e263c2748f9f26f23f92b2ec993044e0eac9065437823250dc7328de72abe18f44c78967130e46cc57f92b7170a3ffcb40958917d64fdc0ec8d2f125e264c842929f258e45bc6dd8d052e465974651873f2dc64b34b758d7f2e8660442b7857916522c4c9518bf317325adc8018ea925f232aca03971d25b256cca8f95792b9e349c68897db17aa4a42c08d3f7286e1edcc0884e91f5d6046aaf896727ee4f9c4c7863d125e261c0ec94372cba1cfcb718d7f2dd62bfc95b929f170a3ffcb4092c72b12328c96697231cca379c5f58d2f22de60445cc91b12fa62fccb5b8ea90efa5d0c4c990851b76341465b91a72d52570496c95b32a3e55e4ae78d271a2233c49c8581d93264e54c2e565d930e0bdc01c8e852dca50d47c8928909ce5972a1bc11927ee263c4c997eb0c7a24bc78e8f9f286e437caaf8967130e46cc57f92b7170a3ffcb40958917d60764697929f258e45bc6dd8d0520ae5c8c7429431290a5d0c651873f2dc64b346bf9395196e13a48d38b991f5e4b548d89135238a5f4c46c8bf32d6e5aa4ae092d92b662e147ff916f23625f4c5f98cb7194643dc6828bd52f964be46558cbf303a5e74688951130464a4458981ef205e4a948495437854213a47f2555f932618f4497860f0c1a53b478e97eb023e263c4c393f712ce3e7c0ec91711f5e3f94b91955f054242f449f89470e7e50dc381906321ba0eb41d483a72a420c2c1819617133a4dcc3b893711f264524b494e85930e0bdc01c83f11d094fde9fb89672dd94fde31e896727ee182488191d526a2541446b9134a207259c9fb86092dae2644881899321ee263c4c393f7131207bc87786090c7a259c1869417217e3e844c490f7061a505c03d90bf22725c1c1f8908d232e396c9b280f3230647ba7d0c8d70e7e22f4a5a88bf1096240c7bc8fa11efe451c7c893d527c15b5e468883322694fde9fb89672dae440c51b93f71312263c186899321ee18f44b396af23aa1b1c0f785132c4a046435f963b2a7a541489a88d9306620348e292ab28fa603c7c89602ad5f5abc9fb89671066233c89a56af9afe264c84291031cca379c3db8a3719e24fdc6978b15241e4a7c5c292bb2d024b1c8b78989131e0c346ca90f70c7a259c6dd898715fe5abca5598412fa62facac490bf23662fcc95092c92fee07bc4c457f7af2e43bcbfb8ca30e7e3aa484f967122de2c545cc90030efa469c9c892f9196e402ab38c8bb1f5e264c842916f162a36ec6828b992006139497c93eb2ce15b5e4c88833119e44d2846d1392119402e80596d6afef44e4b8383f11cb63dec9b2954301e6460a9fbc60f22061834a76553397aa4a42881d103107a259cbc19532acbf52d44258f78a20743dc31e910323aa259c363965f131e3bf44c4863d12ce0c3423d95d91fca54149fb9126a207440c4c897f7023e3d0abfbc9892fee0c344c757f79312261c4b39103132220ccb74965f132610e421b863d125a3c7487b90bf1d9e07bc85d5363a2961a22aa2cf850a163decaa29362add7264cc7b88d92dd652d47bc5103930e263c31e8989132624bc78e97eb21be43dcaa3830d217e4cbc0f790baacbf597c88197171321440e31e8119132624bcbf58f1d21be26244c7830d132643dca0b81ef00ea4cbc85d4eeb9dd63bb48354ef39de63bd4835565f92ce5bb487b8987131e5cfc4c89547130e263c4c490f7061a42fcb9f8991132618f44978f1d2fd6437c99781ef217547be4c490f7265e07bc85d5547932618f449797eb1e3a437caa38e5b285638fc0ab8155290d551e4c4830d00f65e5c8dd81571ef1415ec7b8f7928fa415aaa1d32f130e0bdc01c83f12a8663dc9529546b077469cc03573fae7e60ec8f7892d31ca579c4c9883312ce13a4496863d0e1e1ed43db94ed22e2173cb2f8fa3119e57bc881885b06625fdab9fd1ef31ca1ed43db91711e8560ee4c791ef3076262279bc63d1e6d60eec728967106657e43da87b722e260ec93e94c51fda1dd4b9f57db994652fc7fd979c9ee33dc4a8757f7875e5fda8f7d1ef30ca5f6a8f7d7db031247bc4718829131e5c54bed98f9130d5c56467873f0e1e5c54a2e8a0327464d1cbdc545d93121c3c39f9791119e238c41498d328ba420ca148ef72f0d4d1e9a39776af0f5e1c7ee589bb13651d2bfbd47d20b547bebed91ef2fee3dbc38789390e7e233c274899308a2261c21e8e65314e259c4198f431f3e0764b4d973f023a524c3bc877527da3c7cad08fed0eca39242e796f5101e00eca328e849dff00eca974f6f931e0a84bed8f6f130d)) (q (ReplayFast.packedGroup 6 0x5f1ac5ac991061a259c4979733309e62d2c41c30d13264cf40a28f7f1d9e089cbef9364afaf617c4c78967125e5ccc31e89932cd2144c9fb97d70c7a1b1c4c4830d0a2624bcc4197732f6662d44c857d78e7e2034b1397d7131207bc0ec8119061a5dc44b3863d132624bcb3496251c7e3c34c7a860d1db25bac46c985d2a76547403d9364afaf2644ac9870f2bc2173cbeb96b4af6700e4bb88989132658941f89333013e56d408c807b2f664d94767585fb0be259caa186c50c123b2c9955543b0be263c8d98beb15fe4adc94f92c5130e32dc4b38dbb1a0a2e148b78fff2d02562408c81d930b226446bf91a71a5e550c58991311c924964ad38e852546328c5f992cd25a24a84b5495c125b256cc5cc9002a2634fdc4c9985f30b21cfc4c3811903b22644b918f9f125e1b9c31e896721ea44c44258849108e4b947d791712de25bac798985d1f22614478e93e12bf21a1c3428fa32142416ca3e92471f4a1e0c7519744a263261c08c81d930be61644c89723132643d4aa18b13131e34bc8d3873f210a35fc57f92b7170a3ffcb40958922de3e7c49791b317d64a7c9628cb70c7a259c6dd9669208e2e648d897d317e64a8496492d52262261c0ec81190dce18f417b80392fce3a14b7294351f224a24aab911b0d521a343379622a263328cb5495c1226200eca0e91c52dd651f4798985d2cba4304bf58fa31bce1ed482598b32fda47fc65f85c919566124c855131932642140ec811922de32dc8d98beb12ce36ec9b8932f2182379c82597ed197e44c465550039ffe4a8c5f98ca3196e341480192f9195632fcbf6979d1a225444a999822a83b264c4b3860d0c1e45c4c7a94ed283a0cccc04573385420a94af65543b0be264c4c798591a5e469c4c8898703b22bfc95b8b851ffe5a04ac48f9f23662fac94f92c5196e36ec18695432e66328c4258849108e4b947d792cd316648447c192d50076496403a80c7244a33c4739909f24d226444c98d0505423f346f3927703862f54b89940cae67617c4c798592a86328c0f7830d132634bc8d38987023207644c890851afe2bfc95b8b851ffe5a04ac4916f125e46cc5f5929f258a32dc31e89671b763414b348b9923625f4c5f992a125924b54b5495c12e66496403a80c725b2031467895b30086601c6888d272b9e55e4a8f8de720da463c0c79500ae671cfc4b3892f0c7a264cb3481ef131e0c3469791a7023207644c897231b76341487a97331e1a5bac89a8de72bda3cc4ba1985d11b257e41138cf11d3e498cc0380b7058a3a9c165940d21764cec0b795629f3f1edc7cf571397be601c5f992a12d5148464c7830d0e7e04640ec9723125e1b9c4c9863d12ce43d4b9996eb1e6261747c8822730a23c74afc94ed2de24f8434386851f46428482d82c11d46491aaa1c98703b2046417b80392a5e550ac2cc98703b2264c4c7892f27ee18f44b38833206a59a4c2c89670c7a24bc41989932cd2261c0ec898f27ee0bdc01c97e72a5e50d49089713119e44d2c2ccf432f6a233c306860f240e53b4c7a8f9f30b245c4831876f1e8e3fb401d880f31a65ab493294352e25588eb1190c2ae27263c81a883303b2046449786e70c1a183c35d86a729da5c4c39f8f9f22e24db438396232dee47ac8f1932f2142451474f4fe78072076408c8fe72dca0d84c2e56f7adee3d42b99c98f061a24bc4c9863d12ce183430794ed1f3e5fac7f28f1d22e23ebc1508ecf283a411c83193752e6602dc85d585f8232617aaa3c989061a5dc449789930c7a3c74bf5954721be00fc77e585f925e617c39f8989130e264c9fb863d12ce263c1869771303226440f790ef1c7e581c30488d7265652d442588491ef2416c78f8fa330a23c74a76936709a61acc9c15607930e26244c798191322264c0f78e3f210a35fc1869771196e46cc5f58aff256e4a7c9629607162a54c4b40958930be328c96691a725aa52ac4b38dbb170a4a8c5f992a12d5257046978f0d1bce412cbf68cbf19564be45ea90089e1b0764186899305421144199847b1d9e50ac786987ab033261c4c4898f125e617c39f89930c7a259c419903530323d0cbda88cf271259a4306860f11ce63d4a76984d13120c34bb8873f13265fac8608ecf1ef26304aa791bb1f1600d401f90ef2e6e3e8c85091790f264d8ac26d45b1e4611ecc26585f9312261c4c7988330be071409497d8b0bf26244c78987061a5dc490895430d8a07bc4c989911c7e43bc17b863d125e617c42590f71312263c4c3830d2ee24844aa1899112ce617c42586091ef251f493c50f79efe087486f8f1d2bf249f491d81b704de09b4a1a9704b03f32b465f981eb0bf259c99555439322261cc4182f7132618f4b7381d900720fc44978fcd211a4dc48e4978d2a8660f40b9844b2ac6617a908c987061a264c31e8967232e24b441990352cd20464aa19773316b20cc4b395d9316a461abb9c1d90232620cbb9824b24213bf60ac8f791efd550eb8389932a86089c1d597df2c5d47560ec80391fcd442e8d39728aabf24bc28994ed1f3e53ea9fbd3f72abe442c363863d23aa259c2a1898f2cc204c43068efd21ee144ca76948f204e1b1c31e89670a86144c49787432022203480e91210b3615c493998ff208e4dcc83d5027ae9a419481384db0ae2487493991711fca3e248ba935b2691) (q (ReplayFast.packedGroup 6 0x6106c20899131ca41047a158e5b0822644c7287b50f6e45c47a150419322183430794ed2e2d63964c789873082264485f937931c96106c2090412bb25c2e36397cd0c7a150c36398fd2d2a2034b8555d9b082410436397cd30824104aec88472bf9576685f8967131e4de4aec55fd8d8e3e7cafe5041a082261cc20892f217e264c22e863d1f3e410c0ec91671d3e01f403b81a1034e497493b968510966172b42c7b522e2259c82391350cf62364b428f889d3f61044b389871f3e410482187b522e20764afc90bf1326117474f82b924d208b439f8f7b10963ebc08c8f8320ae5214ac7947127c53dee31e984112ce261c7cf904120861ed48b881d9125e42fc4c9845d020a411c89a867b11b25a140f5811928e25bac73794849f134d947c48f7aa2cf259c4c38f9f20861ed48b881d90dce263c85f93f7228a0c2c18192cb22ce212c42492e51d965a1c87c98b3023257a436493610076415ca42906726e254bc7cc82f92c2d459e37392cb0c7a259c7cf9171125e264c22e8105208e44d449f867d0cf647a48b3961923fe172439f9373238a234ca3e9169205a4d843c389ed31b15a167c1811b005e5a14a765043a0863e7c3738987131e24bc85f93f70c7a259c424884725ca43e48b886bf2bd24de436498012bba47a440c907b11c2232c45f5043a17e259caec898f26f2261a7c4c73f1f12410ca6b5041b082263c18690bf00fe07dc4c3899308ba04144b38f9f208257e43da964b24d23a7c8b881d902325c8c39f96eb202e3dfc8688e451cdd41067cf898f130e0c3485f81f71326117408293f712ce5facb43811903b24de4aec90411fca4b9487c8f830c1e3efcb75803b30ba405c9b89225231a054c03394872b1d39160219470b08342fc9fb98410d8e24bc31e89671c8a411c33898fcb08326244c7830d217e01fc0fb899308ba04144b389873082472c71f8043254a57e43da87b72c9654ec8b8816d01ee5964a38830d00fe49dc93a8f62acb3026404b9333028e596488052a59312264c0fb8e3f00fe0c348e5845d020a5facaa396872786416c95291bb08160fbc92e81af1e2542fe85f89672dd9401e4c98337200d42fe85f985f27ee18f44979781269e263c4c4804903de5b5cb6c5781925e18f44b389872f0224bc4c986090d8a18f44b391f12dba3b2c4c7854b283259a4b9983092342582cb219206a3e3261c4978993045e1034304863d12ce2624024831903de47c4850807521de43d446b91351096212486e905b30a23c74c8194ed0d661cfc9b357819322234441996c5314e2464bc0898eadaf259c4c98609269e262402496d713225734184822f081a5414a0c90472cd2426414394832c1603f4ac550bf92ce5bb485f86c727ee3aac4238e4524de57f2755c92f30be42fc4c78309132608bc206863d12ce5ccc8239669290659ac08c8eab0c7a259c37396610c1a183caaf4eab931201240f78eab045e103407e81010612262484c80492fbe562cc2b4eab82d64834755932ea17f259cb76898730be263ca0090bf13121b9c0ec8119132608bc20693f70c7a24bc7cf985913221cfc7418f691096211c9728faf26fa4c547bc91712de200ec9b8817302de58bcc0e985108ae614cb0d952eb0a73de40ec81192e46264c87a8f3120b63e447d19852ac5f264c1528fcd1e3a0404b054f698e7e26247cf892f30be0c2437381d9132608bc9fb863d12ce5cccb3493732bb2582c15c93950f6a3e8c07e90a122e21a24798913511761a2c7c888d30ef63da49f085a722cd42fe85f898730be012418c81ef231a263cc2c89912c5e212c42492e5242142fe4c3985f131e24bcae6940103de0c6402489930c7a259c85f97972cf2264441991e12cd238eab3cd40103b2264c2068e3f26ca416c7bc81011e6251d4b3c8f7aa3c320cc4b395d90f6a1edc8b88f429c77264c11797df00920c242068e3b23c24cd4a1f94752c8e3b24a90828721de0a4414981e91ee65872b17d5cd280224bc4c9822f081a18f44b396692c165f7c9ca80fd020251d4b1793652bbe575c1b681d91f713a0ec2f898f061224bc4c9822f081a259c71d82a11cca0ccc2288e8323364e54a5382b91d9e548488296c921423e2c7d1873f29b200d422890bd05425004117840d2fbe4784b9b9475052238f49f4836506da5f5aa6cc9890dce53649bd8905127e251c34593e126e6452485257d783be04f2c2fc9672dda4fdcc2f97d726a25f5c4b3932aa6a324bc4b3863d2a0a4d4442388490c121b1c97898fd0cce449c7d790f928d23efabebd85f0d8e18f4beb88491066211c98e86e72bfa141ca9f851f11f6240ca6c8f351fc217b497d8fdf22214c769fb985f1c8a5f5ac05c993132242146bf8cb71b76602a722c98910662644a82884910961b1c31e8967125e144c4c78e45263a589ca7d94ed224e577433798fca63b24bc36389930c7a0a84732845108f64c7497898fd0d264974c2e95ab2e15602eaf594a13076427cc0557d7b0be18f44b397d70dce5984306860f2abd5f5e4b3863d125e411c4a3985f131e5ccc4c996690a261b1c4c4830d2fae62d4808873f101a4dcc08c931d2f7a63f4c6e94152c9e58d446c96031f2252b499784db2a8162d64c78989061a259c31e892f2e66264cb34931d316a0464b8389670c7a264c49796692c4a0fc49939883036e) (ReplayFast.packedGroup 6 0x576c7e6807b24d24fc4186847f025e468475d83cb05f2026cabe9580b19742fcb3e90d70662632a86bc993217e59f486b98f31096259c8ec50d79326435c85f93291322261c28986c72da2203480e8ec32ec63c2ca768f2726bd435e4c390d70a86144c363892f0c7a5b4440695651d225a548fa94ed0f6e5b2c7958f5b2171435e4c990d7131e262418681ef217e59f44f789870a261b1c497863d025e4ca44069719203a3c2caa091cb265e3e44b67567da17e4ca4b3e95e711ba175c362970b2aba5b1482e97172e025cfc3a199071cd5579e85f95e71326100481a83eb2a0e263a81ad67d131e40d4853967d217e5574b8595e7132624b431e96752eaa5cfc72586e70e1e100439f81d9025e233c4c793291066259ca2d95ef27da59a494494f300765f849e890f1212153ceb7b94f302da0f3c78f90771f1a531486950a7a17e59f4b85955d0c7a59d4387873f119e263c1868ebb23425314bf08769214e451c1e7945b23263faa725c993131e10044c481ef061a43bcbb8883312ce40d4b348e4b25a55d56b3e88cf2e2e1c3cbaa9690aceb5574c6555e7acfa24b4bc195e6ae1742fc23f898eaabb259caae970b2cfa237485f9675298e629aaaed0bf2e1659f4387862f2aba264c2008f79127259d499493010e7e20cc4c788cf208e59a41278947127e6174b74825f04c245d486791ceadd35ba4ac387b50f6e45c49f395e9118e55d447096a4aabb259caae967cae1762a485f5675acfa5bb64c397172da25d54a76567da17e263c4c8967d2dda264cb3a970b08fe4c0413096feae175bb44c390bf132259f44c7970b13261174b439675131263a4b378e5d00fe5e140218e7528e262fa8e6c45723993f4603d8fd0acfb18f485f892f131e11fcb3e96210d8a4e84a6396ed1c7e519c7cf86c50c7a259c7f28faf29da453c8834e3f932211fc4c988d7131207bc1868e3f2ee23abcc2889671e3a411c3db929d1f9e3ebc40783cf22fa1c443e39704a74342fc99493a0ac43263c85f899107ce588423f9625298e469c65b8beb23662e14a8a929f258a328cb768bd52572562496692d50c7a24bcb3e812f1326259cac390851b2a4e940ec97232e8645bc6f38d2f1afe3414678909f25b256ccbe68aff1ffe2f7c5f992a11f8e344469395cf2be2543c6918d0d19f239e465592f92f962e648d857cd925e18f43638513101a5ef4c7e97cd1db63c82ac3c47f13264c0420083e7025e26240f7830d1c7e5dc480395872ea64c8494e97e92612053404d9580ac4b42fc994899107ce59f44c7847f0c7a04bc4c386c70a265894b7689932602097c13096d1101a5c6480e96671e1606d4bf795452c765f347f2567da17e263c23f892f0c7a264409782a12cfa61ac362950b298e62648fb97831326114439f88d71dea4efcb2d902d298a634c878880927a241dc91c898909a6097c130830b1f3e1b9c8ba91ad1efa3cf422285cb28b244cc7cb92cb2829542e4c395d12a164e82c35c98f054242fc4c8847f025e0f9cc35825f04c245d479e970d31324e9485e953927b605cc895978301e6264c990845125195c3685f986b04c2097c8ba93291322399423f863d130e1b1c289880d1e164074b8695c52eb9633e1f29506b0d742fcc35899126025e0c4c95459a7b65162b1dc9892c7607bcc6791cb2d663dfabf7c5130d8e18bc7c897ef2c064f8494495951d4a61ca8e5c98900ea034c8e54f5182de077c7a84f3b931e0c34c388f3aabf7364c4c98d052bf64c2ca878d871b3a467c95790af1ffa5f049568daf2c9a36a46d590a9261d3f1e6518cb7234e3f1a863c98f28023f347fc57398dce150c82897392c9d584e47f93c8a5a73dfc11392d2a89f4dd43c3510582024412b76c9672dd93f4e3c8876aa93732ac73c4eb39d66608ac65c98713225c5cb68975529d9435e4c384d90d8e144cb6894f121ae632c7be53199a0a4c62900c29124014c6698c959f1a215e7668292dd1a2233c4af2559fa59e567cbce5597ab2e63da8e8c98900fe0c348e8582db0462e64c1650a991120f1caad563b931200fc06c963ab08b0bdcc22543bae464964ba0974327d64cbcc7b879126e22364a1d55b99b5656e4854879128d6457c40c885d10c2526a75dc30d24713bd63628eed1dea3aea820ccb7234e5ca2c20c03f217560ee65b94a1307542fe85f984120823f4ca2785432c2620f44b3863d125e411c39f9373218d584e85f98412082513c4b381eb131e584c08c96ef2f925e4482057c993225f24b12912b0e7e05c4a728e42a89f42fcc2090411fa6263c4c3940112ce0c2431e883d125e513c47191c52f2241028e2c9910e7e4714a7895991dbe390cb669170ac27238c41e89670e7e584ab66d6cd1f0a404c9915041b08242fca16899312ce4104c2090bf285a26444c98105081a1174117920d23ae18f44b3898f061250049fb949100fa4cd48f05041930e41044c795292c3e26229fbc2a1054a4c92a94c45d045e5734a94584192ce5bb4c205845b08a263ab75d6eb29096106c2093f730825fac3db91970e7e519cc805197b08218244b389872fd6263cafc9197132242fc4c9845d1ca21cfc46b965f26554fde4b393f726a24caabf5d8410c121b144b397eb1d964caabf5d0bf3082465c4c889932fd65a1c4c3860912ce262403f88d70e7e52d44c78f792375))))) (q (q (q (ReplayFast.packedGroup 6 0x4cca7e1cfc32b254f969f2847b131d54d668c8d1b2896200c3e08f8f31ee2364a9a53e58e7e52d40ec811927ca399431a898f054240ec7ba500d8072076408c982126e250841b49212a61b46cc5f5930d2eea4034b5e563fac7e517cbdc51c3ad8236cc95792db213a56cc6c38ff11b3a470a8b1cd8722c646daaacd5592f415b6e20896daaadf33e4ab756db83e25b6ac09d8131f2e44228f6cdbb255d551e68d90e70f86462a833c47b22ed497e37286ed133d50e6a1c925f20ce18ac9e854478e7e511a9f2d4b527ca2622967d1a7259d43068d395c0a09b56cc82650e393220fc487152019efe010490052f9aa264be2951d2ef2545554685095509e6f45bcc8652cda2de3eda9bed80326f942069759080aa1f361c7f8950f233e4bbc966537d9f8e403e973941125de573cb60900ea79f5b049e7504da8224be2857d2b3215d4ede9598ffca15f3ff485793c1a5d655e48c0d0851b25408684e92af1b0e467a996cd872a1d5dfe65b91a725a94de696e8d0d2b664b1497cd2e72b9e4bbcb6092a39fe64f3e6d992e8ab5f56ccae78ff5a5ce5b04840d2ef201f36cc966cffd25d34abc9595311a62236c27f8cff125d15f067f88da2aaf355e4974550faaf2368ab8fcd131a514b7668892dca58b3444694529fa53e4b1295ed2bd25894b1e94f92c6a5df379c97752b59bce4ad2959cde725654016a628485247146de8db90052a2a2e848d8971f17be46a4c0196a9300e344469395cf2af236845f9968f195632fcbf68cf91a1a348ca878d871b3a36d48b597c1257a4b1c9668ea9213e4b64ad992eb215e403c8408e10a01f403c7fa8485131d56e69a595b8a5a74b4c4c94e9193fe3a428e6c3fd23994ff69fe898ab08b61144c751d58232475275dcebb131d3d767ae898ab14f2344c534fff9ffe56ba771cee3279d3ffe7ff92a2a0bf417c82d54b5acfa52d4ae358cf86621004c67580b9bce602c97c8bd52f9547f606f91fc9ebf3d7c7a78f80a96b52d49bc898ea96b263c23d898f054259f4a5a873f2efe4cb4810577facfa2074373862f2efe460475b894d0c1e152c27493c1276e4132810c62f23025dfc4b38eb72ad640842a584e3099a1d1c9be53d58e7e4f547c0559d8dce150cace57c59b664abc6c390af28825f12a5ad67d2ef21cfca5a89891e6e26444c984512182263c186977112ce59f43d7956b108e551c8f681d92dd552d646b86091e6e26444c9833312ce263c4c4873f296a43baa28c993081a51429ead02d27a943be186977108a23de40f790ef1e3d5fe61f39321250551e66c394789f6f3edcbfc535d970a4d729ddd3bb29313cde4968f372cfa3d0cab6860d0c1e41c29fec1170202553aa4dcca3293551aea3593fc9ecb2ca47b28b269e6f59f479b98d326f2263ac69c98f2cfa634c23b8f36b1a7259c317898f2cfa634cbc18259274e3b5c4c4977f204a4e8cb3e862f12725e0c4c793a70e1e3b5c4c486e704b2259cc699025119e47ccbbf940122a25cfc8b9977b0b9e5cb4b51967d22a25cfc4c486e70a4a24e44c791732ef6173c71b854b2c32405492791910e2a41847c091451e2247929d1c993274655a4b519751101e41dab96c7f30a225cb4bb187b3265945ce3738835106e58648b990772d563c8a812d025131d3b5e4c79783274e047420382592cfa259cc69830f00923b5cbc1811d2cfa259cc698345131e096480c88d9061e1c3c9d39401127218bc39f96b127e65aac811919123724e348c485d322c2594a76bc99312a23b5c8bf91d30e7e5d428bfd40122fe0d4cadb5783acfa259cc6997832cfa259cc6993ff13122074bbf86e70a4a24e4317898f13261c3cc3188cf0e7e5ce4b9f91e51e223e544c486e70c5e59f42e99161293a216a7cad04d1f2a167cc409851129e250c7d197af20c61e1c7b09067229256fac69c94d31a14ffebc1967d27fe1fcc28898d32ec54ffe4c7967d0c5e24e43879151119e5cfc9ff86c928da1e34360902d0ba6510c419885aa88745843749442a8db455c08e899330c61cfca3693d10ed200ec4078809239250d491093530196264c39f9871080242541a283e307d24774a4b8f3f2ae643c40809022a6a74d4c9149252a7ff24e431793ff127218bc94553ffa37e263c4c9870f30c61cfc467902d31a61da2812d40104b240948bf4e37a51245cc8d08e3720453c4678893fe9f2b2624292881d2792431482693ffa7fe4f428f9c5d322c247ca730d5ad1cc23e5488b50bf8b9e494a9d3d67d274e3cdaacec4e70b2e5672b3ec9672cfa42fc86b83311322263c23f90512e7e0d14c658f9f0dce5bb41a490c723560764994863d125a212c0979287123e5ccc3da9171217e59f486b884b06622644496898f2e6611fc8a283db234145c68b886a72aea47a44c7830d1e763d543a19377289d47a68f490a10cde19e494294d52f1e1e1c9ba95a900760f2c16a9353286a446aad4d077101e3fb28b8d0bf2cfa435c31e92870f6a632c7cf932922e256a2828d0bf2cfa435cc658f9f2dda0cc44c8870f23560764994892d10961b1cb8b8513101a4144b5389672b523b6c92592890b9e3c0ca2696b50f165c3a925d24b1eb63f62b76d0bf2cfa435c19896ed1321632e85f967d21ae0cc44c8884b31961c3c8cc58cb931e42fcb3e90d7069226240f78401061a4734c6598712ee2) (ReplayFast.packedGroup 6 0x4f9431a94b5311653044c4898f20fe45e4bd28f252696238c4a58b13023229044b089650e8607648b78c152c7e52d49f2988b131e41fc8bc86352f4a3c94a60898911c6252c520896112ca1d0c0ec81190072093c17b98ad27ca263c17b803911c652d4c4594c1131225844b281d9125e50d4b9897a12bf25b82c56c92f286a5cc4afc9187228a450c88d98ad25123cacc10933329da0fd427496bf210e40c47808f58ac7f58fcadc951919e224bca2397312bf242cc878943b278e35fc5ea8eef91c651ac682906b196e46cc5f5920f253e328c96b92d5213e4b6469795b3288e2e1495d96812b12600c7e394112b9e55e4777939317be4a4ca4d8cf9261a42746c397c1233e4ad47fe92b3255e45ac6dd8daf114a4c4cb27930f15fe616c98557a5a96a4f94c45811922ee5e94ad68e9907b639fcbfd93e5296a622c69797a52606571c68291a723662faca608b13241e4a7c60a8ca325ae32dc96a8b8525765a04ac498032d52570408c874303b250ec96c93b32526526c65593192b9e3ea4a119478aff74bcc92853b3a9822c4c5c292bb276556b69818b852f4a3654a5a93e53116263c83f91790232530458989891a5e29044b089650e8618d40ec8c15125e571cad693e50e865e9498195c71a0a469c8d98beb296a622ca608b13241e4a7c60a8ca325ae32dc96a8b8525765a04ac498032d52570469781d9023250ec96c8cf11f8e5044ae78fa928f242746868cf929364ecc94955ad9322233ca14870f27da36ec85982a5123633c4b8b8aff17aa35f468291a723662fac907929f19464b5c65b92d525765a04ac498032d5257047e392dd2b6626445ef929331a656b4bfd8f6524b23fdcbd850b393222904bbe85cf119e48c44979489131e622c31a8f7511fe53b49e490c509d2434c9e890f1099a42cc3c353b397aa2f7aa3ccd9513264214973898f311660e48408db31b764ad4a148fb31afe51e495953c7919e4ebc9e393b32eed4c0e8d98beb296a4f94c4594c11626483c94f8c152f4a328c96b8cb7234e4b546ca89931a5e45bc98183db1b762e64c8696812b12600cb5495c12b8e629c4c88d7f210a634c9498bd517bd4c0ebd288d7296a4f94c45898f20fe45e4520896112ca1d0c31a892f26065e9467893e523662faca5a988b29822c4c907929f182a328c96b8cb7234e4b5484f8993314e26448428d7f2b8e3414a23892f1b2a34bc31a8bd52a8e4ae496c95892b66600c9738fc72822573cb6090811b6636ec95a8fb3256645aca208d87213a343467c949b25262f7c5cc8fd4a607246c7ba82d9229600ec9e8878b214644349df930327a950c67fa95cf28225d0487394310ba21a3494092a6a5e70d641ad92f325ee40dc71a97d09feb36547fa8992a29724bc0ec943529de511c49788d70c6a4efc8c5960f205a3e049e8914b1eb6188c9ee57a5a96a4f94c45811929822c4c9078d2f148246cc5f581d922de305401c981723562f5495c958930065e945c292bb17be2fccae38d05201e3e9c4c8972323aa5d0c5cc8cf1252a602a807d3e52b8e3414a5a8c1531165304589920f17aa4ae4ac49803196e5e945c292bb17be4a4ca5098172efe43048d58dbb1b2a264c69781d9023233c4c1d92dd201e52d40ec8039125e622c08c917720fe29047e1803903b20464c10942126e20dbc909500f932235fcb9191d5210a56ccba1900e9f4f24bc81d8fc2af4b52d4c4594c1131e0bdc1288039023245dc4c481d9125e50d4bd28fa71f0a60f4ae890eb29f55e96a5a81d9131e0bdc01c9435125e622ca6091ab04a2264c08c9177131229044b089650c6a5e941528fcd29663e1c0808e7b2b06583c31a892f231658249df87430bae4574b14952f0c3a4f3489d92571d425054831932f225a4fd2ac1c99123aa0fc486f95831efe54bc875926f29f55e969f28635125e52d44c7988b03b20bdc01c94352316571c6829817182a5304589920f17aa4ae4ac498032efe46ac6dd82511b2a264c83f9179131234bc3a18f752d8a1edc3da89911afe5e948ea908515fe556cc2492cd236d3fd64c88d7f210a3fd2a35c81d28d54e9e49786351296411abc1d4a12181634e65b8ca32d52526c7cb57b1a3662fac5ef929330765044ae796c125d64bbc9118ffd2f964accb5e92af195a5124bd88db4ad135a2495950719b0e36cca2092b52adb45ac9598fb29e674f9441e892f11ae5cc44a594a329da441c39f84d31e6625944b093d1315e583a940d28115fd3d0e39f88d70f6e53b48bd84d324f21ddc9e850ef890a11fc81f88bd2fbb182c30294ec9e67235c799576595fe5d9458a501ba9da134c9e891471e66583a9e7d2db2fda56cc9e752458c6a46cc5f58ca317be4a4c65595e525b65f2cb5e94bf19f24914ae78fa925ce4bbc7f992b3255e36ccb6098391afe427480d97dca20b264c1528fcd1e3a4412bb8c989061a5dc2bb2d26f2ec94136c1d904ca79f4b9c67c92ef248a4f3ab75c92f311e3eec2429732b1af51f4c6b51b799e22f5484f91b6a06707bc8194f9799565e7498c95aeaf43450cb0750af9b0e5f048cf92af215d46de5ef92d9252656ccc1d900ea09b4b6482657b9932603f41df905aa79f3fccae793cea5f3328c682949b19564b3cb8e931925ba4be2833c8cf0e1e5f8481d53e5a96a4f9408c898f087a419a81dc36106be)) (q (ReplayFast.packedGroup 6 0x58fc4c894310e7e235cbee9765173245bcc8696812b12600cb5495c7234e32dc65194b5182a46cc5f58993132250c49f28b99257a4b5c96a8dbb210a35fc6ca8d2f25f24a4c5ea8bdeaf4b52d47c7899327ca511cb1f8991286236ec8428d7f2b8e34144978d95196e18d40ec916f182a00e4c0b91d505ee50d467897a52eca2f549df918b257241acac492d53006427c5cc990d1a5e4132bd2c92f0c6a24643db87b522f6235c89a584183de6102a18c47f2601511ea5a89931f1e45bc9f28c15311653046978b1319e2571c83b82f7314e511c4c8930128613e3e7c797a5107a4e9a7c7d7a50e8632dc9f28635296a076408c916f182a36547c783dd1b7624bcae39821132235f441992c32d8a2e144c78d2f2a2a2e64800976f243e5624c01977f1e5a4f94bd2982113224b0cb628833125e076401c8fc29e5b328cbbe870f2dc6233cb548f2d27da481cc488efb15fe4f448d887912fa6467494992f8b043263cc1091a71946264c84293e52b8e24bc7c783dd1b763654bd28743196e18d48d98beb296a076408c8c151a5e582442589190f6e1ed4a688b99200250ec95e976f25ae562496a98032d5257047da94b5182a5dbcac49803170a4f944c990851b2a07648b79067101a2bfc67891b117aa49127dacd7f25f24a4c5ea8bdeac134f9431a87432f4a3e3c1ee95c730420b7417082df296a04640ec96092e463ed46bf91a7196e328c60a91b317d62e14a8a929f25ae4b546978993210a36ec6ca90012d025624c0196a925f24a4c5ea8bde9f6b24bc4c981d910663ed4467966928fa3de49698e691cee02d491f803b2e8d58267c78d2f296a60848d38ca3132642149f295c707ba36ec6ca97a50e8632dc31a91b317d645bc60a98a711ae35fc5cc90ef257a5d9496b990d25aa5a04ac498032d524be49498bd517bd60864c794b523aa4f94c0b803913264214ae38d051f1e0f746dd8d952f4a32dc31a81d90232305416e846d08ea0b8416f94351a5e60849f297a52c7e35fc7c78d2f296a076416e8039286a4754c0b8993210a571c682892f07ba36ec6ca8743196e18d48b78c1519e25824bb28bd5277e462c95c906b2b124b54c01909f209a2e64c865609925e58248775821970a6084b73944b2a2a4a245ea94e722364ae4347868d2b1241acc0192d52f1a40ec6bf900117be4a4ca5090c125b256cc97392ef1fe64acc9578db32d82573ca088cf130755e360ec803902324dc40b983f12f1a6084b9191d513264f947ea98510896277cc8296172f3643d48718f6b2afa0dcc90c4fd5b0ba53ac03982bea4330a5490c504d925e18d45ea918b17be556c949904caecb4adcbb2920e9f1f263ca5a94c11626483c65b93e503b204648b78c1522ee3e3c5c292bb2d02487cac498032efe571c6828fd51d320f6c73f8d2f17324a54be992932942430497994b5182a5304589920f1f1e2e1495d96812b12600c65b916f1faa0f6c42593e517324a54be992932942487cbbf90c11a5e36ecae38d0523662fac0ec803917aa5f2cb5e8cad28923e9c98c959f2b9e4b747d48ff4a5e7328ca4d979d19564c64ae78fa925e60f6c6dd8d9513261d0c842943b210233c4ab752f3a5e649427ead3e5125e3e3c4c997a50e8618d40ec81191faa5ee47ea91a7296a3054a608b13241e3e3c5c292bb243e5a04ac498032efe32dc65196a92b8234bc9f295c71a0a36544c997a50e8646cc5f581d9023245bca1d908525b24ecc5ea9293293632ac98c95cf1f524b9c6788cf91a1a4274c1c8db3256a3fcc959916b28823624987982d26155ee64c8948910664b0c467870f2cd248c4a5793ed2dea5ee4a768f1f31223e34869902d101e3bfc9e84fd5925e52d47c7907f02323af48bb81d9007209447ea82f7007207c44c981d902320fc4b73900d28424dc49208fcd029648e4768905a9fab26444198fc29f1f5e949f2863511ae24bc7c78d2f27ca3f5446b94b520fe45e4a608b13241e5e943a1916f182a33c4aa38849203624bc31a93bf260a235c3a197671eea247416c8947229600ec9e8910d205a1744a1c55479b2a264cc538991210a35fcae38d0523662fac94f8ca325ae32dc8d392d5213e2f5495c958930063f1c96e95b325ce511c497863512322e64aa3990d28222f7cae792932d82526c6d98cf9256a3434b448ff29f1f1d0c42583db2fbb22f4bee8918a86346cc5f5920f253e328c96b8cb7234e4b5484f8993132242146bf8d051b2a18d46dd8b99321a50c48d38cb719462fac8d9929f25ae4b5484f8f8f31de439cc8692d92d0256ccac4937ca8635a04ac498031f8e634c96e92932b6650c4be94fd5af4a093ca5a8c1529822c4c9078bd525725624c0193e50c6a24bc0ec82f7007250d48c5963f13224754aad8d7f2b8e3414c0b977f1b7634bc678909f25b256cc7fa95cf282260ec9498bdf17323f52b1fd6c525855e963a193e50c6a52d40ec811922de3054c45896512c22904a60898f13122c4c83f917722f207c4bd2894b11c63c949a5963f1cfe62b4a8c94b52c7e622c4c794c1131204648bb907f22f25e9473f86351e4a4d2c471874304a23f349fc9186aa3356e4a8c93f919e224bcb9895f92472401417c90d32a6a4f1c6bf8bd51ddd62b631a88e312961d0cc56863526963c94471898f0e8609447e693f9230d62b6a239518ac7f) (q (ReplayFast.packedGroup 6 0x3e3c4c9845d020a52d40f581d9023207440c3960508ea11b4936863520fe40fcafc87b70f6a5344acb9365005e4dc4997957d044e5974b5c815305be52eac6bc84b108e5a1cc6b932f2e46592493c5723ae464dc487a802f285651c2acbd8d72b2e61728bdd3e52b8d592630e86192c9245ea83fd4b51f1e07acc45907e9f1f4f94a5a86351f1e612c4a59177132224b4c8297313116263cafc94c1267e4a5c83f8309200a26243a191791de2233c9a593af2d3d45dec25883d274e4f94c25894b107a3e3c31a91b317d652d40ec8119182a622ca60898f1a5e2624589830920fe45dc9078ebd1f7645e40f8929f194633c49a592d7125e571c79997311a0a2e14afc8f49257640149eb873f1ff25a0417c82f31b764eccac49535225e4a4cc0195eb2bca427c96e94112b9e3ea49e38d93081a624ca00939508960e5c9ed961707da481413e921aa8030bcc17c81f122f20c24a00863503b20464206822f312663dc8508e672bfe640c9b28693074a4974225948523424f6ac7bc22f03e2046493482b92afa112c9ed83ed31ee49ac7b553c78c6a4204b6093c71afd612e7c793e530964b0c4c98f8f27ca571c7a1960b01fa0404117840d296a076408c898f28020c24a5e8fcd2cd60ae4c47884b262a514486f90dd1d9e617401a8041074e4804ac682f927b641d483f558d931e4f5c91d846d08ea51d4ac68e630169623e7c793e52b8e264c7a1960b0202263ca008fcd296a08bc18482b92cd60b0ca5e80fd309624bc0ec81192bda1edc3da988f26ca399c8bb81d108da052c89a8f3105960b14c4d93dab11f4f94497984b2bda1ed47a195c71f1e263c1848993045e582c08094011f9a59acc4794bd01fa3e8c31a81d902325144c2e903d29114b0e4c88833258657e43db898f2dd61c3c46796f529da5a8cb7198a91ff15b8eb7188c51df61ddc9e8513591ae45ec89a4f439f1e264cc258635125e59a44c78f1d2bf204640ec8847109252f4c47948919e24f94ae38f8f13261034c258635125e59a44258f79296a61444c788491e3a57e4c478ca3297a36ec69799051afe211c8428d051b2a3054ba18f43170a4004a8a921f2d025624c018ea9213e4b64ad992e725de3fcc95992af1b665b04ae794112bca4a4c5ea8bdea9133d0cb9151a1ac2e626e1f6926ab0973e3c4c993e52b8e08bc497840d0c6a52d40ec811931162904a60898f1312500418496eb20fe45dc8bc984b296a4f94c458a412b8e3e3c4c7907f03e2046475e9177280224bc4c9840d0c6a626c22594b32bf253d49eb82f905e6624cb0b93db07da09fc902589b931e0c244c9822f2c1604047e6989b2341612e4c897bb314e1c3c46793ed30962644467892f2912263c520863530a252cc9e495f9200a1cfc9d89498b097612ca6495211f9a39fc882584ba96a0464c45898f22ee41fc52081d921ba483473f814b1f9a612c802873f2fc14ba66ce8ff31b6a4ba2c71c98903de638a7c7d3e50c6a52d47c79845107a238c39f892f274e5cc44c7988b2bf241fca6091a122f255644c45845a7ca571cc228991296a0464bd2981703b21cfca1d91b317d62e14a8a929f182a328c96b8cb7234e4b544c990851afe3fd46828d951f1e263c69794311b7633c484f92d92b664b9c9778ff325664abc6d996c12b9e50447e39803288e5622c0bd3e5302e52d460a97a5170a5454c22899117aa4ae4ac498032efe0464ae381d92e464754ba18993210a35fc7fa8d051b2a34bc8d58dbb19e2427c96c95b325ce4bbc7f992b3255e36ccb6095cf282260ec949900117bd61167fa93e52b8e24bc8d98beb2f4a2e14a8a929f1b2a3e3c65b8635296a076408c916f182a20cc9618ee32bf21edc4c78d2f308a328c8d3873f0e1e233c96b92d527da2e6480096812b12600cb5494db27ca571c6828cf123662facbd28b852a2a4a7ca5a8c15308a328c96b8cb7234e4b5484f8ff50e7e4004b40958930063f1c96e8d2f131e264c6ca8f8f03b204648429431287636eca0895cf1f524b9c9778ff325664abc6d99839213a343467c949b25262f545ef54db9afa5bd47be989115fe46c4be9929329b611fcabb952d234241dc4c49179228a5314274911521a5536e6dd96e325f23beca6d5845973233c49f29817296a3054bd28b852a2a3e3cae38ff5258657e4c228b1325765a04ac498032efe427c4c782f724760c0cb63847508da34148b792952fa64a4cc1d92dd27ca571c8d58dbb03b2263c17b8039286a34bc4c9892f0c6a20ccb348d051b2a046438788cf2dee3d440b9957f2c2e445ca0895cf1f524b9c9778ff325664abc6d996c11afa4fa41f898d51fce3faca7590549feb4f94ae38d052f4a2e14a8a89931f1e52d40ec8119182a622ca60898f1a5e33c458992bb20ee5a0490f82f70e7e5624c01977f1f8e427c96e8ff527ca571c68294b51f1e33c460a97a5170a5454c4594c116264aec90f96812b12600cbbf909f131e41dc17b8fc725ba046475e9699132641fc0f882f9222e1cfca629179131234bc520892f1b2a18d40ec916f0e1e4ec446793ed27d650445cc95cf252a3ea4be99293293633e4686909d307242046dd930121a6584ca454ff5932235fc980943b2b6636eca0895cf1fe961060b89840a88f54545ea92b8af4b263c65b97a5194652d460a93e50c6a511c4978f8f1326) (ReplayFast.packedGroup 6 0x2bf495b898b17323cdcb4092c725ae5624c018ea92d5257045f58b131d7e4d72bbad7b50eee3fb29aecef9252632acbce8ca3197e5fb498c95cf1f524b9c9778ff325664abc6d998391ee2629c9ae97749edb261c406898b130e18d449688cf0e7e3db408c98292516496ca465525aa4a26229cfc99110665a8c4c35223994632ac65b96a929364c64ae78d7d234e46cc57e92b717d64a7c96b8ea92b825e74ad9898729c62644b6092232b224bbc7fe92b3255e36d46ce8d871ee247049cf5807b00e4f3a7dbcfb72fa63054c5e9735a2de5cd2af0c98f0612096483495f92e2d4f7e286859527bd5df64c8977d0b9e53b2af6c80d2bda49bca91d52329d95a8e4c8892d2e2e144c406977d0f6e173cb5196b52bc14f269e489672cc563864529884a19b4334c7053c9a79204644c553c993164f24b31959b2ce54f26b31959b27924ee40f7898aa7934f2408c898aa7932634b31959b11f224444808989121e261c9e496830a2620343848e91275a48dc7c081cf22f24ed2748c987101a144c50798291d2248d29e4d3c922f25ceab31c98f131a598c4c5967d2c2b261cb6896151d6d40764c3901d0a825902936c8cf24da527a91bd1570a262034732892f246e5caaa02d1571e4b3a448325663acc6262c23d81eb2771618631a894b30c23c929ddc63526ae2642b31c98b131a261cb318987131a4eec4c5847b280a2624930908b2b7a55ac458929a9ddb3bb439f86351296238ca2f5261931a498468293bb234a0ce4758898d182a262c57e92b717323cdc23d94051626261c4c494e31d7e3be4949949b0c6a46cc5f591a7196e328c20095c519e23b74aca8bd51cca47046bf94b11a5e2e146ca8f7922de4964aad9162a4c3264c41e93a6a6973a749a551a5931a261c76e8990a4b760a4c6e50d3932220cc496873f0c6a203486990471fda165428c925b128e46929ddc98b131a261c9dd868d0c6a11ecc7e915724c1598e346863508f663f48ab9260a7771cfc4c6898b08f6261c289880d277655acb318849301a1344a568ed31312046485b580d931a55ac732898708f660344c48119216d4eee9dd898d125e18d473294b113260ccc4c3880d0a263ac48d38cb7182a328c57e92b713162e6479b9681258e4b5c96a958930065aa4ae0847b1a0a33c4761916d17aa3f1c6bf8bdf252632aca4d931919f23434bd58993210a36546dd91c11a5e3d5cae791c31ef2556abd5c989023242da9ddc98d130e264476ec5131d855cd65ea9760b0830464c2057998e7e5e62abdc9910e1e20cc467957b101a264449c870f119e4ec4b9a8edd27753ac64c3898d1d625b44bd596151d6d5eaeb3e898a9d63263475889872f5626444c7892f1cca58f44a686350a2653bc3f1898b1326114423d81192056582c4c48e9d32055eae31a97aa9d6339944c6892f2c7a264c2288987131e0a84a53898f08f60a844c984511cca4f5c758971713220ccc81484451316264c1178119232a5b6ca4a5641ac823eb48915825826e04ecc1295c8abc7578c8aa4f5fab6235f28a0c80d0e1e233c9d8914131c13b0e7328ec2ae6b203441a88371efa548eb5195229e9b261c4c494e316262bf45ef92cd13153b06686971f1d823d3278bcf7d21f23c5ab79cebf2de54926924973521f23d7a967ccad303e4b3a96dd021210a35fc96d8990ab0b262403a95852b6954962cb9524a4db204c75d5769b0a25da29e9c4d927a53fa608c8247008e3fa27a6d6c11b6663147a654b5931e5734b844fd1931207bc7e8552ba5724b1a9bcd59f262f4c5c9bc4fb181b23ec275fcafd1d7e261a810cd7f1322364c8108992aed349bcbb452cfa59e56baba0d10b261549666828cf91a1a4274c6292592e824c2ca95910aa35f607c67c55af9a0a4c6496e95ae9fa713547e951cd86164732810d5b32b9e5b0497595af25de36a46d58ffd078e2224959955b2041543ea8791af25b5543e682979d261656ccc62950eac1b26240f6960ca9c3361cbe0959125de3ff4a7092b2ab1f44e4ac757958e7e434a838c9911afe42148384e559b125f02951cff12545442e65b910aab2355e497590e91b2955b695a8daf2ad959fe7f8967eab634214ad8512f80fe44bc18395911caa0344bca52dba5b64274ad9950eaccb2534b324f8f9f1e52d44c7926d131e3e3c918907f27ca45ec4c8892d106618d4c788077123e6144a5a81192c0a40fcafc847508da07ac0ec81d123fa635cac997b51326173ca3e94df240e05cc7c194eb2dbe51c2918cf8f296a04644c7917b13224f94b028635106640fcb62907f125a247cc28926d03d607644c888330e7e233c9188e890e1e59dca3e98bb27da264c7bf9571020a58aa8bdc98f22f620f483f93a6b1af20f483f93a6a2f73e3ca16917b1f1e52d40f581d9023207440c381852c0a41fc9f2892f31ae5dc48fe94d11096417c1528fcd05b63e0c01794a52a5d5346a5a81d91f1e07acc6b91fd00ee3e34497873f22f6264c22e811903a2061cb02847508da49b431a907f207e57e43db87b529a2417c9b28f83005e481c9b8817329d659ec15f9063228a0b5c887943530ea40b28fec16f23f9417e4c9845d020a4f0c03b847508da53acb3d82bf20c608b48a2830305be563c9f4905f2681635e4978f8f1326117408294b503d6076408c81d124da41fcc6b873f22f6)))) (q (q (ReplayFast.packedGroup 6 0x4f5c75e81cb217651d476a81731cce5f7c9348457286d52f64c694bd28162634c3295ed1a5e571c6828c1519462bf495b898b17323cdcb4092c725ae5804c018ea91b7604648b794d3210a103411791db0376622423684752072456c6ca9743262e261c4069774a62f35fc98b8049299a42ec4258cf1262a05cc84f963325b256cc97392ef1fe64acc9578db32d82573ca0895e525265f4c8d892a727922e128edc987281626344c5811923b6571c1178309125e534c419932527ee59a4a9182b91f0e399ca3a9068a3b7476c4c695c7045e262c4c38513101a502ca6981ef20660124ae697092866554ca3a90652fbe1344bb451db9afe34bcc32898d2b8e57b460a8dbb17aa42baa5ec993107a4e9a9e4d1c116294c5e98b898cabdb261c4c6899110665a8aa91c80d0f6e548ac32d40b30ca57b4241898d2816534c49793c9115e52f44c9894b1236263c12c94f4a7934f244c754bda97a263a9e4c98d13224f244c355ed9316101c08c898d2816534c4c395ed0322063c8ed98b1131e261c4c693c9132162c61f398b0abdb262caf696d1297a263ab68c993107a4e9aaf6c98f13221c3c497825908fe5c0499288cf2dea631caf68988abc72bf44c391b1254e578c5c253c988fe5782847c9d5211e51c2804cafd130e262458994e320115bce5cc96f313155f968b797e4a817502c4c693c92cfa262a9e4d3c92816263431e8967130e24bc28996d131a21ebcc7894ef1f5e54143f093bcab63573c9f78fa92b6235f4951508199f24202951cd872f824a8cac890e925de3654974540ba8162632840cd0d2b9e427484053efab9e42067d498392102622c951572f931e0c24b97512f931207b48975635ac6a4fbaa05d3c92b8e502c41e89931316212c4c7939f24ee262418691d7020a1174b0694732d0e59bc03f979f278662fc73a8e9321ea3dfc82d942b1d0e06bc0ac98db266e558c7e68eb93085475e9e4898b281649dc4c488331afe30546518afd256e2e6479b9681258e4b5c8eb8cb7234e4b549cf9589300618d40f78c1527722f54c46934aa4ef4f24a05883d131649dc9cf88331afe290460a8ca315fa4adc5cc8f372d024b1c96b91d7196e469c96a8d2f131e59748b7847f17aa36ecc5c8bdf30065aa497c8e53236247045c25277982a2bf495b898b17323cdcb40958930064f2431a940b106635fc65192c725ae475c65b91a725aa4e7c93b934b29f24a4a93bd40b107a264c9cf898b24ee0464419884b1a5e263c4c390b71e4a36ecbfc88b11f0a4a6c7d751d7a792571c4c5940b273e263c41e8993081a20cc425830923ae08bc7bc94df262a11b423a9099182a328c57e92b713162e6479b9681258e4b5c9e4940b273e263c41e884b23ae5624c018ea91066537c23f8dbb2366264c2068beb1ef242146ca8d7f148234bc8b7938130825d0c5ea8bdf1e32568c94996bd19563feca03971d19e2601a84cc9892132638c7e880492b9a3f24803947524760a1c75a8e5f1efe48bc14794fd133a3a34829564f8e7e4e9c452964e9e33262c8b7811917322bf4b7997cb03de3c6402491b1217604d45c2540ba8164f2431a9664a81730544c5940b218a07ac4c78e9d08fe36ec9e4988b1eda35fc697939f023207445ea93a7194632dc57e92b713162e6479b96813172600cb548bdf22de4b1c96b91a725aa1cfc4c992f9020a394c8d88ebf170a235c09a94af2a9d502e9cf8e9d218a262ca16988b274d431674e93c9182a328c57e92b713162e6479b9681258e4b5c7b68d7f273e562431a98031d52431474e898b1eda35fc9cf93c922de4c5c31a94cd131d43169a5929317aa2f7a9a5cca3196e5aa44c7847f1b76622c697988925f3264c6ca908525f14c5e9c08988a99b262c02481ef2b9a046423a846d311253344c9985121764e54b455381982a328c57e92b713162e6479b9681258e4b5cac498031d523afc77c92931956501cb8e863517d6263c23f8dbb311634146978c1519464704c448b8513263654bd1908527025f6c98b4e9d9d3a59764c581eb27713a766978f6d29be262c4c78119216e3c946dd8ca3182a2bf495b8b991e6e261c4c494e31d7e2c4c77c929319565a04ac49803196e5aa4a4d93192b9e35fc8d392c725ae3aa4ae0979d2b6645bc39f93c90c6a46cc5f590111a0a4e7c9dc8e9d17aa45346c397c1233e5974c30894b2696238c862940b22be208439095b92af24ad47fe92b322d636bc6ce93131b2658c4a188869170a473c130903d1f0a44a2b2ec9931b2a421497390709e4b30546bf93c9273e2f5485754df9316263c4c38119216e2624a6f8dbb04b22034c1494f50a263c92a6fcc151316046485b93c91afe34bc9cf8bd5215f2bf495b898b17323cdcb409589300645bc75f97d32526328c96392d71d5232aca03971d2f3a56cc4c48b1323662facb7996bd27024c64ae790af229b261ca7191b317d6328c57e8f7123822e14c2d4f6d9eda45444c34f6d931e3db423f93c931164e7c4c3898b023245340f597b52f3251f44c994df08ba0414b2e94e91cde4cba8a6d3c91eda622c8a6894b128e24fc4c7898708fe20349cf898b22de36549e48635130e046446790111b7656c46978c152eea32dc8d397b50e7e5e4c47090d926ba62ac8294e6f88ba24b473780772e664534c2192690cee19f483e535d9946) (q (ReplayFast.packedGroup 6 0x20ccc48977caa27483423f898ea41b4834ae3898ca41b48344c5916f023251548d38cb7182a328c57e92b717323cdcb4092c725ae4b54a05951317aa62e4c0196a92b822f7c0c3818513aa263449789870a262034a69898f20221cfc697956d1b765f6ca3790ad2866076c9c292552f3226446bf95e3131a51544c3880d241a4044ab6892f2816544ca69851313aa262ca1992552f324e146dd8d2f22de469c65b8c1519462bf495b8b991e6e5a0496392d725aa2f54c5c98032d5257045ef8d05238241945c284d52362439c72992d91956526c98c959f25b634346788cf8abc72c548e88f632bc651c47e68d931ca642c474b98d32c6e116c8975799af323fb44b2910cafb755b46dd898d241a34bc4c5916f28aa469c65b8c1519462bf495b8b991e6e5a0496392d725aa2f54c5c98032d5257045ef8d0513123afc8e08e53251e32aca4d979d30465f6c98c8cfb2b9e3434810898d130e502ca6994f1101a1c3c7f688cf3122451a810c9911afe40848428cf12a1d55b6a0594d3131a48344c3898f2a26061c0c289d5131624bc289880d264255b47e7943330fe4e149a698e0aadb502ca898185030e261ca69898d131e4c84906883d1a5e262c8b7811928aa469c65b8c1519462bf495b8b991e6e5a0496392d725aa2f54c5c98032d5257045ef892f0a26262475f91c11ca64a3c655949b2f3a608c98c8f712b9e3ea4ab6940b29a626349068987131253c4406870f1fda233cc489146aadb26446bf83e72602361c6c997c1233e3674ab68da91b560f14444964f1f1a5b528a3c513228e49bc9fd911aa41b36544c9898b22de0464a2a91a7196e30546518afd256e2e6479b9681258e4b5c96a940b2a262f54c5c98032d5257045ef8187030a27544c6892f130e20344c7920d0e7e262c4c9810508ba41249908ee929ba100472b970113225e54bdd816d27623e34a5b8f7ea41b36ec906873f130e502ca69898d1316544c4ea892f0a2620349d88fed0f1650ccb01520d932235fc8428f6323822e1469791b11ca6634a7b1c98923a20c3403f8f62a9c3573c7d494e09eff3dfc113920caa27544c4c69223107a4e9c4b2940b29a624bc697973128aa238c39f8987202236ec8d38cb7182a328c57e92b713162e6479b9681258e4b5c96a960130065aa4ae091b317d63414289880d228242bc0f7943317aa4e1492a91bf17be451c348868b310a61f494993d311962c54655949b2f3a2e1486c91092632567cc2d965525b542be4c3940b29a62634a89892f24465cc441e93a7228235fc4c88d2f1b7630545ea90aea44736544c989872816534c4c695131b7651548d38cb7182a328c57e92b713162e6479b9681258e4b5c96a960130065aa4ae0892f0a262034697922303de50cc5ea93852aae46fc5ef9795310a4a4c84294f731a5488e4c595131a5e45bc6ca8993131a36eca2a91a7196e30546518afd256e2e6479b9681258e4b5c96a960130065aa4ae0898916263afc8e097d3251e4a4cc118cab29365e749118f71263242149f75513aa26262ca2a898d130e502ca69892f0a2620f4b9893a7114a22dc851894b1dda4a6cc4294ed0bce533a851c98903de50cc9c291bf3109544e4c589931b2a51548d38cb7182a328c57e92b717323cdcb4092c725ae4b54b0098032d5257044c691b317d624bc4c385132816534c8b79513131a502c8518986aa2726446bf908517aa2f7c9498cab29365e7498c951325ce34bcae796c120e23dc4c1196bd2de65f2c0f791b128662e149c298dd11ae6212851c92f0a262034a6990110e7e4ec47f688330f16451cb01911b0da6173c851952312355386a708f5f27dd4b6eae792db132149b69ab98dd24d94a3e4c5916f1732261c4c494e316262e1460a8afd17aa4a3a9efc51927bd55b67f8956ca8ab51544c6961530c951564c698652cfa262a837d59f2b5d4de66829378b0cb2634a0594d3130e262cc328189125e41bc3d7945530a225244c9908f2a921034082822b1312495c84583352af541bec32940b131a261c8378993030e0614a698189131e51d44979731311253d2837c9d520de06144c5908f1eba1174117898f2d9259b442583352d4561964c7940b30ca4f644eb9096b0cb263cc32898d130e404449795c72bda30546518afd256e262c5cc8f372d024b1c96b960130063aa48d98beb1b7645bc289880d2816534c69794bd090a259485d89931b265cc48a08d7f2f1607bc39f943317aa63f48df8bdf0d1662bc94993d319562e14a03971d23625f2cb5e94bf1f2e58d4ad2578b930e502ca69898d30ca52f485d8993125e5cc48a08d7f090a57b469795c7182a36ec5ea90aea283290449785130e1e233ca9185cf2b86216c459887b22821a3cbc550bba97a1214a05898d30ca57b469795c7182a36ec9eb90bb28162634ae38987297a12149eb8989148224bca69870f119e629c6ca924d12966184a9185cf0bce570c42d94cf11664502c53d4bd12ca12144c68987202224bc4c58513101a502ca69870f119e629c0f7873f28664ec486658a7982a262c57e92b717323cdcb409601300661944c695c722de629c5c291b12fa64a4c6518cab280e4b1c96b8ea92e3a5e74af690851a5e2fac6dd898916265e8ca5f931927de2f548a650bb9afe2f5485753d7845e0c244c5811903de40cc02495cd296a) (ReplayFast.packedGroup 6 0x11d4ac2873f1316264c90698cf26e60c3408c898720225a9c8ac947d295e491c3ac962d2a4d5a9e49789870a26203490696a70eaa1d6c83286d3245a41eaac2d5852d165b4cb225735ae6a62f2916c59b24593fbe60a8afd256e262c5cc8f372d0245bc5c291b12fa646a4c01898713122c4c94794e31fde34bca508cad303e4de2c0ac993241a26444c3898f125e144c40686d511ae60548e08989061a07bc8e590ef109645b47d890f52e0a09dc136923b2bf23c7486e82b5278a16e49cc50ef925e43bc93e89189f63262401f8fb0a2db261c406920d04ea09ac8b695f924754d16b00873f196e261c8088c1515fa4adc4c58b991e6e5a049638d051b2a264c906892d119e20cc08c891f268a52bcb3495f919e220342898ee3131e5b143db8d2f2ec62e147b3916f23625f4c8d498031f8a5dfc84f96f5319e36ec744937311ce43648ac8989285e5eb44c3851322121b4c80e57ada5b25eb2b7ac987101a144cbb1870f1316046441988cf125a1cfcb7a945b2f765ad47ad98a51da640b44c48f8d29724354c0751599316264cb83830d03de4564b46915b1e3e603c9b2807b21b55eb660a8afd256e262c5cc8f372d022e148d897d32352600c6828b13251e3fbc656981f29424c6467c97ad2b6148b640c922cae532fac8d99728ac0318d44c996011316264c90694a7130e62a4af054a79322633c4c756019b76580439f898b241a261c49688cf1d1220cc08c96690eee4d14afc880d0a265b144c798a52ec6529c9ca84db09a20b349978ee52ef958064c88d7f19e2263c184920d048e30544c58afd256e2e6479b9681285a5804c0191b3243e2fac4c99085081a08bc8da8d95130e45bc7e894e3238234bc5c291b12fa64a4caf5909f17aa5f94b5e8cad280e4de4bf6916516260124ae6828704e648ea7e8c98b023226247e8903321194836906898d2c2a502a906d40b131a59f44c5540b930e502c4c6920d21a65154a69894d0d1a275c4c581190a2663f449791572232552aa2ad0d328aa2634a05920d130e3b348a8988511b2234c289880d0e7e534c217843d0f5e44dc915930725121fb44c5911b2a9a48a48ab946b21c22622766c9872816534c4c6920d21a61a3c766898931fa455c8a65151a1a6261c8a8898cafcb262c5cc97e4a9e31ffc92f50d3a1a653c4697898f264251544718dbb241a243c47c890b1202502c21e843f086610bc8d38cb7182a328c57e92b717aa54ac96b92d5131a062495c958930065aa4ae091b317d6275ca6989871e9a3aec409926d132235fcc128b851cb232aca4d979d2632144cad995cf227a144c4c88813061a3d4ca77916d2d1a485c1c890f524c60ae47c588032aa144f66c9913d24865b0458a93c119e23d4cafd91551d65609639f9825229944f6a2a88e30e7e502c906818913ae2634a69898730c2262c7a781ef2866637489e8f810afa413a936c73f24da455cc17514da1c2262a7a6d0d329e234bc4b28dbb241a243c47c8d0528aa469c65b8c1519462bf495b940b17aa54ac96b92d5131a062495c958930065aa4ae091b317d6275ca69898713122c4c7a694e32526262c5cc8cab29365e748b79319229a573c7d490ff238226446bf8b851b0e58c4be0919f26264f04b3f8ead210a5932a78d20d264253c4869940b131a261c487890b120206240c7819129a622dcc4a898930c254fc94d8f7d0bce533cb275321931e4c841869794a643434c9908d2f12ca36ec6ca8993241a243c47c9455234e32dc60a8ca315fa4adca058bd52a564b5c96a898d03124ae4ac498032d5257048d98beb13ae534c4c389891e9a47049498b851956526cbce900926325af4ae798231f523dc4c1c92eb21fe26446bf90852f8943fe289880d20224d5c87f532193264834869890f11f2502c0c78191131a534c4c3901112ca263c99093bb2862262a9ddc9912776203428990ffa1fe3fb4c3495d2a1a72634869883d274d49b6496926ca1a7264c4c3940b29a6263490690d31cca3f2c4978513101a4044bda88331fda574c47390471ece444a7e5c991210a35fc6978513101a36ec6ca8fcb1c825e527e5cd0528aa469c65b8c1519462bf495b940b241a2f54a9592d725aa26340c492b92b12600cb5495c123662fac4eb89891e9a3f2c9498b851956526cbce90092b3e56ccb5e92e7304633ecbf88ec0af2b4834732898d130e144c406940b087a10fc21994d313165e54a0290e0af2b2624497880d1326262c87098412b0a455cc7e91bf0d265e5492e8ee6a1a7502c906818f0322434cc4a8988a1a7264ca05920d031e06444eb898d130e263c8698ee91315483690695c713194836906898d253e3054a05951317aa061c0c2920d31162634a698987320a36ec4c798911a5e4b8c6bf899328aa469c65b8ca315fa4adca9592d725aa4ae44c6898b17323d8c79b91c131722f7c5c2980322de46c4b548e5325f14b8e808892f0a262034c4592e32f6a3fb4a9188e7221a42fac82d20d08fe263aa89d20d131a544c94fd88b107a4e9aa89d40b131a262c57e92b717323cdc60a95131b76261ca699455241a263cc48988b1a5e328c65b96812c02600cb5491a723662fac94f92d725aa64146bf92f925262f545ef59058e7e263c406988b25c65ed446799052f263fb4a9188e7127e4bfc2e78fd6b123264438792e3119e))) (q (ReplayFast.packedGroup 6 0x3eae4c78fab131658044c9920d068a100487d4fab931e580423d8fab28294ac695897c31ff93eaeb00920d131e091c84b4f37a56e3cdc4c552b59b6a4ad28f6cdb523d945ae6da916aa35336cc8f652dd9b123672989cd8726255f0e6dd97c2a5df36ec97752b19b764ac284fd09f25b95f4ebe991a8b0ef61dc4c65725ae4a442a78bd0cb1e2d5ff6bfe898ea82b261ca0a898f1f5626244c6898b2c02483473290dd125e580473289871f5626244c7847b103a18d498d95f726ae43f4a92901ea1bb264486e892f211618d4363959d2f7a507c98f50dd93260a84228833308f6046475e918706160c0c15b90dd27d2076c22295caaa4b3f04a92917920f150564c78fab131226344c5967d236650544c88bd51afe34146dd8cf11a5e47046ca8993210a2bf495b8fab1626261c4c494e3259a5a045cc92a71df246a460a9803258e5dfcbb0968f2f0660ec96e95b325ce580423d898b196e2e14947916f0232607c8558cf917d65d047605415931a580476e8986aec34b345cc92a71df25d844c5577fa5925dfabb0d16f2ec144b6896879f28294e769ce8986a83f2634289941f2c053eaeb00984f2419509631a868d284941e62898541224641e4a198faaa0832f5457e8beb23664102b00c98d2b8e5802ae8d0eb2ba253b29cec4cf27394b36966898aac0358044c5967d1319572e17a95caac0358044c65783996e5e0ab00c98b13264834b00988b2eb226444c79139239a633c85b97c7054653f2c67d1cd125e261c289898b13264834bac89912c02622c4c798cf1b7634bc8428d7f182a2bf495b8b991e6e5a049638d9513122c4c75f94e31df246a4c018fc51f6e47044c44fb7970a4a3c8b781191f6e57ac65696733052501cb8e8beb236618d45ea9385237a459483597ed20dd47364c58993241a5d644c896013116263cc678dbb1a5e42146bf8c1515fa4adc5cc8f372d0236548e697c717aa0a8cae68bdf31724b046788cb730065dfc84f958f2c0248344c9898b31165d644c8898f239a5f1c0f79139054653f40e594d3130e50ccaa698cf14825ffc3148619026a4ff4a3e94caab1f2e148b7970723625d84ac798bd17d646cca5097e52d7a4b3a8e6c98b13264834bac89912c02622c4c798cf1b7634bc8428d7f182a2bf495b8b991e6e5a049638d95130e26245898ebf29c63be48d498031f8a47348e08988a39b2e14947916f17aa3edcaf58cad280e5c748e6898b13264834bac89912c02622c4c798cf1b7634bc8428d7f182a2e646ca8afd236a50b45f58cf123665c848b297ed2b5d473665b92ce9f6f3edc4c557ff931e5c1cbff575999e2261c28996011a5e263c496988b182a2bf495b898b17323cdcb4092c71a0a36544c9920d236618d4bac8b8522de04648d897d32352600c7e291cd216e2624589928f2f9e538cb4795eb195a427ca03972125ba4c646be9085319e0fc46dd967330522fac5ea935730ee46fc8b2955b20d65fb4a089080a63333c460a8afd256e262c5cc8f372d025804bac8b85236245bcbe991a930064b1c7e291b3130e622c08c898f239a42dcbe7968f2bd6427c682928f195a501cb9092dd1a5e3654ad99319131e261c18492d92bf25c5a98cccb7303e4c6467c95cf1a1a5b04ac894451b7650a44c3898b023242dc4c494e316262f5483b5445a59e5114a6452d9b116461c90651cd982a2bf495b898b17323cdcb4092c713265804bac8b85236245bcbe991a930063f1408c8635236633c44c385131a5e263c496988b1a0a365490691cd1afa633c1f88dbb17aa4d5cc3b97612ab65a3caf5909f25b253844c7920d13160c247f4972f1cfe44148c354e1996e60eca0894e1213a343467c981f251e5af4be397072f960a8cac78beaa39b305457e92b713162e6479b9681258e264cb009759170a46c48b797d32352600c7e281190c6a46cc6788d2f131e25945208961125a622c6ca920d130e47340f797c7061a4f5cb8381cb28662f54afc829f1d7a32dcbbf97d92e22076cc7e94b3213e39fc5f592930d16509cbe594a11cc25af49678dbb28520fac94151cd982a2bf495b898b17323cdcb4092c72c025d645c291b122de5f4c8d498031f8a18d48d98cf11a5e263cc458d051b2a261c4c48b13251e5f3ca71968f2bd632b484f94072e424b74ad991cd131658044c78635125a622c90683091fd25cbc73f9105230d473665b981f263233e4ae78d0d2d8256445ea9357299236eca149076a99332b4c0f9319259e53846d48dab213a5324aad507793160464697898f1326483457e8ebd20ee0bc417a91cd1316264c2008d0519f2343460a8b991b2a445c6d992b51f664acc8b58daf1b3a361c84e92592afe63ac5f551cd83e24732b97d20d1316263c7f482472e5d5d66bac8986b0ef05b4c3b925cac0318d4b00873f196e305457e92b713162e6479b9681258e34146ca8993241a4d144c88d7f210a33c44c798cf1b7660545c2916f07e246c4be991a930063f14bbf909f1fde0c34c208d2f22da441c42590e52e864b64ad992e725de3fcc95992af1b665b04ae794112e6a60ea883c987131e3654b008cb7268a35fc4c98991210a262c90698cf1b761cfcc0a8cf1182a2bf495b8b991e6e5a04963916f170a46c4be991a930063f14bbf909f1fde0c348b683f1023224bc2899107123259a4afc927d08da) (q (ReplayFast.packedGroup 5 0x263c3d7892f1f5620f44a496c3241a091c84b57c793163bccae3920d2f8e3eac41e956b12c218d43d7898f2b8e11ec4a8872511c604649068987103a627c292969d0fde1fb43f8984f283620742738fc10f021e7c92f541ba8364f84c3095ff20e55f1ec2789889de7262c77997c7241a263c1238fab2946261c41e892f274e622ca5a898920d25cc43da95f929da448ca62923ca0d3263c184920d048e0a8483457c79f563bcca51920d130e20f449793a731165f1c7d5883d274e25844b289871de6238ca51920d309e39944c4953f21d643e4add8f170e4250948af57c7ae6257e4a7697c721d62622a12c635284a24bc36a851331ba583c89696029de7263c7d5920d1de620f449793a72e62622c8c2824729e946167798fab230a20f49d3988b241a24bcb9895f92f8e2624c30898729c64a3c589898b22de2bf45cc8f37256e5a045c291b12fa64b1c60a9803259246cc5f597a72d1e57ac08c8d051a5e33c465b983b235e427c68692c52b9e3ea4c6293b7210a35fc8748ff125de3ff495991a9307239546c9920d07e218d4497916f130e144c820987726165fca9dbc9911afa43a49db58c5a2de2e1460a8afd17aa6312779c98f1de611ec906824705420c248344ef39a0a33c44c5916f15fa2e6479b92b72d022e148d897d3258e3054c0192c9236646145f597a72d1e57acc1d909f1a5e263c906984f251e46bc68692c52b9e3ea465b89871312538c589847b0232144c7d598611de60fc47618d7f17aa442cc62930b265a4f04989930f2ab6439c40684d5304e4cf2989d31323da4ac46d7918126213b0e76189869de7261c76189909dd73eac4c38ccb199a3bac779983120d61e8487694f127bd46164c78fab241a20f48c28247061242dc49793a72e62622cafc9068a30b262c8b78afd17323cdc95b9681170a46c4be992c7182a600c96491b3131e2f548c2968f2bd63eac41e81eb0232341469789870a2633c4906983b11c6427c8e8898b131e07ac08c847b20e5474649793a70c6a5cc4c45896512c257e43db91d12e0e4a3c8d78d0d258a573c7d49079286642b475e918724aa076c8a2830b0d1619b48a19813116643e484e92851afe421283ccfab125e5cc43da8635130e26446be90e920f24d5cabc92ef1ffa4acc8d4904f265942de4c581eb023211ec839504fa13a346c87387bf209d47464c7898923a242dc0c297fca16f263c4c491d1216e04a4bfe58c59a0a631498591b32e495c1e08c898f2f8e5c1c14f98daa98b53149ce51af996e46ba842d32d27824bbc7fe908525654edeabc932d25de46a49db5085a35247b48428d93279548f64c782472479) (ReplayFast.packedGroup 4 0x98d241a3e3c4c5520d931a48349d38fab107a18d4740520d931e4834779824f2e3611e4b81571b931a5c6cae393a6ae373bcc90684792e36263c1279096ae375c6c3d793a6ae37263c9068ef3049e3eac4c393a7131a262440e8ef308f2262c90683eb2e36627ca9f8ee0a74f4e9c76e898d125e3bcc7d5920d131e093cc639730a74f3b749d3988b131a24bc7798fab241a263c12792b729ea5cc295bcafd256e2f54a9592b91626261c4c494e3259a62e44c6898b2cfa3054c01977f196e48347798edd274e263c1278d2f12c2229445b88b51f56238c41e916f311624bc2898d0519e2252c31a926f2e6257e4ae887b5170a3ffcc5e983b213e2e6494791af1a1a5c7cae795172b864c046c98f4f24863bac9068ef3131e093c4c3898d0a263eac0f5974d2866461cb018f0f28a53bae5f58eeb2e526314985983925d64b749878d1b21ce1efc3e08fd2ab87261c4c68fab1322570c7be912309d24dba9d3c98d1f5620f49d352dda5ba4ad47fe92b322d636bc9888f5f1afd3b7676e8991241a261c779898f08ee093c09283392a361c444c68e652d053b764c68edd130d3bce4c68ef31f565de4779967d13153b8639288e31dc2254486592489de73bccae38ef32f8e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808000420a000008040000000000000000000009000000810200004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808000420a000008040000000000000000000009000000810200004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808000420a000008040000000000000000000009000000810200004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 45, 52, 59, 84, 87, 174, 183, 205, 207, 213, 218, 235, 243] 0x808000420a000008040000000000000000000009000000810200004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j13.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
