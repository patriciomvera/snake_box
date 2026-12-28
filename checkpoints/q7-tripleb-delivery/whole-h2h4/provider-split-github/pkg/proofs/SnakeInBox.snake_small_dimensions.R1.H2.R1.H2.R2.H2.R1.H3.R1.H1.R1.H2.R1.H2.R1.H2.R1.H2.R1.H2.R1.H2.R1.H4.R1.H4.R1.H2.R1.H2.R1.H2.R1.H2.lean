import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf21a432829) (leaf 0x12789e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1d639c71863)) (.fork (leaf 0x16224447889) (leaf 0x11462126a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1de3ac578ab)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1b235c6a899)) (.fork (leaf 0x101177) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x12620c09803)) (.fork (leaf 0x1e22c457831) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ba2f45089d) (leaf 0x13e84c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11f80e)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1aa34c62855)) (.fork (leaf 0xfa1b43282d) (leaf 0x12b826))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb4d62234)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1c23746a8cd)) (.fork (leaf 0x13224444809) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1722dc1c837)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x141852))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd4da2246)) (leaf 0x1da3746684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(bitC h 58 0 0 (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 1 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 10 4 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d61ec3582b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1d62bc5582b) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ea39462865)) (.fork (leaf 0x1a62cc49883) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xba15429815) (leaf 0x1ee3cc6b8d3)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x102a03) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1422741081d)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1822844e899) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x121892)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021c437851) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x87)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1762744d893) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xbdd742e6)) (leaf 0x1131c5)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1be35c6785f)) (.fork (leaf 0x19a2b44688b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x2023e440879)) (.fork (leaf 0x1f22e45b899) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0xdc5b124a)) (leaf 0x19e32c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 3 7 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 12 5 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a233c64851)) (.fork (leaf 0x1d61bc35863) (leaf 0x1288a0))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1762b45588b) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1da3a4728c5)) (.fork (leaf 0x340580a012223846010) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1be35c678c7)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1b235c4c859)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x130830))) (.fork (.fork (leaf 0xca15422843) (leaf 0xba1340e80d)) (.fork (leaf 0x16e2d4598a3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1ba2744681d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x120810)) (leaf 0x1d633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ea35462895)) (.fork (leaf 0xfe1bc35867) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023fc60881)) (.fork (leaf 0x17e2c45788f) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1d239c64869)) (.fork (leaf 0x1b22644b889) (leaf 0x125e44274))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xb8d6a236)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1fa3746689d)) (.fork (leaf 0x15623c45883) (leaf 0x10c611266))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1722dc5a899) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1ca2b452825) (leaf 0x142854))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xd85a9248)) (leaf 0x3b06e0d019a3286208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 2 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 11 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1b635c698c3)) (.fork (leaf 0xfa1b43584d) (leaf 0x12a824))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1da2c45682d) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1aa2744c895) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xb0d5a2b2)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x106605262))) (.fork (.fork (leaf 0xb214424809) (leaf 0xda1ac1682b)) (.fork (leaf 0x17e2dc59897) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1de3ac678af)) (.fork (leaf 0x14e29451883) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xd619431843) (leaf 0xd0d9a244)) (leaf 0x1a23346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xfa1d42a835) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x79072)) (.fork (leaf 0x1622bc56831) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x10d19b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x11e80c)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19a2b44680d) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1722a453889) (leaf 0x145683504))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xdf5b724c)) (leaf 0x1de37c6784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 0 2 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 9 3 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 13 4 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1a233c66891)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1d62bc568ab) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1a224446889) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1021e42c839) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1322240c809)) (.fork (leaf 0x1822c456891) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ba2f44e895) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xc758723e)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ea3646a895)) (.fork (leaf 0x1da1b42682d) (leaf 0xf15db256))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023f47d8f5)) (.fork (leaf 0x17e2c4578ab) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e23a473869)) (.fork (leaf 0x10d197) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xb6d66234)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ba3546689d)) (.fork (leaf 0x19226444809) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xea1942a845)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xd65a5348)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 6 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 1 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 10 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ae35469853)) (.fork (leaf 0xe21b43584d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1da2f4568ab) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1aa2744a893) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1ea3cc728e3)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1318b2))) (.fork (.fork (leaf 0xa212423809) (leaf 0xea1941a825)) (.fork (leaf 0x1e62ec59893) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1de3ac738af)) (.fork (leaf 0x1822844e821) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xced96242)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ae34c63897)) (.fork (leaf 0xf21d432835) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x6604c)) (.fork (leaf 0x1622bc568a9) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d638c6586b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xbfd782ee)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1d639c728e3)) (.fork (leaf 0x19a2b44888d) (leaf 0x110619268))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x144681286))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xdd5b324a)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 8 6 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 4 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 12 7 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x1c2344668c9)) (.fork (leaf 0x1d61ec35863) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1d239462865)) (.fork (leaf 0x16625c49883) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1de3ac678cb)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1f23646a899)) (.fork (leaf 0xf61ac2d83b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xca15426845) (leaf 0xba1540e815)) (.fork (leaf 0x1e62d4598a3) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1da394668ad)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13666527e))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xcad8e240)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1bc3582f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x20238460881)) (.fork (leaf 0x17e2bc5382f) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1722844c889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xbbd702de)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13a2444688b) (leaf 0x10d613424))) (.fork (.fork (leaf 0xa213425845) (leaf 0xd219c32863)) (.fork (leaf 0x1822e45b899) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x12581a)) (leaf 0x1de37c688cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 7 5 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 3 3 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e635c69893)) (.fork (leaf 0xe21b43284d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x139842))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb2d5e2ba)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x14624c41803) (leaf 0x1328b4))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1622bc1882f)) (.fork (leaf 0x16e2cc4b837) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1de33c5786f)) (.fork (leaf 0x16629c51883) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xd2d9e33a)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf21dc33837) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x640a813024043084)) (.fork (leaf 0x1822c457891) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x13a26c4681d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xc357f2fc)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e6394718a3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1f62ec5983b) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1d22a452889) (leaf 0x146685508))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xe05b924c)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 0 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 9 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 5 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 13 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c2344678cd)) (.fork (leaf 0x1d21a432849) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1762bc568ab) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e639c718a3)) (.fork (leaf 0x14224446889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1822f45d8ad) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1c23646b899)) (.fork (leaf 0x1021e43a869) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x18620c21803)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1da3ac728cd)) (.fork (leaf 0x17a2744a88d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xc658523e)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1da1b43284d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x12363f272))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xb5d64234)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1c23746689d)) (.fork (leaf 0x19224444809) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xba15426845)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd5da4246)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 6 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 1 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 10 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1298a2))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x13a2644a893) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1d239c728e3)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1021f43685d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xce12423843) (leaf 0xda19416825)) (.fork (leaf 0x1e62dc59893) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1822844e891) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xcdd94242)) (leaf 0x1d636c678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ee3646b897)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x5602c)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1762744d88b) (leaf 0x13c848))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x11d88a)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x2023846f8a1)) (.fork (leaf 0x15a2744888d) (leaf 0x1348b8))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x2023fc4087f)) (.fork (leaf 0x1f22e45b839) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xdcdb224a)) (leaf 0x1be33c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 8 4 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 12 6 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e234467851)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1d62b45588b) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x16625449883) (leaf 0x11762744c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1a233c668cb)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1c23646a899)) (.fork (leaf 0xfe1ec3583b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xca13424845) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xc9d8c240)) (leaf 0x19e3346584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ea3544a855)) (.fork (leaf 0xde1ac3382f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x2023e470881)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1de3b47586b)) (.fork (leaf 0x1722644a889) (leaf 0x126e46274))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xb9d6c236)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19626c45883) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xba16c2a853)) (.fork (leaf 0x1722dc5a839) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1161a5) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xd95ab248)) (leaf 0x1be344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 7 3 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 2 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 11 6 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b635c69893)) (.fork (leaf 0xda1ac2682d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1da2f45682d) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xb1d5c2b6)) (leaf 0x2023045c8a1)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x14622c41803) (leaf 0x107607262))) (.fork (.fork (leaf 0xd216424809) (leaf 0xf61ac1d82b)) (.fork (leaf 0x16e2cc53897) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1de39c678af)) (.fork (leaf 0x1c629451883) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xd1d9c244)) (leaf 0x19a32c4684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1ea1d432855) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x610a212422843084)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xc2d7e23c)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1d6394718a3)) (.fork (leaf 0x19e2444788b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1762cc5583b) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1622a452889) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xdfdb824c)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 0 4 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 9 5 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 5 3 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 13 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1c2344678c9)) (.fork (leaf 0x1d61b43584b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1762b4558a3) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ca38c62865)) (.fork (leaf 0x1a228448889) (leaf 0x13683c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1da394668c5)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1f23646b899)) (.fork (leaf 0xfa1ec3585b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x19222424809)) (.fork (leaf 0x1622b448831) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ba2744a81d) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xc7d8830e)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xe21bc3584f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1de2c4578a7) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1422644b889) (leaf 0x125643274))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xb7d68236)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fa3746a89d)) (.fork (leaf 0x11e23445883) (leaf 0x133836))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xba16c2684b)) (.fork (leaf 0x1822e45b8b5) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x124898)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 6 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 2 2 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1e6354698c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xeadce252))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1fa3ec798db)) (.fork (leaf 0x17a2c45688d) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16a25449815) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1ee3cc738e3)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1021fc3783f) (leaf 0x105e04262))) (.fork (.fork (leaf 0xb212422809) (leaf 0x620bc1682b)) (.fork (leaf 0x1ea2d452835) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x1408d0))) (.fork (.fork (leaf 0xce19431843) (leaf 0x122814)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xfa1d432855) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x6b056)) (.fork (leaf 0x1622bc56891) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xc0d7a2f2)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ce394718c3)) (.fork (leaf 0x15a2744680d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1de33c5788f)) (.fork (leaf 0x1f62f45d83b) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x15229c52889) (leaf 0x144e82502))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x12689c)) (leaf 0x1de33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 4 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1c234466891)) (.fork (leaf 0x1d61ac3182b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x16626c49883) (leaf 0x13783e))) (.fork (.fork (leaf 0x101153) (leaf 0x1b235c6a8d3)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f63746d89b)) (.fork (leaf 0x1f61ec3583b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xea1541a815)) (.fork (leaf 0x1762dc598a3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1da3945686d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xcbd9031e)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12d82a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x85)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1b22e44c889) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xbcd722e2)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x15a2744688b) (leaf 0x10de14426))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xde1ac33863)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16e2bc548a7) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0xdbdb024a)) (leaf 0x1a233c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 7 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 3 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 12 4 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e636c698c3)) (.fork (leaf 0xe21b42682d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16e2644b893) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11a804)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x18628c41803) (leaf 0x10960b264))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13be70280))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x123896)) (leaf 0x1da3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1ee1dc33837) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x9611421803) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1e22c457891) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x17a2744d81d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xc4581300)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1d639c718c3)) (.fork (leaf 0x12223c46889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1622bc568ab)) (.fork (leaf 0x1f62ec5583b) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x1d22c454889) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xe0dba24c)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 5 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 13 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1a233c668c9)) (.fork (leaf 0x1d21e434865) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15e2b4558a3) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e639c718c3)) (.fork (leaf 0x1a224447889) (leaf 0x114621440))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1822f45d8b5) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021e43b859) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x14620c11803)) (.fork (leaf 0x1822c4568a9) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e23b4758ad)) (.fork (leaf 0x17a2844e81d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x11f88e)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xda1942682d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d239c72869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb5563234)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1c23746a89d)) (.fork (leaf 0x15224444809) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x20230440841)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1f63d4798e3)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd55a3246)) (leaf 0x1da3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 1 4 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 10 5 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d61ac2582b) (leaf 0x129822))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ca31452865)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1f63cc6d8d3)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1be36c6585b)) (.fork (leaf 0x1021f43d875) (leaf 0x103e00260))) (.fork (.fork (leaf 0x102145) (leaf 0x7a0d416825)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e23bc758af)) (.fork (leaf 0x1422744c821) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xcd593242)) (leaf 0x1d633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b235c69897)) (.fork (leaf 0x1021c428831) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x4e01c)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1b62744d893) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x11d80a)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x116a2b)) (.fork (leaf 0x19a2344580d) (leaf 0x134838))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x2023f44087d)) (.fork (leaf 0x1722dc4c839) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0xdc5b1360)) (leaf 0x1de37c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 8 3 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(prev h 12 5 (by decide))⟩,(up h 103 [101, 111, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1c234467851)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x12e25449883) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ee39c6b8c7)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1c23646a8c9)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1308b0))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xda1341680d)) (.fork (leaf 0x16e2d459893) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x120890)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ea35462855)) (.fork (leaf 0xde1ac3384f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x2023f470881)) (.fork (leaf 0x1de2fc588af) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1d239c54869)) (.fork (leaf 0x1422644a889) (leaf 0x126645274))) (.fork (.fork (leaf 0x102159) (leaf 0xb956b236)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ba3344e85d)) (.fork (leaf 0x15626c45883) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1a233c2884f)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1e638c698b3)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x1428d4))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xd8daa248)) (leaf 0x1be344678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(inc h 2 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 11 5 (by decide))⟩,(up h 103 [104, 101, 111] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfa1b43582d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1da2b45288d) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xb155b2b4)) (leaf 0x17e2dc5783f)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c23746d89d)) (.fork (leaf 0x12622c41803) (leaf 0x106e06262))) (.fork (.fork (leaf 0xd214424809) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17e2dc59837) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fe3bc738af)) (.fork (leaf 0x16629451883) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xd619431823) (leaf 0xd159b244)) (leaf 0x1da3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xea1942a835) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x2102202402803004)) (.fork (leaf 0x1822c4578a9) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x11519b) (leaf 0x13d84a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x11e88c)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d6394718c3)) (.fork (leaf 0x15e2444788b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1d22a453889) (leaf 0x145e84286))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xdf5b736c)) (leaf 0x1be33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(prev h 0 3 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 9 4 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 13 4 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1a233c66851)) (.fork (leaf 0xda1ac3182b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x15e2b45582b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1da39471865)) (.fork (leaf 0x16228448889) (leaf 0x115623444))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1ba354668c5)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1b235c64859)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x15222414809)) (.fork (leaf 0x1e22c456891) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x17a2744a81d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xc758730c)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ea3646a855)) (.fork (leaf 0xe21bc35867) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622bc5388f) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13225c4a889) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x11b806)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ba3546685d)) (.fork (leaf 0x1922a444809) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xa213c2684b)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x124818)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 6 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfa1b435865) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1aa2d44a893) (leaf 0x138840))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1de3ac738e3)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f636c6585b)) (.fork (leaf 0x1021fc3d83f) (leaf 0x105603262))) (.fork (.fork (leaf 0xa212422809) (leaf 0xee19c1b827)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1c22844e821) (leaf 0x140850))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xcf597242)) (leaf 0x1d633c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1be35c63897)) (.fork (leaf 0xf21d42a835) (leaf 0x12e82c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x6a054)) (.fork (leaf 0x1822c4578ad) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1d638c5586b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xc05792f0)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e639c728e3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x110619430))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1da3345688d)) (.fork (leaf 0x17a2ec5983b) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x12681c)) (leaf 0x1be33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 8 7 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 4 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e2344668c9)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1762bc5588b) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1a625c49883) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x1f63ac6d8cb)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1be3746d85b)) (.fork (leaf 0x1f61ec3585b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x13a2540e815)) (.fork (leaf 0x1e62d459893) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1da3946686d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xcb58f240)) (leaf 0x1d636c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xde1ac2782f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x5)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1f63b47586b)) (.fork (leaf 0x1b22844c889) (leaf 0x128649276))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xbc5712e0)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x19a2444688b) (leaf 0x10de14266))) (.fork (.fork (leaf 0xba14426845) (leaf 0xda1ac32863)) (.fork (leaf 0x1822e45b839) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0xdb5af24a)) (leaf 0x1be3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 7 6 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 3 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(inc h 12 3 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e635c69853)) (.fork (leaf 0xe21b43282d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f63cc758db)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x10e195) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb355f2bc)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x18624c41803) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x720dc1a833)) (.fork (leaf 0x17e2dc4b837) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x114a27)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xea19431845) (leaf 0x123816)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1dc33837) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822c457831) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xc3d802fe)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e63ac738e3)) (.fork (leaf 0x19e2bc4780f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1de39c578a7)) (.fork (leaf 0x1762ac4d83b) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1722c454889) (leaf 0x144858))) (.fork (.fork (leaf 0xe21a432849) (leaf 0xe05b9370)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 0 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 5 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(prev h 13 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d21a432829) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x15e2b45588b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e63ac718c3)) (.fork (leaf 0x16224446889) (leaf 0x114e22442))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1822f45d89d) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1c23646b859)) (.fork (leaf 0x1021e43a859) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x12222408809)) (.fork (leaf 0x1622b454831) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1da3ac728ad)) (.fork (leaf 0x13a2544681d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xc6d8623e)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1b235462855)) (.fork (leaf 0xfa1b42682d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x10ea1b)) (.fork (leaf 0x1622bc558a7) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e23a4738a9)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x13a844))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xb6565234)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x15226444809) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xda19426845)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13de74282))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xd5da4346)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 6 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 1 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 10 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ae35469893)) (.fork (leaf 0xe21b435865) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x2023e4748b9)) (.fork (leaf 0x1622b45588d) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16a2744a893) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1da3ac728e3)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b634c6585b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x131832))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x15a29416825)) (.fork (leaf 0x1e62ec598a3) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x14227448821) (leaf 0x13866927e))) (.fork (.fork (leaf 0x10218428821) (leaf 0xce595242)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1be35c69897)) (.fork (leaf 0xf21d432855) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x5b036)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1b62744d88b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xbf57723a)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x2023846c8d1)) (.fork (leaf 0x19a2744888d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x143856))) (.fork (.fork (leaf 0xde19c23827) (leaf 0xdcdb2362)) (leaf 0x1be33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 8 5 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 4 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(prev h 12 6 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a233c48851)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1762bc558a3) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1d2394628a5)) (.fork (leaf 0x13625c49883) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1da3ac668cb)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xca15424845) (leaf 0x7a0d40e815)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13f84e))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xca58d240)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1bc3584f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x2023c470881)) (.fork (leaf 0x17e2bc5588f) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1b22644a889) (leaf 0x13b846))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xba56d236)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10d613266))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x20238440861)) (.fork (leaf 0x1822e45b8a9) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xd9dac248)) (leaf 0x1de344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 7 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 2 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 11 7 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1e635c698c3)) (.fork (leaf 0x1da1b43584d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1da2b44682d) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1aa2744a815) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xb255d2b8)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x18622c41803) (leaf 0x10760740c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1622b41882d)) (.fork (leaf 0x16e2cc53837) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1fe3bc678af)) (.fork (leaf 0x15629c51883) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xd259d338)) (leaf 0x1da344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1ea1d432835) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2402803004003004)) (.fork (leaf 0x1622bc54831) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x17a2744d88d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xc357f23c)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e6394718c3)) (.fork (leaf 0x19e2bc4888f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1da394568a5)) (.fork (leaf 0x1762cc4d83b) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1722a452889) (leaf 0x146685286))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xdfdb836e)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 0 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 9 6 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 5 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 13 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e2344678c9)) (.fork (leaf 0x1d61b43582b) (leaf 0x128820))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1d62b4558a3) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1a22c448889) (leaf 0x1368bc))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1ea3946a8c5)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1f23646b859)) (.fork (leaf 0xfa1ec3583b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xca13422843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x13466127c))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xc8589310)) (leaf 0x1b633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ea3746a855)) (.fork (leaf 0xe21bc3582f) (leaf 0x12c828))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1622bc5382f) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f23a473869)) (.fork (leaf 0x1722644b889) (leaf 0x125643484))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xb8569236)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ba3544e85d)) (.fork (leaf 0x13623c45883) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xbe16c2784b)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0xd7da8248)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 6 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 2 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(inc h 11 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e635469893)) (.fork (leaf 0xda1ac3282d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16a2744c895) (leaf 0x11de34270))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1f63cc758e3)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021fc2f83f) (leaf 0x105e04406))) (.fork (.fork (leaf 0xd212422809) (leaf 0x7a0ec1682b)) (.fork (leaf 0x17e2e45b897) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fe3bc758af)) (.fork (leaf 0x10e1a1) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xce19431823) (leaf 0x122894)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xfa1d432835) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x72064)) (.fork (leaf 0x1e22c4578ad) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1f63ac5586b)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x12d653278))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xc157b2f4)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ce394718a3)) (.fork (leaf 0x19a2744680d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ba3544e895)) (.fork (leaf 0x17e2ec5983b) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1622a453889) (leaf 0x145683286))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xdedb624c)) (leaf 0x19e31c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 4 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 13 3 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e234466891)) (.fork (leaf 0x1d61ec3584b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ea394628a5)) (.fork (leaf 0x1a626c49883) (leaf 0x1378be))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x1ea3cc6a8d3)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1f63746d85b)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1762dc59893) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x121812)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021c437869) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x7)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1da3ac5586b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xbd5732e4)) (leaf 0x3883906a0cc19031442044)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19a2744688b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x2023c440871)) (.fork (leaf 0x1722dc54839) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xdbdb035e)) (leaf 0x1de33c658c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 3 6 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(prev h 12 4 (by decide))⟩,(up h 103 [101, 99, 119] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e636c69893)) (.fork (leaf 0xfa1b43284d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f63cc7587b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ae2644b893) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb4561234)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ba36c6685d)) (.fork (leaf 0x10ea1b) (leaf 0x10960b414))) (.fork (.fork (leaf 0xb613425843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xd45a1246)) (leaf 0x1da3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1f23646b8d5)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0x12f82e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x11620c05803)) (.fork (leaf 0x1622bc48831) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ba2744d81d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xc4d82302)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1d639c718a3)) (.fork (leaf 0x14224447889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1141f5)) (.fork (leaf 0x1d22e454889) (leaf 0x147e88288))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xe0dba372)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 1 2 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(conC h 6 (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 10 3 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 5 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 13 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x121e5368a0d104a21b2242ca7113ce2804240448393ea27e419d448194e2277459189d888ff298c0468249019911f64818905058d11e6404880305b511ae3d589a70fe9119e5068a7088cb1664531446391aa236c53e445f90fa117a230c43d10ba117e44082da88b7167453144598bca24142dd444f81a2112607780f105b111165068a6c887f208c41382c6887b29ac42c827b10b910e620d8437862e0c5415a44298106032220dc2c306b1103677d8f0a868b0d146a2440b868a350a201c3451a8110061a28d3e87fb0d1469e43018602316a1f5c30118b10fa61808c5687cf0c0462a43e58602314a186c30d18990f861868c4a87bb0c3462443db861a311a1ebc30d18890c3e1878c2e879f0c3c61643bd861e30aa1ddc30f18510e9e1878c26874b002c60f432d865a2f521d1c32d17a50e861968bd0873f0cb45e7430b86162ed2188c31117490e761888ba286270c4c5cb430786262e52181cb8706060c1c5bc439586062dd21c5ca5d0ba50e1e5308546870b297429c40a194be0282049ca5b01250dfe506835f8ee624ba1adc82514d90d661ba836286af1994576866286ab177c33143538cd2172432043518ea624fc3c5434d9aae35641a4c77514d90d1669c80011a750d0e36686cf0da21b4c16d881d103e29f219aca6704e617a4360402b81ca00ac0744333920e24241634331947625c2197ca650c822b9c31f431f975a2ebc048c537012229aa187cc2305da3092186cc410bd6310a184cc31154e30ca182cc5d18be056e0ad860b14c90c0662782f118a10bfe6088c0f17d62a845f6400b80163004606400b865e0cc41968bd706462f2418f8bb906222eac1878301060a0c2418682ff00163c247838b3a8017002c5a442ff85fe2d5a186c30d16c10c261848b6e860b0c145bf430186022e3a187c30f17390cc65ec8be8865f0cb4191830b17fa2ffc5f58bed17b22f945ea8bc7176a2eb454d8bae86070c0c5b182dd16c90c0e1818b66865b2f2c1778bcc86470c2c18f8bb686170c8c196830b060e0c0c5c48b8b17062ddc5bc8b7316ce043c5b2432d86262e62191c311174d0c7e18f8313061e2e6a18fc31117510c4e5c8800317250c465cf82eb17410c3e180830b17190c06182830116f90c16184830516d90c26186830916bd0c36186830f1e0e3c1459c430f80162d1a186c2ff16a90c2e180830716f50c06182830116d50c16184830516b90c26184830b1e0a3c0c59b430b80162d12184c2ff16a50c1e180830316d10c06182830116b50c1618283071e063c0459a430780162d0a182c2ff16a10c0e1808b5906060c1477f8efd16610c160058b3e86070bfc5a6430186020c0c7808eff16650c0e0058b4086032d3c17fca5f1695002e52d8b3c80130024572800a85fb0024571800a85f70024570800a85eb002456f800a85e7002456b800a800f0024561800a800b0014546800685e30014545800685df0014544800680070014543800680030004542800285db0004541800285d70004540800285bb000453f800285b7298452e8a7885b3297c52d8a76858f29745308a74856b296c52f8a728567002c52c80088563002c52b8008855f002c52a8008855b002c52980088557002c528800885532934005429d9492002a14dca2700150a4e512800a85132884005428591ca002a141c789000d0a063c3800684ff1e14003427d8f06001a13dc781000d09de3bf800684eb1df4003426f8ef6001a133c779000d098e3bb800684a31d0c00142458e7e000a118c73d000508b639d800284571ce400142278e6a002a112c5ff000d08862fe8006843317ec00342158bf2001a109c5f7000d08462fa8006840b17cc00341ff8be2001a0fdc5ef000d07e62f6800683c316e400141dd8b6a000a0ecc5b3000507562d8800283a7157400341d18ab6001a0e7c559000d07362ab800683831554003419f8aa6001a0cec551000d066e2a780068333153400341978a96001a0c8c5210005063e28f800282ff1474001417d8a36000a0bdc519000505e628b800282ef145400141458a26000a0a1c50f000d05062868006827f142c003413d8a12001a09dc507000d04e62818006826f1404003413589fe001a095c4fd000d04a62698002822713440014111899e000a087c4cd0005043600384cb0009042e00384c90009042600384c70009041e00384c50009041600384c30009040e00384c10009040600184bd000103fe00184bb0001037e00184b9000102fe00184b7000102de00184b5000102d600184b3000102ce25780088163121400440af88be0022056c2b5000902ae157800481530ab400240a7850a0002052c283000102661408000812f09fc000407f84fa000203cc143000901de0a0800480eb04fc0024073827a0012038c13b000901be089800080db043c000406b816e0012034c0b50009019e059800480cb02c40024063815e0012030c0ad0009017e054800480bb029c0024059814a0012028c0790001013e0388000809701ac002404980ce0012016c065000900ae02f8004805300ac000402780520002012c0270001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x12be2a78a650a6214a4257875109aa0b6c16386690c0618fa268c1c109a10a161428a6689ab153c29884d48b5b276458489de8a5f12b454f859889ab14a42578751058e16f416d41f38a2614d42978a6b03e608b2256ca630a26299438686050b5a162453584d5045b0d9456a836082ff00cc532898d0066009c01680250062298c16e8003005212cc2568a6501ce2a7c5338733013e05fc390823514e206ec11645b18c1225da142c5e9050916866e78de2891718244d887910ab908b62d0848a8427390c1798e4482ff29c40128029006200dc01680350066299425980e7153e298c16e8003013e299c13985130a9e00342c9850902fe1e3c26487c91006084c28a85e3058e08b43048a3b0a1726c44be44bf9daa142a0bfca630a261654533809f06ca0d8456a8a6b0b6212fc0bf86c5142229b2256c025005200c401b802d006a00cc25980e700060b7404f8a9f14ca12b41b0836515aa29ac53185130e1a16542b0872f131a16c65338509097e12bc16385e303b21b222d7c6c914cd16b6532870d0a9e12bc3a885310a520b1c16d860d0b1116865338a6d0952284446c8b110d8a0d841b281ff10762b54438845f14d5122e536848b0b3b20cc41d83608a2f145c76f450b8a2e3b7219fc33f14d5129630185e5094907ce293850a83ab049c0ea85c50a2a29bc0d881f308e607aa2ccc237157a08ca2c7ca650e1a166214fc29f0b1d166630985888b1f1d6c537458994ca18f4108863a89ff073427f82da8ae3084423c422794ce29b411386a30951154650685508a6f14dc533452d91a622f41b1451f8a0621b2259c4b314e113fe27f827f0f8913562b4878f0b2e1f240cf84788983286c29644b38066009c0188037013e038401a802905ba12cc5328571093229945318003131a147c2c48233157a08da259c4b30066299424c898d147e1302259c09f01c2009c2c78a6d006629940188a6305ba00342598605131a13522c7c233157a08da19fc33d15920cfa2c4ca6514da23844c6854f14c6000c38686050a1218f410884ff09fa1d9c16d852509a913fe0e684fe8a3f29b447085890732147c1198abd046d161616d84790f1a1d1c3e5451f917a2994302851f0c7915e64d889748aeb19ac3314571931a1e4430489b10abb25dc59789748ab719ac3378a7c8ab33a141fa8e868aaf299432886570c79155676484751d95154e3ff8aed0ff9147e337866b14da231446488d311a229ac1b185050632147c439888d14fa28d439689b7149d15463b9886c8a9f1f1c58a87c48a9b223453e45179db20bec76d448b94da299c508848b10e612ac28b454b8bd224ba113ca6714da140c50882268a8f178c2814545931a1e440e245398d521a9c1634537941e14b62f486be8a0720e428145219462293a28fca6d0cde19a428284ab05b5147640389950f91146e5338a6d106612a450884ab0d8a07fc16d428994ce145435f82890a33282c53e4517864212a436281ff098f074c16d43218d4a1a8c16342278d7e21b435286a30eda0b1a00cc0190f2200cc532898d0c1226c44ba8977165e29c20e2ca3f11f625ea051c8fb06fd006624c801881430fd4280401994e2089c04f851714ce071407085e30031025653688d910e9024e304897c8033299c0188a630122006c01482dd001a29b40508a110146006404a80930642132446c883309160b1a190c36106420d920e2c02d004a039c0138227013e00c45318091098e071228bc02d004a2a7c0738027044e2a7c0188a63013e024426381c48a0720dc16344c794da23840198a650062298c01b8397131a299416e800d0e1a181425984c70c7a0754326864b0a060b1a268c7c909a2142228aca670d922c1c3604213839e084c16d450f8cb62bf432e44bf94c6164c28481cf042611e425f4507900a201c53e44bf85b61d443e2428594ce283c4da86bf0d4a1a8c23e82c70ede24ba113ca710a1e141c24c8a6d14ce28440188a630122027c0198a65005a00dc001802700520b740e280e10e6612a436086a50d4606ec1638235106e1c8428985950b26073c113848b050a16b42d784bf0ae223642b7451391a622f41b241c58466071411b450f89322a7c2838027036208ca286c721092d142e53285090b86172416382db0f2e1d1c3e3450994ca18ec57e8638896b12d45334507813e00cc532898d14e200cc53286050062298c536809105ba003425984d484f7074423c82db04f61f12282ca03141229f2281c78d0eda1fd2280c3c715920f2227fc27b05b513f65368875164221ba276c28305b513564d88791147a0ccc4be44d38fee2c543fa44ad94c61c3425644d1842611e2267c75713de249a266caf7099911862308a6a899b1714163878d0e9a1f1a265c47d06fd132641f86a50ac6148a263ca650c76191c31c44c594ce1a8450786be898720f416344c18c1226c425ec79112e912ee24c89a9093e29c447d897889731a845384127824e1744537409f813e299c2a28a6c896f09b411e44b58d4212a2259c8390ac21aa429143b5876a0dfc53844af8f1a1d2c3e344ad94c622f42b48594857b2994275898d0c750ade15e82b7056901d653783c3079601d41f882d8895721b413788728953299c50886be894b0bb434c85c30b75128e17685c30c1e16ea24bc1b10479122e536877110d9122643a8b1310e5) (ReplayFast.packedGroup 6 0xf24537414785e2051a0c5c18b14c906160c28a64830306045324187830e29920c4c18914c916ee17685ba83fb07f453342018402299a31fc63f14c919063208a648c7718ec53248cd925a29ba461c2fd149521ce4398a6c90db21b453648b993b229c2453c9dd14e1228e0048a4e913b27545384899924a29ba445c9df14e1148e4ed8a7089e3275c5384489891229b2258c2eb0a450ef600484b087432994304898d0c7d011e02384f114c90c4e1de83a118320bfc60d8c01180a2fc45ec8312874330041d04883836217be135823e85a737ec2f78dfc8307060c53242cd859a0b4c15a487194e2283c35086bc90c30e0c45a836490b332443388c92899f133c537485787660ad226bc2dd0f2613e426b43558cd20d5242ac895113229f2427c9a9109725e458b89708ef71dec5c243a1874230222aac5551d9d21262aa8ecc863f0c7c5d8475d8eba2efa423c1b90e8521160f68aa903e1210e535838310831d5c430483d9d5626ac756474385d60c5c3a146d599c61b5467248179bf6220c6fe48158f9e1f344cc84ef14ca011c53148138cfe06b416d800505b1204668f82731a39203e6788cf319c6339466b8ac1199d20366d5880b1b591afe35f8a668ffb0a6419d47f7853229aa3f6c9870e651ce623c873905b51f4e4f689e714f91f0e53789f513f229ac14c83c28f830d9c56683608f5726c431c89708f1329bc14c847307851e1e43f887b14f91e1653180d1152203323c1c9db104a29aa3c0ca1114260e46533820704010dae1b7839106d51dfe0ac824704751df63078615058d0e961268234869717a432d432382b208d2187c1250bed0c361a5888314d50c2e3118625058d0c2616e84d6824f187c30c82c6824b04940938a64860329bc1f78500814b1e444c287ce80df01bc05282b480170c243be8301061a0c4461f830f00162f641858be1074a0bfc5fa400b874a0bfc1918bf91816002c610477d860a31a2184cc7d18f61df4635830918d91df61888c3b07c20fac1e7c30518cd0c461e7877d0742302c188832317f51df660e83a1180230221d0c31117ee2f64189c30317b90c46181830b17c50c0e1d0877d0efe0c44189877b06051dfe18f8bb28efb1d745e0477b970213ec5c147799a56001c69647779aca00146b347759ae61e546ba47639c6a0e6c71b47619d42263c75145558aaa3b2c3468ec88aab29bc2aa8a7087473bac17e8eec865b3bcc0048ef486470c2c5f3832d0eba0c8c5e2430b87461d8418f830a8ec31d745e1431f975a0c7c531808f175d1d7e53783ab00e91d765dd809f17791d6e6078c110b4e168c16d4743810a01ea3a0c4eb117a153a39fca7113e21a544ee473d89ca190a39dc5df0cc11ce63a887ce8e6b231c4608a7c8e6725e458c89728e5f254449c471b930e25da389c7910e1f26144bb46e98f4a1eac1b143f79d0a0fdc74346e58cbe07ec0a182da8db729ac3648b1f10bd1b2642b8a6a83f7196c0fd865e8d7b29c44ea8b1f13b9080e1018a6680fb0bac35e807d00f51af602c805f03d51aee4b98b0112f51ade3468a6e8d6729c450688fb13a91ac647988f5058d18f631e8a648d1b27cc538468b872e0d92344c1b3036a0ad2343c9ef11d6277a342c49906c9166e2cd8a628cf32a740f74667841204740f84657837a05ac24c826b0465192e0da807a8c731e8c3d482c68c6f29bc21783b1078518d653783ad078a18c61f883f305b118be5358757116a20ac4f786288c5b29ac42e8b0f10bd18a642c8a6a8c17249c537403794da21dc01b886c8bff082c16c45fd811a03222fdce8512863a1a2fcc67914f917de0f58a9703dd17d608f85008be729bc1f9811f078d17c607685ab85b6001422445a98b5216ac53e44c38a521652019c83f09850066538803314ca263400c45559d923b2c2aa89f714d500662f88499003117c60198a65091517be448888b05b517b63cc890712e5176e239833a8ba71b8453e4545934e15122e8c945129629f2113c50313a9006601680250032089c07545b990e229b22dbc8ff11fa0b1a2d9c4790f91151e64b8cac8a5f338c1078ce4844f089c538451f90c229aa0bbc17703b20b1a27fc773136a134a144c87715e221d213dca6309fe09ec2c942278512299c11385dd006600b4012801901da1ccc5328669095e18241ab42278512299c536802d004a006416e800301da1ccc47082270a820b6c23c8767072e1e442a94519940a1462289c5250991143653181cf0382164a259c46903dd089e5368a670966151c11344d59456141a268c5070f9112ce5338a6d142212ac439886d05b61db40e983210d8912be13680ec895b18342e285ba851300940168019012907ce75a82f51d6d075638687210a1a05fe55f8234812b09ac0764037833a13b201ace851d0e25444a982da806329b43b98a0d0a3d009e16d875110c100660bf8033004e00c401b80190966299401a800300520b7404a84b30052009c01a803314ca0b740018031006e05fc4c6852e812b26345388a630a2612bc535822d0f1e1f244028a650a3a299c25685990e66027c04a87170e421c7c11a81bb0512177423c81c10b661b1204ac09f14ce298c25685990e662994289854f0a1207cc26a8a6b045a1e3c3e484d10a2a07542ee84ff08f21494163883d045602522dac73301cd16ce5028a0b0a0d))) (q (q (ReplayFast.packedGroup 6 0x2445314a4f8c26261c4be48578762215a2feca6304ae17f2526ca6f0246110c14c878915b20f02525c28d050d047e08f8188948f0a44143418183022ab40c149cd8342069416c47fd811a0cea346ca6b08ea27c45378a6b086e0dd43fe44758d1a11d4537418794ca010c0d281868fdb184c3f649a1807605a446a438d871a232c535499f85aa0b5c15a499d811a29aa47bc8f711f20b1a4cdc5070dae11e24c8c8f712cb1db4492495d8446079a4acca6301a22a64065494b9cca39ea200ce571c5610024a4ce011c2925166eb8df09287375c6f5492d9b62371a471cd871b351de66c38da08eeb1de43ba481399d233f2408cce91a050e9e1d38cd28eef32f46694763997a3362182c3051959020e0418c888ec331c464445738106320a2aacc71190514f62aa853d134239622aac7631ccd14f629e8401133e38b229ec3fd133a385a1fec3e51336380a1f2c3db132237b21edc3db12ca37621edc39d12ba37221cec34d102236ca1a6c34d0eee36721a6c34d073a0f6c1fe8d4e869b0d346c4439d87ca0e744ac8d1487cb0f5c4a58cfe87af0f5c4a48cea87af0e9c4a28cd4874f0e9c4a18cbe874f0c144968cae860b0adc1f28c98856f020c1eb8c8481070e9c1828c72805f003c00682dd00ae0adc017407b85d6020c0df807a8a7719dc0d488128a270bac29e8512895b0bb447c86a7095912864718572881b291c29d42a389420a8a181c30313990c7e1818c05063e1d8460b43a786060e9c2068c0683e707cc2aa49bd83e626f24d5c9ab137929267408e92947f3a0c7484a299d023a42513ce5f1ce5289672f8e70944738842054a219bee383a50fcdf91c19284e6fb8e0c9403373c6f249ff9b4e36f24fecda91b7927e66d48dbe93ef0fa46c943459a120d124f9cd0b0689277e6708cf493bb337c67a49db99c233da4ecccb51991002e0058ca493ab002c65149cd980a0e9a181c9cd06062f7a4e6cbdb17e50cb6771832c87d73b8419643e19dc63b9a1e7cee11dcd0c461888c8c872b0c44645400b8622002c6474313872a31d2188c9cd079e0fac1f08313062230f24e6c39518f127261ca8c76865b3b9419645179dae145a2aacec70aa926f6762855490933b0c42449bb9d8221220f9ce9f03e526ae74e81f28ef73a6c3bd49a59d321dea3aece970eb91d8e4d08e54881738cc20544039c62100a109ce2f04261d8c71e42138426392a4d0c99f134238a43b18e389343084c723499f9c2626766ff899b9bd226466ea89659b8a25766d788119b321dde1a68d8487d335541f443e79aa60f9a1eecd5107b91dd66a683da869b0ff43ba87771a960d346ad47778eee35a23bac7751aed0d1668d8344877734641dd439f9a2e0e7a3bccd1307390ff64ac83fd0ef234444088d208ef31de4697495999f6252e673894999a2251665d8943995624b664a83e599020f5e1828c6e874f305418f43058ec20c141f283d7186a304c1d34305860a31823b0cc03081b2f6c5f7430796e60c1a1d1cb71060d0cb6206832d07463bc2196c32d1df11036206876107463bba3b0c32d1ded07ce0f98eb30ec23aa20f9c1f31d791dee3bd8eb10ec23a9a3bdc1f31d751d763ae8eaf0ec23a923aec1f31d71102e20587631c81102e1098e4e8807100c3b18e3e8807084c726440188021d8c71d4401842639221f4c3e908020d346b144018eee35c21f4c7751afd0f9e1f383e9069a35821f4c7771add0f9e3ba8d7c87bb0f741f3834d1abd0f9e3bb8d6c87bb1dd46bd43db87b60f741a68d5c87bb1ddc6b543db8eea35e21a2c34507b6204469443db8ef234da1ddc40b0776204469343bb8ef234d21cfc403073e2044692439f8ef234ca1cec401073a2044691439d8ef234c21cac39507d20c4c61c83dc872b0c14632431f863e0f9c1ed83bb186d0c7e1828c62860f0e7c3ae831f073a0c1c1ca877a925723e42e386990b7523864708a6c8be3027c2a085f08bf321fc43d85f908bd1e0e23b84730f05192e175809d0c9504561768161025e0452494c247024607ba397c7690e5d1d1600087a10ede1d12493c1590749210e1bc88428e7719a439d42fd85fa28ac525489b85d6020403d47f7931a12f21e5c9f114de27e44fa87f707950e6e1cd889b06cd1cf6532866d0e791f0e175809d00f519e64f887c28ccf082408e86790ccd17d653783f30be91a1e3438a708a430bb40af81310229002600485208987298c2b084c2876b0eac1da44c985d613221a9c35314c90cd613583348e6f092424b4351800a0d4222cc2ed08b1129e11a8ab3047110c61bd82fd0862123425344ab895629b2280c50114dd129648284a481730bbc05c46c78d8e299a361c6c314cd1b163628a668d831b045334007800e1cda321c64314c90cee19d8a6a924b00043a242f585ea26f217dc2fb14511e2e002878a91df0bf425340cd819a298a2cac59514c5164e2c98a628b2f165c531455f85de157a42fc85f14d521d643a8a6c90df21bc536487790ee29b242dc85b14d50e1e04f8386850f0004143485d90ba29aa288c0030a210f0e1e18a6e91cf0bb408a4339867229aa19ec33d14d50d061a08a6a87530bcc1d4460185e21802472c2eb00f503460688a628193032453140cb8196298a067c0cf14c5235616e802e919f0f2c53743c1878229ba1e3c3c714dd0f161e28a6e8793) (ReplayFast.packedGroup 6 0x299c59e85e915ea049a5dcca650cda2b963048ae4976f0b1c2db85e709452aae5558a66976b015c5d74bb3947623c44f04bb194e220cc5d64baf807223525d6ca7114222cfa5d5ca6b0eb214d43144aef95de147a5d4c45508492dae4c28b6a94171f343e784ef131e060a004ca0b00112e9e4c6809292d725bc4b5889c974b1dcc49d4ba382ca2e861368598973f29944cc85cf0a112e764c787c8854f0a4415342778f9209dc3e34b9b89de13ac46a815714c92e665328609171516fe16381270bae16fa153c2a7050d2e5e01e88d4827b050409e8592972b07fc32e427584ea24ba5c9c24d02b208da580c47916020b6a03cc07905b12e4633485dd06ad2cee23c8b3a8ea711e416d87530f9d2e365c68a66971f23ac45c4b8d941e2cda59ccb390f9d01ee04e807a9717299433485c906a62bac3214b2384d22c8a504ca0900112e2633482da833b21b458f8877033a0b6a17ac24905e92de67468e8f0ab239d473c489b858a0afc5a7446d8e92249217ac89b159a0d9c53882f5094e08e453b826b08d92d8e0468b6288db26c44708a6714da2e245088b4116f10c7e67186df19c90c0e23688ee85ff0c0c17f831e971309ac5338a1116d12e1e02384eb01912e1616282bf0fed2e0e1d18047060d2e0623c8ab096ff362c6cf4b7d94ca052c5bd402d819a00b406441a79922069c6494b7b94ca0b644e6803f13352de63088b1f09ee0b6a5bbcad7119d2dd65b98b18968329b45a08a6696e7202455f4b7185ba0ad22dfc3330b7d226e44d82f5049209ac11c4b499cd239e244dca7114ce226c5a4824905ea129c11c8a77167a299c5368a11072e0d845b882cf06f229ac23b89ef14de0e041b988fb135225dc5a98b6a96e323ec4d485370bd224bc5b4854114b52dbe37182da96db021c3184a5b8ed60b6a150ca6b0eb2296c1504b6b94de26344c78b5914c92b8e571863e86970f3c1f54137869617a409b4b67992219fc6494b4994e22cfc5338a1114d92d0e65c8cc0955b299c2ee8663043216ba44dc89b10122afc536489b96ce29c41bc8a6b08ee09244f78a6705ea129c11a862113622ab45b48a6f06f229ac1be8a6d16922c5422f898d131e23845888a6506c216e4091815702a6027c1e1889b16852da653385dd0d8e08643314aad937e27044b8897d124e2ab25b3ca71167e29c45338a1114d92d960cd82da96c7048c0f44b6190122b0a5afc26d046d2d764838b5496b7338c3718ce496b3048c1e44b578d8a07fc35f4009935a00220e6c51f039a18a254dca6f11e21d5c4c28a9a96ab1d2c4924b5384ca09c456b42f585ea06dc0dc8b51072e0d82129c253049a29944c6835296a30b4416582b485eb0bd41be8363058a0afc3fb42f585ea202455f8a6c969f06f40df82b48ff3099411b47f7836e06e415a46d78ff22c443fd44d5849a052c11b42f594e21fdc0d889b114da299c5088b3f0492135447088df11ae2c44550836714d60e344f789eb13ca29bc17a845f0b72027c2a0873908f20b6c4c6898f0ff61d4453284fb0f9a048c07280470dad13565368a67142226c426a8b411631122e4c6848a969b324433b8c929697351c14f8d48969329b422f8b1511c22c441b385b9071a150439c4b15962a29b25a3ce25071a389a5a2cd470eb2352236bc22903050bd653389b10212177436386d70432089436e8a7d13020bd25a0c54110e6074c36244d59362299c5088009167e2d042ee85430d8e0a4c36b82190cc6049c483876d113a13543ff47f794e206c45368a6714222cfc1368599134e1fda56bc3ef15ad173643b819d10d9133e53788f1130a17342674b4380fe0ad22dec5bd0b752d0625481ff0d891fde0b2814b02ce29943fb898d138625da59fc523165e22e259ec5e913520d2c09bc1370cc51b4e36686d296770b6c39c875116732bac3e64b3794ce1b3c5404b358b760b1a2dfc2c70b7e16ea599c26d01c91b4e3698a7c966337cc70446e5820e040c09c86e4965b09b4591c16504652c7e536876710ee09fc3ff4b15962a117c43940af815e29ea58cc47905b61d9c3ff4b1594da2bc42a08aa6961f0de41b14b018ea61f2a57ec983131629f257ac5430d7d2b961d08ae395ea18f2570c9a906952b7e3b989a70ffd2b6e18682d895af0fb453d4ad58da20b6a566c367159e0d8a565c6030c0e0b1a562ccc119ad2afe5578b11157d2b0e2748ab2957f13dc4d887fa95672634558c7c916161f2a557c4f713621fe2556c98d14c9029623c82db0ea60292555c6d10a821b12553ca6d08be0b6c3b388769547149c2584aa186f20d9a54dc60b042a233254cc233155e08e2548c4e90f92050c31e4a8d94ce177436786c69517089410286c68a671f1c09e87ce804f29ac230845f0a66009a544c45f05b61d4442f4a8794d61d5c4fd8628950b13ac4cc87c6889b11342124a778c1218841d28a648d6f1c3453b447788ee1ada541c26b01c92a062f086c694ff26b44514a798e1229de3028700933729940c28aa503151b7623c86dd133529d64da834a94e7137c1844a698c36185c1634a6182aa0ad252fc269047d18463fa87f904ce1b92306c6110c1a0b1a52ec4e1061129661d783ad056917f601c85fc82930ad434481170292239a52bc61d136225c252ac74d124911d623a852294a724fc4a082da94a306e40db899e8123)) (q (ReplayFast.packedGroup 6 0x222a67ac98d04ed33ce3ab89850f8d33ae47088d906cd33a64fa852299cf284429143b7876e0ee415a4ce189ce1f3266fc9ef14e1336647b88b899ab079c0918a6499a715a4668c7290d421ada144c28914d92e3e5388825141a2e3a664ce1d080508c6536843f058e08c443b4447888e23ba65fc24b048229ea65ec2c7024e178c34885c699770ccc44e4cad995a29c2569ca65131a2b4c5584cb791e227bc4454caf84e609b44d8812709f21842656c82513ea32ae34a8bac994b29b44128a1110e5328e4128a709933299426e8c288b8f171c2dd4c9797b6325647d8a70991f23ec4d3837e967f2cfc5384c8d8cda1982645c05701d531ce53788ef16ed175e1398a988b7b175c2de41ed849207b226ccc7314dd0c2626c8308895f01542574c89872e0db25dbc0df016e1a445db4a258d621aea41ec83d14490c160a68bae856f0adc1828547034e31fa1a7c34f14da205c5354a9581d22a54076405980b2017c0f6478594c6021c3c24c259c0a084e6128e1904253216032806b03d90186030806703d9166e531846515ce166a5c4c66d17111a7634f869d058d0d3e6fd834f1bf903ee60880fb181d2b4e2c48478929336ac5698dac91ff252420046238c4623fc4b84c83916e22ba640c791131e25ea235c77308d52a4e532818b1526062263eca670a821b8c63dc6c515f21b0a349c6930a862a8a63cc26b01d10d7e4d3835e98bf158c293869318bd31de0a981570569033e0678a6298eb26a4093897098e7173c4c3860a98e3299427587210c75018e0f4806303dd31be5338ccd0daa335c6764bef94ca13ac5f74c69834a06322ffc2090bfd319e53785cb0c15319633485dd0cc513062608a6698c7299c2a186a5095131864188835058d317e41a8c5d8a8612c262dc16d001a0b2401d8c548ebf29bc23982970ebd203e679880f199a335a62cc8eb14a624da62bca0d0d0d315646a82b498a713e4628c60709ba0c22627c31f16b60b6a1fcc3f914f5313630384d6898f2d5c36284c70b712a7e20282d912a22a7a625c8c31cd918be046862e818f031c06281e8989314c416d4c478ada15ac1634c45813e21b2621c8d910d92bee3508a1113c124ce49c8afb1265024638585350b29023e047809098831a5c4fa89e0987f010454b4c3d823607a254fc00305b507fe0ff866084031dc449241fd94ce080454f81fc9877045c61cc25703d130de3cd8ba6986b26344be4c33936a0dfa3cbc797124930c613986c6985f23ac50689e080bb039c02e80e4985b36d4406453386f20c64566427f8f9e14cc13f82da933b0e341248a9701a623244ce444d941e2272213c499172506b6213844c8353324464981a9035a0b62241c9f109060a645374185830601c40c24c2b83d201cc0f640f381e603d453d4c2994ca173c4c3863a984f019c03081e697572994091803d03b7055c0c141d783b6075c1e14b4b886e2c3a52ac8f714a92d1e53589f517552bbe14f8bdd1249288e5358aef10b520f65a38a2288032d2c5a384008ebb20f43ae453d87462d2c5a38307168a14f473d4213968e084a4e4c3a313911dd65a2877487bb2d141ee43e7968a0f9a4fbcb4513ed0e561d1839486270e8c1894083860e0e8c041431187460c421edc307168a0e8c1ed8dea869b0e8c5a2830706990e9e1d18307074d0f961838b4507460f921cec30707462d141ce8dc68ae70c1c1d1857287af0c1c1d183d719f90c161d1830706090ade1d18307056d0bfe1d1830705fd276600589d8935720f44d541f3907a07ca4dec83d13791dee41e877a934b20f44d24a279696289a512cb4b1449100e5a3840288172d1c711840a984b2d2c72d48c3969639723acc5610aca0b1a23dc8d111850ef6531837301990a7e3ac829f14d509e623d8451073209e424983bc984715842b28332826704cc473473784d61cda610c40f131e157260fca6f05b218c414b83c48093060c0248188983b057c0b182b49837103c4c7855c983305ac0b682b495ef14bc678473d94ca1cf4272866d15ed305e2118e94951f299412681590305033e0678a8f019930563b78b549827216c585885c981b20b441782c69817283c5c7c9ef171d302605482d8980f29943218af795ee18f2602cce304463392601c2bf058a0ad25ffca6b011a11cc19c4bfd94e21a845fdca1111392fe65368a1117ef15042dc44a78492129a5fac15307492fce5338a0f0bd21b1a52bca3d14ad0cfe5358379067d2fc624c841a97df1c6431d4bed84d608e25f4c30707460adc42c854697cf095c0644be58f4e2f8e46c88ae97c302340478628952f298c0658a97019d2d8e2398b6297bf0c2c4b84bdd8f1a1e4c1634bdb893e1af25ebc599093e1af25eac79112ed2f464c2897a93ab238446c822c80170e8c4ea8bd518fe2e0c5e8800a97ab0e540054b83834e31aa5a5ce511202394a1d1cc31024a30ca183c3071706298c27783a2968b2d145358b4a968f389c7128b4717a7234c5314bd186260c42544ca8914d52f3e13684d4979b1824532419382c62994126819309a92f2e0ab8bb4979305642298424978f21646364bc594ca00e4217812303052f0e2ee86770cc52f060ab8bae823f068408f45fd94c617f43fb4bbf8ff62ef60fd84788ecb1d1c3b2892484eb09d449b4bbb86f20db20c9ca65175e00e40c9899a95eb) (ReplayFast.packedGroup 6 0x1194574845a843f088c10f82d8881b329c0dd8ca8870f299c6678cdb15ed0e161be836284c702dc27c8d868323233c55483c68097012c16c40c1935209d40f0849b14d6064435c826704de36140dd8263021629b43b58825070e21dc2dc885b14461524470809f14c610341c286971b5e2a0c63c8bed09f603046c383650f2a0b3c6c9449b832229b424d89a904ea07845388d891062274441b8c749063064424d89a904ea07846c4871514ca29c46c28d9b1115126e538826304ce1ae40c88a6d0ed620c41378db1107621dc44588e1093608b26d8c49914da1dac35c826304ce0644418836111c20d8c20d8b0f14c6234c6d880b709be36243e64db194da09bc3b588770a0607844d4827490631e5441889b506fe078416385031249064613781909b5f127c4454dad989639f23d0c7a10f4e0b1a35cc6b914e11c564c685b0800f1c540034dab8c3a213a530c15d14c11ae651d86b8832329b43b581909027204c3ba46b99b56222a1c3c5b90d720e1a6d5c83314d936a62b387a718a5369e4a188fe84cf099c14089329b430a641e04d9d97b2216453281a901f60ada591c4991645366e0dd8b09093e0a0e1358a9884df09bc141893295a3126469a436786d22b441b34d99872e0d926cac39706d131861638c611249361e31c86d6870f0e1c2dc411582360452101c5ff040509f65ec8d8684c7098c13e89329b2726a41358cfd109e25dc37c898d153229926c8c4031b451b2653588c90a6a1b226c7c9b5100120c616789b50f2a13e436b479790621e5a5acca6f085e2d620c8c19102f616e26c4c7990f3e0b1a6c3cc0105fd361653385e9135209d26c1ca6b06ca0d84465883b0a3d35fe047808d10b535f64bc8b1b12ed35ee4d488e912ed2c4e13986ef0b311bae12d86eb046924d649a8b13126d182e09281230c1532f61b88cbc83b7299401c81da94e713e45394d7994c603c46ae4a738ace29ca6bbc39f19da340224bc247092d35a66b4889c9aeb17a449d4d7384d635c60d8823c9adf04641e14065867601941a0439f944e0e7a3baca270ee90eee51383ba93e7289c4f94345944e0d121a6ca2706990e76513839c9adb29bc239812307822b641e14d6b941e34526b4cb051115359e53782b5023229bc52c86310a0135964d8812712f9358e47d8d61934e25ea6afc05511a93576531803f12b1356e2f1892a94bf091c52f4d5994c6232427585949aaf29c44fa882511712cce02d8b329aab048c12387f7010a07a247aca71148220cc44e45c791ea171a5a1ca6f02420fcc1e4480f99e2203c36a8b42986308dc0bf8c309aa711e439c84e91561354623981e89217263c48589010785323627b8c8c955b299c5568af116d10a26536876710fa0a22592cb89065d24c64978b2512612a7e7428e8712a62a7a617c9ef185d353e1398c6295d7190c57586409a9b17942654d4b89ee19b432f4c49989229aa6a4c66b0cde118a6a3c00505b5344e04380d2891329b422f8d130a82122262cc1ef03d6096c047859498933124230475594d621f43aa4a5b98b2294c2ef8a5b1271351605b80df0c0617142f18d369a8708341038a7a9a8305dc2ca4d3f8c42182469ec235048e299269dc6990d360b1a55fc6e5157d1e1653180ef0f09343e2f385ba9a1b29c441d889c8f5f29c44788a3b0f5d327e3a8889310bd289e687825b1a190c4651383111572321a188c311193d2ae66488c93157231fa54fce85153e3a1a69cc56514e534de47b8b349a6b091c0ac8882867b11dc4f7833c9a6712641164d31852e0f021dcc1b3077204ca697c08d04ae07a455dcabb03cd34b6532804704ae062a695c8f114dd10a6531842905690a9615282869a5314a4258486f94da21b458e886e9a4f22ac3ca836280c323841b0405985b217fc0458061190a016405c4aff92f62bfc4b84d258932059411f4d23849a05fe0bf8236942f0e5c5a8822c91bb1cc446e8a171145348612387f704692cde5338a0f0d2a2cdc56a86c69a3f049c32d4a5f8362297a68ec9b10125346e12482348a9b22142a64d1994ca19a42e586409a2f1db45364d158bd226a4497483b907629b23aac7551445344e536845f05b61dac43b4d118c72314a685c1d10b2532f61bd8a7a9943092411a4ac18e9a2a1254ec1ef153a07c23d7c82b13b51eb63d687af0641277e4d4809293b727bc29048c393be276c6718ce519b6333c5608ccc8b2f22d441588ae833f165c0cf85948a4329c42788b071115102e08d852087bb102c461439f873e0f721cac395193d289e1888ca09187230c51343e9918639ba1f3c3e7168a0fa46ca472187ce3642201c3e71b1d097e70f840284b7096c532825f0e42298a528c24914a207a2358c6b11979342605f80b50f5e31d2681c101120e2bba52ac0ff14a933fe4d488fb174d313653881bb08992f9e12487f704711a364fa868c854f0b2c18a82a68ffb29ac23987fc823f047c53244e389be298c27084e317ce299260ac78d1829302e6058a7096bb1e645ae4a778c3a29da4c8c8371321275e53889ef11d6275a4d0c2c9134111fe531837908fd2ede0808bb6860b015418243f989c231321fbce851d0e0fdc1fc4a9f880e2a7a609cc1314d5282646f8a0899fb06ec0ad86f504650e1604783848ec327243b044c98a52150c2644cfb8f5e1eb41634cf7941a)))) (q (q (q (ReplayFast.packedGroup 6 0x9ac11940c193ca2cfa058c79118690136538814714ca10442048417082626a45368825009a06ec09a825b0e1a2b9c38b871f0362299c5088bad12d611dc4f789e50802233c53781250182105c20980b10f2226343e485990a0e09cc50440c191f61acc2f4895b04ea0cbc5c485990a82030209aca71009a06ec0a38a650c1229b44128411081206c45338bad0802049415e40c184e614da058c415082e104c6e6843106e22d4c11b404d828e299420b8413009a096c3868234809b1024208814714da01345388a650c1203042008125057902be49a81cf032101360a38a650c1229c42088409009a100409282bc809b02c4536814714e229943048825009a2b444ab895b111501364d4814714ca29c4304804d015e29b41c884090822112c228820d0162105c2098135057907f62f185ba826b209409a8b3e816329b4057844b08a2051c5388391041a29bc204841103220fc41e983d114ca18244128a1114ce07f42ff8003057a0494058420d94e2051c5328609104a105c20989870e7a23c44f7867f06520cac2758c290c7618f409285c50cd619bc0f481eb0b3e116c4f7898705fa28442828a6705e6083465f445b967e222c51e896d194221246a0439194ca18240ecca6509d626342c441cf94ca18244c38d18809b051c5328a7114da10442048415082e104c4d48ba9014619642f485e514ce167c5918a3d0d6e14e402640af815e051c53284170826096c3868234815f29b40578a71081210440a38a650c1203042008125057903064d48a7111f610242088413082e051c0e78191126a28345328609104a2cfc060888b147a256c6508ad105b614c46ac4191832229ba0e7ca0d11f62994304882514b61a1c2988a3d08b6073c0cc83350b3102be0a38a650c1202bc568898c815f2cb45388a6d104a37342098415028e210c057839082ef238458a413588be29bc532812503b20f0c2cf8473026a312428f874902ed0e465388825028e2994304841108120e44058c40101610e4609282bc8163117c53783c308e6312428f8750815f1144225814714ca18245368a71104a10442048415082602bc532860906c60af45328669021218244d4812503f20f1c058866307a609cc3c08cbd0f222b4a057c0af0802049415e40af94ca19a422886090822102420a8417082626a46e78a6f024a07e41e183c70cc611bc1e883d304e60d842cc83930e520e440574dcf865e255c4ad888a95a713ac569484394da20946e68a650c12261c68c873d13de117c33f836310860dd405285311ab12cb65388a6d104a051c53284110812105c2098dcf165a28f43098dbd024a0af252dca0d0e7a296a6e7c25b0e1a08d26e6ca3b0f4a2f8a688c8df1317235c2ad459f816a344209aca650c122174230887b10fe1394568859f1306262c2d2813514fa09cc396823297ef29b44408bf69a531a7c69449358bbe254c49a4dcb948a1ca4380445b88b6092411a4ad194ca19b4272863c92a325443c5414794e2051c4128a6c828f051c5378a7115a2104c20b8dc913de2eb45364dc983761a84123823486e30e4c1b8836495a32b4453346e58dca2aba2e3c6190bc6171a6dfc7731b0d34a62a18d288c5b117c298862c950f208458a496591a622dc1b248498e9e25921a5c535150d07ce0f98849069536764c2879112f930be4128c2e99971d5c3144cb58e9e1dbc492467f8eaa312233bc6770cfe0b6a0ffc21903fd045e08b83b897871d3c4c844f599c6087c672430989ea0c2c18482c691cf045c473413f94360d7a09ac135027e197a513cab109ce1ce21fecbc318ca06220a3c3fd081210445388be906b6289a096c12d028d289e0dd81b1144e299a5f4c12308010ff61fe84170826091c11a4b9584322e525ecc82514d92d1634a8a0f167d289e5d68a6c9247248c1e1404d904a1dc45ae4019803201324ddc79b0c3e29ca497c1350b251fe649782c68cbb139c16d406191b2018225fc349050d126e12187f88697145c25f834a827704ec32e440d937612fa200c47713de0f0a1feca711b7e209453643a3881a367215bc40d17b20ada183c49b17b210345138401168a0c1c1d183fd1c2928062068bd917d114f624d840d17b2289c29e492d893624b24ecc49b1401168624d85a081072f6404143db89362f642068a2707b50e9e5ec840d074d0f9624d840d17b2289c1f2457397b215ca1ebcbd9081a0f5a17fcbd905fd151e20685468a9310344ec400b881a002c65a8cca8a2f152428b44bf8a9212fa6e3c49b1b9532ce2068cb2996310346584dc5893637326dfcdbf14d9370e51e89a911e2261430e897c9b8311dc27841a384aa068c0c44dbf94e228f40918411081236f2285c61d130a28f447887910a1536f647d8a0d11161a1c23b83c29b6f0c2c4be4a8791922a1a497c5b70bce24ba6d9c4790dad36c63ac86929b371dcc49c404d809a23526c9c39706c12b563678ad4805f00f40174d87943634526c2c03d005d0e7601e8d5e815f0f1c05780b1878602c41e3434d881a126c5ec834d125a1ae41ce4ca993de02345354ca791f6213a408c811073d31e647d887095ef1a9c4848d0c9553110c0c14a1d823635424a4c4e905b520c60918d508d7325246cb454994da3b4450e8ed28937370424d8dc114da20a46e1449b94d60c646e1446594e228f447d88a688b7) (ReplayFast.packedGroup 6 0x1b74363467598de0e7a339c6730cea29f2048ca631192137c048439d96222fda07ec813063e30141ce8c11181e1d6c07e800509e9212647988489bbf0bfc2aa4dd79b4637166dc8cb09b07379c4a14d5586ea0d8a6a2c04506fa03225e1c7a317851de66c08778989f286c3b9893096bb1db45ae41ab992206ac64947798ef220346274a7f943229fa69ac10902063122694c5611a510e766368a6510260e745ad8c7398e632425d9ca11176519de64886771925157e16d845f0abd0c262b280b5061132be05f80b5195d341e00a800d1aa9327e53588c1193d316e08086a31a89102e1d781b7081527ce008800f18b50f9e4f983e6868b0d141f349f793e627da28bc34513ed0f8628b83e0879f145c1e749d99b8a2762659cdc51bc132c66e28dde872b0e546594311862232ca1ddcd070775327664e8cb09a0708b46c1475d8eba29c22dfcd3b0b7d32d66eb8a7096472c8c5354577934e15da5a2c8ed19691a1e3438a6495ef2d1453846e58dca29aa424c8231091167e05b859e94e72bdc53841a383462992131c0b504c51e763ce8a72936f126469a48dd936e23725d4c0ff1a051d7e010801d0ebd2bbe07f810115dd295605f8a548d230eac0a7842f1751171e34885c686970d2c53546eb83761baa2dec6030b790a9e1d682a696bb20b45ae438b824a0e2a017c157005d378e2db8de29bd322d45f14a5f861636244ba469f94ce1a7c2a1872909811f0e04087c28e871d0c50b4497892e23ec5384497892e29b45388a0d147a1af435486a70c72295a0a6c2c50299192e042864a8eeb179c09f43d78296297a1cec3d70ee905360a6839c942b1ca43478700815f2854057481199da20423a1c09d0e852c5e6f38dee8123024453147c58f9a2c5c3e24d71848e35c224bca7111f629b4532849714ce17a409f4de583620a0a495c5e51255378e6c4832b058d1d8e440885e8a8f151c3b14dd985721a2a24bc26b092e06c4141449791f6127c4278621092d375e51589eb11151d7669d8d5683e73a244d2875d03e5244648789108d872b543614dcb94361dc447e8d148e3b18746e5436986ea0da223dca2b13121c7423d4dd598062e5a6e7c1270c7215726e6cc1101fa303a6e3c79b14762f464788bd0954b29bc4678aa50789370e3a888030f9936f64c28d7a9b6b31dc11a4cbd8f4a2c9a1d1cbeb18da32f42a38005074530b66e38c2c9ad7367c6274d5984d6125a6a0c7f7047d34ae5378123088211bc1e14d05947a26a4478861d10952aa653280451551340619981271095332e68283ba9937326c6584b2792ea2c9c4b84cbf931e110c6958978997b2fac5318c6d14ca151c15b8b4d0eb531e63fb88e693b729c447889da98e714ec6494c4f9b6a371a620ca71141e0c8435e48d39192234a581c977160625ea421c791108530d62a38cc297d3212c5ebc90b12e92eae0d8892896db151c3bb4b6598f229c2596cdb51b8e376a174ca6508860ba40c14b2393de332a579c23d03762f5a573ca65048e052c5494ad389ea00146274abd9922324c0d482ef0ced2a5e53282471755296e002875a949f00f40c14a279cd237bc612439f9a020e7a4ebc5471986335a4d0c8e917a12446488851e926b24dc496c405080e0b62471c8e90e25234e23c8a2690d7139c3e4484391d2210c4d38b0317a1210e4d387128fab117c58c82db08f22c443a8878a8f031ca45c84749952e298c01f8b6d019d1b963ab89ef03991a1e33485cb0c7d196651e88f1149d16ee02a89a08aef23ec51e845b8c2602c2225c03b11a910561248882882322d43cd88ae87df1e7c29c43d3870223ba1e8c8fb147a2834620439191c624b2195c74b04010756208840914e223ec0ea8a65072228f41958a7103aa0e4435386a9147a299420884091b12370c53781231b7a29b2195c32b14e10e46532804d14c61044204841708260f440dd83911a46299a1e8ca65009a298c20b841307490e465388a0f18160ca459f432b89e2275c194cbe914dd07565368a7111f607540d88a670ee635aa0eaca7111f626a40ea8a3d0c261acc35486a7131a36244be41d5809a298c20b84131941051e1be8364809b013453840af8e5a228a026c9a9028e29940578a3d0c12013461180b0815f105c209804d0b3209941ad814714ca02bc22a860904e607540d88a6717222af40dd8a6d142228245d6847713de27944f58329147636a42b18390865329bc2048411119e0fbc0a38a650c12114c228844b009a1054209832914f631cc195843111a615dc38b8791131a13421c8c3330d790cae5378411081211bc1e181250579075620b84130b32051c057845508a610442048415135208d412d824b06560d6c532860904e62e445368a11072229b4508873d162a23844ea896503a90e46537819116a60ca43d288d90dca2c52195c417082616641358a66865329b41b8839312ca1e44275898d16e62cec3e48b150faa2fda0eac9ef0e7a19fa057c0af11f6051c532841313522e8c51e8613016102be4d48413082e10242088147009a0d6c53288fb0c12075453680af0652166451e86f70d650ca65368a0d11f609cc1358a671ad62b8409b84890ee2044443583210a6d075612d8af303aa08dc11a8a6704e606ec2f48137141e0d5429b8bf304ea2d92026c04d11910bf604d82d8841b06c46268a66826b)) (q (ReplayFast.packedGroup 6 0xf1270cc9a711d22bfa706c8fb1c1910ae21589749c2b38545384e1794ca1c34302873c8407080c5334e1596f62ca45fe4e1391ee29c2707c9f11171319e2268a66919b29b446c8a0d0ee620cc2e644ed98ce13b44664e0d9476269c3d28afe9c1311dc45346678362091c333488f930a1aea10ac221042a0cba443c887111e29f2407c8e9101d30de3a6820087b726a447d8c36860f0f6c47f8307102e374a498c9b51261032e22f887680eb29bc16c829500e90106531804101e2032a702c333131a3472701cc4501d9378e70382129baf1cec22f4d7d85220f0a3a2c47d058e00cc3a240898112033a6b7c729095133766b78a6e96571794473463794de048c31b442b965625ca1a1c42b10320d0a407c9a91af90e1e660838719ba203a627c9b5189d373e3ca879b045904b631882d90bfe04b26dbc98f131a06226afc0b70435355614f865e9a8f29943028b8a96670e5c5994ce19012338269bc0810c1934ae15a899f1abd130e53188c90985335653783ab0c622d6208ac85702291b6636c86dc872336041c843f394c614c41f94bd3947a33fa29fc53f09610e0e1c18bd2835306a442c8a6481cb027c072499b8e1611cc045825b0e1a3352226ca710d4211320c2c6a11139012e4cd818500952f165388a3b10661aca47aca71141a23d2220ca6504ae2f12181c441060533b63c8898f085e358a61cc26b169e2a620e5c1df039608d20b4c7d302d1206e4128a6c8e9709240d88bec8c7710bc5e445939832105222dc4e9180d10ae369881b06850fce53188c909d6164a090c12107e60f121e9c33308b50976215848d04ba0f4a306c12318710946275863c83bb232427581dd0e9609420eec5610e1a18343ac81dd0c75094612887c6982b29c423e8c1487ff10fc6f143fb87f60ffc0794ce988fa343a268c79109a12576043895c886311c42184ce78b42284a545c2250b5e2a2a3a7c8ed0e9d32de2558b8898af07e431f402793ea009a60aca0d0d79045615a868902292fa646484eb0a9d0f8653889ef07c12dee53886a119cd2bee538869719d1297e01685fe93b729c44128c56875332dc538416985f629f20b0c16902c103d607a83a89217021c06845f788fa0802104c2090bed05860b082b48bef04842fb45d991e22bea2e0c82514d9125e3c8898511d236da22ec9031829115667683ba843f1b7c6a3821e880724044b843d594d237b21dec4031bad086e2ec85c11a6d024653185650121075639186c682a311545388151104a29b20a8c9a9092e29c451e8a670d420f5453281d514da276c22e8cad175a2ff453784771202241c4848123154a242c69583f307e21e445f48a5f02a234a4531825716f6309c04381e704360ef456b445594e211544128a6c88ab0f5422a81d49a3f1fdc6924d058f2a157258ec24d074a06ec61846c9963a1b224eccdb913b12f463c88bd0892f29c424b882514d9125e1ea8a65048e052c24b84b7093e29b40dd86b2892f29941ea814b174107560ea849699fb09b467e4c9794ca10bc4dcca65048e26e25ebcbd712e12f0e3ab87d095bb23ec547427594ce17a409b86bf04ea1b1a1eac3d514e2209453643919b2e20341c84a8f94ce283c2f4853717e604dc13ac19b04e926e6091818892ff2d6c6028c7291a7219c578470f86e62b5a35aca65085e048c547465f9192137c2a7455f84e62a62204ca0f192d0f561ea81d5092d0f561ea8a7087bf1e4446943d587be299c536855f131e10244dc86b514c61c3c5328a6d14ce102432f8a11167e11dc1ea8aa48e1f06ec35286a31b1215744bd849f14ed1ad65368a671422157c4c7840913721ad4350861d147a34a444e89750f3e0cca35aca6d14ce10242af898f13721c3c24f86b514ce284464b470f94ca157c5368a670812091c4c789b90e1e06ec35286a31b12157431082348e1f29945368a670812197c5088b3f08ee0f5455246b58d4a1a8c6c4897a8cbf299c12389b911e2276c4f78d05093e2eb40dd86a50d46104c31082348abf0f7c2af45f99c0631222afc55f14e116e630e8a3d14ae1c2c6118a148abf16e45338a6d14ca0ca45d68a11081226e447889db196a36bc2af45b987aa06422afca310d421a8c35281bb14222f0c54c8321024e373c13984f912fe347c32f81fb0d6a17e42dc8b111949105e298855e88273624387440994ca2b740268413082e10245388a6306522eb40dd86a11941286621b8d548cfb117c33e878691b709cc2cc48a391b6286439888a29c071d44511497b92f6157430f8332865327bc1944275926e09d454582da9c03051464f4dff8fee346a6fcc2470fee08d26fbcc0101f90f36217812308e60f321f0c8f70a410f4e23783d2865b0f841964d9b8f3629144ba4aaf955e13dc6cd4df18f0e21ce4398b110b711fee23c87fa9bdb13e469c4deb95562bc213fc1cd04fe147a5cacb950d8d097e702825e9bc309a46b84bf782b2348a59ac7211b451fee27b87fa8d9f299c2ee86cf17ed2bc623c8b1909ee1b5a473ca69166916be57885ae82ab055447347638bba1b1a2d4c5310ec503f66668a67197231fc6368beb04fa155407e8a62874730442d48c0e822f055408b40fd87461ddc07e4d9b828619823a7c74f040131be2f4827487d728346cd43cf879e0faa627c5e9189d18a6294862897ef16bc5788a8c91e7) (ReplayFast.packedGroup 6 0x1fea2fbc0ff0bed2ece4198bb2861302fc184442182021082590c8d918111b6605a8bbe85570aac36c48ed91da30da545c205151504860908a6e8c37186c6f649b39a8a298a2d4c5a914d502be4d980ae905b042c69a47c3886a32fa195c82306550f4641283d089e329c44538b2109e11b8e63d8a668b5b16b453845af94ce16bc36340e584e6039210fc6e3043d1176416845c836b06d43e1447b93da11ea614c8271a510e6e1c1839a91df23bc6fd4c1799ee29c2113c0bf020229c45068226969f007400d81a8950b1ef46c04a5f8c121c6a33cc47713ea19e45358ad91b4122c645788b10fa5125e4d3849680f30f2403c818892472634304855c922f23c444746ad904237a229fca5305b61dac499443194de048c21845258a4a14fa218c4430f1106060c08a648497092c218468991d633da0c2c18514e1114617882d2888b172c19743d597120d5a0f6c68918cd0276222887680fb114403e8a67104a29ac41d81b1013a11cc0f6882514d60274239807d14ce06c474a84990d5a30a4532898d106e20e4093883b09d609ac32587911362136415e8917147a0f541e94917824a09ac74a84990cae08cc4cf840f083a306429682911246153a0f6ca6306f21ff4046824903da0a5c52f44d984b61c3411c448d936202c204eca6f0a1629bc4788c2914ca263441c8837091a02742e28d891ac90276419882500fa299c6148a65107629ac0d8809d1d2a126441b8839024e26345318c7104d608e2246ca6f00fa299c74a8499091a0b5416b84231c45123674a807d14ce06c4419849912da27145188a2b0d5a30a4532883b104a29ac04e8a6309d6263441b8839164214b45428277091a096c1358238891b049c532898d14c613ac343873d057a18f416d89170cde19ac286854d05f6134204ece95093202746504451985229944c688371072049c03e8a67106620945358b2110763a542468c2914ca01f45338833104a29ac41c883b1d2a12642288a63013a234c3ca82d505ae2d3c26c882514d620cc74a849908a2298c299883b1542238427c84fe89b3381451e8d1a891b29bc47889f10b9e13645f7829f14c60de404e848d147a1a5c60b448d893209240bf44519d2a12646148a65131a20dc41c812700fa299c4128a6b107611445f784eb091a0b1c6c4812504d637b423985990c96103c20e8d7d183134c6537847314de0a4431b4c2980fa299c4db8e9497ef12645fb406580ca0b62034c11d00d1305e535808d0ffa0cec53788f11c11163e532898d09d6163a210ca650efa26342104ad786ee0dbc56b4c0991c20d9a5bac29715492b6e4968d3105b12aee0918473157620c24e9c20b1c3d0f361d582d90c620a5c1e648ef9bfa0d3c56d44d38ece134a469c499161d1ab64198e95058620945358375107612641b14079809201e231dc0b71656179448a8ba48b8729ac14c87fc8b7b036c06944b5969e17ba251ca6308fe09243fb80dd047d12365328719185101f63b9807c88a32994210c5c317dd090e24c824280bb0e5c02d805c843720e441b821b0a05084653783ab15ae14020f5c48d11dd027674a8421182e2c3a034c069181101f641c883713a60c8428183331a72049c0fe807d013a20cc74a849910760b3c6c9409d84e6178c41b8839024e1e444d88357042209ac46984a880fb20cc74a8499104a29ac41d84b513a6140c41c8333106e0c8409381fd024a178c4128a6b10763a5404e81eb02b2299462d84a314de11cc22881b900f907ae0f5809c896b298c25a8b0e8ae30eac24c82cf0c75090e1678d92842f26c46d941eb93a6140c41c8333106e0c8409381fd1d2a126459081eb0d5a166451e88a683d72094535808b05de34e44e9850310720ccc41b8321024e07f409285e305da20cc74a8499164220ec2cc8a3d0e5238240f5809f10ce211c4cf8d930f22154c2b8835683d712a43658217036207aa04ec82514d620ec4198e95093212d45878d3913a6140c41c8333106e0c8409381fd024a178c70e8bf1045a0d8c470837707060dbc121809d013e1504423839708a21e442cc89b10e5235bc5ba409d824e07f409285e31d2a126471088e1024e07f409285e31d2a126400680150fee021427e809d081e056420e8a6518b616f44c684eb14de14046a8863104b6000c13d4e2188a2166451e8729095206c411f824714ca26343c88d649adf084433144519d2a103c0ac8c19083a299462d8a6f08e635f2121c5e31d2a171c2518a6f14ca0eac0ac842f084a1404228863115ae090c02444b593a6140c2f182ed1d2a12644128a6b0846267c04ec8470b32027c04e8729096934e674a8d3913a6140c176899f106e0c844128a6b0bc612644238ba3013e02746b748d38a82234a69cc83913a620dc70e8e9509323a544d88d391745029623c879110d6029270fc08b03cd1f2e57487ca9a730ccc74a8a3d06160f4c6ce8a650d2229ba4e9c8331d2a12644128a6b107634e427c89d29a73364c11688e11c3d2efe3cf830b1a71274e74a883b1c42298c26f82cf08460b543cf82dd093220e459088371362049c6f687f519d6219c1c18e2313a631ec5d187f70b3208d4139825b0a1a2efa4e9c9d113a637240588a649c4709ac5a782329c433a54167883b104a29ac24c837919d6387e27c89b109a5347e1248d1e9c3b23ec6c34e1b8522))) (q (q (ReplayFast.packedGroup 6 0x155613e85548557201c40282ab0ba61b7218fc31f16b61d4a52ac79115e121ae3c88b188ea711e44358752902b295440a44e799c220242738a549a1f267c1b04c839042320a67bcc8719350b066278a6c850f0b04143485b907620cc121451f94d6147c465885a822b29ac08a87fc8c5f023c3174cf5859e33c651e8ce991f636aa387c1591b9226dc533423b83761a8411d438187021c3a0d7c1af0ce2299266dca71147a061265ec4eb19e90d1e4d88cbc84a3336c67840f9931a094205cc0f9068e02e265fcdcd15a532963cd888e98f7365c4068d6a98d3236458a4a9b93de2a6a617cc91192619ec3408a7c97df24740fe47238e461c0219dc47719520cea573c9a91ae9062642c8a6480e701cc03b818886630cc45384ad5947a29c209cc1390ffd176651e85d88d970b6c56a85410d951fe650d8c290ff12736011801f14ca04744e68ae697cb11dc0314bdf9b12245a5e9ca710d4e23d22dbc5b714e1221e4438dfc973f048c0244b8d8f4a1eea554ca6502462aa25bac9e714062cfa5aac61d135225c2577c9030ede2bba2e7c9990b9e2fba3fdc7fb05b52c36092832e92f3263c2168978960b20c42398123011601242b64ae3885a01342124a8194ce1b7c5404aab9b122f4a021c04318d12a3e53888fb182d04ce08d81329133266444c4a75858e2f7430d4a55961a1f22079c27101e5293e56581fc8d8f29bc1478636886b299421a88570246293a025ca6314ca006c00e803f00963572044c5f50ada008404442c982ba0b245cb419b8d8e066c35f4a51824a048c284418194ca091c0c04a2386f22e1a4a4c7f7194123f653284eb173d23ce083810314ca2e2431e84e891bb29944a482688a6720942998a6a90f323f4195487384e609b459e46fb8a82220443c45b1885a26a42d846f18c1223ec4d489788cbb182425d463b934e18e44bb45b18886263c2d88a648bfb055c69143c794de04641d783c68b6f23c432e44b590e629b2254c9b11a9509a6532860917122b8a0c7c2730e5208da016c02d14e1028653384c10a82286c2f48aad026e0b6c529876b127500b624c8a6d141a16dc37b86ff005a29b450686f70dfe10bc0c78a0d0aca158423e822709e226d41638b2b0bca18ec09284cb174a0ed4050418f91f616dc1268a6d0dee1bc437d86ff02b223d4686822709e222745878aa1031e14cc1bc82d505ae238413486ad058e12d4254402d94de30bc47588f51a1a089c278889d161e063c1bc802d136a18ec2fe45b794da1bdc37f8a630aca15844da85b714e2283423e822709e20b1c59585e50c7604945d28a6f085e0eac05045b794c629b410d89b50ac2159437b86f10df616dc4db8a67143609d23b4cc5b058d1aae16b80188bfb15842b28bdd0eb2140c2fe465d93e213c22fec76d14a9179e1bc80888adb17d45ba456b88ee2dea262c2d7060901a61618384805b093423b89f119520cf452880cd005a01a419d437f848e35021b7c2d7086d0d461c9836f06cd086e53888fb09320f5c12386f70dfe29c45338a0f1a1a15ac438844d04da29ac10d8a6f09321bc40ac823f06a2159469887f705ae1a444d38a6d0a06179c1bf44a994ce179c68786ab0d8d0d461218a6b14ce283c5318379161e2a843ca82d511c229b41348aab171a11e456f426994c617f4563421b848e12640ac8269043629aa134ca7111d61bfc4388a6704d206c411f421b94e223ac24c86ff02b209b411f820d14e215ac24c86f70de220ec5f8856d0aca06c4533821b0ed2200c1a88a6d0a06218c254421b8aca29c441d88eb0dee1bc437d86ff14ce283c45381b9036e267c2968a6d0a06086c2f38d0f098a247448f85410cb912a62f384a88cbb19742a7456d94c62c3c1bc82d50bf915ae37b856b14e215b423e88f514d922fe23b88a686730a5c186833890b7216c511808f019122ee4d48354914331dc1d2489f934e0faa400cbdd16a91eee47d87b9934e25c2235c2b908d51e9e05f80b509c723ec4d38bde884f06ec44e4331941a305c582889c842709243fb823c82df09cc1368a748253084c6c18e06822706ec11941119476138c41988d9022605bc3d388af0ace04440948a63134e23643b987f511f612640588d9d14ca29bc5fb84270ae2249c5e7827303762a3a0b7c7a711f628ec4d388af02520cc2089c7a70ee6236444f81130f4e1dcc46c87b90f76138c24c88bd14c6228445d889f141a0fe426b8a6502de2fdc5c983a5119a299c13981bb0bd2237447947b989f2363a089cd6311f6269c3dc833102262002356c4f909fd138e3d38a410ada1ab44198be5117a18945318a6b117e023427184d6822b0a4408a4c678e962ad439b439d94da15044408a11104a0e746524c3794e223c439f48498f4621225baca6f05b218c45ba480f8c12203a3e6c4ef05ca1f323e8c7510fa12d8e27d8b96815b02a405683c08113298c224808905b11f2e3e587ce958f095c5b14a0194e2140c35942b794020adc5324ab794de2d0c56381208e3b1a8438e482994d6040c084845f104a216a20bc10b0206042420b47838f0629c21cac39519220c441898c6d18d62adc649431b94d629b4414831a95b72b6c5374c098f223812595c0b716550f4e51e83d28bf329ac46485f894172ce45054bbf816e33a2548c1611a551fee5488a6483bb07745324105820a) (ReplayFast.packedGroup 6 0x2cd46e24a158c3a2852671cce50dbe338a295ca6b08be14aa6e2cdc5101920d653886971bb90e361c68362904f286c2a188348a5714ac4138c129c9729c45068d569b4b066c16d4c61917a31821afca710d661e4441c835e990f321c6d24ddd947a16da4cac6d30b5d24e64ca863c86bf29c451e88fb044e138a102c773134e24e4102835e8eeb29c447d8775140121be1c88ddc81cb03944374e49802e00546018a188f970a7c14c87ca9c8f231440287c890eb066443a4bf98a9a2fe2722c5691c89009e5358825004d39165208e4092eb184c4c68a3d12e92ece4f88bb29c87362c35c4b65934e2d92662cab914e11ae666286b88c47269c31142fd8f1a0bf2720c83315690cde19b8bd6897b263c25e4e3f94ca0ad453084409c7b263c21786ba9c3f29bc3188de88ec331fc36485730ec1278670f89e09c7704945754e3989d22ee217bc29905ed244e2d689131265116e53289991a322e2422d82da9217298c077890a968711dc5a148f5920223d2013c02714d533ce6c48cf29aeb38ac65c83868ff729946ba87fa9c6f29944c68ad080b713ec02d4899913229ba6a3c99f0d211ff63fe8a6a8e131c2453247818c0a1e02384c7091a8d356e2a086e29a5713641398b9099631db453645b387060d9209fc13f0b652ad645e8be28a97283c2a54447941e111a4d9c9b314c51d3611e8ab504710bf63a689908407299c17e8202978f2324591427d84fa34ac63646c998fe1b2235ccdc519621ae46cf4b9f94ca091c5cf462994d620bc3144761986a2f1c3b046178c2e356a71ac33314ad37a653783ab03213276537842f024606441e0890108ee305a5b2c63915fd2ae651e8b6489b711e426d873884fb09f464d8c9d15721552511c08d144536ee41d8c1714d936d624c86f0998f283c6da45478a8e35dc1cf852f198d1ff61bc87fc9b73140c60b4da599362e0c17f4d5f8a060cc2378c98d093e1bc2697c14b1bc134a62398d2e80b7016c32d4cef89f6143a33ec87f0ce619f2444c85517110bee17d888d11120b6a47ec71911f927e62aa8b6c906b29b441a89f8998f33345b646bf94ce1ca435f44b394f6350c2594cb394ce333c2978cd708a90bfe17f8c9b193a2ae46ef46c99c5a321c64e8d2b18da377a1a5ca6b0eae27ec364834a8a9315246944b05960a2992041ce2d010532c66dd8cb08ff336e465947218e421fe2662c7211b490eee67783ba873f33bc1cf4395872a3312661c395198d0c461888cc48eef0c44663400b8622002a15bc2b70eed1d8615b8cc284fb09f43b049c984fa272217fc2ff0ec11916084864488e3052c23843b592020ed2669cde914e10ce619c8a6a96c70b145b148018202200233cc67914dd2cae0808b2a977f1a8c6af48819482334a392c6050e4a1c14380470f910229b22f2c9050bc903060608a70871f0ae41c7468989321c3a19dc68914e1016600f8058836727bc19d4133836604ca299c8330a650c263518bbe820b040c08240b7816e0c22713ce2714e117de05f85f69ad335a453844279202109a43cc79910f11b6605f86d88843037c2104a8b9516299a3a7c8230e9d186e3c9861a97c71e3c5f146459712172432245518aa229b2719c8390d2534a64618d289c530c5460c4e058f22295a69ac24d1a690d167028cf91c52331c1a28ccb0e9638aa109c26d042534a669483449c6326c43894e2f85861a12716c2ff1391170e53584370b851fb651e88f10fd938ae5338ccd0daa0942714c00b198e230a713ca3d11f61132712ca6d0ee60272711c4770b59388647d8d0899f733ec4be4e1f904a29b270ec9a7134126ce12689b28c970c5c3254aeb95d62992497ca63071a0332440c881033212d21dac3ab125e0ed2646c9b5191924be10283ea8bcb1794619412b825624ba70dc631125a227a701c42f14c21092256c5e5095930ee1be82c306c9067609c819c86ab26d46a5835505b51c8e07388e11c0507060468c3a832f065c0e086c48e0702ac03c468f9c3629ba055c0ab078517de08085030bed0a9634787030e4504e609c87f4833f0eac16a828b054904fe53184eb033d04c60dd81b1175a299a097c5eb026204bc09f8a669aa302346a84931907629c21acc013001a10dc1ac44478bd224c21c7c37d191109861c78261088d170e53583890b852b764d48adc8e3723a438d4c45988a2392704c9991601176e53580850bb5381e23b85ac88e309b41bf41d594ce0aac0ea850684b3192c4cf41eb88e209641bb81ea9c0b0c4413e89c89bdb12646504de9942236d6190889c9b47352c57c8c8c9b43096c38482389b3b0f3c24e832c8dbf1b7c1078a669b1f0b3c34543db94760f6a6c1ca71104a2bea6beca65130e0cba6bac8c9197935863d28d609adf052c5d04d6b81e200fc0694d5d85de335268fc26d1a3d353624c8bce9a8b0df415c8d98940b052c25b40c1940a03026a0c499174534e647d820c9a2703bc6894d3582b205fa695cc7f10b233da694c387199523b63cc88ec9a37091c6da4c6187062b32621cd4d0e891f364f78aa914dd047614f87cc80e7299408e807303dd016600d802100b1136e26d87c8963318744d4897c91df1dc4630445188a223ba4feca6509ba301a443c8871bf527e653687731885201e1bc83628ff327e44fe86b91b451b763c8877310f21fe22e9cc2907fd)) (q (ReplayFast.packedGroup 6 0x5640168a6719a2012464b8729136217a45078bf3033618742f487290e0204dc1ab821f133614ea5fdc69f09952c96531861b14ce33442b08c08850b1a3c5358a6317f62c941428a6c964b29b43478bfb164a298a142c159093a34c469082dd14ce091c0c789b10f960a142f4854309952c965338a1114ca13ac24e8a6b14de11cc3c88a3114562cbc4ad896f1b7e0eac618816d0846103c0b584370a5a32f43e487c705560a7c37183c30a8204945924c3194ce2cbc3c88a6509d6391c5158a31136228442cc82730bd22fcc5d283570536156a5fdca6314d61a3c5fd8a650f2233fa5fdc9b114ce056412387cb11f6152c3b7849917af299c50788fb031e227429b827502fa049a3e5c2471a6229bc21781590f2226c45338d6d053e00a42758609131a1f2c3a0854f0932063c6908c6505ae11e4116852d11c229b441d8a11168100a65378473075610bc3af82471a62048c0ac8183160a01e43fb82ef011600a40f382230932299c0c78a6d0f2226c45338b7313aa16bc2ee886a8d1f1a3c5388b6b83621e444d88a6b14de11cc2458a650246199c1238d071756018c5b5861d147a100c25e8bd705220a5c5fd4b6b891629940d88a6b16d6127c1358a9897f731dc03c4b6b91f6122c532824714de048c4d88473194e33b45b5862100922b6c44f8a6c96d729bc5328123109632043108d6d00923942545c247024606c4239817f1a3618841488bd6944f00cc5fd8a6c8d1f29c46378dd3197209f46608a710916299463f8c6d0aaa23ec7028cf912fe179c6ed89c906220e1c66583bd14d629bc2398d07048e299c50785e90f2226c44068d971b02230c4fb89ff0b42298c24f8a3b146228ac7088a6d18662dcc5d28df707ea0e44347894514b233940ab818f15160b4c50f8de7144d1a3e1238a6f02461e4423983c516d61a3c3e58c77186131be65386190c3e28045364c31855630c2513ccc91cc620f474a8a6f1bde289c61285591b29289e6648e63107a26c474a8a6f1cea31bc49b8db91b5a3a14524840513562af41e78547144d25fe6668cd714ce35dc4bf8546944f10342f38a2684fb272413e421394e228446ab4115824e329a058c115042602c40a58de080bb09b402e421394ce084c6568a6c842735343c889a714e223ec0588e5b042636d4536421394e2299c507873f14de33b434a8d0d14d6234c57f82129cb702c408a849f179d1a4624c86909a9b02c45388e5d14ce23ec507873f14de33b434a8e5b1a1a084c08a8a711cba23ec4d387950162353457f4213822a29ac126814b02461ff40ed82910425397608a80b1093e2f3a72dc9f50d2a283c4f04e59983a2e8272bc77d0e653776532871901f1320e5388a111bba29c20afc563190502c653888fb14da29945388a0d02be35a441c88370efa269c058415f893e057c08a8ba09bbb28ec4198d689b6b29c44198a3b11f60cc2655ca6d14223772215c7331319057e532898d02ce057c3cd816514e228ec215432d995629c20b1c9ab0659057e72b879914e21e7c69d8a6d02be27d44128a0d167d057e538879514ca058c0af8a6b1b6a2d2a72bca65131a059c0b28a71134e1572407c987101d38ee74a89a48f731e943dc4b618f222d826d3c37d18060db253fcac3131a0a241cd8d528ff31fe440643079b02379c5368d97056e0c1c4098b4f072211446d34269931a09a225fc29f097d1cae3958a7e833f067c2244e0b9362295208aca6d022a29c434b8bc497072a9471d83c4947f24045fe432d947e0cb2041c2ff1706020a6cace6907d2349c5bc89ab1b2927766ed89dc9beb150c0184df3881a0f3a6eaca491896156473a4a27934a376c5138b789b7739a46934a299b2e27fc40649dd944237bc41e89dd145233244d58dad065a3a3451f4db9907a33245148dad13563a346cac3cf147f269420643e987d228fa6afc3e91cfd312e6258a3e9a4f312c73f4ce59bea382a510cdf3144127766f98e0a8017002c4ee48c38016230a4d5cebf135526f675f89bc881b3afc20644b1811e12c2663ca4114e12c165828a6e91df23bc1634c79801e31e25e3c00d1ba919f643d867c977f331c5384bb39b7229c2595c0131695293e6af8a70906b36ec5384645821a1912400c695176512f621784bc891b18242464679978e29aa262c0df0202293a219c0ff10010ebe4f886788617037c595430982022efa0f5c43303d504ce1d781328437037c18440b78f5202da0dac49f1a4d04565368a7111f61a5c51e82270d6620e41e88a6b06f22834686883514de086c0da879109c6131408a41b594e229942bb40f981f2299203dc31700f504560da8114843729b45338cad14d60de45388a11147a1a5c47d8d0d043633d46ca421b94da29c447d8697147a089c359883906162844686846513ce27b46568a6b06f233941af85771cae299410d82a49caf29c451e85070f220d7c5908ade9cab269c5ea4ac38f222b0c16d444f808e113a561c4791585394e6bc808899370a5c0d440838106326a728c2970bfd0bde22182f6906b20d453645e79b02179a727ca711422360a726c0470f911d4e45e87529bbb150c4364dc58bca29d2672c72b14110da615c836898f70a7c1e243bd9b02365c40683bc8bcf362c63d401f935231ba00dc021003e006c2f38a628b4f30442d38c0e8af318742bc4b359b2e) (ReplayFast.packedGroup 6 0x12647088dd319722fac13e8cc119f231fc635855510b2151c2f38ddb0bf620344e48311070e332c1de8d810a9228a42d08d9714ce33346d1811716da3004704881302160e443ad894507ca33946f182d3023505be53385e902de1664565827318c629b2169ca6509d626643048687145628c44d88e4714ce368c70482d31396274418342d394ce29b450882d2860f299430489b109d629b417e8541064212d4131888d0ab6141c38b8c0685a701f42a084b503a61b8a042ca65009202120f9c1b10932298c53284eb133204d4135874d09b229b463885c502f105be17e8a6c823733244068d811b2e29b46f3830705a628841ee83e91cd6357c5bc853d03e502e653284eb09ce1cf433688090171045e53284eb13321a1c5ad831f160211e427b873d0cda02e62c08510810b26c44788ba6809329c45318049010a1aa43538a750c362f7471a811701721064537842f024629ac23983c3053e17dc53640b994c601240428b090d521a84533861b0d4e29d45ee8e35022e06ec08d89b50ede0414535816f14de192c5368503017105be537842f024629ac23983c3053e17dc536411b94c6186c6048a6b14de0eac217824702b22c1204dc2790135045e0428a630c3601243548b0918122992042c08514d629bc239811b0862240409180490376091c031844305320f0408b89b1078a127c0b7848b173e188442543c5810a29ac5378473023629342188901009206ec1f5828314cd05be70d8a6c8237045c532848a822f126402481bb06460214535811b022e29b41ec411b94ca02145318a67023629b2042c049037629ac042816f093e2dac5338b070d4a0f120b7ca6b14de11cc042848b14ca341c123804903762dac54c8d1b046a299c0008621064213e40b743c58f2226c44bd898f091629941238a6f08e6048c03187bb11f60454310876f173e01cc56d8ae6810b1264042422b8ede08aa042c04903760214191c24706450e2e275838a845711f4115438b84d604d426c83c4845726d42a5408594ca0124531808514ca01240dd8a6f14d6298c2ab83ab04d604d426c8700810b299c04286a508550216531804914de29ac533808504562cbc20d89d10d461a945838317062a29b460c86eb0715106e536841b075636fa20dca6b14da274459786a30d4a2c1c532898d09d606ec53784731b7e0e2c37584d90af6108c207826504e2153c1b18ad7083508ae532879119fd021635289b114ca18246d18b07131a298c2758a6b07f230241908a31145627440008085062e29b460c876d16261bac5c880f90b0a19ac3378bf8810b00044c68a6309d606ec21a8423183208b4296808511c2153c1158c44886b26c43048da3131a1e4453184eb16261bac5c8813f0b0a0e6c65885cc885726ec51d8c0888370a7c467438b945628c453286090f220af407c81d9071619ac33785d5094215bc27c82170a82153425a42118cd2315c330404994e20124108841b085629ac5328431120229bc2398a4d093e29b421a8227016a1ea463a442b8422106c24f860911f610aa21ac5e51401106e24c8211842229ac024841b147a18741ba8a6d0d661eec41d86e8883729bc535804908e6106c2188a4d12020fac53381b104d62a6220dc21114ca122a1f5cdbf14d90b2647d8dbe84df29ac18b85da842301245358a6f042210c469889b505920fac535826f14d90fae21883eb11ea29b21f5ca6f08620ecc2168a9708710b26239899b02b2091c6838a671a4210d40c785e919de0b22108c04914c60844536841b14ca0fac535441b94ca179420d8a411b52280220dca6b083620ec2654211809208445368a6b03622f14161841b06b20c5460c813484df0b0c537843108e6293447a8a0d0ee6275420d883b1c4a173430288fb113a09bc3798354899728f435943eb94de10b41d5878909d61c34528898c822f298c536811714c908465328a6f009210b45358a6314ce0844440870d0c0a1e04394841b058620ec53689b113aa13ac5088da316820b6c2698b1f09f20a141d587890f6629421dac6091b450846024821114d9095628982c68423299c5328a63023729ac16189b113aa045c2f287730bd21ab42818cab0995045e5358a6f085a0a641d58de90f12046c08b8133906636a445e8a3b1812158c5f1411784960b0c21c837102da2d4c2cc404994e2012409989b70d1d02e63b98a0d12020ecc1da83eb133e275401b409b83d629bc217875f022e34c409184730c96298415a86ab19aa17fc04d808b13a6095405c8210933711cc0d88d071a3504ce34784990d1e012409985570aee29922abca6b14da0f660d88a6314ca13ac2f2826b0b3213640bcc16b02da298c3258437133e3064296806100021ab41638031028a05e42ca413380921a3c531813313350f4e3b989b509ee041427f879513a904ce24c8a6d14ca1c3453784eb14d60f4c32583d902650f4e1e98a64826704cc4cf89d5131a155c27f43d38c3626c451e83d30ac21ada4cdc68f09322994024868f14d6298c0d884eb04d6166426c83c487b3299427583c582d605b453783ab08e610dc325825918320a4452383d9078a2634528470189d629bc239898d081e29441e182910c963062142ca670bd226d45fd41379b9a13d2024c68f14d6298c1428137147a012209bc285147a29945928284809329bc0918247085e))))) (q (q (q (ReplayFast.packedGroup 6 0x26c18b831518321664139826b078a00a204dca6f075611cc004839d14da209453183bb0136192c0d8826b04f2195c53281350e9a136412c862118320904042806105222b5c1448b8917050eee00483bb14c50f363ab899917d10f163c88b73078900a6532868900510f163c8860917222cea1ddc39d14da20941dd8825037604c43e58853078a29921ddc323179a1e441918a65077629fa1e2c98d17d10eee69581d8863f09cc26c400994e20022049c5390d6d01ce22a8c0508aa0eec5ad8c7316d901260ac824708e610bc039809280130024024850a84ab172c6be4009801229c2049c159048e048c5cf8063079900260498009009229b415f8a670612290c24c8254861306c414142bf90660afc5218308857f284441987a5136223c451d82bf12e2188430c861f1b92289a184ca1111e208dc15fc6891139024e004804914ca00c64d888f10f4a28ec4c380928013012401882bf00110c1e1ba835906c60c5468d42bf94d6074c0ff849f04ab26c45e84237893e23c450882370c32187c2818daf113a334c35287a31322246c512423791e226c459387330f521e8c66983210a062fbc27841ff83fe2e1415f8a991a36211c18b80e10f8107fe1ba836506b20d8c18a8d1b0fee31dc0db8bc701c616620e9c375058612640ac8e2f17e2166418a80e3172e37e2004ca650012122a0bcca6d0f461ea430489b114ce316c6d18321142218e42a18cab095612d437187e103a607fc16d400994d600c41ba82c3001202160d88499026a192c71483628013299c0188a6b09320b0c1ba804914c638bc1b18a6d11c20d6441d83151832166413988f1001225b43d487a319a500265338a6d142229944d888f1130e182468e84a900122c7c5c88a2b05b606742a08b410eda12d419086eb111a22142ad89fc80fb1e4453682fd14ca13ac4cc8a67142226c44788609174e12a4004868700fa28ac4358321060e2014131407d94da26c447880a080630124018848b136226143c88a650aba091c3108d73006201244d88bd1145628c424f848b0f2226142ae8a6514ce188412382350376063c5368a670f2226c417e8a11024e150c63186e30caa0aac36b403180fa26dc03e81b1006201245318a651b5213ac4cc826b0f1e22f424c81350e9a13643108c711a32021205ccda90ed102162668563027d01f65368a6700922844018883311b20bf403e8159048e1e3c53188bd09ce1264344818f1682146c2a18127142220cc17e878f0f3a0b1c47b81fd061222e448e875280fb299c018878f0092298c45e84e714ca26642758da918b62b0413b8117058e0b6c2e586870bba14240ad825b14da299c6318499031d00c601881b1093201245358a63050609ac09a8a650e9a1364310899909d631c453685c502f100c60188159048e299c24c80490d12063c05c80851cc238446e98beb139232e4188827d070e33e466583bd0a9228a42d0849914d600c41238159046a06dc0dc899f045a379c510883d03d608dc138849b14ce0124160839307ee330463f8c0101ba303c2b9897f0bce376c6f78ce51992312c5368a110d1218246fb83911286378c7348d5f1d1a26f46ce840d134a01f44b540b994da26d447580a0806301245338a6518b6298c2758999093229ac18f816d02d610dc53680311422313c3ca879317ba14b4030850305d6150c2a7886d18320edc25f403194ca298c0248a67063e188427589990d0e02e4704816b14d605b421b803114c6299427589990d0e299c62d849904b62b4412a87950f262f74296827b14da28441e2425594ca2664531825b15a213ac603825518e100c662d849914da15041f282730e9a06e44cf80610d5a00c21f2c0b914ca13ac4cc86871c12299c53685411422299427589991c8e26c44788ba71412108c515852d0f920aac37189d1060d0f16281854309690c7e5328049093229ac2cc8273063e12642cc8a650092096c304827314ce299462d8a6309d629ac60383c50f2a1e343c98bdd045a0c844708a6d03e628442818543196d0f16532899914c62b442758c0704aa142218fc235037606e40db899f045a23843048a6714da28445328c5b14c613ac4cc8687078a1e4c5ee81f30a06150c43684ab0fbe0c7a1e2ca6314ca13ac4cc868714da299c62d80b916021ab40f9431f9a960b6a169c4f90641095653184eb1332172c5808e470cde19ac53389b111e22e9c5188a2b0ab614643708a6d0a82153437189d1096902160248085091626c44c2879114ca157412386211ae602140248a6314ce1e444c289b10aba18845e8849f0916299412382350376063c12a8ae9014909564d88bd1093e1e444c2855d0c42122c532824714ce063c11a81bb1362299c3c889850aba187c30c8a6d03e60bf412a8791130a2c045b98a6c814b299c3c889851362157430f861914da07cc17e80a504ab049c2ee8c6283e7042c0818a6714da2844281854116822c44263416f8eb60ada042c08503e602140248a6704aa01240b7425594ce12644d88159048e23ac344818f014229b20f9c49902b2091c0bf416f91e225bc30c861f14da0bf42818cd2810b01245318a65133202143a0890d02371e3c4d88a3b174d045e62d8254817313dc05c40858f2212645328049010a056c0b781b1026902160248a6b03e601245318a6509d6266434389b5010a) (q (ReplayFast.packedGroup 6 0x2ba026ca6518d621644fc40298eda10ca004ca63009a00a400480931212241c5368c2914e9024e0268029001228f4536882517f9013647d804d005228f40048a570f461ea429c8a6d104a1aca026ca630052299c4db8a65009a024c5318009005229b453389b714ca1874026835b147a074c35486a70dee18e42cf85390eda249423680a483a70d6c51e86b2812728f448389691846314c04940a5982e28341aa884d10a21c3c2cd404d801200a45368a3d0dde0d6c359402983a600a40bc8a65014a127c0048247009a27bc0eb86210c32187c11a8c0d026229b20ebc9ef03ae1e8c3d4835b010a29b20ebc17914ca26c453688250262175c55f4179936218246d1402982f2029424f8a630012379412381d3136201344f7802914da20943aa8849026208d454c862104e60e7416d8aad05a607ea0bcc1d302f2013447889b114c600244f7802914ca316c3048a5f0c7220bc5368a110eaa150c25a839d08be2e2412a41d383a6299c052849f1bc9074e0e98a6314ce06c4052849f009a299433684e50c1209ac26c8c0683a7299c052849f1bca00a45338a63001201345328179136223c452f87950362029424f826b06b613640e789ef14c629b422f867f12ca23847124179801201340bc81d313de1a241ad8bad14d9074e052849d02f2056453381b1026905e60528a6502f2074c0eb82730c1212a453241d7893a29942cc862112c6368a0e9c02914ca00245368a63009a27bc1e682c306b61d540bc8a11014a12740e98965073a23845538b890b96075c13986091721075e2cc86211af9060e27b85e9191a060c31088da83a727bc532835b0eaa2844416867f1712182453285cb0bba2e4419787310e4e265c4c98787096a2444357860083a325bc2544183936a17a428741798012298c0268a650052029424e8a67036209ac09a84d90c421cf45368a65079a0b0c1ad89ef02f2259447081cf08be38920bcc1cf0cfd03f64fe82c6817312640b68598814b013400488eb13de0d6c60b8a6c809b0024052849f01fa013430f8178809b002402680a5017203f20bcc8fb1882117205cc49f017103f605280fd009a127c5338d590c42329a07ec04d14ca122a05cc7bb08121e8c3d48320814b060c67c8cb917d609f46608c7f14c630046f28a67199a335c052818302f2379460080b9009a3a544e48cb9062209f467c8549070e332c51480291ba216840048d97166a122c07e8d8d1b3e30b46ed81d0814b02944bf41d194de1564708807c8173060c05c8a6c83070134532848a82f30134004882b14762e34706815f0c4234f20afca3b1a7102962b98d770b4e32fa026c0290932013453381b1064629943048a6f0012298c135813509b21074207835b0149013602688fb1b7e29b2026ca6f07561264014800903a229bc1d584990012298c026815f14d901365328159048e0c8c21781230d12063c0dc81b7173e060c4cf835b084a01340bc41d194ce06c413589b7026a08e4310840f04b60d6c052ca6514c62324275898d0f22076471b8a51014a14c41f981d11826217c14f840082f30a7c2778a6f024610bc4d888c90f220b943e38dc319c2257c4ad895707fa37046ae82da82bf00a40048a6302f220944d886091b4629bc1d5849902b2091c191842f0246063c09883fd06520a7c0af4179801228444d886091b46298c46484eb131a1e4447d839d014a177410a8ba482bf2324275898d0f2216a4052c4790fa20b6a018c45f0bf100a60048a63005200c40528a6d14761e9446c8849068e057c09340a5805200c44d880a5093e2f42052c029006223c400489b114c60294014803111e200244f789b114c6297c1e686090f2a07fc1ad822d14da2384098817904d6136439e81cf08be3892052ca65048e07fc38988c90c4216640bf823504e606ec052408586422eb2018c0290062002447d849f14de26c42458a6508ba1e4408a8085016a20bc5df8a66810b048c12384731ae62aec310833680630214532803114da02e647d83091b7e299a042c029091500c6014800914c600c43d28a3b116e20ac5378473136202143d28a3b136236a457f83330ac622bc46c8a6c810b29946838a8b14ce0964536403194de11cc0188a650f22091c4d880851756266c0bf8abb075a0a443108c2103ad02160148a6f08e600c45328a4d1c22156474a8cf9139232e4188827d070e332c6cb8d811b22330463f8c6d0aaa29944bf85e70ff21524514880d13b2002403e8df710dd01f67318a6f14da379c40b8a13166237bc41e8cc9184a3652018c48b005300a4536803114ce00a45368773136a23ec2a54031893226dc1ec40298052092c24c82c306ea01f4533864b036209ac4db82790cae04d4042874d14ca05b460c8241086e0edc146836d072600c45378473085a2dda03ec00914da209424c802905862754144839d14c60e2c17e807d09920afc05c8a6480fb29b4531800900520e74412849905862754144838b06ea2fc404281d306b20c5460c859904e601f21c5c2c3093229bc239842d07560a64526878915c62994092862109d62e244c6863e805312640048a630716298c0048a6d04b200a21c5ca67036226dc53283cd07150966264882514762d744dd809b8666334a014ca6d0012298c01482fd13de1d5c4128985175a197c190402980120e7453188c914da) (ReplayFast.packedGroup 6 0x3502041cc0117d6272465c831114c60e1c12881370106338c52d4267886e0da212dca67058e1a742f185ae84b313ac5594255859e1264116418b848e052c0c5412d94de10b470f404d8376298c464812d18b101267318a21107a39d453780491bb62cc46f7804c848b1a8c6c441d994ca26340ec87fa826f272465c8311070e094409b808282df32e460082ff1982335c5f5816f1aee0e7c00284f51b9a0ada111c247140905be17f8cc117d6298c66b8d77073e338c0b7421583761aca056ca6b015a29ba108c49f1741081e1cb8368815b02b414b834083ff209460b41ad94de29ac14c8375086209bc42b41638622230a096c4df0f6a0cac29c411b94021aa429c8d890bed01366648c251b5a39a45248b7902c500ae5388a6d11f604b4532802b009a09ac08d849f035907de310861d1ab106b66538dab0c4235c2026c02b0236127c533804d104a329c35988790c3e0c82026c02b0236127c0268839106e0452026ca671c4e04b4532804d14ce00ac08d849f14de329c35988fb0c3e18643528d891c7a00ac24f8a6514de29ac2398d071ada0a7c1488c771ab2299c2fb809a82671aec3cf8cd2825b29c4015811b0c12127c653411b893200aa026ca710056046c24f8ca70c12299412388fb1b5618846b98a67009a29b208dc4990055013665386190c3e140c6e586b30d4a0452024ce751cc629bc6fd8dfd069e205c4488a9f1ba62772015c009005601340248057859e0162024c0090056013402b8049023629c2024ca6f0756114c2398a650092341c6988e03036e0b3208dca6d0266298a07cc60502b6166202bca7101f2015c01583db14ce283c5328159048e26a447d8dc91476345444e824517ad03e6004802b059e013402cc3970459015e015805707b626dc532405794de00ac02b83b3036200243a1804c80af0024015804d00ae29941ed805880e706c43258c1902690166004802b009a0b3c1cb822c80af06c41678a6f08e6048c683842f02b2091c4948d3103d6380c1e181ad1576274c1038457052e0c9403c84b307b60daa026ca7114d600240158a63009a015c53780730ae201644c6860909d623241ce879113620f7c3e487dd0421016647d8057023601cc0048a6f005601342168d8f14da0b8c5088de907ea26a42f48ba4809b015c1ed8a67005601cc0048a6b00b229bc02b8a631c2215c40d8826b1b1e29b426c84eb131a29440268cf9098607da026cde714de01cc2ac8e631ba232e45f5827d1982272418883871966230c1f38a670a5e333c66b804d10221c842d08a6b102e204c6c686b9143e20f45988cc9189631ac02c8c0100560eac02b885918fe298c30481d91c6e03e4018867108ee096c6c087791bb637bc6128e691abe3a344de83cf081a1dec744894b11fe250c1a680fb1b9a1d6c002812c80e723ec53680730bd230ca039ca6704d606c402b8a6309d629ac4648a6d141a20940158a6f136e13640398a6b14da015c53184eb104a130c0fb4073826a188420e898d081e076471b8a510062117c2008477053e0f242d4807305b507de51e8aab0d4e1aca0a8c55b127229f2039c76b04ce254202bc02b14de2994004857100ad01664128a6c80af29b45068a6b104a29940158059157205641238057046a06ec4b5818f15b90166532802b14ce0564123888280af06c4135877e805700ac53840339b12248a015c25514da01cc0158a3b11f626a45e287ad15fd00ae536807300b200ac53182550012299402b825500e629b45318033106628ec35085690e3a090406081510821015e5358a6f08e6341c1258a3b0f3622f41238123106628441538c771b92063c5d8889d120207dc14981ff1a420b74168805717360ccc00c85630a26150c2588b5703ce11e41118b9d0ad907fe3cd88bd106628ec2b4871d0482054445741f7920231dc50885af0d8a17ac2a18c7916e20cca0a8c7070e22118a039c073091501f630487170cd603e2039c25514ca00241cb805914de07fc0fb8a6b04aa17a400481ff14ca374465c89c9062209f41c38cc10056333466b8c7f18da15540398cf9042a29b402c81511b02390c46183e70e4216846c58e1114de156474a8df70ef2376c03e41f788e608b468382a705a21fdc68d4151904a26a4532824714de048c6ec82b906e20b8c17382df005e0ba41bd81510c4209641cb83ad07c61fdc17c81f704710966194819102622d4c11c41f784e6016a02cc25514da23ec6df402b94da095412c827914c600240158a650f3626a4491402b84d620cc51d81b114de048c1238397051a29ac239866700b22a740fb8de5147e00ac60f4279906628ec6e588fb1c42334a12dc2e305ce0f0a12cc25914d6095413c800884b30024536825514c629bc1cb828d14ca298c508882504b2096a146c825036228446f28a3d0d42336c6148783066624a436c81f709f62a0a13cc9a9072e07fc6f28dcf1246299212dc9a911f6379453287910e29096651e8cd11846336a026cc7f009909562458a6514ce379451e861d194d00ce51d8e21194e095430c803284ab29941238a3b02be329c3108234849729bc2398a4c848318744c089a31b35085665c827d198231fc5328c6d0aaa25fa0ffca3d11f633d4226883b1b2500260048a7083af18b416d41d396d23692014c823005102be1558762814b368c16d409391be))) (q (q (ReplayFast.packedGroup 6 0x391c51881a30cde156c09285050fa6050409a841d02d6103c211816d086e1404030852d14aa14344a782fa828326c45388a670d2a1b4c19681ad0dc6219c52a413f94ce1a545f98ae70d9a174200fca63003e2994275871914da29c44c68b991772068c02b8a6314da29c400f8a650e322e644c684eb1772068c4d489230f2a016200fc283003d00ce4d484a50065007e5368a7114ce1a541098a6b027e157c5368a71003e29c4533869514da084c53582330abe130404f82a70282211c63b414180b20b441538df8803f299c5088695151a372c00f84c10bd21b2c04f8b3315e904fe02b8a6514c618246ee866f08f6299c34a8a11035a0e5c6e7816f124623144d786530c9a2652003ca6d000e29c44f8849f093213c434d8140800f29b45318233027e001a0a0ca7113e213c434c8bde800f2614538847b02c627c453386951422171c1968c370abe06b441d88390a0628c43678d8909be07b413b87c70f920b6c48c881d103e0d0c0a081430dc6218c003816884f320dc476424f8c3224aa119ca7114de23c4538823314de09a424c8a6314de04fc127426994763292127ca71046629b4537880114cd08ce5388a6f0466127c24c89170f3e1e6469d85b714d908ce1198a6f027e298a101c8f105fa080a119ca6f14e2299c5368a110466127c61b423394e229bc4788a6d14e2299c34a8a6314de058c2af86cf142206b44f888b9106e20e41198a7114da299c34a8a1114de27c445c8839106e298c1a5805700b21e544c281271af508ce23c86b11362098a102ca7113e20cb441b86b0827f0a0c09a815b027d080e0938e3083db31841cd89b114a907ae1368c1d046507761bb824f0605076617e861b0c2e140c6d88a74835b299c2a086d10dc5068e53588c9004d068647d82048333286c2f487290d95061e385802d142906063c88e1c81f72fac13e8a630ec230d46088c0f01f6168c639416f94ca13ac65e826882c723f4532414f8f22358a09fc5cf14c904de312879f12e504a64a28128823f2c5c672411b9bce2882080c6df16dd037e12385ee816f015c5d18008815b0c84281852481472b2c6a780f8808717140214031806229aa015c02b14e1026e4c68e54811723841cb819c810704045b2404d886e0dd41b640438c1e086a015c0490086022c01587910c461e9c6b187bf023629b2015c02b0092020c53782c30d2229b40158049010605340518901035a010c0458a6f10e2299c04d885705d6053c2218123030e11745318825141a0a3471186bd0aca013410585ff052a386c64e40a38056020c0a7804914de110c091809b030e05340d6808b0086298c4d38a6d11f629bc4128a0d040a227c0518e230bd62d6436384051c361cbc20381ed04da0bbc16d8203016e1b7204dc5770085022e51e80428107010c2bb8a6480cb1aa441c889c808700ac136804914de022c0918443048e052c02180831a5e35bc11e89cd05d20604533849f037634e447d82e5141e102441d88bf015a0192045c02b14ca020e6a086f10f22269c47d8082809329c4536808b013601245ae8a3d0f22138c51e80df016a1aa450040498116026c08f8049005629ac09b8a3d0f22091c0a5822f027e1e444d38974827f04fc4808a56827f2c144c78578826f04dc08f802b07ae299a09bc09b011628f4350835e823f022c5328576813729c4536808b14c6047c0248a6f026e10bc1d5809b136e299a04dcb5d104a28f46148bfd01362dec4ab8d55065104de531811f1192022c53284eb0e1a1e4451e858f16c20964309898d0ff604fc13d81dd07e606644be87d90fae13f208fca7114da29ac024811f005629bc0b18317081604da0b1ca6314de00ac024808b023e048c5358d3102c6022c2bb4163829e10bc0d183ab08e62d640f58e4507da0c041a88a7b09260e6413c4137933e1a4208fc08b0aee2992045ca7114da022c0158825023e35bc111849f1a71047e08f808b005609b453286f114ca2634531879104b22d8427588251192166409b815b14ce15740d887d70fb213640ec858904f621d41f9413794221e445328259100a263446484eb0a3a20942cc815b0aba26b43eb87d90df6076438f871709b229f40dd80c0823f3504015408b94e204dc5378a6b08e60124015840b093e022c6a0802a811715144d388fb14ca3204091814b048e341c6b68b9f023e0a5c14882d9056a022c61381e700be12ba09bca71005604dc6a0802a826f269c3c888fb0107058c02ecd6f14c9012653881370f22269c01588fb0092017451e8b5480bb34bc0b18a64809304dc3c889a70056298c533804900ba28f43d386230ba629b2024ca67026e012451e86a106be29b202ec8fb02c629941118d6f03761022024c02b199a299c09b88fb0f22269c5378cf902c6299463681231ade091c0a58223093e07146db8c4d034a06845368137134e23ec6408dd30056020c6658d8102de390c5378a6b08e63a54419889f1c222b6c02e804882c72bfc4c6821102ce157209bca6d14c600ac6a0816308ba37140158d41026e037c05a86a914010a3629c8c1482c70a344db8a6d093200ac6a0828d026e053c53386a114d634c4136837f05ba1dd2024cdd302de179c4068d971b02272465c81630056020c4fb89ff0b42379c024428d805635042bb8a6484f3053c136837f05ae08b209bc02b147a) (ReplayFast.packedGroup 6 0x127c0ff8a6c85c727d447d8bd915ee299c14181bb1c9629b2159cdbb1baa0b8c1e782b308190b9e6258dbb05c60b9c6f942e994e223ec5188a0711150ace17382e90ab239d45a442ad94ca261c117ca651712111416d422b855a0acc11740bf817e03fc11542f9801a2caa17bc6c91c5a321a174ce8f1c750b9e7468e3a85c73a544d542df88ee248463d40df8362037a119c8e9046502160428a70842328f410842d38e52157a0c5c18b14c901960328a7083ff07fc53842d18c3a34fa15bca37056d077624881dc859b209c53642cb8022392215fc54914510ade4d788a2852713cc628428d8fe2196a0ebc1d714d50a1630485cb18ca19a42af8d7c84fb1c2c6118a1480bb28e402e427b8b4a1442134ca6514d6261c4fd81d884b329c44f18a031115093e4c38b0c845f118c45988ae840b2dd4538410594e22844082850302f9080e4d883751432055c5b1803d0f221b5c40582f683fb29c44f889b1093e299c5088695195a171c19681ad14d620ec41b88390a060dd467581b5024e13e430887f515f21d9c4348aaf0d850766535853506a62b4423041c789b21cf20dfca6f14e220ec18b8437065a296423b8cdc82fb29c434a8e0e826735640a9802f072e099c099410594ca1c64082416994e228446b48141136229c434a8a111ad213c441b8839024e1eac4bc81fd02c704941d74151930e395a0a0c83b10662fc209fc66b0cde2222082c6151931017646f872a8017132c5384007801606c40034049820a2cea005ca6d00ba002c0248a7114ce002c02e8a630282002c003822f14e2002c0be8a6d14c6186c1428a6700ba076453783ab1422001c0dd89b50bd21a7c23e8151174a10bc1fa8501024a0c2c4738503027d05063c885b8827f2bbc7038aa4825328f450a411f8bc2286c4a089a711d22e92005ca6d0016127c02e84990285002e538805d001627d40038a6d104a04c203ec79104b1002e0058a6514e2122c0be89a714da001c0dd8bc514c6002c53284eb0f222634723805d084229c423d871914d601f45cc86091bba19bc09481bd037e047a094ca710a0a1e445b989b1035a21ac46f87d30281047e3b98a0d133e275412286ad0a06022a08dca71141a27c41278503167d03ee4d8879111b226ec51d8e410ac625ec1998d010eda05a43cb403589f216fa005c0070362071c7318dd302fa20346cb8cf91b0233345f589c900ba299c36a800b0a2e27fc2d08a7114da284400381bb14c611ec3c881631c2206b45b980351ade31fc13e87771aea332c1de811b107a03ec0ac805d14da001c0dd811f0d9e09cc2cc411f82b201740be8a6d14ce29ac00381bb14e228440d689b114aa275416a82d71bf103ee74a848b18da155460080fb0cea050c47d877315ce179c5188ddb023e332462589ab079e10344d28e8d1a4e39a40948391102604fc5a6894d128e0e8c1d3413f91f6299c508877315ce1e445b989b114aa0b6c46b813f0e4e17420b1ca711066317c51d81630ace2ad20f6c78f0ea5071e538805d13e2299c536832d1072080c5388a6d00ba27c4533832d107205f43c88a11000e06ec0ac8205035a13e410b86cf038e063a0bec0070362299c0be81ed00b906661668198846f13ac38c898d0c1219120f6ccad14d905f60f6817d00ba127c536814394e223ec0a141ed94d6001c53681ed00b20b4416587f683db36d402e4199885e0eac5e4417d893205f4167805914d505f65368db500b904ce478826880bb017453640b794e205f408a405d805604cc0158007037606c45388a67142201744198186812329c405b889c80bb001c0d88a6714e200ac04880091a8208dc245805c8123001c53881b114ce284401581bb11e2024424f8499113a20dc41c811481230e5c0db81b916a229c402c859d012229aa0c3ca71147623c444e409193de04c2024ca710d2e28f45318a6b13ea14d40488d83104a13c46098333184621945514007809229c40038a3d19d1054630d8a65094a140c384869707a606640c38e3308fa054453a41878ac21d6423e815197ba1d92024ca71000e28f453681ed02a2001c0248a63030e26dc0a8418794ce393c0c38a6a82a329b4531800703da01245328a710c3630245328a6314e2001c34b860509d61c2c2b088390a4e1c9435b85950e5a2344462815113ce280c59f4279927e2af2122c499045908ce4c28b18842729c450688eb13de20942d641ed94da001c099ca71141a23ac17e8a3d00ca125a003c133000e29941ed8a70816f2ca4291400782662994003802b14c60f3453581ed093202da0f6ca710266122c53241a394d627bc42040ad815a0b1a099c2470266056424c82348267001c015898502660a0c0fb84ba826729c4003802b14da09e453381a3093e045441c81328347299c11185e9135226144758d3f0abe35ec0508c63048905f65388a6706422efc0be85368267261453888f1122e1e64099416f91e21e447188917093e34fa003c0071b6a29b20b4c7b70aa5058e53883331905001e00388fb14e1001e0038499093e29b40a1ca71194e186430f8a4e803f09ac6b8864b18ed001e00f800714e2298c23d8791136229b45b981430506007c3c88a6d16e626c45388a6308f6299c34a8a110abe1b3c0d68a0915e20b6c46b8b11027d050e532807d0e3213ac2458609131a12345cc8ddd057a)) (q (ReplayFast.packedGroup 6 0x29b4538820314ce29b45388a651b6a078a101ca6b07a21d2a0f1c8fb0c1215dc04d81e3026908063d487a312da25a4669419d906606720ffc8e111b230ea0fec8e11a05072e5328b8b03962e4204ac65700f6267c04a41eb81b2034a0f2ca71117212040cec83b161d02ee3b98a0d136a1ab4281819c812b12640bf8b0f1a660be441d831511c229b427f855109f6027c04a86570175078e0b5816d09322d2c03d899e83b3236454341cf8a821b020e5c2731b4107164c18df0837b1fcc14641b59b6e34b4558418194de10bc091870316b105f624f81bb0df2249a0b4ca65049a072c0ed8df8827711e439c8ab109ee04ea089ca67143629940b4811311b905a60588253031e22ea0b1ce3914c905463938574826717a450888d9022226d43b982cd191a11f4099411394ce1b442a081ad066a044a0a0c63105bd04ae5388a1102f902ee05d8c54813b29b4412809c820b29b46da812b0bd229b450d802f000e12640a88a7111f604140a08c8f02fa092a0a8ca6b025632b4536412b82a204aa06fc02f02b2037a0a8cdb514d904ae5338a6d005e001c24c812b14e20b2c03981410d2e002a095ca7114da29ac1e88a6b14e227d4536882502c6020c003802f0586298c0a887190ee628346568b3f151e0ba44d38a67037625bc4ad896d145609ac3a6812b06a6022c4b24163893200ba0a8ca6514d629c44fa808394da29c4506802f0d12020a09cca71147604e209ec24702b208d209cca7118b6283c47589870c1226a44ef8cfb0f5a20fc0c3411f94e23034605411b8c721962041ca7106b623ec45c404f85a22cf2021c2f7198500be0178795009e00ac00382b90012269c5368a7102722e141118a651c321c6c0ad8210805f010c5368083005e1dcc027802b11d2286c5738d610f72342448786191765020e51d8a70808729c40418a6d005e013c015811b0086261c50788e914c620944f785d91b5e2e3c352813d072e01644b2811f19fa18ea041ca6b14da013c015811b130e020c32e80588107001c017804f0056010c4c38009134e1fb40a8849f038a020c3d486a51401054616583591cb1047e531882d009e00ac3aa8131130e00bc4d486090bd22e241428663189209cc169811e827b013c01588e9001233f431d411f89b223ca08dca6d023629ac532804f023e013c015849f0301047e0038059059600240a68470823729940178a0f009e00ac474800714c620944f785d9048e36bc0988d6f046a0c1c54c80090c4221cc1cb8965023e19fa017c11b005e013c407802a805f2994533804f023629b4017802b0f4a04e4697411b8236299c027864b14e200ac09e8987000e00bc3f681b10cba0b2c0f5413d805e299c027802b14ca34bc421413994e228f44748a0d00ca269c3118b030f4e138c2818bb31236080208dc04f005629ac5388a6311921d5c4f786290272046c532413994ce00bc535804f005634bc1098a6c8237269c471845d0ef900be0178cf114e100be4d4804f0012299c01588e9000e046c52f8a6514da04e45388dc7005d04e6027802b1b7a187c30c8a6314d610fc1ff85290cf229c208dc04f023600ac40789870cba1e54004805914e2013c533811b0056203c4c3865d001229b430487950362298c535882513de1d5409c804f0056261c32e81b1050504e6135868b07061364416873d039e0b6a099c0371275046e533804f14ca046c004802b000e29c4099411b809e046c5358a6d00562c6c4ed411b94ca299c08d849f1bc9046e532804f14ce001c004802f14da013c01589db14d500be017801f072e005c133404f94e229b402788fb141a1a5c51e8065044e28f43c884e2809f013c6da8a6c809f058c5368a7111f6013c5328bb70236127c198883916c9046e09e816314da013c082c00706ea37643b98a6314e223ec5328bb7020a29bc50d8dbf15ce078c1fa811b19d6275418c83170f2a0b1457b85b114b20f2a08dca7111f6298c5328bb7020a29bc50d8773134e1c6408d8319195618e40ce8150823729c447d8dbf000e0dd41b181b508d616c427c850315ee120c0f283ae809f29b40b18a7111f604f400381d9009e127c0f1404f800e04f40b18a6d03b2110c14c8a7111f6286c1ba8773009e33ac4ea8319058a05f40df8d86809f29b409e800706ea37643b989a702c60764221829914e21a5447d8a1b023617a46df8ae7035a05a41fa81bd078e080c6018795058a11ac1758adf027213e414082db166e16fc1698837009e1a3457b41e382d236fa0ecca7111f6286c003837514de1cfc0be849f06320b2c0ec8c39037b001c1ba849f1bb235bc0fe41518c120d4c4c6408391d2020c0a8416382c629c44d487911245058e0b18db514d9058e5328a67027a001c5368a7111f6046c15c8059040e127c18c8330823729c447d89a9027a001c08d849f066220dc41c81270f561f0c0b1411b800e0b2c1418c39037606f444d82dd0236080c53741638bca1a64278816308b1077e5388a0d11f621e43ae41d9858a0d8a09fca6f1cc217ec173413d94d629b40ff8a7111f6392c34d8032825729ac41289f514c61c64304853510ba2d1c416843d04d2076443d887f027e263c57e812b05b60b8c2ef86e70c02078c0ef8953078104ae53184e5025604f413d42e394c61c642e486331a160b6a0ffca7114ca29ac4fa88fb05c6) (ReplayFast.packedGroup 6 0xba0d9c02b14da283408281ff001200bc42d8090803f29b40d981b114ce17a4538813b0376007c535808d10b2299411988eb114e0de405489b504f22e92119c1bb14e229ac05b88fb1a721e44113883918e906ce538801f14d60234016885914ca091c5638a6f14da06cc119847706f20cf40548284846729c4475868909e106ce538885914ca00b45358ac714de0a02054c33d015206ca00fc01f14d5083612f8a70816f02340168a65048e29bc698847301f6341c71f401f86320234016885914ca091c536823314da26a418c885914ca324c474820d134223b44258dab0f3e192418a801f016d08ce537883103761aca106c85914ca0c64536815911d208344768ded14e2002c1f78232850b32140d442818f22245a12fc1bb0362097c048427d94da150409d84b484f7278c53842699a7229c2133ca71037606c435e825f8286299a101c24914d6080c2e140f5872603d2129c825107629ac0468473067e1ff46428c9a81d3117c58a84b511c203a2126c83314e10906419833a846f10b403a420582760812111ca6d0be212aa107c6a10276148a103c249096d081619085228407023407d41ff834e216453241fd94da28343b988cd0b9a23841224095812a242c1c18e4c83f7056c302823483c7003400a8dfe83bf041400441d788be07f20e5c02d1a6e31da0e0c20f0202299a0dfca9b14dd06b61ce8b80834b2cec0838d5305b625541da40e9813e15042d580e881771ca45c880bb1629067e5368003172231a20cec0470b0e03420c5c0470b0e242a024ca6d08be2c5425a88e116221504430804882ef05dc1b241858b0e1f1203dc10300f505a653881430309009e124802682c729c44f78c0d19b101de016810480e301c403b4143942229b209dca1114d904ae3fb8c3d056904a63048621176a299208cc8bd125d00fe01f81a50315044e0168a6b0ffa2b1c14887f6821329ac14887fc81fb00b40db81c080ef01dc0f340fb836e2872067c6051b4502ee5088a6c8163224c44a8676812b021c07780cc811309cc394874c80570414015404b94da04140158a5312661dc45348a6314ca1c34025407b94d629b44108a63116e041401580598212042c0eb404b94ca29b4531804b126619a43b880fc809714fc536403389320162016c01b0932127c0a18a6c804f263c4c681da803700b4536801b072e1e7c6e781df14d5006e53680b10066299c5388695005a009c1268533195a2eb41028a6b13e20de4537807b0c3a28f45fe872904fa2b7448389090ae20a9c0258acd062e00d4007801b1af2359c4c789a90ab901ee013803314ce32b4535802d06f236d45668315062e22840db8034809728f430e89ed04820adc62382a508c622c201ac379159a0c5c50b403394da29c401685330e961a5c005402d94da00cc30e89b114e228f4013850b14de12f43c88095049a32b453583790592022404a8cad14d6009c01980b114e2142c537802d02521c2c00d8159049a18744d88a3d097a1ca434a8a7900960de45088791075615b43188ac90ad60f1c41d8837107206744cf8ceb006a01ec6f540898b72100c6bc8473011100ce53880950d2a009c12680330c42063c0bf86190c3e1e4453681f316e6140c36782db042e1d9c32a8c63024e0ccc3a38924806702540198a6b195a29b2021c19b027500ce1bc879114e2025434a89b1004e29b450880430066248c2ae898f0e9606b43678af119d60c5c18a8c7702d100d64d8803503f500ce021837914da00cc537879101622dcc04a8a7114221a544d88027049a05645fb842f15ba06b436783ab00da2bc423c82db0bea13e43f589d503fe2c8400282d7107606fc1928449086e0a7c5d480cf05da046450582c70afe1a4a021c37914da00cc7318a6f101a365c0588c010d920d144ff8c7f008602546568dd314e228446f3879119f21a5436a89b1004e093413987310e4e2be40c78b93191e054c0ab8c1b1246157421b8c6d130226246758ddf110e339c07d8e11107a1d2c6668e2b035a332c52a8b4d13ae35dc59a8b3101762b7a07dc791136228ec41980fb080611d47294033812a29c450887910d2a009c2e388f1006638c409581ad172620ec2818ceb195d025653381b1012902ee4c48e63101a29c46cb8a850a0e2dfc5968def04be0acc61288fb090a384204aca6714e2009c1268bed0bde0564678406d8f2226c40fd82168067142c01986211a4500ce47889b10a1634d438940278162299401380bb0cd200cc30481cb04a62e440c7809505e217744c68237008e1e4403689b114e215740b68a6d14e2323c6568a6b06f2256421b819f085102560138a650cd200cc04a8a70817729c40588a65004e299c30489a90e7629b447d84a509f2293c51e874a812b182412984cf144629aa013c09514ca29b401380bb195a29aa05dc98d135218241bc80bb1b6a29b205dca7111f6363c3c88976806729944c68ae4804f29c4536809514ca36d44c68163004e1e445368db5012a0de45668315062e299429988fb066228f44d48a6712463064124817e804f29ac01389f5070614ac6c78032812b29b43b980b1136229943048a711b6a129447d8a0d03c617a46568ae702a229ac1018cff131a15dc04d80bb145628c44ea88d70846174404a8112840729b43ca87a90c7227546fa41e383c606c453341e394ce)))) (q (q (q (ReplayFast.packedGroup 6 0x29ac3a880c902e605c40588a6b0ea228c45158c93192219ec3408477138a27946138c2f0e6a034440c8185193d02c609d80b102e904ee28f882514d903260338677008a29ac3a880a1005a29c400f8a3d165e28c4515885914ca31cc0438c93192219ec3408249093e018c69181bb14ce04ec0548a6f02460324538882514d9032659f80c108ee30bc39a8c271032327c0ce87c4815329c44f781ef1171019e53880a110b2299400f849f00ce11dc0548a6f147a0324535875702fa324c648867b14e2007c5158a310d0203245358855015229bc3ab806708ee028442c8a65049205cc0f7851e82fb018c69181bb03c903260548a6f0192019c23b81888193216453289b714ce007c42c8a6502b2028424f80c9074a1bcc0be8a71027617a40cd40c9816629c4050801f093e06c40db81b9133e03240d8801f01422164532817d02b202a4537806708ee29ac3ab81e481932c3c41d81ce815302a45368c9110b22994538801f147a028424f83a502e6092411c8c930cf628ac033847314d61a04518885508de11a423b81ab035e2d345b3802d04a600c4609808f01920dcc1388a7a815329c4033847314d611dc0dd81b114ce04ec0548b3e80cf0bbc0858a7110b229945b380a1049200b40338a6f0246065c537885914ca0284124802d02b211040c083b110ae1fdc69b4197832e02345638d2903ce06ec53381c114da04ec6ad4197969e0bbc0338a6f10b229940918a71003e127c51e823303e2324c648867b14e2007c5158a6b0d0228c442a8a3d10b229940338a6f02460bbc0d480a1049200b424f829f051607340e589c7137e279410f85fd0e6a166442f8273032d08ce5368233192629c400f8b2f147a216453281230142127c0068011043e17f40138d1b0b32299c0dd82730276066c323864d0f2225da119c1cb0c6a08cc0d88282846729c41648a668397028442c8a65003e127c69087f7039507c65388a6b104a29b2054ca71104a29b2033ca711926324433d8681003e02a40338a6b145628c442a8a71003e29ac3ab80a110b22994124849f192207c4538801f165e21645328757130a182c0508249005a06c40f485c11afd07c6533813b03de2cfc28f81731b91073653581cd0a3e35fc39a817303d2348c0dd80c114cd07be4128a6c83cb29c40508249003e127c533813b031e065c4148a6c80cf02a4050885914ca03f40c4801f01422164532817d02b229c424f8967147a019a0e7c85914ca056405082490166007c24f8a67031e29c409d817d1a6623845a040679a6a019c533899f027607920c4ca71003e261459781890c4238c20c4ca71003e2cbc51e80a110b2299424f8c9300c6348c2cc81bb14ce09cc09d819b03ca191c3268d0481530bbc0d48a71014221645328c93192219ec340801f093e271414e89ef195229ac07e8379015210dc536821f147a28c4691854d04fa299a0bac897185d02ce5388a3b003d026e4c6809b0c4e1342022c04514d9019e050801f093e078a031c49f147a3282022c0a1003e127c5388a3d008a06dc5fa8188808b007c5388a3d01420df4124802d093e324c6488045003e073c5388a3d01420df424f8063170a2d2c1b2821f0b32038c2254063803e073c5388a3d0142092424f8ca104722164532830702ae300c21b884701c22a82022ca6b0466018c5c28c0301022164532804502e2034c0f880671bca14ec1ce8a6680c729ac11981cf14e2209400f8a3d146228ac050837d049200b424f8c9319220e141b28063043e209464881310fee029c04b817510b22992031c239016621645b38b4d0cf619f45328171048e21645328c93192206bc24f8477138e26fc4f2826100c607bc617853b05e6350c63e42479826023c01889b282eb05d4194423394e2209400f8a3d0142092424f8235026221643e6421f82ae06220e7c01f147629c2050c0a110b229920d3ca6b13de1d52050c02f003e259c00f849f01be0282066ca3b14e1028600f849f034e00bc4d48159048e00ac5368a6714e225bc6e4818f0141007e00f81cf019a29b20e7ca6d13b600aa0d9c26717ca222a066c21f14e2007c4128b67169a117c42c8a65046629bc091802d048e2c2c140821f003e2324465885914ca091c0d9808700ce03320d9c21f003e231c6498c910d0219ec53888c10a0a20940d9885914ca2d9c0d4853b000a07040e788fb14e1073e44589e50e6a26bc0e7884a850309e46bf84771a7224a213cc84503ce097e23b8130839f191c32481f7039d087e538801f104a2a3c42c8a6514e206cc00f8247043e1f343108ca6843f11dc42c8a65046629bc0918a71036600b400f8247169e324c13c828110b229941198a6f0246091c13c81db14e2007c23b825f16ce2d3422f802d169e0a7c36d808f0c1a079c0dd81b104ce1fdc533890913820a2c10f81a9157a1b8c2a18d890316370a140c3c30782240456c826700c626a46538a0d125a191c49b427990b22994648817514e2007c41281b3048e09e43cf87990d6623ec6788a0d06422bcc1358a6684f3263c47d86ba84bf29c400f882510b229941198a6f005a34e45634233836629c44d88bd0839f073c53341b3803e06cc13388fb14e107fe47d8a708367216453281b302b212646f681ff082a299a0ffca7111f605a20d9c01f0b8229c200fca71003e216453281b30d12) (ReplayFast.packedGroup 6 0xc3c889b1059229bc0a185dd024e0bfc4c7819107ea32545d2400388f2016c4c7809509b61ce43e780850006050202dc02b14de0ca42f9819102620fc454c844904ca09c41c0874880a71e444d8833d0286182417d81a50bba2e44334866109f61fcc3f780e480630024015874b049200b41cb8a6f062a29b404b8099014e000449885e90106048c4d4835104be049c0d1884f019a366406280c304f200c41a885e9005609241cb8a6f028609cc169818f0b6a2a540e1805300be2a940f289348063016c59e80eb0136030c01680e701d608a404f80c705d211dc10c80308137027c0bf408394ca18245328009005617a418a8a6b01320e5c4b281431262026c532800900560c545358099072e25945378097014e00044988083054a0b14275810f037a162c2c1857d0bd21d2c124802d14da29ac0a1817d0cd219b43158d4908be086c6cc82f9018a1d445448541015a105c05a8101108a06ec0cd86511b1229720dec5e906ae00ac124818f074204942078320821f002453284eb062a29ac04182c5054a11dc537802b01320e5c4b2874b049200b45368143012e029c498810f02fa35246a28d99018a06f44c78a5103d2079c0dd8c7d17121f9c13b41bd8642049415e409b935205440d1817d037a050c64a8cb5049209cc39882390376057c0608d450135049e0938621031e0c1a0d1c9a90bd20924330866309f609cc2da82390186057c6cc410f8c7a190c4c781250641020e5368931062a002453285e9010619a43368030810700ac124835702620222004c31514d629b404c80011262337c004831514d6337c53689310346043a004ca63005e04140d381f1171e35040dd82e70106002453285e9072e181c26e8965105a2e24603831f06ad068e0a18341167e06ec253410f862a29ac66f814314da0264000893106820ea40668b3f010a06ec1248239021e0df46a28365067a1ea4657410f94da24c418a8a6b19be0d041248143167e06ec11c8273000202141d480cd01321e7c08788cb06ca366419e8cae821f1e7c4c28a6b0eae187c66f8143167e0a6414e83a904c2094c67981a304fe043c43d887f0bba19cc332425f86f6097c31b438788860ca20bfc249194205fc0dd84c086cb23844528364870b30646f6437b82b20e92016c02d020901160228a70841308245384377808a29c20f2ca7103ca00ac51e849f0e9507960f7815903c9073e0e78a70835f06bc53841fd83fa29c20d6c1ad14e1019e0338a70834f069c538420f841e29c205dc0bb14e106fe0df8a70840b0814538406380c629c20a1c14314e10b261648a70813b02745384373991e29c21b8ccf114e106860d08a708347068c53840ad815a29c20a7c14f14e1028e0518a708423084453841f383e629c205fc0bf14e1045e08b8a70822b0454538415f82be29c21b5ccab14e10da651e8a7086bf390453842fd85fa29c21adc4ad14e10d567128a7086a71794538435191f629c21a7cadd14e10d366218a70869718bc53843478d1229c21a2c85b14e10d0e1ed8a70847708ec53843418bb229c219fcbdf14e10cf61ce8a7086771eec5384337986629c2088c11114e10cd66538a708437086c5384333903629c2198c74514e10cb65ae8a70865711745384329865229c2192cb2314e10c8e2bb8a708643100453843198dca29c2188c50b14e10c3662d8a708617165c538430999a229c2183cc6314e10c0e60d8a7086032fcc53842ff8aba29c217dc48b14e10be636d8a7085ef17b453842f38a6e29c2174c51514e10b9e1908a7085c720dc53842df890e29c2168c90314e10b365978a70858b279453842b9938629c215bc82f14e10a9e41c8a70854b27ac538429f939e29c214ec6a314e10a663528a7085231aa4538428d91d629c2145c8f114e10a164f48a70850723e45384281945e29c213eca3514e109865158a7084a728c45384247961229c2120ca3314e108de5168a7084672414538421f8d4e29c2104ccc514ce28f447d81f1141a209410a8e2304110116022821f001629b210fc6a70d522aaa0f8ca6d042600aa0f7c02b005a29bc0dc8d3683cb29bc0918a67028617a44d481570c4223ec52c8a6d03ca263c72a41e594de0f241fa8ba481df29bc145863480eb03bc078807483af00bc31086091551073e4f78a3d11e227820e6c99909da06ae4cc81aa839736cc0e0ca670bba2e520d7ca6d0286075c58a41ab89d2153a0d4c2d7100d06060158a6504ae0602025c02b11d6298c70b86a90095065e51d89de80831e14020417383b229b2099c1730dee05cc0dd8ded032e299c53882490e9a09cc0ad8499094e22a40588a6514da2e44099419d97fe0c3443b419782e61bdc63341898a7229c20b9c17314e22834536418581e230fa0bec66d0cd212220baccbb14e105ce53888a9115a23ec44e404194de010455b823682e3057401c85bd175d04ee35081430d7d03260ae8bae816729c4520824114e102c65368a710d122f12055ca6f085e048c0558b58814329c44788168807f00fc5324067904a29b2022c82514d9007e42c8a6500ce31cc53880a10492007c24f8a3d008a0de40588315062e31dc4a480391a2502c600f849f01422d340598067008a29b41bc8b6715422b3447089b110d5011602280a1005a29c400f8a3114562164532806718e6021c33b82491922)) (q (ReplayFast.packedGroup 6 0x29dc11c827314da198c59e8ca3091208845d2400380062384018802f0036331464a8267093e06ec0a185e9135202a417d879114ca019c59f847714da0cf41b98ba515e207941128b1c800700bc00d8cc5192a099c1298261093e06ec12481430bd202a417d879114de299409180030296135458e8195055603ea001c9a90bd2006c6628143192a099c24f80cd005e0bec0db81bb037202a4537800914ca019c59f87910492000c64a801b04ce127c0a181bb005e02a417d81b1065626a42f48a6f14ca048c124802717aa049c5364003856a01bc001807f05ea0ca40c78621060500265328123005e00fc3c881b9036206ec124801b06c203a400487f718ee064c5e08027031e13ec0e08042807f2e140a340318036325413380cd005e127c0dc81b716a20e5c1b080490fee04a464a801b04ce033401781b9036e2d4424f836100921fdc4d48bcb0062299200fc01f14cd002e536807700e22994537812300ce020c56a802b007e102c12b8c95151e002c233820910f211dc0c480ed019207bc0778b70810700ac53282570296020c24f8b5e810700ac532814b040e01c4033826880e329ac056801a80a31e3c2a94035805e127c253401b8036299417d401f8e52096a00dc051093e00d40178a6b019a2b545878aa1159e20346cb801b011a1e541bc8cb90492007c7088cf9059a374c5e7874b1ad631fc5338ccd14da379c17d8dbf16e611446368ad3062633dc5628d7700e230946f78b2d16fe36041258b8502de29c2038ca6b005e0144066837915aa092424f801b011a35ac01a8b0f15422b3c3ca8bcf14da2dcc2288de71ba633e43a58ccd197231fc1ca8a6715a60944665801f05f631b41898cf7158a35dc59a8b31057e339c7088cc907ba04fc061811302461ff473183bf010501460288a6f05161e44447405180a200bc01a811280a300bc0288a6f0246009c0a7405185161e44447403594d6014401a81bb00e203cc5338299053a0cfa079ca6b00a200d40dd807105162614079813703121bd417b40f394d600bc39b815302ae10da038c02f093e2b540318bf502ae10da01aca6b00a229b418a8317006a24c4533802f036231dc03186b2806b00bc49882570286026c0488b3f030e127c23b80fd062e0c5421b8c7705ba17f42cc8273042200d4536814305161e4417e8e311362049c30c865503e6072a028ca6f005e29ac0168249158e02340918473037601440d881b703ce299c0a18379062a077421b8a6d18ee00e405b80f3093e2b54066859904e601c454080350f2211240028c7d16e60b6a079c02f14d600b45378ac7126209a2038c249005a048c046847303ce01c410e818d087603ca087c64113fa247c477410d821a0c8c532410d8f4a2914058861d0675042e10581e6820f29940ac8aa88197177c4a088e9174902760158773171e0434087810d021600bc04e8165136a041c0ad8ca308ce1dcc27c873b0195043e087817b05bd043e085802b005e02740b289b503be041c0ad8ca308ce043c085802b136a2e3c6518467051a1dcc0f0893b128200da087c2c7168a1fa46eb8230821b042c003802f005602740b281df057626d4083815b1946337c53188e111b21fcc71782450e76232c33f410b805600bc04e8165020e298c0ad81590e7a276c4da8d4b093e2e3c0dd827309b10276083802b13b6127c5c781bb042602745d081350306299a04ec02b1946337c017800714c6042c04e88e111b238bc46583750cfd0276085845f0ee60272085c02b051a250423387730bbe269c49d41078056276c24f802f04262e3c0dd813d14c90416474812e8207041c086822281f72a4c0da800681db019c01681b281d70abc158822a8037006c08240e9916a16ca073c10b020e04344708aa681cb32540cb8a7081a700b409540c984922df202cc10300b1031e1248d12818b00b410140c3856604fa05bc24901a502b605b802a814f0b5c06440a194ce04ec538409b95aa028204cc02d01f5025e0a18cda812b08cc5e9408585a2089a041c24903b501f656a8a7280eb06e4472405f8372239202dc02d12510126024849914da012424f893100021acc14c811480a703a45364049934e002600489311c4d00260018009005635045e78ba114ca059c018c791131a0bfa001c009005629bc0188a65062a29ac001833d14da025c053800112620b244d8879116e6095c0248477065218dc552898f07ea0bfc3ea81f70bba049a024c9b102862cfc04281bb04c6187c27c82d31779010619e82db0ea206ba018c0090056050c18a8a6b14da025c04c80a7000224c40bc803106fa01245358a6d0c1226c4164802b02860bc42ee8b910cd2054433082730e6213ec27c8249010a0bec5378387054a11dc0158a6d085a01041908075024a03b4197809f038901260ec817680630c545358a6d0c12000c0bc89b1059200240158a6f0286025c04c80a7000224c417d898d0f22012417885dd0f022e4433481510cc209cc39884f9049208e42cc82e7010a103c06082a503220c8428383f1039201f42278ab08007000c4988e26800700c4004802b049229bc5368097014e0b244d8800306fa35143c281850f4a04b431881d70322263c17f400394da0b2418a8a6b067a00c4004802b0e9609241cb8a6f012e026405380170002005449888610f22014c53281230332) (ReplayFast.packedGroup 6 0x12645368a6b04920134032800714da006c24c8a6b06f2023401f824914ce38541078a6f08ee026419c802f06a90196009823502da10dc02d813306be11fc06e80d51776211c4cf405b80361264535802b00b50136003801b093229ac1bc803f0492299c3a6823f021a38540b6816b005629bc15a829704dd00f601e8ad5000e127c00d82490026013411a405b800e023421b82b51542038402f404d893e0334003801b02da29ac2118b4a807b001c0dc81b70376127c5368a6b011a006c01f824914ce050c02682dd02da063c066805706f2267c342803d02e22d04532805b05fa0c34163854316ae382a02dc00714d600fc533814314de0a5c3b9819c809b006c24f8a6b0fee0334015403b800e29ac1c4808d0036092402d810d009a27cc01d81eb01710136003801b00b6043400982c3093229ac062804d00ca29ba009c0070026005c0db838480cb001c08680b114ca299c186813314da0b0c01f88e106ba0b041fc82fd058e0bac1b583b70692292c3fb838480b7001c00d8a6b05861264165822d06b2306402d80c512920c44537405b800e29ac1c4808d003609244f9803b0b79016600385bb1a3d013e003803f049208f42cc849f0419010e24a82710b3100fe01f806714d500fe01f8067003500fe0038499011a0de4498803f11a60d9c0d4802b0fee29b415382e30086012c5f3838501c201d2025ca7514ce0bb42f1899f0142027c03a4043893211fc25180d7108e306201fc24d14d900f624f8364803f299c39484b902861b142a1801e807318145338781021a126401bc0070666050c61d89b1067a039c052402f800e0de4590836f13a900ae0038011002e0b545a5402194ca05640c0401d8042007453782950259001e017802b14da298c01b8d4103be012c1a28a65000e00f401c8007006e00bc6a081df0096299401580730272299a01cca6b034e01ec4ed8b8f007222ac456805b130e08ba01ec037005e35040ef804b0c12299201cc02b14da276c455874e800f00dc0178d4103be29b400382c3005600cc53589db12de00bc00382c3006e35040ef8033009629b453183450056069c24c8d8f0706016401c802f000e0b0c01b8d4103be00cc535804b14da298c1a2802b034e2e3c0dd84991b1e0e0c02c8a6509b209cc1358a67009e0ab201cc73d055900de0178007058607c45358375006e00e424f8cc706c500e6015828d14da119c0178a6300ca024c01c824d016215a4059809502221e8412c8a65050a0cc4075870d0c0a246c2ad810e807307c45358037000e0dd401782c309320d8a01bc9b5006e077c0258a6500560d6c015828d14da119c56a8065007900de0f88a6b0072001c0158a6d006e053401f8105086d00fe01781f114d60c5418b893100560a340038369029a05a41db814914cd00de01781f114d60c5c18a8161007226d4536877300560a3423389310b5a298c5328e170e1a181401b893b0bd2193c5338c0709de2a4412783b8806f29945368467005626d40658773050a09ec4878915006e3444320403980560a34536802f000e02743b98337007229ac2f58a670c9601e418a8077007e010c0a684190291010e536802b051a1dcc04e8a6b0072299c039806f00f200fc03b81bb066e17ac01781df008610dc20c815480ff0bf453a407994da0274535802f000e0b0c03c837509320d8a03cca6d013a29ac3b9802b0072299c039806f052226d41468467049a0444489834c80ef00ac5368467051a1dcc499809d14d600e4533807300de091c41a8915121e0a144988093127a26d40658a6314ca385c302803713160cba01fca6d013a29ac4988773005600e4533807300de00bc00382c308ce037c0fe803e80e7001c1ba802f0586350424c81df00e60c54644406f94da119c015828d0ee624cc1a98ad508ca28040328085121e1ea46b24043805e010c003405b8376299401784990056298c14982e714ce09ac07c81c680970e5c015802f14da0d1c0588b8f04aa29aa021c15d1b0900fe10f804b14e100f608d8a708073111c538403599fe29c2018c039007a001a013c21314de000c532842f1946119c57d812303e2095c01380ab02b201e2013c087021500263c882168007000c533802703620022013c249005d00261b8800314ce002419a849f17d900260018a67005e188439b4003805e006c6628003049200b40a185e91352009c24f826104a600d453b823904e6198c59e8009053a086c092806701822cfc605847714de010c18781e91aa229940fa808f0ab6327c0e94009803633140018027006a00bc24f8a77049208e41398b3d135217a4331825304c200240a18c95006200fc05a82b7023e030459f84770086299438a855b1b9e1d2c1798e0103a500fe0188003003633140178249004e127c11c827314ee00d40318143192a26a46c484130e2a29bc5328067167e11dc01f404394de09cc00d8cc5006a00bc031803f80b607940fa834e8063006c6628003004e00d4017849f14ee092411c827315c20a6453684f907fd009e00d8143192a26a435e884b053a0a6430f83ff14d900264d48c95003633140018009005e09240a1801b006a212c35e86090c42186414c8a65047a0cfc6c4819514de38f44dc40098286002424f8bdb10960a7414c861f07fe29b2004c8e1000600bc00d8cc50492050c64a85e91352))) (q (q (ReplayFast.packedGroup 6 0x11dc00782b900420bac0dc8081011207ec0f4833d172204942628bdd0021008600780090042299c15a8049019a090a012c03f14ce050c59f4005800e000401f824914ce050c5378cdf0eae26640d583cd17c2153c02384e11446034428f801906320c9422481cd000a0a7c70982db028a172c37182251131008600381b702d6018a007c00f14ce00040068299053a2f7401a40118932299c1cb82cf01d20692007c00114ce050c0ff86bc801b001c24c803f005a0924533814314ca05641a3818f001e29941a3803f14ce050c0068cdf167d00360038a6f0d6a011c5328499068e001c53385e914da09240ac818f13620cac3c8895b024e0032007c0910a461af453784771202048c010895d0601003655681ac801300040088009001a043400780d90171003e24c8007001a0024224800f000100460038055014e35041bb8a64801f001c012810d02da092411a81bb14ce063c3c788b505ae04cc05888d514ca011c00780110f1e1f6c066830a802326343e4400f8f1e299c0a1898d156226c440481c102e5003600380090892009400280f701e205b4008800f001a000401f824914ce126416b8077031e00bc00480d901722b540038009093205b412480d9017213ec533818f001a004403b8001007e050c0488a6f1362110406781c100a500be05388d514ca011c05e868514da0cf447080dd171202e407c898d0f0200bc05d847915da1442012c00702da27cc06d80d9004a043424c8c3a804b001c12480430b321d34027849f091e29bc1fd842d052a0192004c00914d9006666f803f14ce0f8407f82048013001c0b68011001a09245338009093201dc1cb818f00dd0026008800d14ce01dc0008019000e12640b68a670492063c0a18b57067a00fc25a887d05b613dc004401985ae001c5338543004a05b400882dd001a000424c807700320b74533800d002201dc01f8143019a05d200cc033006229bc220801913e600e461d80e30b310066003816d09320b745338249031e00042a1800d002201dc0188a6f1362110400c800f131a25bc017403394ce0034008807705ba00fc0a18174806300fc533814319be058c14188b8805f001c24c8a6700020cf401f824902862da46d18aa705b6238401780050ea203a4544854f03160b62012c05504da1dcc02f4001800e00fc1248a67028629ac00d808d007a11245368001023224bc4ce858d0afe126402b802b00622994012800714da0924535808d007a11240008119125e26742c6857f0062299400d84990056164453382fd00960a6403b800d0065012e0038a6d14d6006c124808d007a1124000811909320bf4497899d0b1a15fc0188a650056164401f8a6718ba00cc16e830d058d0096537809900763174025800d05ba05b435581a9004a0b64177804d1a8209b402f8d1700fa0b1a026c00714da1264124808d14de026401780730099012e003801b14d61264124808d013200bc239802b007e299c0a187f701a62d2c21b805b188a1d343b6804a80bf00fc53381430e4500ee003801b14d61264015824914ce06ec25c80770e9a003402d4033800e12641248a670fee07ec26b830d058d00c60038a6b00361264015803f005a299c0ac83470062317469087f706fe2b1c02d8a6f05da01fa00fc007049206dc0b582348003001c0198a6d007a112401d8a6b011a006c5338379093211fc05b81330162011c53283f9003e0004024810914de266408b807103d9007e003803d089229ac0468379016e011c00d8033021a004c23f8499003e00ec533805f001a01dc003849914ce09240b6818f016229940998a6d007e299c0a1878f11b20d7c11b8241131a2d043e480af08f1017e0038379011a0ad421b8be700be03841b640718d0e1774051406f85e6027c6454033800e007c00d8a6b007e299c0a188d300920c5c03880770122001c533801b14d6007c4698049062e01dc0388c19007a11240468379016e34cc4708033093200fc124814300ea063c5a080790fee00c40374079800e299c00d8a6b003e234c18b80491832018a03bc007037612e41c2406f800e299c532801b093209240c7806f14d901d6003803d089229ac0468379016e006c01f8a67028635041368d1f060a12e437686fd0de600945a0810308b501c6003801b14d6007c469831714ce012460c8d3311c200cc01e808d09320924537807108e6034c35582d905de01d4108807280eb01c40ff848c80e7001c536824914ce063c037c96312de07445c8886a809b001c01f8a6702860c241c281bb03fe227200fc007007a112400d801f14de01bc003807314da00f4224801b009a29aa037c49900dd01ce0038a6b0492023400f8a6f0132019c00d406f800e29ac124802d011a02643ca801b14ce050c015837908fe02dc16b899f04de10dc3fb805b00be04744018809108a1d3404f810109721b8a033c007093e2b5421181e3133d007e0038a6d007a112401d801b007e092453381430136107c2118235037608340c38007093e1e54535808d003600ac1bc847f016e0b5c023881505fa007c009805b17cd007e533828104fa186c155801e809b04cc1af847e807b00f40264065807e299c0a1820d084e0642026c00714da29ac046803f14ce050c1bc804d037606dc106852314de11dc14b83390ffa10dc16e84b50a8605d2026c0070036) (ReplayFast.packedGroup 5 0xb34066849f0c1226c40008023007e09240a18a6f002a002c00282fb14ce05e4004801300ce1e44066849f0c1226c400082f1007e0c0c20e8a6d00822d0c16440159bda063c0f181bb167e09d423b83ab02420bd4193804905420a8c18e831a802300040028a670016033424f82f10c1200dc001400b8f2200d2004c03f1c4e299a002c0051a82000a002ca67007e389a000c003000a00443d887bd001600240008017001e039400786090029005e008800114ce0cf40df84788023002c002800900020064002800b00120004533800f002218243d7801480230014007800b0012000400b8005001e002c00480010c120054086800700260eac24c80050012299c00881b90fee0124147838f1b4e0a1c470834900a1005e1a18016803329bc66f803f14ce050c00e800714ce092424c82c306fa00641b180490fee02246a2833d1876238453681fb1722382a00eca65068e2cfa00cc00706fa092445a80b1069629945c3899917861e4c4558018802f003c53385e90932005453680bf01450056003800f05860df424c824914ce0d8c02489b1006e1fdc0448c648023001c002800f001610b41d58609005a007412e837d000200fc1248a67028602243a6819f05b2021c063884505c20b94035819101ea2d4a007c0070492041a005c005000e299c24c80591a8201240868068800b001c0048001007e09245338143093200140b2826d1a3e2e8c692823b002a005c02482d5021a00a41218d0f14da0cf44708211012e25844ab800f14ce050c01f8b3f054a0174060896b039e126423c81bf034200c46a3800b0e0a1a0c0ea81f915d5003e10084270ffe12fc3e74005800e126400480010492299c0068011004229b400782730e520224393873100262f9c0dc899f009200a400283b10932299c0248061004a00fc1008a66804b00c4017400f94da0084000800d007e299c0a1833d001e150c5ab84b510fa2b0a007ca670002003419e803f001e1e345ee8acb0bc60f5414487e50fc6143a007c00100420094536800d001e00cc533833d007e178c30185af06ae0f545c8866d0cde19ac3a882890ece200c43e878b16760aa414d873480670cb41634031807e299c0a18b3f01820a94283402f967212fc2a94029800e22d41c6402594da001c0008011001200341fc849914ce003c37f802504e62f9c02482d500c21ab2012ca67067a13e4303806c8043001c0088001001a12641248a67037602240fd8a6d067a00840008a6d00520a7c007402185ce13e40364011800e000400684990492299c01081bb053a0a6404481fb17ba2e4419e80108043001c000800d093200b41248a67004a)) (q (ReplayFast.packedGroup 3 0xb4003800b1946119c0228c95042a388c0138d3707620ecc71f4005800a0004003801b14d61264015864b0b25002e56a8009800e00046338002800b000c0008007021a319a000c007005a0014535808d00360004178803f0492299c0a1800908ee30ac0db826902be019c4b689631a6629b43b9808a8013299c01f8e27192a001400d8143167e148424f80cd003e00ea002c0050012002c5378003001e0032005c007001229944d8803f14ce050c66f83a905162cfc24f81bb068e29dc3894009800a0004178803f14ce05e4004800b093e033417d801300ce004466f80408023001c005800500220bec53380090f22) (ReplayFast.packedGroup 0 0x29b40048005042629b40018a6f00020024002837714c900060048001000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8800000a000000080004000000000040000084000000820000084000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8800000a000000080004000000000040000084000000820000084000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8800000a000000080004000000000040000084000000820000084000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 31, 53, 59, 86, 91, 114, 158, 175, 205, 207, 231, 235] 0x8800000a000000080004000000000040000084000000820000084000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
