import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1101c7)) (.fork (leaf 0xe619c31823) (leaf 0xce595242))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f63d4798b3)) (.fork (leaf 0x17627c4d893) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ea1d439835) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x720dc1a833)) (.fork (leaf 0x1622b454831) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1e234466891)) (.fork (leaf 0x1d61ac3182b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1722c454889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1f63bc768eb)) (.fork (leaf 0x19a2b44688b) (leaf 0x13783e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1da3ac728e3)) (leaf 0x17e2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xde19c31847) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x15a2a4528a3) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1de3a473867)) (.fork (leaf 0x1021f43685d) (leaf 0x10de14426))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ee3646b857)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x12620c09803)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1e23b4728cd)) (.fork (leaf 0x13625c49883) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xbf57723a)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 4 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d633c658c3)) (.fork (leaf 0x1ca19422825) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1e634c59873)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1e639c718c3)) (.fork (leaf 0xee1cc33837) (leaf 0x10960b264))) (.fork (.fork (leaf 0xc214427849) (leaf 0xba16c2a853)) (.fork (leaf 0x1762dc598a3) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ba35469895)) (.fork (leaf 0xe21bc3384f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x4e01c)) (.fork (leaf 0x1762bc5588b) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xb6565234)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf21a432849) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x16e2bc548a7) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x15224444809) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1f63ac5d8ab)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b235464859)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1de39c678af)) (.fork (leaf 0x16e27c4b893) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x10aa13) (leaf 0xc6d8623e)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 1 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 6 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d236464889)) (.fork (leaf 0xea1b434865) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1be27c4d88f) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1d6394718a3)) (.fork (leaf 0x1ea1d432835) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xea1942a845)) (.fork (leaf 0x16e2d459893) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e635469893)) (.fork (leaf 0xfa1b43582d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023fc60881)) (.fork (leaf 0x15e2b45582b) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f63bc758cb)) (.fork (leaf 0x19e27c4888f) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xb255d2b8)) (leaf 0x1f62ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x19e32c4784f)) (.fork (leaf 0xf21a433865) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x20220438861) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ea3945a8a5)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021c436831) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd212422809) (leaf 0xba1340e80d)) (.fork (leaf 0x1622bc4782f) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1aa25449815) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xc357f23c)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 0 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 5 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1da3446688d)) (.fork (leaf 0xde1a433863) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1822844f821) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1021e43a869) (leaf 0x133836))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xde1ac33863)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12c828))) (.fork (.fork (leaf 0x103145) (leaf 0x79072)) (.fork (leaf 0x17a2b45588d) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1a224446889) (leaf 0x125643274))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xba56d236)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e2344678c9)) (.fork (leaf 0x1d61b43584b) (leaf 0x1288a0))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1d239c728a9)) (.fork (leaf 0x15623c45883) (leaf 0x13683c))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0x1de39c678c7)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1c237c6789f)) (.fork (leaf 0xf21d439835) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x10914b) (leaf 0xea1941a825)) (.fork (leaf 0x1822c4578a9) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x2023c4748d1)) (.fork (leaf 0x1b22644b889) (leaf 0x13466127c))) (.fork (.fork (leaf 0xd619431823) (leaf 0xca58d240)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 2 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 7 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b232462889)) (.fork (leaf 0xd219431825) (leaf 0x122894))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f63dc79873)) (.fork (leaf 0x14227c4d897) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ce394718a3)) (.fork (leaf 0xfa1d432835) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xee1cc1b833)) (.fork (leaf 0x3603c0588ae1582a048030) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21b43582d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f63b47586b)) (.fork (leaf 0x10e18d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1f63cc758e3)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1de3446788f)) (.fork (leaf 0x1ce1dc37867) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1d239c638a7)) (.fork (leaf 0x1021fc3b83f) (leaf 0x1348b8))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1ee35c5b897)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ae34c63857)) (.fork (leaf 0x10c16f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1322240c809)) (.fork (leaf 0x1622bc558a7) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13c848))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xc157b2f4)) (leaf 0x2023045c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 88 [87, 86, 84, 72, 120, 24] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 4 7 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1da374668cb)) (.fork (leaf 0x390360680ca18822024) (leaf 0x124898))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x14227c4c821) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1da39471865)) (.fork (leaf 0x1ee1dc33857) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1b235c2c857)) (.fork (leaf 0x16e2cc51833) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xde1ac3384f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xca15424845) (leaf 0x6704e)) (.fork (leaf 0x1d62ec558a3) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x16224447889) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xb8569236)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e2344678cd)) (.fork (leaf 0xde1b43584b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1922a444809) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1ba354668c5)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c23746a8cd)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x14227c1081f)) (.fork (leaf 0x1822c4578ad) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x2023c4778e9)) (.fork (leaf 0x16e27c4b817) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xce19431843) (leaf 0xc8589310)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 89 [91, 81, 25] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 2 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 6 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x19e3346584b)) (.fork (leaf 0xd219422825) (leaf 0x123896))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f63cc59873)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e63ac738e3)) (.fork (leaf 0xf21dc2b837) (leaf 0x107607262))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xba16c2684b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3a43c86d0d61a630849052)) (.fork (leaf 0xda1942682d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x5)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1d638c5586b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xb4561234)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d21a433849) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1161a5) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ee39c53867)) (.fork (leaf 0x14624c41803) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1622bc568ab)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1e61dc39863) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xba1540e815)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x16e2644b893) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xc4d82302)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 1 2 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 5 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1ce1bc34867) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16629451883) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021e42c839) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xb615429813) (leaf 0x2023f44087d)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfe1bc3382f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x640a813024043084)) (.fork (leaf 0x15a2944682d) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x340580a012223846010) (leaf 0x126e46274))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xbd5732e4)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1e2344668c9)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x10ea1b)) (.fork (leaf 0x1d22a453889) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1d239c64869)) (.fork (leaf 0x1962ac45883) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1de3ac678cb)) (leaf 0x17a2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1be33c4f85f)) (.fork (leaf 0xea1cc32855) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1822c457831) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1722844c889) (leaf 0x13f84e))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x121812)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 3 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d232463889)) (.fork (leaf 0xe61ac31823) (leaf 0xcf597242))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1f63dc798d3)) (.fork (leaf 0x13e26c4581b) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e639c728e3)) (.fork (leaf 0xf21d42a835) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xea1cc1a833)) (.fork (leaf 0x1622b448831) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1a233448851)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x129822))) (.fork (.fork (leaf 0x10b13f) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1d22e454889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1da3ac7186b)) (.fork (leaf 0x19a2b44680d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1de3ac738e3)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a233c6388f)) (.fork (leaf 0x1ce1bc33863) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10e615428))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1ea3545a895)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1be35c69857)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x18620c21803)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1da394668ad)) (.fork (leaf 0x1a626c49883) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xc05792f0)) (leaf 0x2023045e8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 77 [79, 69, 13] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 4 5 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1a2334658c5)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1822844f899) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e63ac718c3)) (.fork (leaf 0xfe1dc33857) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xbe16c2b853)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1aa34c62855)) (.fork (leaf 0xe21bc2782f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xca13422843) (leaf 0x5702e)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x12223c46889) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x11b806)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a233c668c9)) (.fork (leaf 0x1d21a432849) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2023e4748d9)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x15226444809) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1ee3cc5b8b3)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f23646a859)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13e84c))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xc758730c)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 6 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d633c668cb)) (.fork (leaf 0xda1a432825) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f63cc698b3)) (.fork (leaf 0x13e25c4781f) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e6394718c3)) (.fork (leaf 0xf21dc39857) (leaf 0x106605262))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xde19c27847)) (.fork (leaf 0x1762d4598a3) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e635c698c3)) (.fork (leaf 0xe21b43282d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023f460881)) (.fork (leaf 0x1d62b4558a3) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1de3ac6586b)) (.fork (leaf 0x15e27c4788b) (leaf 0x11e635270))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xb355f2bc)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1de33c6388f)) (.fork (leaf 0xd219c32829) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ca2b452825) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1ee39c638a7)) (.fork (leaf 0x14622c41803) (leaf 0x11161b268))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1de39c578a7)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b235c6a899)) (.fork (leaf 0x1e61dc3a873) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd216424809) (leaf 0xde13c1780f)) (.fork (leaf 0x15e29c4782f) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1de3ac738af)) (.fork (leaf 0x1aa2d44a815) (leaf 0x12de54278))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xc3d802fe)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 0 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 5 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1da3346288d)) (.fork (leaf 0xde1a433847) (leaf 0x12581a))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x14e29451883) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1021e434859) (leaf 0x10c611266))) (.fork (.fork (leaf 0xb615429843) (leaf 0x2023c440871)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1de1bc3584f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xae12423843) (leaf 0x610a212422843084)) (.fork (leaf 0x1da2c45688d) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1a228448889) (leaf 0x125e44274))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xbc5712e0)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e234467891)) (.fork (leaf 0x1d61bc35863) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1622a453889) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e23a473869)) (.fork (leaf 0x15626c45883) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x1a233c668cb)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfa1d439855) (leaf 0x130830))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x620bc1682b)) (.fork (leaf 0x1622bc54831) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1722644a889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe619431843) (leaf 0xcb58f240)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 3 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 7 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b234464889)) (.fork (leaf 0x1ca1d432863) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ee3cc69873)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1e63ac728e3)) (.fork (leaf 0xea1942a835) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ae35469853)) (.fork (leaf 0xda1ac3284d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x2023fc78881)) (.fork (leaf 0x15e2b45588b) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1da3ac5586b)) (.fork (leaf 0x13e2444788b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xb155b2b4)) (leaf 0x1f62ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1a233c4784f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1021fc2f83f) (leaf 0x110619268))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x17a2d4568a5)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021c437869) (leaf 0x12e82c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x19222424809)) (.fork (leaf 0x1de2c4578a7) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e23bc758af)) (.fork (leaf 0x1aa2644a893) (leaf 0x12be50278))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x11e88c)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 0 3 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1da374688cd)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1c22844f891) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021e43b869) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xda1ac32863)) (.fork (leaf 0x1e62ec598a3) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ea35462895)) (.fork (leaf 0x1de1bc35867) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x6d05a)) (.fork (leaf 0x1622b4558a5) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x14224446889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xb956b236)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1a233c66851)) (.fork (leaf 0xda1ac3184b) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1f23a4738e5)) (.fork (leaf 0x13623445883) (leaf 0x11562326a))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x1ea3946a8c5)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ba3546685d)) (.fork (leaf 0xf21d439865) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xda19416825)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x2023c4768d1)) (.fork (leaf 0x1422644b889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x120890)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 2 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d63346588b)) (.fork (leaf 0x1ca1d436865) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1e638c69873)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1d639c718a3)) (.fork (leaf 0xfe1dc39837) (leaf 0x1328b4))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xe21bc3584f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x7)) (.fork (leaf 0x1762bc558a3) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f63ac6586b)) (.fork (leaf 0x15e27c4780f) (leaf 0x139842))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xb5563234)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe21a432829) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x18628c41803) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x17e2ec578ab)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1c23646a859)) (.fork (leaf 0x1e61cc31833) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x11f88e)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 1 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1ce1a433847) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1c62cc51883) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1de3a4738c7)) (.fork (leaf 0x104a07) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1da3345688d)) (.fork (leaf 0x1ee2dc59897) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1de1bc3384f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13625449883) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11d80a)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c234466891)) (.fork (leaf 0xd618c2582b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1722a452889) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1e23a4728c9)) (.fork (leaf 0x15a2444688b) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1ee3cc6b8d3)) (leaf 0x1f62fc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x2023846f8a1)) (.fork (leaf 0x1ea1d439865) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1622b41882d)) (.fork (leaf 0x1622bc48831) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1b22e44c889) (leaf 0x13666527e))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xcd593242)) (leaf 0x1ce33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 8 3 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1a232463889)) (.fork (leaf 0xe61ac31843) (leaf 0xced96242))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1f63d479873)) (.fork (leaf 0x17627c4d88b) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1d639c728e3)) (.fork (leaf 0xf21d432835) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1822c456831) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1e234466851)) (.fork (leaf 0x1d61ac2582b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1d22c454889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1de3b47586b)) (.fork (leaf 0x19a2b44888d) (leaf 0x1378be))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1ea3cc728e3)) (leaf 0x1f62fc5d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xde19c31827) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1021f42e83d) (leaf 0x10e615266))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1de33c5788f)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1b235c4b857)) (.fork (leaf 0x1de1bc2782f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x14620c11803)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1a625c49883) (leaf 0x12964b276))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xbfd782ee)) (leaf 0x17e2bc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 4 4 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d633c6588b)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e639c718a3)) (.fork (leaf 0xee1cc2b837) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe214427849) (leaf 0xea1cc2a853)) (.fork (leaf 0x1762dc59893) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ba35469855)) (.fork (leaf 0xe21bc3382f) (leaf 0x12b826))) (.fork (.fork (leaf 0xca12422843) (leaf 0x5602c)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x10d18f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xb6d66234)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d21e434865) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19224444809) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1722dc5a8b3)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23646a899)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xba16c0e81b)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xc758723e)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(inc h 1 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 6 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x19e334658c3)) (.fork (leaf 0xda1a432845) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f63cc71873)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1d639471863)) (.fork (leaf 0xf21dc39867) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xbe15c27847)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e635469853)) (.fork (leaf 0xda1ac2682d) (leaf 0x12a824))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023f470881)) (.fork (leaf 0x1762b4558a3) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f63bc7586b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x11de34270))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xb2d5e2ba)) (leaf 0x1f62ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1be33c6388f)) (.fork (leaf 0xd219c32849) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee3bc73867)) (.fork (leaf 0x12622c41803) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x17e2dc578a7)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xb214424809) (leaf 0xda1341680d)) (.fork (leaf 0x1de2bc5388f) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12d653278))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xc357f2fc)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 0 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 5 4 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1da3446684d)) (.fork (leaf 0xee1bc34867) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1c22844f821) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1021e43a859) (leaf 0x1338b6))) (.fork (.fork (leaf 0xae15429813) (leaf 0xee1cc33863)) (.fork (leaf 0x17a2e45a895) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xde1ac2782f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2102202402803004)) (.fork (leaf 0x1622b45288d) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x16228448889) (leaf 0x125643484))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xbbd702de)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1c234467891)) (.fork (leaf 0x1d61b43582b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x15229c52889) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1d239c72869)) (.fork (leaf 0x19623c45883) (leaf 0x1368bc))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x1ee39c6b8c7)) (leaf 0x1f62f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1be35c6789f)) (.fork (leaf 0xfa1d439865) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x2023c4748b1)) (.fork (leaf 0x1422644a889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xcad8e240)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 3 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 7 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d232462889)) (.fork (leaf 0xea19431825) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee3cc71873)) (.fork (leaf 0x14227c4b88f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ce39471863)) (.fork (leaf 0xfa1d42a835) (leaf 0x131832))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1722dc1c837)) (.fork (leaf 0x10e1b1) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1b435865) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x2023fc7e881)) (.fork (leaf 0x1762bc568ab) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1da3ac6586b)) (.fork (leaf 0x11518d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xb0d5a2b2)) (leaf 0x1f62ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1de3446784f)) (.fork (leaf 0x1ce1bc33847) (leaf 0x12689c))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1d239c53867)) (.fork (leaf 0x1021fc3783f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x17e2ec4f89b)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1ee35c63857)) (.fork (leaf 0x1021c43786d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x15222414809)) (.fork (leaf 0x17e2c4578ab) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1e23bc758cf)) (.fork (leaf 0x16a2644a893) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x11e80c)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 0 2 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1da344668c5)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1822844f891) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ca38c62865)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x20238440861)) (.fork (leaf 0x1e62dc59893) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ea3746a855)) (.fork (leaf 0xde1ac3382f) (leaf 0xf15db256))) (.fork (.fork (leaf 0xca15426845) (leaf 0x6a054)) (.fork (leaf 0x1d62ec5588b) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1a224447889) (leaf 0x13a844))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xb8d6a236)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1a233c66891)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e23a4738e5)) (.fork (leaf 0x11e23445883) (leaf 0x114e22442))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1da394668c5)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x7a0d416825)) (.fork (leaf 0x1622bc56891) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x2023c4778d1)) (.fork (leaf 0x13225c4a889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xce19431823) (leaf 0x120810)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 2 4 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d6334658c3)) (.fork (leaf 0x1ca1a432845) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1e638c698b3)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1d639c718c3)) (.fork (leaf 0xfe1dc39857) (leaf 0x10760740c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xbe16c2784b)) (.fork (leaf 0x1762d459833) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x10f1d3)) (.fork (leaf 0xe21bc35867) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x85)) (.fork (leaf 0x1d62b45588b) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f63ac658ab)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xb4d62234)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xe21a432849) (leaf 0x12781e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x15e2a4538a3) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ce31c53867)) (.fork (leaf 0x18624c41803) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1da3ac568ab)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1c23646a899)) (.fork (leaf 0x1e61cc31853) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xb613425843) (leaf 0xea1541a815)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1fe3bc758af)) (.fork (leaf 0x16e27c4c897) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x11f80e)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 1 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ce1dc34867) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15629c51883) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ee2e45b8b3) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xde19c2782f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x12e25449883) (leaf 0x13b846))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xbdd742e6)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1a233464851)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x110a1f)) (.fork (leaf 0x1622a452889) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1d239c54869)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1ea3cc6a8d3)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x116a2b)) (.fork (leaf 0xea1cc32835) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xde14427847) (leaf 0xde1ac1782b)) (.fork (leaf 0x1e22c457891) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ee3d479873)) (.fork (leaf 0x1b22844c889) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x121892)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 91 [92, 89, 123] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 3 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1a232462889)) (.fork (leaf 0xea1a432863) (leaf 0x122814))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1f63dc798b3)) (.fork (leaf 0x17627c4d81b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ce394718c3)) (.fork (leaf 0xfa1d432855) (leaf 0x103e00260))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1e22c456831) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21b435865) (leaf 0x1298a2))) (.fork (.fork (leaf 0x10ca17) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f63b4758ab)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1ee3cc738e3)) (leaf 0x1f62ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1be3446784f)) (.fork (leaf 0x1ce1dc33863) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee3a473867)) (.fork (leaf 0x1021fc3b86f) (leaf 0x134838))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x17e2dc4f897)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ae34c63897)) (.fork (leaf 0x10a16f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x12222408809)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1a62cc49883) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xc0d7a2f2)) (leaf 0x2023045c8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 4 6 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x19a32c6288d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x124818))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1c22844f899) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e63ac718a3)) (.fork (leaf 0xee19c2b837) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xee1cc2b853)) (.fork (leaf 0x1e62dc598a3) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xfe1bc35867) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xca15422843) (leaf 0x5b036)) (.fork (leaf 0x1d62bc5582b) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x14224447889) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xb7d68236)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1c2344678cd)) (.fork (leaf 0x1d21a432829) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x2023e4748b9)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19226444809) (leaf 0x114621440))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1f63cc5d8b3)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b23544c859)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1622bc568a9) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1de33c5786f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xc7d8830e)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 6 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x19e3346588b)) (.fork (leaf 0x1ca1d434865) (leaf 0x123816))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f63cc69873)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e6394718a3)) (.fork (leaf 0xf21dc33857) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xee19c2b847)) (.fork (leaf 0x1762d459893) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e635c69893)) (.fork (leaf 0xfa1b43282d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x2023e460881)) (.fork (leaf 0x1762b45588b) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f63ac7186b)) (.fork (leaf 0x19e27c4788b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x11a804)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x19e31c4784f)) (.fork (leaf 0x1d21a433865) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ee39c63867)) (.fork (leaf 0x18622c41803) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1ee39c5b8a7)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61d439863) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x7a0d40e815)) (.fork (leaf 0x1de2bc4782f) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1de3ac7386f)) (.fork (leaf 0x13e2644b893) (leaf 0x13d84a))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xc4581300)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 5 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xde1a433827) (leaf 0x12589a))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x15629451883) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1021e434839) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x2023e440879)) (.fork (leaf 0x16a2944a835) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfe1bc3384f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2402803004003004)) (.fork (leaf 0x1da2c45682d) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1a22c448889) (leaf 0x126645274))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xbcd722e2)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1c2344668c9)) (.fork (leaf 0xde1ac2582b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1722a453889) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1f23a473869)) (.fork (leaf 0x19626c45883) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x1da3ac668cb)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1fe37c6789f)) (.fork (leaf 0xfa1d439835) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1822c457891) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1b22644a889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe619431823) (leaf 0xcbd9031e)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 3 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 7 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d234464889)) (.fork (leaf 0x1ca19431825) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1be27c4d897) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1d6394718c3)) (.fork (leaf 0x1ea1d432855) (leaf 0x105603262))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x20230440841)) (.fork (leaf 0x16e2d4598a3) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e6354698c3)) (.fork (leaf 0xda1ac3282d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x2023fc70881)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de3ac718cb)) (.fork (leaf 0x15e27c4888f) (leaf 0x138840))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xb1d5c2b6)) (leaf 0x1762ac4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1be33c6584f)) (.fork (leaf 0xe21a433865) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ce38c638a7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x110619430))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1da394568a5)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021c437831) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xb212422809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1de2fc588af) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e23bc678af)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12c651278))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xc2d7e23c)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 0 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 5 3 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ba3446688d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x10a139) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x14227c48821) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1021e43b859) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xae15429843) (leaf 0xea1cc32863)) (.fork (leaf 0x1e62ec59893) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1ea35462855)) (.fork (leaf 0xfe1bc3584f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x72064)) (.fork (leaf 0x1622b45588d) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1e23b4758e5)) (.fork (leaf 0x16224446889) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xb9d6c236)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1c2344678c9)) (.fork (leaf 0x1d61b435863) (leaf 0x128820))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1d239c728c9)) (.fork (leaf 0x15623445883) (leaf 0x115623444))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1be35c678c7)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1c237c6b89f)) (.fork (leaf 0xf21d439855) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x15a29416825)) (.fork (leaf 0x1622bc56831) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x2023c4768b1)) (.fork (leaf 0x1722644b889) (leaf 0x133e604be))) (.fork (.fork (leaf 0xd619431843) (leaf 0xc9d8c240)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(bitC h 27 0 4 (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 2 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 7 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d63346584b)) (.fork (leaf 0x1ca1b432845) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1e638c59873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1d639c71863)) (.fork (leaf 0xee1cc33857) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xb215c2a853)) (.fork (leaf 0x1e62d459893) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b2354698c5)) (.fork (leaf 0xe21bc3582f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x87)) (.fork (leaf 0x1d62bc558a3) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f63ac5586b)) (.fork (leaf 0x19e27c4780f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xb5d64234)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d21c434865) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13224444809) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1de3ac578ab)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1e61cc29833) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xee15c1b817)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xc658523e)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 1 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 6 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xee1bc33863) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1021f43a85d) (leaf 0x10de14266))) (.fork (.fork (leaf 0xe615429813) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1ee2dc53897) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1be3646b857)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12d82a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x11620c05803)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1da3ac6686d)) (.fork (leaf 0x16625449883) (leaf 0x128649276))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x11d88a)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1c234466851)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1d22a452889) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x19a2444688b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1d239c728e3)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x2023846c8d1)) (.fork (leaf 0xea1cc2a835) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1622bc1882f)) (.fork (leaf 0x1e22c457831) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f63d4798d3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xcdd94242)) (leaf 0x38c358670c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 91 [83, 75, 123] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 8 4 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x128652d8740893b2a84127806301a5123633582ce88c3093c0e2823e88b72a9433486d8848706e41214459871e0e2c168444390ba2dc44304441954201c412780d2887b248449182ce886f21ac43282d2886b160c435883c88430f9c275441591a2105220cc34f06a20b3220bc33f116e105646a82d288272a943718b550db9104629184e0881f221c44582ce881b0d2c1a482cc867f2aac459829b116d0cd619c833505990cbe55682dd065d0cf619f833d0599102e7988f40863b0c746d44409863a369a203c31d1b490f8e18e8da287c30c746d0411f823e32f21efc11f19750f7608f8cb887b7047c65b43d9823e32d2183c307195d0f561838cac87970c1c65543c3860e32a21e0c307194d0c261848c90876b0c24647439d861232321cac30919150dfe1848c8886fb0c846184379864230ba1bac32118590da61908c2a86b304646074317862e2ffa1abc31717f90c6e18d8bf086470c6c5f7430d97c20c8c1868bd286ab0c8c5e7434d91262ab41e983a4865f0ed41d3432b954a1b8c5a186e086530d1416643278c5618b455e405580aa0b32192cdbb1b7a1ff218ecd9d0002367a18ac74d0e9e1d443a982d310fa220455e4313924a249c167430f93a6259a184cc8505c6321a183cca3194a19c2181cc9315de3252180ccbf198205060a0814d15461a44552411f99620bbc65940d981b2316a005c00b18d6316c180800b06220c84635811f184230c4621800b18da312c62a4301986a2b9c61b411f98b6305c56e8c1880170c9408f832118660c44612831d182a0c5c602830706060c2418783130602002c79f8f3d1729002e0058ba286030c045d8431386262eea187c30f17910c261848bd886070c0c5f44307862a2fda08fc3210622046418b831b188e312461b8c311842308c60c8c1117fe2fc4193830d060e2f445e98bcd1782047c5df432797c218345ee432598963162191c323177a0b545df4323860e2f02190cc2705d230a2188c119063a304a08cc32106460c44186830717c62f945ee8bd117a62f345e08119177d0c8e18d8bf286430c5c600431d863a0c6c18a8bf4863b0c5c601431b97d6000c5f6431797f20b645fd431586060c445f3430386120c0c5eb4309861e0c245e3430f86260c3c5dc431386260c5479e8f3b17250c560058ba086270c045d7431186060c345ea430386120c0c5e24309861e0c245db430f861e0c4479d8f3917210c460058b9e861f0c045d6430d86060c1c5e1430386120c0c5da430986120c3479c8f37171d0c360058b9c86130c045d5430786062ecc18383091e6a3ccc5c5430980162e62183c301174d0c0e18183071e6e3cd45c6430780162e6a181cba906032a745d2400b95322e5a004c0091676002a17ec0091672002a17dc009166e002a17bc009166a002a178c0091656002a003c009161e002a002c005159a001a177c0051596001a174c0051592001a001c005158e001a000c001158a000a171c0011586000a16cc0011582000a16ac001157e000a169ca9f15362ae2168ca9d15322ada167ca9b153e2ad2166ca99153a2aca165c00b152a0022164c00b15220022162c00b151e002215ec00b151a002215dc00b1516002215cca8500150ade540800a856729fc00542b191fa002a157c811000d0a864078006853b2034003429b9012001a14cc807000d0a5e4028006852b200c00342938faa000a148c7d300050a3e3e88002851b1f3c001428b8f9a000a144c7c900150a063e2800a84ff1a1400342778d06001a137c681000d09b633f800684b719f400342598cf6001a12ac679000d08d633b8006845f19d4003422d8ce6001a10ec63d0005086631d8002842f18e400142158c6e000a109c5fd000d08462fd8006841f17e4003420d8bee001a105c5f5000d081e2f98006840b17c400342038bde001a0f5c5ed000d07a62f5800683cb171c00141dd8b8a000a0ddc5c3000506362e08002831716fc00141878b7a000a0c2c5bb0005060e2db8006830316d4003417b8b66001a0b6c5b1000d056e2d7800682af16b400341478b56001a096c5a9000d04ae2d38006825315e400141278aea000a092c5730005048e2b88002824315bc001411f8ada000a08cc56b0005045600385690009044e0038567000903fe0038565000903f60038563000903e60038561000903de003855f000903d6001855d000103ce001855b000103c60018559000103be0018557000103ae0018555000103962a5800881c7150c00440e18a82002206fc5390011037629a8008819b14c400440c38a5e0022060c52d001102662688008812f133c0044095899a0022049c2d1000902461678004811f0b34002408d853a0002045c29b0001022614b8000810f0a4c0004085851a0022041c28b001101ee144800880ef04ac002407582520012036c1270009016e092800480b3048c002405781f2000202ac0f70001014e079800080a3025c002404f812a0012026c0930009012e04880048093023c0024041811a001201fc08b000900ae02a80048053014c002402780560002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2d405982cc8e6f0efc265473599ea1bbc67b4733865a11641b344bd897a2aba398c3f105991c6e46d88e315791c2e4ea870993522ddc4d0467f8cfe2f7a1bac37518c513f627e8f048def13f478146e986ea3192339c6731815196632c8c1a8db72aac3f388ed11651b6636d8aa4867302e40e183388daf07dc57881fa8da32aac1df87e71175195677389d71dd101de085807703f10c7e707831f1c210ce616c83390ca91b3e6a387551a911b1e72988d71ca91b166a3875b1a911b0e420883f138a2a8c01d8aa08d831bf40da82d3000a0b4235fcd830f7e360235dcd551a8e352458546b99c1e21b470846b791ba2af235ac5e901021d021d2caad074a2b8c1d746b1936e18da31ec4370c7a0b4a356c0b704891a7e19683aa8d230eac58c83a48d1b234c4678abc8d0b2a8406b8ad101a51a0e2f384a08d0320742c088388c131a5434d82ce8af7094c11d455783b2075c166438d8aae2ac21c4caa50cda16d21bcc13f04750d66551810f04ba0582190c03102c10c460ab8181106d0c2635486ab059d0c1e16a857a82231a9434f82ce821f043c0888aa2860720544da8840823f015c04582cc823319943a7874481b326d448985ee817f0e341c48aba80170c0c340811f060e0c5c650830906f20d64005811906220c846408c6f190630d462580d9186a31bc60380bf154103666078c2301b230dc6388609183103666188c1f185e311462a80d918cd0d661ac8c3f1896314a1bccc4b06f23154634800b19051a061808cca8607337c66e8681199a0c0c6674681862e32741ea83df076b0c046644317876a1a041ba8c69062e0de462b468198fe0dd46318c5b18fa31c45748c6e86eb0c5c6258c5286370c3461d4317861a0d64620430d86ea1a043418317063619fc18646838ce63032340c659183919fe5ed859f17b919f66c780071b2119ee6e480051b9519e66eb88191bb119de73f88f91d0114f676f89bf1dc113f627e8f010a023bfa27ecaaf0a7a3c0427e8efe8a7b14f455846759e420bf4791437d9e520024795437986b231141be8659062230821acc3790cea19cc1ac46758cb2307a339cc07154201cc604466f8cda1ec43a446699a8e08ac6a44659982e17a460c46579c12386c70e8e0f1c22380c58e8df88cab019c02e464d85d20b42323cab114761c4c515463d8fc2210231dc8eb11d22af2274c4fd13f613a231cc7510e9e10da152c00105b60a9414f463793522de44d1463592f2259a319cec508be3b1a318c9a714262692316c8150c4726d44d3461f8bb6186410787468c2b2a944ee845b0c3e1fdc30a461f8baa216230ac45b059d184655286dd0bee060c16945ff955e24cc5b689348bfb081410886188bf722c455545f9836e2aea2fbcaa50b6a08bc36e45f5954a1eec33385b48be7394c72a839111ca2aaa2f8cab114462dec515432986820ca22f7c9a316be26aa27ec4fd0bdb140455744e589ca2ac22f5cab114ae2464511408f86f6023c1c045e3921e244416743538d7e2a8a12cc353155908b6552822d04b21b6a280ca3d0a022ac22eec1bd00b917564108823059d1156557848f07de1092229caaf07d2109c229845505a1174605280a90599172e20284030599122624484911575171e43d888505a507ae30d81eb0c2d17164598aaa8b8713e41f684ea8b8324bc55745bf80e2033a2decec512e63b1a2ddc8e111ce0b4a2dbc6f7157916d636c8aa48b672a84001803705a6035c0688ad9067d14ee291853a8b6316743368a59087a257229eceff1e0214f45208aaa863312a418c45af8dc22cfc36f45ad8ec22af22d5c437107916a648e891b059d169e67d8d10843f351c10f8d4886330b0c18c44b58cca12d2017c02f154116962ed87468b472d0431045a191762aaa2cec7bb0bc21cac290446388c62aea2c5ca590cca1d043a485e104fe296421e858992c22dc44b24587899e20ea2a5c29705a514c655185310a961d222bcc6490c7d15de77782f71de1153e16987f10a9e130a2bacb070475131e10284c68723394c1c88e548ae73b14763897912f60b4a2b8c2d30fc222ea2b7ca4b14aa133a1d4caad07522c841d2456d8d1e269a266c66d099915ae7168e3e8ad31a3c4ee88150a7d159e74582f11d1915964ee89ac8abb3c2c2ae45638fce2aba2b0caad06860e922afc3f909c114de29b8f148abb14dc78945418a822aaa2adc96d12d62af22acca5114922af22abc4e9160a13822aac23d160608e22a7c3cf15590ab6156854e8aa709fc4b445518e9e1d2a2a7c7eb155d15364af8b8712c5152e137825b0d7514c62988aa28a93193c16943a7874e2ab22a3c1bf09c9150e27f84e48a830d8458883628a7f269c5c489a488af3b1422b8ec68a7b3bfc2878f008a7706fc275453990722dd441b45379e1e0bec78845358cda2572299c7bb0a4114c6116822f0d7514be414882d10b914b6397872d059d14ae21e8a228a43296433687408a3b29c454445198e561c9c16744f5964a0e9a277c68f135913663a58b650e85135636c8b590db513461d28aac899f219c4348abc899b29644f087410e561c9c21e82cf0fee2572265c3a91559131e15782d28987216c5ba885889830cb41d644bd8fce28e44974417882e2aaa25bc725096b29643a044af902a2692256c725156104460888655155d129625584ad0db1) (ReplayFast.packedGroup 6 0x21d616e80ab10e91cc61f787308b7f2a8412e85be915b00c40558133005922a615f829e914f2a8c555810d00e209742a0889902cd22860ea81d30599226e550825d00c6033a44cc18f0326116244bc40107fe0b32449caa309320434446c15f15ea0582442c18f03260b42441caab0a222206038835c90ff09c412981310489177604080630bb9143e280850f155d1ac634c86b090fb2a8c12e810102c121ee5588a39121a138a43ac033029e00b2439c60106e90f1e1e388ed155521c617582ed059921be48a8917059d216e2678757086d1fd648a87f50f710a46145829112b90a4e149828d12b91f5e72e8e5f0722391c7188e368fab08a40f847d39d4e3aea3e8cea71d6d101e74d8e77080d1f3e72b8e668d8338d472446bf9c6a391233fce131c4d19f66f48dfe8cf737a470246798cfa19e233acd4d1ac115de6a68d668a7b348469b43e19a4234f21e0c3c11a210f2e6698cec86030c04673436999a6339a192c3250d7e3852192c3250cf63802192c32506d20f2c1f08db2864b0c946f5436987b20da43eb8d7887b30f643ea8d6287b30f643e98d4e87b30f643e88d3887b30f643e78d2287b30f0433f8d1287830d541ec8cfc86ab0c041e08ce886030dfc1808cd480bb0b640528065039e0172143c6f5035a1b02142c28705090c361868c5f06aa19d463b437f861a0dfc2bb8c6089fb14f427e47d98fb213f242bcec31da521567608ed2909f3b0c76848359d823b42419cea11d6520c67508eb0905339bc32c48279ca2398a412ce4f1cc5207e7288e609023393c730480f9c5a3902406ce2f1c7d202e7058e1e9013383470f48079c1a3882402c3e31be90c766b6831c900735bc18e48019a8a35623ffcd431ab11fb66a28d5a87bf3464696400b801634221eac00b1a0d0c361ea830d18790f5661c8c5086fb3c5c1be43b59e2e3c72051c0a319e10d5e0518cee8017028c0058cf2862f0d5c66b40a38fda0ed41ef83d501460c5c64f47ed86ae336a3f5c35719b10df678d837c8a6f3c3429b44fd9dfa13f237bcefb0ded14f676e853c8fb33b6c29e46739db219ca33bced70ce5196673e8658881339ec20445679cf2159c33b8e848acf159c74846bf9bfa19ee1928de687c736e41f143dd9b6e0f721edcdb507b519e66d883ca864b0f8433c867b1b5e0c946df467b8cf6373233cc6791bb50c766bf831c878735f41e143959af60e5233ecd7706d10f863eb83e10cfa35d435f8d848cfb19f46c947d79abe1f566a587d39a6a1f4668f87cf9a1e19fe67c83d999ca0f061808cd086ff31d41aa43018cea0c041ec83c1192e31cc1bf43018602330a33acc5d0aef30e46264323979a0c8a205cbcb06450df6205837d0cea3c9a1bec37d1e5d102e20585770cea3c922bbc37d1e5914f62bb8eed0a7a3b922bbc5771de919ce3398eeb0a7a3b8a339c5771de5196632c86771d1119662b38e948813102433b8e868813159c7494407880e19dc74144078ace3a3a1f1c3e3080e0c946e344078cf637521f1c6791bc50f761ee83e3064a37121f1c67b1ba50f7633c8de087b70f6c1ee83251b850f7633d8dd087b719e46ef43cb87960f6c1928dc087b719ec6e743cb8cf2377218ec31d07961afc6c643cb8cfa366a1e1c40907861afc6c543c38cfa36621cac407072a1afc6c443958cfa365a1b4c3e306d21afc6c343698cfa36521abc35707ba028c64d83ca86af0c04663435586aa0f6c1e1839519310d561808cc486470da432c867306ae0c8c1aa867e8f9b00ec55043f387e6242c55747cb922e192c38e863e8b6f234c46785b708291ade126810d03f117ce7298e550be61ada368c13f0af517361dc8aab14721b422e4c2d90b9a17223e4c2d900c60172257c9bd095d0eae47c83aa81f70b8c1f5810301f501f616c809b00fa01722bcc2e30af11f1e16c808100b9177616c85dc85e30bc446d89008a3b0b64032833300b9046e1718145023603ea004c0090a390c3e47c856085830afc160830e85071efc1414243849e090a3e2c381162e0e0a0b2c23b15f208fa0b1caa302c62bac0b246dd8dba2a92371c6e31549139e2738ab089c3138455847c3800e1f2a36fc6df15491b863708aa486bb0d7455547b980021f5a3dbc2f713e915164988aae85fb0bf42a240d381a62a821d7c3af15590eb61d68aac8f5f0eac55647ab91722aaa3d3c8b515550a7e000829e8f4722dc55545b9800616e23d0c2f1120110962128aae8f3f0b8c07d435b86b62aaa1afc35f15550d861b08aaa86cb0d94555436386c62aaa343c2ef0d0d1e3616c805c81af035c55040cf819e2a82068c0d11541035606a8aa0805b0b54016418983122a92216c42d155d108e2118aae885310a45574427884e2aba215c42b155d134e17b84d282d305a4551477f82c62a8a0afc15f15451de60b28aa282cf059c551463f85c618fa3bac933155d1dc649a8aae8d7b1af4551476f926e2aba3b6ca2715611dae5158ab08ed3288c5584767925a2aba374ca2d156116165148ab089c72894558439d89c62ac21bac2d90b910c6e55789c50a02170201dc03b0b0a2a8a051c39d014631e463d8c7118de312c55080e718b6317c627831b015f30d461b80af1559028e1ba8c5b0dd22a846258c4f063630d40518c368eb706e4139824482c3058455140b59562296439285f08167))) (q (q (ReplayFast.packedGroup 6 0x1d043ac8abd099e20ec42f803b153925a61c18a98924b09e411e48dd8f6e2af21c1ca59028d0bde3048640858f05dc48940c3924a2a0a044caad07760f1c1dc8aab077a0ecc5408147015a25a4268808914b2051a044ca991472093c0e081c30a222a544388ab313a6093c5188a3513b20f1c5248a8f0bd203fc5188a3513b212bc11e827b04d2030c54785e101fe27640448a7905aa162c18982c710c6216c3a4865d1519030e1bd838301862aec17b86650e921d5c42d8abd10ba237454d4a49954a2924433859b10b92ace31e89d3155a2a9c1dc8aab049e28e45578a31146a27641dd83c7095e176c3a38741041e1d64267886310760bc401d8a9d15792aa61078759099e0bc455e4aa7954a148433682030e912a7e6a387631a912a7648c8949134e1edc3578aa3032e244a54dc60b0f412a660a381c50c212a5e26782f0952b2abc4de89bf15460434212808714f2009c01281608b77394c2dd8e54952720ac2e24a8b8426082c3d14969955a051c1e9896914b2051a4b4ca93152a2ab41dc8aab028e28c451a89d9152e2ab454785e101fe051c1dc8aab0a22071451c8aaf146228d44ec83d107760f1c1de83b3015a24644e986650ed212bc3a4855504b609fc42d826912ca25a442e844f0fee165c167863f0c12261c5518841021a2a2a54bcaa513ba29244338a24952b2a544e98a970bb622f254bc3bb095e0ee45558a31146a27641d183d3078e02b43a388bd041e187c109820b0eb2167c3d584cf0fd2218c17887fd157a0a7c4d88a79107600ec0164a95954a27742cd8a250c3e10da549c1c50c212a46086842a951f1d1c11a874093b327640044a8d95060b3a545c7e9084d2a264de89a2950f2a94330874b04de1b62106c5a1041a171236dc3bb078e0ee44b085cd041a1b6a542caaf121a1f9c4da895695071f6c3dc4a81828e296c5568a81028e23cc52d8a270bce10543fd88cc95032aac4ac83b906de0714308850f00e20d8253fc4bf154929f605683bd157612bc134855494f70b9c17082cc839b07340e782cc94f307040e182cc94d321745b7885e94cf164442e49cb90d625fc51a8a311546299413c85910bce23cc42e8619139627641934a6584a604c411e4569937a15a2531ccf50dea33da52ecdab055a36b2528ce73078e39d2526cdab0fd236b2524c9dd01fe19843a4875704de09fc3ae8abd13621eda51ec2130e8d113e228844e8c83190431f4a2794b6179c34182350e8d12be0a58131029a2a8c25789bd13fb27f44d346118b0a2e243b64147955a02b45588a27028e07145584147873a051c4c883bb07722aac1e3894b09f62aba0a3c0fd01ee2ab40568a3d07761ebc519814713a6093c0b2823b154a1a9c3084a438cda27541c48a41825a1b8251ec0f701f22ab40568437146625645558a3781f203dc21b89d312fe2a8c1298165154a164c49a8388946723e42c8844293af209c3eb88291cd620c420489d6945b17a41bd49fb8e9a27ea513cab1155a02b451384e1073a147c2918a61049e13ec0b28aaf154a19b43a487410406175c481858894570b4c31e87e114532cf441f4a27838a2ac2512c8f90b362172181c74f125903b63f3830281d331c463780e901da0b42511c63f059d284e16786430c7d281e16984150fdf1fbc46649fb8ea62af24face4b1cb91b8e0c181470dc5017e02f878c93e7011c45649f1955a02b41dd83a705be0b6c2ab4095812a2aea4f7c43705a61fbc43149ed87720e9a4f5c7e3107927a64e2843493bf27541c449d7906a3a7c4e389cf9d5a3af476649cd82962a924e4c7fb13a6218a4e3c7d90cee14dc37b83b50aba0df2227c44f157526ce0a381810c311d463a882d2935f09ec55d499585ce0b842ab4991955a1ebc58d83a6931f349469d497f8b0626f44bec83b16d220f24bcc59313ba21724bbc9bd154525b63a8874692c310dc16987e30605256e47985e70b36185a4accaad015a0ee43d749578b8209b43b7495584722bdc11f43538b0620ec0c1835292a715fc18349518cc21d3c3a4494f84fe09543a4494b936a15c63f3816d907205b442044179556105c20a85d30ae1251655789b5120622ea49fcab1038a24de27f839c926b1a3c353857b15450c6e55787e70ca60c6a499c24b04ce08fa2f6c66d0bce297c3a045118a2217b245dcaaf0bae22ea498c7cd154200b444bc0a701560b320eac0a70156225a0e9c1d503a621c2497c7490e8e19842ed8436925b19943a4492b924a0c4c1848306924707440cf49158bd201fc30b48cb858e232c1bd491395461dfc576816892232aac154838b06c9036e2f480db0c2d243e0a8815306511d7621b875d10b5242e0e581c910e1240655289e1071123fe350869d059d23f609d82cc91f70f4c05083b08ddb2a944e786ed0db923be1388244852b216442e82950c2123962ed87590e85237e10882130f85235e2c0830691930fac1f482cc8b7f00c42df489b9542029c44d45dd868a029c2ee48c78406083c30e46938d2615e2462c9e3096622f22a8c6650aa122f616984370fe2218a45dcaaf0ede1dc43f1865105a522e64838909059d22de3ee87b8916b176c3a8887f8e962d5c3a3419f815a21fa0ccc199033e1162459c24f015a06e412245d792de25c416945c98bae17221f9c3f307ca0fe45578a3b09c522c634c89b71359) (ReplayFast.packedGroup 6 0x2a144da894b090d276652a89d894530f3c4ee8a2489df26f42774999933e26643b449fd829627e613c855493d726fc41d49d790760a6441c465b827a2a8a044c2cf0222196c04444d589aa2a92453c7f7059d08d611a86d880bf01e402f4297852e2572276c51509da13aa313c6270c4a2af2441c253027e08f242dcaad05ca154e1e783a48a2f10dc4f582d280eb01d4168450f954a1b9c330832a8a0310dc51544af9c5238f472589d6890f10dc16987e310811136482876c8817296418143879452210215bc487157509fe13f8748804b093c01242818dce0b4a029cebf10ae271c7668ecf08ae3ad475c4025955a02b40128165154a24d4029414780e225a2061c20703d21862029caa513ba166c1c4402583722ab4056805313221ebc1e98025154a166c4ee8a25154e140447c83a7028e0adc552859b13ba2ab451c85110382070c54a887113fa0e1c55289dd0b362a1c0618280870f10dc30f89f713f217ba15bcaab1426143c48882b7154a0bbc33085f705a21b64353868f0dea0e1c55142b7886e176c30c862908810a062f08110804b2ab40568053074e2a344e98aa7155a02b402987af0a0223e41d3814705022ab4056814700a62a9c3d783d1079214041d382b7137a145c54785e10382070c43889fd0c12000453c802501862aac03880ce856f03fc257823d04d223e452c89d9056e00ec012851114f2021c4418a39146a28c454a897d10b624b215bcaa3122606540ba816f021a058424b8abb056e246433287fd0aa61d2215bc9190cca1d2413f844d0b110a0645389bd0a2e276415b8147155a02b402987af11f226444ec89bd154e0e9c51a8a310382070c43889fd081625f43578280856f2aac4418071055a2a6429c883d056e10dc20585db157d229e55680ad132212bc11e82690f5e0f441d38aa314b2229c47c89d9154614442578a39146a28c454a8281032e244c01d87b6914f2aac4538071092a125c55c41a599ea069467b4abf8ec21d1a55cc0bf0a811ede4be840b886e133c2ed87590e8d0a0647c82811466218c45e85db0e821d1c4a487590f6e18ec5544281886e102c26785db05021d1a061c7f701852ade6a3875f1a91145e4fb89f913560bac1768a78889b113c28b844c956b33fc680873519c60da2559c1751225141e28382fc954f051c0e28a590c212a7671b8e471cb118e621b86390b492a6e2f08740861b312c1864501849e14040a38aaf121a2ab40568053074e059411d8aa509061a9c4ee862c8a032abc55680ad00a60e9c0a38a9b14721404555824f00e20d740438a79004a033a54dc1471536051c52c4a9b838a184254cc03b019d2a3616f82db14f1102e21b84cf0c4a1d643e14323881600ec1914a819bda380a53eccf50e0233da521c5e1059d28de4cf899909c500a60698029019d284e555806b071e15022f6ccf5032e33da293ce5307423952292caa305a222141c3c03712250b0e29382c306f62ca41c340898626284a041caa50cc6259413b86e080a72ab405680830372014a041c24f02ca2a9449a859b120101de7548eb880a72ab41dc8aab028e02b403b8089147e28e4557824f0a22014c55680ad0382070c51b405382ca08ec11f8aa5126a272c1e784d100a6290c1dc8aab147e28e4557824f0a22014c04183cf154a0ef41d982c314fa113c29285210bda28b253ec2e50a2229044ea89fc9487246452c89d50cda25744bb89650e920a5c3b1c76305a5290655789bd137e2a4455140538dae07e4031805314f528de1e78a7b09a1272e5218aa492f30ed41be46db954a0e243368a408c6333d437e8cf681132ab40568089049e059455289d501122ab4056824f02ca2a9449a823b00ee051c52c8611079e13441728631137a2a8c09c8a7b0f9219b435a43839a3a349206ecaa50cc21b84137874a8183282c50489a0811301dc55680ad079e134417382e114f101de0a383830112274c55683b9155628fc51c8aaf077621ac4bf8aa3021a000c288824f078e02b403b8aad07722aac51c8aaf077621ac4bf8aa3021a144412783c7076602b40b289cb14ca09ec2c8885d10be23e42688a9502da1fa42128427092a29f406e80c1146d01de552859312f223e426886db137e2a54215842503e601dc0498a808db72a9441d815b0cda1b62044c383028e2ab41dc8aab147e14441278a39155e28c451a83c7015a02240b2823b154a1a9c4ee86db12ee2a344ee88f9144a00244348437155224ba546c4d10906009c2b48aa3021a04e40f98063059a021c21289bf13f92a0603482d0946f1ff41c249fd93fa26924bbcaa50cc21d2413786e08db727dc4fc89a1135a1b444bb438393a62ab41dd83b91556051c056838314b218440e28a368707093c1c18147155a02b404486db02ca2abc5528a81028e2962540c61111ba147c48c85210cda25743a487f11493080c1694969821a07ca46ec4fb09d51d5e435897e87072ab40a380ad01f202241c189dd154a093c0b24383955a02b4127816504762a9435386610dc209bc52c874881132ab41dd83c707722aac0a380ad011223e4268838312d228e412781c1038614444388a9514922ab41dc8aab13a628c451a80ff11ee23c433287490eae09bc13f885b11b9292631e89d3155a2a9c1dc8aab049e28e45578a31146a0eec1e384af168223dc47885db0e8e)) (q (ReplayFast.packedGroup 6 0x289244ac3cf14651fd635189348a5314a44654717912a1fd2220c7170b9e21ca1e0caa107721102021c04307811e8e3d18aaa959b02a456643e9839e02e41a287c6854b0fa41a082bf05492ad61e58ab48e071c0c67b43cb8fd60f2a5ddc7e7136a20e25dccab10b960e725dbca3915612ed6437876c97670b541674bb19cd610225d7c59b0b692eb648f891907392eae55289d50bed2e7e5cf8aae97530524128c0470059091e128824715752e9e1898768974b02ec2ab4a95952a2ac25d1caa50f620a5254ac889147e1c4c54a4ba181760b325cfc5d70ca215125cec64b0c7d2e6e48c8ab097330a5c16946118c222ac236fc6eb0dbd2e5e3f989cb05a52e561fa83f705992e4e05c878c9063201441843c1813a04cc55c435586aa0f042d385ed19c12d1648189d31161159e72c81a7968a39a42b3405199ea069c67b404b809601440fb42818dd60a023cac7b30f292c763918721059d178e2f187df0f711f3e7078b1d1c21101e3e78406964f2ac41ce8b2709cd2e462cd885c971f1aa448e89a0971b20544df89aa95a72a8c0b48ad302cd1d163a38b530e892e2e09c813d0599035606a8aa083f304444d0404983e601240fc4b819a621b3c69d8d50939f02e443840e79542312c07347c18fd2273a004c7c100112df619b8b7989fe13aa5aecaa50cc6278436c8b5d0dbd16fe55083b9154202ac2df4b75955e193c2e049d7815a2c822f2caa50dce198437044a18bca1cac25046c59a8e3524362876515790ade24582b68d77355c35d8d311a751b8e41d89d70dc60b4a5b9c3310a46170a570c24115c208e25b8c3fb11512ade16685d1005918ce55b8a9f05a502c60588b6e88c73b14763863308c506ce55182530efd06be0d781b315752dbe03f878c95b31fa4756435f95560aa4555836515b20d7a039c07315412db638c8a3f145d2da63928a59145d000e001839b05a11fe63fc87b896cf28ec5174b6382022d7e12e81f296b326f44d64ac1955e0b3c4378ac096ab1efc3a4479d8f321e743bf4b4f8d72385a19dcaad07720cec4c84b4d908205b414e82d2963f29643b44041819e01040684883815a220a561cab103a210420dac32d015a0f3c56141ad99ea33dc0d681b505a101660b080590efd016e0f9805b03ed2c462cd861a95df013402081f0806b00d4295c13d02c10dfe5588a590a55039e186837f01ce316a52ecaad066a27b234bc6030d2e165c46b4a51954a278422d88a709850d6e555807106b6143458f835c938f13fc1ae4117954a045c0c781888cab0bbc1694053938e195402949c7955e195475f88571622271a257c65514a22bbc70e8e2b1c2e12ba414c655138d20165288828880f2bbc52884068acf29442b347eb94ba1faa33cca4d0cf10f6e52683da87bb29341ee4357949a2012192ca5d06ad0c5e52e83168147297405143238646297452683251c4d0c061918a5d06010f6652e832307b10f0652e832307810d5652e832306a90dfe52e832306fd0c3652e832306190f7e00583de8fb319543ec44fd8caa13f2339c6550ce519de32a867690672bbc419483195de20c2204ca51081119665288e710cb12d165778e9c8fd32bbc74f42ad8fd20ab4555402b82c200ac0b34145828a0524166447388e626fc29f4b4382a2054c1664b3f879e134259ec2d30bae1fc44b142918e421c8c55287b10cda0a4416788ff024a0e2259dcaa304a604fc0b040d581aa2b3c0694a838fee2a0a3d1c7a716d21e8a59cc88f11220b3a59bca59089b28e42264b3581220b42449caa3007209744494b2d95560cb422c85409657166c4f088589653351c1148d48964729dc0b2435b955601c4286835a8d3f2ab41dc869e9643093c0b245479562148c2a34b19827215ea58bca590cda1d2258acaab07721502348c691155902be0578aa0953b2aac719839115392c4e2eb89050b112c462de8ecc961f09cc04f823e961b0c8c52e83550b4e0f0439a8ce28afb16342be8306843701a410d81fa828f14340a3431f863e380c6f28dec89832ab41dc84c08e0733d42f6870315450ebe3a18b630e81029e55688f907560ebc053887095371ecc3918a9a96130c244d04b079026205c16747298e421ca4582c0ad049e0592581caa1155a0d0459288970e6d2c0640a89a695ef2ab416e83bb09eb13d42654ae98966148455243d5936a26aa005ca5d07aa2bdc6708af315d2002a57bc35700152bce2f68ccc95df3a5c48f8e9894bb324c0878c9486470c8c5504a4d949a29745554a5194a22a82574c31701452b9e04f827914c92afe0a48aa304a62afc53242998b021a0414c883a95c71cd46674adf954600c42478add821a058256bcaa50cc21bd43704ad1955a02b44f64acd827a2ae2565c3c9076112362ed861f0e82165c2464ac9954216fc53c4ac7942624441684ac594b2246451744bf897e12ac4d540e798e2039c6374297852e2592561c3b907612b063ee85c0957f2a8c55c803102e6244a4efc9df154901160228ab9806200b2096c12d02f618624f6c9ed15592a9e30e812b0c2d2a565588a5b0c2125b62ed896c854324644e98a590fe2259c1508862950f2a944ee859b02220a5201ec02f007a00b252ac3cf11f210dc51988bc948312ac242427f923229644e9866504fe2592515c9b5148103865578427084a03842274487955e) (ReplayFast.packedGroup 6 0xc741ab8c4d0fd6028c6438d291a7e35546b483c3173e37e47038807101e2d3c6448e3d1c96209c3eb8bb107b60c8c71c8e471cb2069c41a83e31d7a3aa47668eb909fa3b2429b867312f2157637b855c819b03345564c038a2228e421240e78686216a057c0af01cd1f066018c690f8120a6634882886ab3184057835480a731a402944af980631a42574b0d98c202bc586467f980619fa407cc03101d15ae601856a864702bc6018c6106450c06057830087b302bc63083d8861b02bc18645a798c2169a1efcc6107bd002e630800b1a3234ba29bcc690a6d1576634855c9913300c7144c8798c2345a5c9cc611a29178e6018e2a80f31fdc2f1406180f201845c94c8594ee274c48689b5135a0c2451945658d4626d453b890d102a1592641c309135932063f888bd1682217a2d1c5a30c390f5e1eb80b709a11d463a7875098ff040c3cf421d821a13ec21240cd87a6158204ac429012a10940668428842f085c10e85c098fb02b45564007800e2aea63dcd531a3a14f263cc9b70d32268a63bca3900e22aaa110c221157531d648c870a98e72a942cd89dd0db916362c689528aef15dc1314c6d923202d2635c49902c12d260828b48883f26d448689a2883b107420f835c8f9f37e43e74c699e0e2984784419b956229dc48c876a833306640cd80be98cf08a411282d097a7147c5308bd298cb07144004c638d4e04dc5524c619a16071c6864c5f955a02b41dd83a698bb2ac41a18523187b2ac461e84e095e310b457884289883148c6204c5995b23af22b6c9bd0ad9315e351870a91fb2abc4b7876e8287050c47e43338cea19e202ec0810666017262ac2cd0ba210343e34c538fe2217a628c3a51541313e1f684fb1521313605780e692bf349c69d895e98932e7c7034a91955e123c5484c4781421eba622c81b103a0b3a621c08106f531061f6834311b930fe55789b50edd30f659784e498770d0c5564c3987da200261bcaab099613444768bcf0b4123be0a588ee986b01cc03887a69867275448189a698631aa431f4c2f821e04342e04c2d8766132a295caa3006214aa32ac39b11c21952615c03b007220fa614c2631aa235923e6c4df04750e563e6883e823b06e412040fb823a03ea131c263072919e613186788787098c1e1480384c6200a18ec26306390c8e1318322984f29645e94c25850e1b6232ac65505a1308e35187b50db90ad615a829e984324644e989aa817b02f41d34857815a2a82414ceb507c63af402988571d5220a475285bd1d992b960e2824f15c9307e3dd866d0bb60eba60ec9dd03f100fe1c2803f06f5306e12688ee901b110c2c888bc8f8337b47048657100e38ac4068e3b1022392c4188e5d106a2ec43e0882880cf04341268a7900ce07ca60ccaa300722cea60bc0f501e22a942cd85b480ff072c1a5807f0f911aee3638e428707355435d86cf07052d5611e857516a9305621b863d0b0625f2609c4fb0a3e0d0c0e284ea969314340f94929937e24a448f84248dbf2a942c986de8dc32a9433186f10dc1037606e8b4912ed2dfe3d88b1d059e199c3a5470599ea1c1467b45f7954a166c3da85f692bf087c6a8495b8f76256a4aec95d16fe257a608c4391d69303e2c986eb0db9303600282d295532aa41b4471f8b2a2f2a344c0eb01e21a24324866714451c7638e871f059d171e70785c71c21302e3df87b108c13026335863e980f1824184811115462a941268164958b1c4c5624c0592322682419cbcf0ed1098e6b982631ae1028e41980a315fe33aa051c0a31a052bfe67a8cf719c62bfc6704c039c4a2f3c7114a2390de288a600c33713d92ffe55786530fce2ff63b38b7f0b812fee12680b7027e1d6a5fcc51114720d825fbc6290c5e0b4a5facaa3007609740b44bf392322a0a5f8c7bf0aaa1eca020caa1049e01025f7caaf0a8a2dac3b84bed8c02180c1674191832a064455d4beb921a14b45174be990320e9a5adc9ab16b626825f3c14b04892f9605682530aeb15d411e4be3849a29e411d4be194b21c4c18187510e9116d655281110b692f7e552859b179523be0dc88ee97bb1efc138874697b7069c5ecce591cb61b1c72186be97af093c2e8823a97ab2754140868f0dc92f4e33689d512b92f4603881f2979f0d1c5564bcd849e02b411d4b0b9672178a302c60516162a825e5caa50f760e225e4c0ad15412f1e0568af6834702dc4fe419b8336068c22c4bc58a221ba256dcd47044a35221b2caab06c62b6c1b24bc38a160bf2572c23b15ca0902585c24f0475200655884fb164d1fb640087ed1a8e352469f8b0b1a612f065578a3b0b812efe1278b65838a0912374cab109c62d943744bbd8c02180c189411b820a046a554cc5b015e0c32526caad06822cfa522c761155120164a1855b0bae252447247e9955e156c55e8a450a89196640287e887b719643f44395872a0f6a192c3251a0520ce0518d048fd31fa441943e38fd23aba1eec3dd149a0f8c6fb4ba187ba37ca5cfc3dd1be11026736840894ff02e45d049e793ce29fa131c263154124c60088930966f03e45cf45e381e6178a277c9d5123213ba541cab1038e2c7a4edc24f14f208fa440c24f015a052c477409d95561434440400993b60022022c09d008928ce4098a82944b2ab41e782d7075911362268ab0926b2cdc55848cb879e)))) (q (q (ReplayFast.packedGroup 6 0x2a8c086881504ba2d844df821d07ea151c018816102663012494c32315d62abc27d8aa3021a2ba440a8aa104ba274c494830905b202bc55188151252318c64a8b8d06422e5265ec3690b4d151e1a184fb0a8e0fdc5ca88970396018c3e48c3d03e607f42f48a610e1a1d543d98746997707240e582cc99732ab41a1855286472a8455189d30646318c0988bde86470c8c55645538aa62ab265bc03b007220e25cbce531caa32741cf8397035d2d864d38b6113552c0e4da890318622d844d347c19caa38c43e04aeb902a2c0a3a7cb971d8d1a1e33289710ca21d3c34340b381662dba0fac1f515d607da651c5a71a4d24a63848929134932561ea89ab137e1092414c3db034e20a263dc5a70a790a4614889a0980b2a943518bde8cab394c72a85270ca90a2e55287b10d462ac41458a77180931b66368ab08cab239c32a4b999c2e322471b48fd947223f22dac7e7187d13262c786d885172ac448c8aa5184e0a2c52c866d01ca17c43a487411336080c262c6db1731039628c872b024a16d2042c0e513a60212257caa3049a04c4569428598ce001431942839c0612ba04bcd2718f5021604b8085098a0a0c14284c8806b00d45514a4994922a9263dcd31170234ec63d4c859c8e159a131cd6504c530c648183d4985b145427884e4984729fc1224c0f972a23725f9c9bf13550f661ec86789733020c5cc4b9d937e0872057c91f1232240c05746ad849a07143564b9788ca119c16849f9816e27e25aec9030c592c0e4818b0313a62d841ea4b0393a618b255ac91f0f3b18b4557475b95622e544004729954a1ec428744f589ea2ab237bc7e7147208322f5cc0f15490abe15785a08a9f38e47238bd90dee3962231c7970f361e7455e82fb032101e63358b9c80db2ab423c8aa100da0d0c1d283d30bd62ad43d9854f15d223e440a847508d6274c03c8aad08f22a840368343074a0f4c2f58ab50f66153c57488f9102a11d44e98697163a2b141c68a611606118c332894f15362e5a03ccaa3043a240c3ad838d14c22d7452a8b030e5201e45f68bf2860f2fb41678597060d2fce2cb81ea8eb7240c53b875a972f16a44b24b038f66295c2464ac5923229dc5624ab5955a11e4550806d06860e9455a85ea95d3246c5194ac58d322d62371c7e7136a1b8a55ac5230686205423a89d3037e14ec1c68c410a22246453b8a85155e295464c8c85192a295e30085c893fb27f455746438c86197c61849fd948e251249cca3f15891d6e51c8b6887630d0c1dd80ad076100ce019802c8c2b027c127875a8a9f17ac55286a300da2a8423c89d3155a0d0c1d2885b11f20f4c2cd85f70f6a308c2a786010c0618522a7c8f90c3607ac0bd88f90a9d24c655787e7136a291c2e048c597da07aa10ec21d155d1fe61de82fc8fb70ef455d471199462aba371c651127119fe33e867e8bd72a84036847b06462ab2259c7db0ff1118e25988c50b2210dc2214323838a2f3211cc70f0e220b3a057cc65155d01b6558806d015e246453b80b483b70f2461640af954611d423581db038e02ba0edcaa3154211ec2bd80ad155902be5588a59126a18446468aae80db01b45588a770d322ac448c89d316b101b6558806d147e322a036cd5d0472390c55889191dee3ad405787eb0146321c6258aa108ea11ac23c847b1a3a34a42f581c7037207046988a5917e624d469f8611133226744c48aaf1d4a2bc46018aad1cca2f1c646806d021e076c05685551bca33346048d470f7e039455a8d55004a2e4c6b48329164a2c0c69283c305aa132c69d8b9f07660ef46a88d6504c637b432b85e30646296423c847b13a612cc5748aa512ee277c58b866d0b3e080c49886e2864737e413f8a33182a380c00182cf0bb214843a38aa519c6083c4fe826902ea31c462d846319ea0c8a2f5caa108f62f3455642399562295c48c8aa108f6274c11c81c70be2266453b899d155a06e405685550f7e2e5c3fd827f184e2a944fe85e710c623cc65c88cc84732ac448c89d3047229dc34c85eb0e5e1cb465b4cb9936610525cbc91913a612cc5748aa50bca177c5cb8c26996f26f462289ac84732a8423d8bcd155901ee11c807b047532d62668203162d32ce0e28a82996304143cf4caf9462184247dc343077623ea5acc81516b132b65e68aac99571c9c333863e95e32bc45574ca9816e0332208c343082122c648188b08fe32d5c3f84ae399c22b8c5524ca7838e1c94126823a992b1aac64a4ca58aae1382651c94b128932861848c988d5b09e43564ae386022b8a0bcc17902c5327e05d8a78993b149c1688c9b9ca60e6c72a4c99936a20544d64c9783923242524c9770cde0a5c524874095c7169c57183548fe303f408987f08007394c72a8527000616ea5aec0f901fe1fc247ec7e70b891f7e55787e511f91ee63ef87f70f711bd655286f516b93256396872f0baa14b43fb8b0a99271bd437e82d298cf351c6338d4880f301e458e47f18bae259c2c487f10cca0b4a648c1010f3d323e1a1838c825704ac0bd86dc926f2ac419b8936991b0434601426f891a295211ac26f04692cfe19484d095172f3c59f433f867e2a2c1694c8b8e2629643084c8199020b4a634ce53072e3952630c4371019218e42f8b4110c52d3e124897984d208f237bc3911c610b063fe896316ae0b02191c3df0ffe) (q (ReplayFast.packedGroup 6 0x2a8c01881791571270621b88bd0b22110a49fc331127d25ae4e0896b0edd0476138811c99bf04fc5f24cdd9742381a312c62505a52b5e65b8ad70efd103620285cb081a2dba576caed154929a621b89ef0b2629a266ac13f10052e0655287b10d4216541c4422d954a198411686d904ee2fba29dc4ff066214ea59ec2cf1172192c2e04b278a2228e45934aed91fe0b3c2cc87b107110ed61c68a610cda25721bec3b506f91fc63f88b3c82c3148c0b046f39702098a378c6f10de62af2095caa502562bb2599c671192d150e49b8b330a85334e599839c998f0c341b44c8b9c0e0d4670d8c36869f0d3c1a88a7f19810e861a183a08a870cdc2a14c8799aa38da5edc0390776033a356c4ff00e207da1d0c51f09c10e5e09886ac835f0e841cb81ae978f31547254b0b8d822f6a4cace4d1cb906c667a81b119ed19a633d89290d7108866a38d490cd20882143c28719e9247667a8c9319ed158655683cf0ac11b762c786dc901f26545564067802a0034033471581de03d45854643923a1c543214803838a2f32344c0f50e4e1a221f5cbc71559046e1f581c102350f7640183dc863b0c741ee435790060d5a29bc31d06ad0ed629b83b48bc7178c4074c558bc638f261bc5e31c750c961928c868147028c64343c39ad60f0a5c9cd0117250ea61d48c3697d7073462a471d94ee2faa160ccd315590afe15f82c081131c740444c4f8d56331a620ccdd155930066008aac91cf239c5554b2f965e2ab247ec8fd155530b66168ab083b7076c5564ac593a62b123dcc9070f71304e6458ab08def1bdc55541bf837e3102602c3e718252cde6008aac8ac7124c4df848f0ac614e254ec0ff166d1816301860492130f9409a848f148122060dc888080f3242403c495f980a3ad204dcc4f155d01fe04d807e8d2f205c34b46938e42242433586928a9f153c54e409792be025a663caa50b321ec44ef442988522aba638c1cb00c607ca03ec06300f903a66388c6f198e03a266ec3370772264266dc4fb073921f6551812f10f9306e0988c1a8e9f1d3c762497592ea3b1a524caad06862cba2bbcd510aed0a4655286a30f62272c524878b05212dde55789b50fce170241bc83f16ee20da66cc4fb172a0e7208ec24d02392b3e27c8b26952709340e2824092d3082c3d145b78df616da19ec903155e13e419e8bac8b4f13ec4b443e18b4e0f82139c27303a22552414cbb1105117ce52f85e70f7619b41d7400798d2001c2f9482d905a2a4a3bcc167159e1de266bc03b12f9322670c8c88860b0c142a94cd59bda26aa333caa50f76199a576c58f0c410f5648683d4885b04444d34427955e10b45768426835f06bc16848e78ba6239c3d14cd394f632e2279c49709e60ef413282fc99a30fdc5ca8a7b115911062f084408e232abc5238710968f1f84432883e8e1316a43844a49954a1a8c3d8866d14912ace45a830305a526561e789950ac104665a381188cf3298452c867484632a8c0988231156519d6558834318790dee3a587490bd229841bd464d8cea19e2233cec51d8e15cc23384650c99332e4da8c32999310dc6294cc7800a2fda661c91302d2043c2e04cc1971608ea623cab103a230f259ec11501fa044c59e4b2f87a6311a387c3e31d790ec61e782d70761092612482448ceb31ec33a40798e1e01e2214c429165e108a647c7f71655305e6678aa3154a338c2f68cbc978b02b42bd49ab9c0624a2239c26b086329e41224401937e14fa022c045080211cc53b8bc515462abc086843113a6205448c89aa88a32abc2818451084d10c655789d3123e0f9c2188b8c978b29dc4e9890d07aa20524d5c9ab178911ce2008045156211cc2a38aac88e7274c48f83e7155e26d45b088148803011455189d30802318c6478aaf021a3304661881508e610e421446678cce305a661c4450089330655883e718c9323e481862c88032a8c12680450802330411d81c7038a330c557810d191d33167298e55073f0e5c1cf8aba991f2ac421c8c8e99872a8c1268cc1047607140e38934850737e435c828298d72a8c01c8c6a99832ab40568aa0991f246452c84270a221db2632cc651561151e558851f191d1006222804487ff071420083ff0a8d325601b8168978b2f1464a4b9d862612660888708806b2a8c24c803493570f545ce89aa997f35a41e148a9838229e419488a898872ab41dd80ad179a309e54684f4980b30442228af095d333fc5c94abf94f23242218c91f08621ba42888422901b13c427547b7955e0f9c10e4287850e33da2a3ca7f047505861a58c42808b05845588919008a29dc05a404582c22ac448c8aa31542097455680ad102a151c5388a6b008a04c44eb8a6504e205d40e387bf126a09fc52c8aaf0eda04344498a3102ce2fd44df87b6808b2a8c0228c6313a62f7a022caa5156229ac5388815015a2464551825d13a62f3411e8be5008a071c3df8521162e24d413f8a590cda309c101875d155e0a5c406810d05a6214c36d86d9130e1bf40ad8ad312f9151e55081611546274c2a34a8387661eba494ce171911021601c81b2808b2ab405683cf154609745e6823d17ca071c0e181c1126a29ec55783a506522afc0188045010a244a2a3cab112321c245418c63179a2ab2191cab114b214642f841619542274c191892914ee02bc5758aaf155a) (ReplayFast.packedGroup 6 0x153c72587d710510396551824d093102160428aa2812b025414b81c7154a04ac4f2866d15461bec0728725051609640f28aa50256279414b80e50d46240c55180950df604920f2caaf187a29841498b811639049655287b1071207943c5829113421cf439d828f024a2dfa072caa3012a04ac14b86fb03ca071c55289e50cda1eec0728ab104b21c7c5518aa5012a04ac14b86fb155a27943dd80e503f22d7238fcaaf187a2984149811117bd07e655886a710062a82072c1e5154a19b444780e5123228540fc47178e3e2a9237dcaa513ca19b423a847b15421bec3928ab104b20e34530829317022c7237dc1c7178a2ab237ac7e710711b6e11b880e852f0a5c55289e50d462f7a2a6c9190a991b66482854c894b31945574297852e1294552812b13ca2a8c55686d9154a1eec0578aad154a07143508679155e332c40a46d999aa2a82350caa50cda1b6c254c74109521d2214bc4a5154a04ac4f280951562224452c8aa50cda1eec5e585330bb61b6c2ca843d052d12962528aa5155a1a9c4018aa08cdf2ab44f88bc48bb337e435c867e8a9b2964552866d0a422c5c36d84a984060a5a252c0951562223c448811115491266086816686170b7447d421788f23142095c30b012a04ac12c821713ce2a9428f84990a3e0964598838c89331a8c1c6891f0bb10f3655683b3079a1eba21fcaad10e20e6a185caa513ce0254448888f0256287450b84990952085c2a6843e825702545588aa5042e22243928bcf0f621294185812a8167018c059454d91221c5a252c095156222445528217111e279c53b8815087e313c5ce443f93ce11e45508c7d111e2f3c4488aa50f620d3426888f90b36199c4628a8687ff2a8c247810d1675085e04a854d0cde288412c81e513ce2a945518aad094a1a8421f82170d4e0ffa350c0950a9a19bc0e38a2107422ab2252caad1442071c59883a0842f071c61e84e509c22abc288891f0fce26d410b84a48d1b30f455a84e08cdf02542a681e5038e2ac44478727143628545568aa3154a09345838c1d027e2f2411d45d987ce1e722a6caad0a9a279c5528aa30bb2247c59883e7155e18b435383fe8bb32a8455680950a9a279c55285d919aa2a8a2ecc5d90a8d188e1dd8a248a9b111404a8ab10a9a2abc447889113ce2a9408888150c4614fc4df843915e1188e04a8aa1179e2ab4056847916e207822a6caa1012a2ac455680ad111e2f3c44889e7154a2a8c0888815136a24342a689ad08f2220c5028a7114d60e9427a87bf12ee23e446583c710d210dc522892e87ff09341ff45f78a3e19d45d2880e8bb322444478a1d142e12622c9c4fb038a0e722a6c891111e0444486862c89cf0ca45b744a5988a188a239c4150df61a32225c3d30d3d10ce5588aaf07ce13ec0e284270866139a224c25d15b90a5e4b28297129e0b4a04ac045012a01b20f0caa304a604fc56f8be2812b01144f1846915462cc404a813f08f211ac5508253155a02b45e28449183207845ed4449954604fc5508bc504a620542248ab1154604fc0568ca711061efc1298a39136a1f9c01284f5146e0cb44768ad7166511265578adf1151084653c8bd68257112c290844914590256022847915422ab40568095155a02b457b4095812a0ee427a409595460114550825308d22ac453b8aa50d461c94598846b0aca2abc64686e9155a02b44c2861108f6205423c87b1094e278c2cd8bbd0bee12940ed84f50e7e23b41de812b07a613441a0810d15be11cc04a412b8256188431e8211040e1e8a284c86f0dd1136628487f8899b102c55c422d85d608b2250c3b3159511a602c8aaf07da2a8c247821c80b3011402c84ab00d908b62ab8bc480b3011423a8058835f178430b40dd8ff623cc5954059808a01b4550804500b22ab45528aa319be15942a34059808a2a8406e8aa1155a011428f834300b22df448581c916e2225c60040dd955a0d0c4f18aa319aa2d343dc8aa501ba06bc5ef40dd955a0d0c42d89e3154633545a687b9154a03742cd822c835f1ec433686a111fe2c742ec84cd035e1d02116caa50f62240442e86a1086e2c7411a8b170cde06be530838c81bb278c42d8b4d15460974552866d155a23e41d2847708d203742c988530bae15341da40dd954a1ec43368aa312021b6447f82d910e204040b386f51992324a02cc9e309522a8c5568cd506862d342a387251472147c55287b104ba1f9c505847708d2242c27588dd09ee13c402c872514722a943d887e714b6128406e896914d1016602c8aad068633543d886f7078e29242cd85db19ca029c1d58c970c0e19c4310820f09b1016602c83c70b3608b421b88cb10ba218c05387fd0202325c01f81670ce2309202cc46908ee0b745518cd50e4a0d0c28f8aa50f62097425484a713c616842cd822d086e232c361886302c601643fe81af0709282e5568343169a2a943d883a511f20f4c2cd8ce5174508b65528661046a282c1164a6994d223ca4b4c5df11aa25a43a34a0b94161d22672c5fd01861e8a5a6caa50f622ab440c83a511f20f4c2cd87170bc2180430b4717954a166c4098716966708345a685a089430b642508b3310e132a611a8748873732a455640b385d602cc43841af873606ba5d1caa50d462e8a38bcb0711fe17d206ecaa50f621c9438b88ff01b92ae645a89c082f3))) (q (q (ReplayFast.packedGroup 6 0x1c5b080af0089016602c8aa082f319743228a228267240c3f8405993a6001c092805915d5025601c83bb01a10166556804500b202541cb8aa280db1d542f4887e80b3016455187b70089016604a80450266274c003804500b22a8c3d9870d00da221c44585e714be0c243a383af0cd6103c6228bed0b1a1d443f981dc80db274c003870d154601140928059155a1ecc5578259012a205412e8893043a13ec08683f707ea108c44b806d15aa33440e580630cf21f240bc81fc82672abc551825d043a13ec0868c71172a04cc19041dd955e0874086891f0c6a10a20bcc5e90eaa1d1a036c91f16c226c44dc87b30e1a22d412c806d02f207744e08a55086e23dc4788b4110c632044fd87fd051a0c244a982cf0cd60dea0eec91f0e1a190c332830312f619e44b181cb051a2ecc5ca41798e1a1ecc30185a916c226e44d8817911ee23c430789fb10fd05e63d9870d116a05e44e0860d0c86130c1468bec80db22d40dd81dd0aa205e421b88f711e22d0464086210c56055c4be89b9136227ec55e8a4f0e8d01660228aa300da01643db41798aa227020bac5e70e8d04962358aad02ea2abc022846904b202542588afb13a6001c551847508f2240c550825d042e0f240928a171122223c6504125871a14541b8829f024a07240e5889702f20b32092c39d024a13dc0c841e58a2213920bac04509f60fb4551810d084a0254217897308d2096457d89d3000e11e40ba89031542097456f8c7102ce05c464b82cd057e0a7a0cdc3b307921eba0bac8150e1a274c4818a47155a085c3d988b514aa25c4371404593a6001c5588175008a2dec029417593a6001c558817516f6014a0bac095095601b205cca7917cd014e558872514b2066a003c09500a612ac0038aa3017220540ba89030c5905d621984010f6d02e6551809500a612ac003813115622ab440a853f137e26d455780e502ea155405d80b9119210e45784129903214fa093c253178a02b40e38b5480a72a8c04a813100a62ab44018aa0824b2a8c23a846b073a08740b38511136a1f9c6174097943a285c4d0401b8036025a091c2ed0459025e00c801d0a49014e558806d111e22445e78aad000e2a8c04a813113f22464029812315622a8c04a8aad026227e4003806d179e2464448888f00a6025c5504123955e18b204bcaad154604c40fc817501ca26fc5804053955a296409882171542205447c8883178a1efc0e3827f04dd00d670d85e2800f2a8c04a8007155a04c44018aa0800f2ab4551809502622ac41478b7b179e001c557890d006a0254551813118862a8201ac815150a2ddc3f389b5042a2ce44fc81270242048c4be8839154210dc47680ad0bb62fc41d58616800f025409284ab097637e455185ed199e0c5c558828f111e22440888ce319d62ba469880a31a5634fc1c1800b0fda357465f83dd1112390c77b8e65155a115c1418095024a046c25d8df9154609342f68ccf062e2ac4147888f112204446718ceb15d234c40518d2b1a7e0e0c00587ed1aba32fc1ee88891c862dec77b8e65155a04c450a8a05142229c4535899b130e313460b809704c62e847038807000e2a8c086824d054a00d40944007800e1f9c4478bcf11222a84551813113f204341268bc5015a07e45f8817504622fd465b897d11da0eac24689c10eba19945aa400789761ae46fc8de51bda380c4948e1b18aa392c3eb85e3104e2ec41ed8457154604342558ed50972128c75281e515b2257c6088053088a125c754842708a2069c2868e311c6e391c72c8e5518d2001c44f889d032221a41ca8cc285070a0c6f288150d722e7c4048e0707aa2a8c2f68ccf062e338c6758ae91aba313414b88151daa3a9414881e4852f305c04b82628523257c4df8c2085072a8c086824d02620a94257803502ea29e4120412994fe2f8a092cab1051e3bdc5568aa3012a04c46988a591232049409485f1038e2f145504129955e16f475189191d6a2a8c2f68ccf062e223c448811119c633ac57480a31a5634fc1c1800b0fda357465f83dd1112390c732899f1336261c76a8c4d182e025c1318ba102522a8c0988c43154104a66f284bd0fce085459c81211072228c44e87c0824b2ac448c8a5915460934147888f012a04c40948ab1012a0a3c44788910222338c77b8a7114d6267c4cd89871daa313460b8125012a224c55041259aba2a8c2f68ccf062e33ac5748d31014634ac69f8383197e025c1318ba11bca37b432b800b0fda0f7470488070bc62ab40868bcf11120a0c75287e7024a296414b8aa0824b347429e8aa11cca2ab455181311aba0c140fc812502ea0ccc5fa8d49153e1d7441e42839aba2a8c2f68ccf062e33ac5748d31014634ac69f8383197e025c1318ba11bca37b432b800b0fda0f7470488070bc63ad44448e43179e0a0c52c8aad052e2a82141cd1d0a7a2a847328aad154604c46ae8305178a07e4141829104623b147638333006e119463341298be20c8c0e38129048205d40958bf301c90a5e3898aa302622f140fc87bf0462102c31c8cd68523379433485d918aa153c72581a7104e1f5c754883117622b64029428f812a01b4255804485172324194802480db01b402241f9815a29920f2cde50d7237b470d85e3050504967218de5024a19a45e3882482572a8c24780e4824b379433485d918aa) (ReplayFast.packedGroup 6 0x2a841dc802918ee29643b5488d956224143c980b4809f2ac444a8bcf120a2ab43c486070f262a8444689ed14b202d43b5864718ee073402d804f10e1225655889050f261362446caad154227b41dc82eb1591221e5e7832d126a2aaa43ec9411d69215e4358a668f831f0455647a78f4e01cc06743c190ae0f02421cb8b0af51e3648c89d313411d9648c89d3161119163228aae8eab069c38fc3911cb11ade5588cd309c9188655883ed18c91546530851f12b9151e3f088428a6709345b2452d94ee0c4c3bc445b954a166c4f0845a89cf2ac41fc8546828f09740a34109954604240c7851c89b731343aa421b8372093c10d4355961a0d5455144d799b62ac2158c4fb038a1ada144caad07da2abc48f840509ba100c26d889705620a2426b881910e20b640d282cf05ea2a8c368852d10fa2824031888689af0ac440a85508513139c16a85cb05621014201889709ae137426d83ed123e205c2a8847d05ba296438f828889cf0b5403185ca85631014201889707da135c26e84db123e28845068af705620b542e5806305110ac64478891142e1014201889707da2abc26e8b3905ea2a8c0b386d085132abc3f38a3909661e343e384e70bd214cc552888d0b2e1f1c3c685e9102e2abc3f386d10f66180c3a389150c42008c47b82b10512083c13689c313f62af43b281f4911b2a8c34b89d6910f1e3433587b30d6915462028403112e0fb455784dd09b6247c2a88aa30da221f426d84dd080a100c44b83ed123e15445518a770da121f651c8b688aa32abc3f38a39138a2dd42a883a6864b0c9467a80a3062e333c6668afd19ed09b60b6826c8aa30eec2a8404f809e2a8205cc0ad017118d6184863485ef03c417b442981d610a21a9c35315450e5e1cb8ab090f3336455844e7801a139a371ca470dc521d6558833709c121be1f6891f13aa15b2037c06f1555141e1648506834b241c0d24469979e11a204ac0951541066e0cd8aac90a72f6c55045438a862ac2259c96b155d0e861d08ab088eb221c25943ab86960764052805e84cb099423a423185ce27ca0dec88f046101f60de807c804706b41d54019803a00640ce401f8046007c0ce471d95422a8c43e889b05991c5648c8aaf083e30c451c86ab0b6a24ec49e87150e3920e619985d8905300ec067425993a632620e6c511147631dc5b1416793a60962015c42b0056059a07dc2e105ce07341708a7b171603ea2f7c9bd0d1e14fa02ac90d0bdd009e045802700a9209e4468aa28ff32abc4828a3b117513a653084e88fe7071c5308a0f09c1130e2618ab088132f64204475595c61d521bdc9b706f508b61168ab08fab2ac465d893688ab2abc2868aaf054e11523e0c871166d19762488bc280eb0c241678c4517da235a015c02b00e903564de8538809f2aac1dc80650cba03541b0804f1669197655583b900ca0d7217bc65d05ed02e612780b88f732aac27f833706b9124e156836282bf2a8c12e810d08922bd40af442f885e2692037c06f071f0e3c1b040859546124c04247b7921a31e23cecab10686311a3bcc69915111dc628884ff0ed50f5e1eb8aac8bdf26d42f7475599c22a945518ccd0e6a32f239ec24f09fe07145e8473b838a13fc02d471f8e4a200a384c905155d1bee3638e328cd327844ae465f8e322d9a1b2c2ad06c9195e01484588c8b194c5e04643821e194c0b34455955e043422a4475878a11d2217cb8513450c56217887706290e0e6928d4107050d9e47c87ae85570aac1b34641937e26f40b346358baa0c1a0bcc0eb02f116d62da8aae8447140c111462b8fce271417a85390b022ce21cecab109f60f9c1ce45ff80e601943d1458783d208143d1455191da0ee4599454f87a6152619483a484db17043b7826d0c7914763bc8aa28a13018c21945078eb21d72271cde50bb10efe48f83e716ed06b61df8aa0834b1fdc45b419d99ea33dc0d68aa30e6a2a940d2819c89b32ac43928b1e89871c943b4429985320b4a25dcaad112e0ee419683a688f320544e98478897318244d644af83862c8224cc1c7164110062008aac88931124551448b9546097456f44798ff623cc42c4475892e141a235c815137e123c6104469955a0f4c3d74465849e06e4587445d840e082c3e1445196861852222cadb01d10c8619082e515590dc61b88aae885f27ec43c8314872b271437a4321885e0e5419044398916098426c4433821a2d7a217ccb9154110a621e8c08884f20542c3442380d21f5220bc9150a390fde55789b712060fda207c56b1021100644b83a687ef2abc32789710bfd0f7613489ae872b0e5455643d593f61d221cac39514ee2ac21d7ca3f082d0e5e65d8cda86e3291c1b843958686216c550437b955e175c3b887df0a910dc655789c517fd0c8e5588719147e08b2190cab1123202d2182cab11472142217acaaf138a192448b84bc85e7052c242419d833a0b42113caaf136e24342e0422383e2089c11182d0857f117426941cb83961f22152ca4716790a3e04f828e853f197c320429792ea3b12148c04710e90a3e0a58279177d0a365e78552850721ac44a4259902a26d44818c8284632484519422d8b0a2e1c27142179562241405a42159aa20f0a0eec3090e11049648f89a0815f259c5ab896280b30bcc17a83a6808b2e7c6454007902a04944e98059137e)) (q (ReplayFast.packedGroup 6 0xd0c59b81d300c90dae1768aab07720d0c48584ff00e20d841b6836b0396172c5be41679542181c5568b4b14b21cb44e981668e5b2fb40de8aab0d3e2cdc39281bd15560ee41a1838b121613fc038840516fa0dac1b0456397ea158c28e438b86860e2a0b3c0f502ce1cb43008603087a18fc3038aad169629643be860714b22d2c55082e30e5a2ab41a188710d6a072a3bec30f037e1d2c3a4825b12b9059e557860114ee059a1c5c38b10e11dce41580c28717242c35a87c886bf2a843038aa506be0e2c40981bd191e2aac47c869e87172a945a5860117da23fc22d435f955a26bc65c420b86be2aaa0f4c1e904161d1a1c3c437070d0d7e1c5835e8edf0e1c3f9475d955a0f4c34f442591da2924550402b884a00aa38fc6c117b1189655289e115d9170e0a1888c8ab72aac2e18aae884b024c21244c7923e24644a9415582960554254c75d154911c60a58bcc88bb2ab41e7869e872f329455843599c662aac360871e85bb1c343d988b4814f0bac1768483143611fc17682eb14ee2ac465d8b2714de29d453b82dd0fce0b94238848308fe0bb417589971312264c4ce839705d60bb453b8ab1197611fc3ea8a6f14ea0b743f384710906265c4c4886b10ce200445083430b821dbc4ab838d0bae156c2d687a514c2029c41784a90ab6175c3f38773154200ec1ac86b311be11742fd44a990fe131c0f485fa814f29d44c487e7132e1dbc537855b0f4a17040878a77156214e44768aa11492176c47287470ce21e1c3cf80a70c490e5e4be884111d22a8401d83970efa12a45588cbb187112a62e084a912fe0d62254c7e70ede22844028862872f2ac41a1897d0fce2a8401d838d072e29842e0876f06b210d43d984e7114212a44a48862943729e45e68aa08cd319b43344a0f87f213aa33ec92919121f3c33e4a0b80321c14142454d93aa15321dbc0150026308a17ec4ff155501961758871112e01943e3425f8a16097c1db82fc94132abc51c84b28dbf0fe436f495f880a324236fc1c512bd12e64de89d3097117ae2f58b530dbd257e198895e93e704c44fc49f194f21f220baca5b02e9279e13c80b893cb0f4c1a084d0800f001c24249e3949632ba4dcc13f0ae925be5528ce10e6a1dd249bc383197d20261268cc0894f2ab40d6899084d709ac124449b8936129c55d4807947224dc55744db89b614f2073c0e71559197e482865e88030ee420047e3900e20243e78e068ebb27845ef46c391f230ec3d34369989a0da22d6c86910ce141c2d6875c8b432abc3f1896f0b41197632e86c28f4f2ab443883a48eeb33ac57441af97da06bc16745a18eea2aba252c91f1206246425242779556168447687a6845f08bc13b8588935f0b944d5ca771232315a4d4c13f016e329a133c26704ea2aea377cbfd155d06de0db86ef154526960dc824f047d268e4e9893491432ac4450841092f72ac453b84c292ef34fc6aa49759bf21ae44d54973954202b4556497199ea33dc37c86ff15791ea617287a892d729dc4b547b794ee1eda4b5c309127525a655080ad15590fde1fb82d292cf298455949658e4a1daa4b1c51118ee0d722dacaaf147216d24afc51f16f1157e2af8ab0927f24fc558420994c219c41048a9a92bb20544e0495388222ac2306c5910c19250639a8aa28e0329dc5584197832e1c0455147df91e627223d4c8191605189655787df0ede255c2ad87a9154e189430e47758ede2d443ba40798d5201e249ec9bf117524ee2ea878c926f2a8c0868c6a926b2ebc552422d8a2213ec116492d959e2ac2210c4f90841248655080ad15592446555832d1221246e3af892c907701240154767938a1d9a1c7c4f9158d01ae555806b071d06ce1688885006e06ca32ecb6b107506060f5861b03020b4a1e2c3c50cb918be314862f0a2d17f647c87ae818717f406185fa8fe72a8c6158841137e209a210c51f0841157e28f855e8e971d2410187408e871d2c3f98742920f0ee454c4901816e0d3247dca7917990e562c0839491af2a942c786eb08252356444833b155511d648d84748bbf177c46a88cc919722d41818639190123260e28b048f2b1c943ca48c58d1e24644ea89a884af095c17e48b7827a2f923c7caab07722cb23c0c7bf0f6208f239ec04f0c0e1e043c78aad0e7a0b9445b869f154122de55288f90c0618042cd8a508e7701c439d48a986262ac2021c2ed0085227e55682dd18bd22561fc8b7c8c8b27143224789800a2212083c107156110c612684308e7b181c55684f507722a82027c6071836013a258c49f09622aea306c86b0885013e30186010b52013c3c787930c4209645574557955a0b942b0410787f20bac17685570741013e55086070c1a2aac0278aad0662246452c87890f021e4c129885b0d3e30041dc88f91032041c52c840b12da27044e941078e7a1dc403881070caf195c1b0460d9542013c5568343123229643c487810f1e216c0de8bed0cd6302425b87490c1a183c2ed825b086e2054221404f9562246402786071835013e3c487931562296441980b5009e1362446c2cd0e6231fa027c60715562ac452c804f155e2ab43c4878115420ee419d89ed12b2206417588f9111a25b420589d3138122365508ac9028d013e1268ab1120a1e243c9804f0a221dac52c404f9562241455687890c0e1e4c4468aab009e) (ReplayFast.packedGroup 6 0x87e10f8c28834f0d640d346b18d8e1aae7218e468d0b01c44e343af875e2aaa33dcaa3091e0422069caa10d0a035c069803b0de919a60d48d1d070515be3b38aae871f2a8c555848f02120e3a2adc79b0f2e15ba289c8711211027604e8aaa89f31a2c39444cb835a132a238c14b14810dae3fb881306d6274c431436b8a262ab41b58aaf037e07140a58471038a219443581bd1556000407789210e4a1ecc33487b30e4a0cdc1f684f909d629843a58671154232c43ae855a8cd30b4c198858a88e311c455045b19bde19ea1b5c36b155a02b4550436b834a01ec5508aab155a1a7c1b58b368ab7176c52c806b0f66168c550820f112e074c3a3453b8e962c4a289caa500022ab42d8851303ae076453f8871061e14ea289caad0a260fe42ad807b16fa2aaa2adcaad068606f40d2855a8b63147c289453b9042323a10ec48f043914d652c85348a272a9428987f713c203bc2d881bd0a762aaa289caa50fee0fb45578a590cd10d6638f835889e3144c2788a0e857f027c492415582aa2a820d5c1ab057d1aa60f7896f199d1a766638c7a87bf33841ef466f86a217d432fc7cf1c05191671888ab1c6518fe09f824d04890e06291834307010f2e55885230f390b0e16185fe8483090464f855486d329dc636418b868a0d040a2834315620cb455589f914ee31b20c2c18b030a0af20f7c3cb15d22e4c57f836883db07b40f780ce8c6f18a430e44e58a2228ec272463580e2241a311c333033a31ea303c21f058902761dc809c8c070d840148b348bef2ba4579830c86ab31ec57983548ab304c408e447395560cb45634399947201ec5b44393910a0e4c1cc81908593234c3788472858b34c463d42bd8f621d0215dca73058a0af415d82c90ab2197a186c30d15d22e4c57f8cc687bf091c6758b9312de333c66342b787be0ada179c53d0af21fb40d482f28beb387461b45eb9c3a31522f1ce1d0bc5175670d8c548b4b2e843f14589974238222bdcb9f0fc50f0e6a983c284c7354c1314325864a34a2005c3250015028e0518d288af3028c695453d8146002a1aac3550a790f2e62683ca8a9b31343f5430d861a0f2a032c32d00c906ce09881b28a4b1534552440188022ab228ac7230e422bb20bcc72702f1141e55685f715610ede0ec83b689db279455644d98bd62a9225cc9e3156104ee09d895e8823104455844ab8956268a210ca3912c50cc6198842088eb0d0c443445f98722ac21e2c645155d0966481825884c309841e242f781ea0bda091c1231561116e2f0872310e510a640d847485970b2c28341a5902606921cdc2d90b510e2e0568aac856f1fb415b431d84a626e2179ccbf06390ade49b831c84b727743164247861a1faa0eeca77121a1ac20d4cd310d9e25da091ca7712321362071cb97035206ac662407b8246038c50e8a171122223c03d8b39188a1aac4e9863504b226b45508aaf137e00ec0af8624833f2a9434e819e80f7048c03d8891111e25a40ee83091836067a0eeca210246223c4488a17141a25a45e78aad06121ecc40a84290cd61d2412d874b13a629543d989d30cd62ab417180eb09a207741c58aa0833f2a943da845a824701ec0918aad026207145e68aa0823304644654123824622444478aa50b3604444ee85f48247048c556807b143a285c448888f0baa3074552813110062a820b3c9d31861048e0cf8b3900f628345108b7b1122223c5e78123155a059c09f87bf1525059e123816719722a820b3c597027e2ab4123839b154202b433783a7061e06b430f8b07090e2424543412380f6067c59c8a0d1442224409181671541048e09f81230f7e2a4a091c13f155a0adc0918aa0856f274c2cb839b0baa09fc5508aad015a0c3c30f8c60848f04fc0918aa0833f01ec0cf8aad19be2a820cfca1700f62a840e88aad015a15ec0cf8c6318ea2a920aac25310a5038e50e8a171122223c30489d316b101ee55680e3179e01ec268888f103222445518a1d142e12e2071c0ad154101ee28a8aa30d2a2ab429285151546283450e8a21142e2f3c2d280e303b20f441e4866b0af218fc557810f07da301427d84ed0b12055403d823b056e091c22f842a81c72f3c50b8a21143a2a8c28a85250b4a2ab41e883c905c621c41d380e30a2a19aa071c579155e07141f684ed02aa274c03d823b17be0adc07184b105e516964de86368a4b2b14551451b948a169228ac8910baa223c5518a1d142e12e2219c5151019034e55083c701a50d7e03884ff03922d8a097c9d10629040e0388b6280d7181c5508aad068601ac0b38a7706be1804301843d14b232e46208991102a0b9c55583bd076614b45518103154201ac0b386010c06181c55688150a5a2a8c6208aab19720b9c1708a77087a29640978aa100d6180c3038aad0686310455587251696296459c866b0d6a072a097cb6916da14440318cbb08661c52081c2c105c604bc59c81c916d22db438a851116c62e54081825d181e032427681690a360642105c6231559059e556834310b501ae0b38a7713a601ac40a8b8e80d7059c1af8601155a2a8453b893b0d322a8c63185d5184226fc4b5834315d606f45578aab09f204241dc806b041609742924167955a2a84303816717da06f4555869f06d62cda0b3c6a902ce19ac5508607155a2fb40de8aab0d3e0dac59b41d3955a))))) (q (q (q (ReplayFast.packedGroup 6 0x76452387c1155508be557843703ae1a1c2728a61045d075e55785d70d8e10da097caaf0bae22ec5f7893d16d6190c3c4872c80a72ab400e814b00a609c44598aa080a7075c38c8aad003a04bc029847505322a841c582d71032262c409881713da2aac0d982a485af0e2c3d982dd0e322ab416b82830d3e2aac53b839885af296446589830ff10a6642d8aa0846f2ab417584ec83af00740eb83eb1541075e40a801d156204dc556834315861ecc16e870d00a6016409781d709c229841818639088623e4550838b0d3e008c3888aaa83af04dc3d982dd155a0d0c386823703ae076443884d113a60c3c1418a5510b2232c2eb865109d225345f7413792e6155a097c12f155604dc310801c825f007409782711542052c4598aac825f04bc4e9829914b21c345508921102a2ab434f82830f66232a14ccaa112420074558892d03ae07643e0412f9542248422e405380a60a645624053955a007416b8aa115562abc0a5867b1546094c00d83b9065a04bc02942d7826e0a6600e8621155d010e55683d300861522022cde51bf21ae402242978a52218209bca770e4d014e55583b900a611ca09acded12e9028655680a10eb904be551813500360e3a029c51100a501b658382ba803b04dc34c801d15622a8414b8aad07620d0c4b984a7079e0e9440c89bd085e1e4c3c1895915560dc41e585610db630f4530830305ba0a6416b839b15420074558829712e604dc55683cf0686256455583710d320e9440c89bd085e1e0c1e5856105ce01b4550801d15620a5c4b986db026e2ab41d883cf0686256455583710d320e9440c89bd085e1e0c1e58561187a298418182dd094e0b5c17e879906a60b4c3f0812f10fe17a40e54299937a15f414c42d7955a2ac41a183cf074a0b9c43c406b94fa1c140354137826e2a8c00e8ab1155a248c55041fd9c860c6a09bc297003a2ac44b981fd155e240c5508aad0db60f3c1a182d70d3e129c2688aab103226d44a5813683fb2a8c14b89730f661c3400e8ab1155a0f3c1a184d105ce2a84036c2531562071427d810d10f2018c0e5806d03f90c6e3eb831b1c950d1e72188251022392c1c88e310cdd0c6e2ea865f0bd50a5e14b801d1562148c5758aaf0f3a2ab214bc2970d32274c4de84a516010bf634c89bb14de10ba15dc43718a60b4a14bcaa1154604c41298aad003a2ac41a180ad102a2bac55784f313a61c343d981c5021a14cc2528c2d0cf209ec5b088cb0c820a0c541819084b3006c55185271936327432a8885021221ac48989bf19ad084e76382970ae621ac42b886311e2250c4a483d480f337e466e8078835f1ecc0d741ed879e13020eac343068e1ba20d9c8910881007600e8a770d3220543c64117902a1e3200ecaa1155a29dc48c811713a62e345758aaf15462054391810915560cb41dc8a1303aa00740d941d5955601c43c7411794ee1c9a065cd490ebe351a064caab077201c458a8aab00e2124c1e240798d720d4202cc059156228ec029406b981a067202cc1c500b1019600f80e880b32bac2c8807900b22a842cf8aad01ce165c5a082fd155a2a840f680c9155a0d0c550806b08061014032840080d72dcc52384110e1a01ec03582590b922512064c0c918ba274c386881500f601ac48280cb0b920962065c5d70dc622f2064caa1155a0d0c5238371022e247c20184050b96225c3e38b7708fe11bc08784f50196032441341178fce291c208870d00f601ac482836b14120aec08b85d30b921bdc3d182cf11d6084c38d864b03a90bf655181bf06e107563cb8738822f2a7421b88bb13a6262c64040798b222a8402c80e7155a1c3416e87b313fa19e44e9881511950166556805915560cdc55080790a462dcc08b407980b2248c550405980b2165c2c882dd0f66175c03c411789ca2aac55186f510ea247c08b413785ba1c343d985a080b30164556411795560ee455189c50ca6170403886f081b3173c44587a280b301641a1851f187a0cc438a8aaa80b3016448680d90b6a29dc38c851f068613944a3835881b3016440a851f15560bf402c890d102a26d453b84bf0a3e0d0c2cf80d909fe2aaa06cc4eb141e036420f8137022e2a841a18aab0772075412980710cad0bf64868a771546225463c41ed85da22b202cc3a1123e0d0c35b82fd0a8626d41d0891f102a0d0c2af8b611542075435b851f09ca0efc18d810f03da00e402c8253104d07b64da8aa1109203b44be83c7007607b22a1c54315550bf6551831b05f91a765518ccd14fa1a72097cb61025e2102326ca59119506262cf86710daa0622057ccc70c9901e638689d3120601e40578751114d1cb655782d315661cb454e45a1955e22ec2d0896709c91d9e33e8e368bef33ac2fb425995d609641b583088ac31e2c3c2842e85af0b5c4b9856086f72abc481837a8ea31fc43a885e110fd1cb653084e484b329dc12c4729925217aa1d7caab11120eba152caaf0fce0a9218fccdd063d19be6f6866e87c3328c1f047278e2a31b2391c137026a1e32390ca7b0aa51c7e4e98b6086d30da4558471594ee01ec49c466f8b1219ba37acaaf138a2aac1dc8653147601c437786f1855a1ee2363c65117dd120648f8c63090226820a1caa3059a050c24542ab8a1a0aaa2fac7b516210e664828399042d0d662f8807b145d0c7e1a8831f0be9) (q (ReplayFast.packedGroup 6 0x2aac196850d00de2444168421d84560f720c5caad03160f5a0e9ce470d722e6204dc9f91559024e55783ed1546074c04d8093091e043427d81c5027e093441d4213954a1bf426440038722000c55541fd9a3a149c64d86230007032c56d800283cf085430383c283c72a944f086d88177054c05d8554821310dc2a382d281df2a942ce81a901de04220d4caa509521674088416d902a121a08eceab060d04263fb8108823309341bc4109887a278429a40e1954a19b44f0859b0f761352045c68f09b101662d68b5480af1534354401d94f60f3c1d6401b803a006c1218131023900fe0888c748037006c55680ad079e1a7c1a38aaa80370e8c55887130486007400d89d3102a00fc51f8c13155a2f3c0fc83a50f7e0e2a01fc01b03fa2aaa00dcaad04860e8c558803f123229643238aaf08d61c4c3b5851106b22aac419825302620ee400d801d07462ac401f891913a61c4c52c883306b22aac40c824316b6220c4ac87bf11f2133200dc01b02122b1a029ce31008900fe40c8df907462ac4389801d0486094c0988d5d14e229ac5c48ae7155a399462d80ad03f22f1412387bf04f629644e9840b116a171c070808b08fe015c76a816d199e0c341db82f30352202c65f803f003a0c84556403f9bca0464109863900a6295462483b110c600d455587fd147e304c5e787af043a0ef424383bf058e3a9437980591d6a2f8c2238031070a00fc1c9891282db2ac438988b513a6296440c816d15621c4c45a840b13a62ab440c82df06522954348416d8232232c1d8839b155503861d18ab10e2600741218ae7155a07e43df840b116a171c4e98a590d9e34c462d8247054a09ec09880ad169e2f147328b8914d629c440c8df904a63574070801d06422ab2070cde50232084c465805314aa14dc1d88e4310162aac7188a3f073615ac6098ccf179e0c341e287af004615e412c83bd07660efc0d488111d4a32fc418804513ea2ec418184af0382079c0f188711daa0a5c1be825f0cee3b3462c8eb5089e0384515816c858f2b9c62d8ccf061a094c09885ed058d0f165578b891262192c4da85b5147e2a1455680ad0e2600945028b3912da18e42cb848712fa008c2bf854b10c10b1e6518cc717c6338c01882c6877f26d42b88961129e1b8a029c8f300a50d6651f871314b20d620fecad1065a2ab202ccdf91bca312402c81fc876f02b418b8579061a316c257814513f10a0e038802884872ab41418243068f0e8c5588a3f003a02b46098a8b05ce0b841df4271909625f2121c01d015a0edc1a3827104850d1e141834715460e6c40a83a31562007405683b70e26274c2aa87bf0c990efe53c8b2085072aac14183b9065a02b44c84283803a02b41db828304e2090a141c01d07462ac43898815155602b41db89d30d3e0a0c32687bf0aa90d1e1dd801d015a13d4190c0ad151a2c82004ca530011092e125897883fb37b41a381fd06410ede40a8aa3137a05340a583a3156214fc4e943b191f21a7a0ecc07103b105b6156816c874700744648aac823318344e0811887170a0c326437786ee390a193c32705a507be1c581ee87433b5433b439d8f5a1ef455e439b902a1d5a1c7ce3117310e2e579877486eb23b41d3437184be0df21b5c8550606115c75a42fd9d520bf21a9cdf90d72202a021cde500850c864188bb1106a316414b8ecd06fa19dc12f431f8fa23b2a18dc3e3109d0c1e1f18ebe86072b6442742fd95b23afa16ece4d1cbd0b5e72588248593392c72f42a58a7a1ffa14cc53d0fd9002e00587ec852f3bdc3ec426d9dee13f212fcef70ab908be0398374843b06b43d74213916a084a0ecc6571555075e0078abe83ab233c16440d981b22aaa0e9c21d155d05e63428aaa81eb03d40bc41c989f22a920d5c495035506ce248825e8277072409d4079863e01e209acccf0ad2338a097c9d31601032640a82d3086e25fa05ac1c50739017e2b5881e80b3379409a405390ae27ba021cded12ea38da00ec01d00a6017c0218aa118fa0f9455783f915620fec1fe891f078a1f9c5558aad0d3e0cb406484bb06da0ce44384043803a014c02f83f9156229dc029801d00be0f945578aad00b20fe455880b5155606cc3d98aa107fa0c8455183eb18fa013c38c8a3b07f6247c1f9876b03aa223c021801d00a6017c1fc8ab1123e0f945578a3b155a075455088f908fe0e92021c12f0eee156c0e98aad07a6010c3d38819122a0a5a0e9c6170bd21cfc3e58b39160e0c1c16a88610a52074c01d846d07461c720e9c4f5078e03b2097c01d00a6017c1fc8ab1016a2aac38c83f3111e06cc551804f06121e5205ac01d1542017c02983fb07fa11fc25d405f80be0074029812f15562a84144891f14ee02d2097caad065a00740298aa108fe2b4202fc01d00a62ac41f68aaf00b2100c202891f00be2ab409b834314fe2a841b88aab15a2074c34f881911f20b740eb405f803a017c1f58aa080bf00740298ab1026e10142018aad14fe0d0c55183ed155e016448f8aa112460b741178aad12460074029840305ba1ecc2028a7f0686066c129870d07da2abc48f814b11f21b0c2fe88f711e20c3c011869f102a076402f83b7077a11b4555827b148e1f9c09784b304da21ac4e18c2b0ede20fc4fd8463021e055c0ad87c30fd108be40a81d7955e110c306822f03ae) (ReplayFast.packedGroup 6 0x1efc00482c105b2020c02e8aad007e0d0c2a982e101022aac05683a104a608fc3df80d9102a141c1f3871300f60092041c9d50cf219b422b87170b521312040c009155a02b41d08253047e1efc5e2813d1632006c55287f501b200fc19889d5067a19e433684a48013002455680ad0742094c11f87bf16321b4400d8aa50fea00fc06c84f30686017440a83cf0592136c291893304ea2aac03d8a3f0aa6129c4c882c101de0eac04083e902c227542638381011e01cc06285ff05fe0be4060808311ce16cc0d5400980362a942f98aad015a0e84129823f0f7e2c64368801b154a1fd406c803f0686017440a82c909b623545558089147e0024195858f05820fa44ea8c75082617fc29f82b30b6d0366556803f00ba02b44078aad155e20541d080ad00362a943fa86d11995022651f8aad015a00fc1d0825300ba006c55281d1063a136c3fa823f0f7e00244ea866308522eac63a846b0dc2165453581d501b2022201fc03f155a02b402e8819036a2ac45558a8b147e304a01fcab100ba006c5528125179e00fc42d89aa807f04945e78aad00ba0e84056855305ce0b8401f813917c500fe0928aad00ba2f3c2a98a7b024a2ac455680ad00ba0cec555888f00362a944488111179e129c07d885b079e037438987bb05be275458b803f0cda29642908389139614fc3a6875314d629c435a8be10c26182c4d88abd062a1f1447087a0824b2ab402e83cf156202b434f8aab147e304a07dca9515562ab4056805d07720cb44c840dd9562017455680ad00362a9407d80dd135e2a2a06ecab101f603745558a77064503ee55683a117ca04e445b80ad00ba0eb42ee8a7a81df02b41e7855301f6073c04082c30f8d037602e84db1559017600d849108da2ab400d8aa500ba1a9c401405d88da2ab41a1846d038a017204bc03b168d017600d805d155a02b440a809708da2a941d087bb0da2332c55784d9123e2a944ee83e70cea29845e989df0d421fdc11c4097955a02b423683a104a609cc40a805d0e26006c55287bb012e1fd426e802500f6283455589510c7228a434f409781ba006c02e80ef154a166c3dd871308da277455680ad102a025c060896d052a009447c83b1004604941f386911556280c0b6427389be0d3a06ec46d07423354556405d88da006c55289dd07422ab405681d1063a22dc3fa8b19083213a455680ad08da0e840e88b19116e106440a801b154a09cc223859b0fea2f9418e89dd0a7e025c2408a031432009402e84e50036037455244e589c2139455788f907ea2e540b08beb0ffa01cc416885e89032a944ee809717ca12044d08a1f004913a6291868c80bb01740138ad088db006c552846d0d4613a2236c4f91556006c55284ed0d4a2774333846c89f3006c55289dd156220542768aad015a0e8412986a70aea1eec38983b110ae1932276c01b095113a600d84a889cb2a942cd8b910a5e1dcc14a44e1815a159427086a717c9138648689dd0aca0c7431644db879e02b434f43a180362a8c070431f84be104418f83a089b3164c55844d5838e1e145e244cd903213d21d7c76d179e27b2195c4a7075d0c9e313832684ab2a9414082d304aa0caa1a5cae500fe2d0a1a4cc8709290b26558852303a230f41a485d1156207442918843069630f20e9ce431c620b240e94393954a1eec2f28392899319045fa897c8983331c10f402b955e123c086802b1521103604f8ab1127e01c40e2840c897f071c3c586d088c70ccc2b384e308c512ce38b85a8894b307c26244959c860e4464242dd932a1ac416e40658602019207acc5b199a331c34e806598b631ec03280f4885f0a042c185b88817275438b426d90aa09b218fc3f700ed09b6205826d06fa097c2178ec907ee0c7a249cc291416087a1fbc5bd1d49002e192800a8267274c09983f689232a9435184a8890f29dc1cc43e19502087e1f0821e858b1464292421f843e0b14131434f869e1f3223ac8890bbe281a239c9d316ba06f4304446d956228fc59c8c1288d716bc552446387e6391a1cfc5b10ecd0dc65578ea30b7a0dc20d5c1ab073d08e62cc823888bb25c4471891c889f0bf41b5829706fa113c12f437186060bf414b841106e1115e3dd88b5183e071c33c444f88220e8422b8eb500ed111e3df87b512a9110635c8b9887f70e441fd443d9d9210ba0f7c3e103cd01861a281c300c1075e00b813903ad015e2a681ef00ad0f7e1ef82470bed09b6767826c87433b3c1d0442f9d9e19ca20fcecd04d9104676683a088173aac75c44059d521f4a16bcdef0b110a5e76a8296806b00d416b44038ad60b5a1fec03510210fee2f1881e87e719f471c43e3925238e21aac8291541026e53b809a82d305a455140f586aa136a004c8f5001103c607880f487af0adc1a943d599ea33dc0d885f88797390c1c889f4878b29841c243b795620edc3b443bf867221c21dbcb830b090eb655683cf167d0e8e1708a4c87271b7420a43218ace1bec190438b8cda27843724385954a275435043798c120b1a0b3c81502cd0d3e09c834e8493099c1248aba86b3205461043478c6621dc36243218d821d52183c39113290bce3af876285bf2a943dd8524858f26f40974259820a07043cf42438262046c48482eb05da273c5f1422b903213420d5c1ab05a102d605a8ab082d30934098816880df))) (q (q (ReplayFast.packedGroup 6 0x2a8412780ad038a2f9c134827b00820ecc1de8343077602dc55d804f0132023c0d6814b096201f418783b91192021403f846f0fce2c9c24389d306f6030c076838d031221142a8404f811e01f455080ad061e01041d983bd049e07145f38269068602dc258888102962324042807f090a20541fc89d3116204cc3c58793009d023e02081ad06860334551404186862a8444f8aa1003623240478041138a2a8446486970fce02b40e2834302961a4c1d382ed012a2a840568343074e1ebc1b98aa111920d0c243847f071902560e585cb10e22c9c24384e70c420e343778a61021e1e7c3388209059e06944e98292811f2abc04983ed158a3192027c5db118e21fa020caa1038a0d0c05b80ad0bfa093c5f3827b04d2052c44088c9010a01fc551804f008203fc0cd83a70f5e122405a849f032a04ac28e810f020221c416c849d039617a406d83730b2e06242eb88b9096e07945f7404195422324551804f015a07141a180b700fa17f41278be704f609a40a5808500fe010455088c91546013c05684cd00fa0d0c2fe888100fe00c40478437118e176c30e8629093a172c3a18671074e04ec438408f954200ec3f389b5107901060688041011e0b4c002888502c6066c244408f8bb618da042c07f1542006c12780ad00fa03e407e808511920d0c04780e71546024c02787e7020e164404a80e715462a84047801b01261f9c1a1824f015a07140428be704f609a40a580f701f206b41d983bd019a10dc05b8819091206446158162812b17f40c0861b02ae2fdc04a84cd107a260c42e410795420d0c42d40e781ce023e1a18aa10036093c0568aab09fe0ee404740e7954203f407b80f907d60322042c08515422a9405681c50fe9021603f808511ae2a8a042c08501ce2a82042caa119aa04fc042807d154a163c03f81c5020e05ec09685f50c0a0634528410780fe31ca042caa1015a0d0c0118107027e23e4552858f00fe006c20988d702b61bf40c18093010a0ec41158aab0fce20fa083c07f11ae2a8a03fcaa1038a093c05687bf00fe2f9c55240cd954202b425087e7049e07145f3827b04d2052c05b8489016a06544da8815196e1dfa05bcc2d051210ca05acaa1049e02b40e28be704f609a40f78aba8107158c551407f8f7e1ed4230407d954201f403f8aa51192020c5578aea80ff01f40418aaf016e07143fa8815199501f603e80b7019901f61858083155e06ec4e2828f154a02d41a181c5016e206417682eb00fa302c287810700fe0d2c2e5872503c6147c36f84eb155614443f3807b084a2cca083c10705d60bb41478083155e0d0c0e2807f01620d2c20685cb08a22ee41718aab0a221f9c212818480fb01f422841ef891207ba0ddc01b051e2a940418aaf0686071405b8aa317f618fc66a87bf03fa06ec17682eb13c201fc05885cb05c60d7c55587e7084a2c9c0c287250db21e441cc41bb87a60d0c1d24185954a27843368397076a29843fb85150c4a0af40dd81850b8907f60e280b7154618fc13e813f04d60d0c1fc83cd09e212240f7849b090a2a8c0418aaf051e2a9466a8565020d07be27b81bf877a095a05ac6a70d16200a045c50101fa2a9460a82d31306022a041c0b50106200c0a8807f087d020e05a828f154a0d0c0e283ed09ae237428f81bf0e4a02dc60584fb0d46020a05ac1bf003613ec1a181c5016e2eb40fe84fb038a0d0c5d6824f016e205405a8279177e01fc0f741fd900623242308aa50f7e1fd44ea88150e1615b466589a7154626fc2848b8b021a04f41fa842b10f2303c21d8a190a4902d627d81c5175a2a944d587f50e16302c05a8c3d0f160f120dfc4fb0686071412780b70c2a119403e81bf175a20540f78aa51356275443c856d0cb507be0988149154621e4591877881af00ec06b41ed95622964261405d849e0172024c049005507660ec8ab083a705440e081d3179a2ab20ecca5912c907565588a3916722ed20e9cab1155629dc10b418b955a02b40c58b1b0d3d062e55680ad0315074600d8aa0839f14343848770826f0c941ef8383197e35743db8aa3199e17b409b41b593ae2a920c5c1ed1559000e7188aab155a390c4fa82dd000630a401f839f1bf207f453d818b155104e66f28383131e32fc022866f079e29ec6148737027105ae3878855052e0c7c1be416995560ee40388131049e043420e8541013a2264018816a806f00dc0c9816883572ab405683bb184d027600d8aab013a051c1538a7882f32aac153809c82c302b400d824f155601c41dc832d0d3e2c540a784f506da0efa081c01b0382040a065cc5b1a3a087c6148301019611120a7c1c1169104e60658a9f0a0102c617682eb14f221c41948063016104de66381ee824b105c438403d85da053c01e40fb854a0a643678d1d014501be555828300dd03be46c88db1239037623b84f481b323c417840c59546123c22440c1849e018c067408f8e760762044caab077205e203cc0790f9e0d42040c321092900fe54081d280372ab401f8343003501764df89bd0a55006e040801b154a0024351803f00ba2ab44ea86db026e154c4d582e10f522abc62e8507187a29843868385154a19b44ea86a3153612ca041c679175a0e12040c00900361ed45524009807e017455680ad101e0364556803f00ba0e8412980ad00362a943fa8b19047e) (ReplayFast.packedGroup 6 0x104558824f14b2009c67a8cf70bda2a8c3838703007229ac53880ff016e189c55e863b099e0362035caad00822ac453b8048804f2ab455580211542093c0248041015a2ac453b8b23095e07040358aa100aa009c52e406b8aaa2aac55083b9015a01c4028801f00321a7c196845907920d84282850b07b900860288aa1049e012400f801901d229dc55680ad095e021c0748aa1009202a453b8aad13ae29640e380ad14e229ac5c48cf519ee17b455187070e0600e412781070aaa0454010806b016e18ec0964087955601c41dc869f065a11644f6836307920d8404385050a1605141ee8240825b26f416386af084d0456556819d05d203fe2f68aa3137a205407f4107809202a40748b890bda2a8c0a682c681d32ac40208aac815302a45588041155902a60248a77015102de2ed876117b902a60a58cf719ea0684028870300722a840248095016e003c00880a917ae15540e2817304f62ac455682ed156e26245358a71007603a455580db09ea0bec476842681d312ec55040b782962a8405b801711f62ab205bc0390bda2a8c05b8aaf138a0124550814b012a33dc5568041015a21c4558849914ba26744cb8a59155612f451c86b30c222eec5e781ad074d02de0a58115029602dc5508049042203a412780950bda2a8c01c8233137a2674556887114ba2aac083411588be2a840398048820f03fc174810705460672083c2e9033a0ca415a40ff8bda2a8c3828cf719ea065c31e806b086e06b40348a9912f903d62ed8bdc81d32a84127814b047a02b455640b7954233d40e0825902de2b8204acaa10026023a039ca77195900e655081ab00722ac40208aac80732a840248a77155a275c05683bb154a13d439a82db1546202401c889a80ab052409e89411549012655080731562246404a8aa500922ab405680731562015406887f518e901ce0208aac809301cc5588095154a1cd4551813f00922ab40568ca680932ab404a8aa50e6a2a8c07f80f501d204fc00d8bcd15462abc0868ab1027e09340f680b7123e144402440ff81ea21ec02a40f59562296404a8aa50e6a2a8c09f824d01d2015455680ad048a1efc5e7819b113e33dc67a81b714c617c448f80f500aa17c44868ab081eb2abc1ff8439102a03d421b82e90056140c133866d0e9503d601d898512f903a607a8095154a1cd4551813f14c6015412681c7038a06e40e081c3156229640748bcf155a1e9c0568871120223e43c089dd0b36187c21b8815172103a60e28ab114b2034448f81c7154604fc12680e90b0a2abc2888807021a0ffc247802b180600ec1748815055a26142d540f580aa03d40e280d1038a246455840f581ea010455640f581ea02545528735154604fc5568bcd156224640f640f5955a0b9414640ef955e1f94157854481bf03bc22e405595422aac00f801900e203fc0838ab100aa071c52c81cf08b20d841dc8aac81232fe4048842080ab041c5588095154a1cd4551801b1556051c55780ff00aa03fc5558071003602545528735154609341308aad015a0ee44ac819b01be03d2083c041155903fe07f8aaa81d307140748ab080cf01c400d8aa3049a2abc22a850d029e019c0a140ff865a2ab207ac3d107a901565558095154a015440c8ad081d3071c52c83b681bf2aac28281f701be0d82073c3551079036e55684f503b61f6a068cab1038e17c452c40cd91e61fba00ec01d1559030e5568041156202b4480823705da279a04cca59013102de3928a590b09026628c8584812b2ab40208ab1154202b452c80b500822ac45508a59015a02645e788150bda2a8c00f801915560254038845907722abc1b08b450932073a05acab1123217c41b4849881332a84556804115622464659812313ad025600c8aab003e01c43c78aac8127074468e8c5b07be263c06582630bda03d2047c00d002a084203fc24f164208ec55286a7011101ce0208aac80cb2774216404b86c200a40258b34809b316c1ef898f048e028c1c1821507862b6c0748c5b00c90106020804d155e01fc575404d80822a8440a808f154601fc026801b038a093c2d38073012a01ec22d8092812b2a8400d84fb038a01041a18bad011e2a8c0868509102a01fc3ad805d0e3d024e53b81bd0ec9023e1a1807f0082071434c808f09f62eb4163408f808201fc5758aae8113277440a89a680ff0d0c550801b119202b40e28aa50fea11843df880300fe2abc27d8089011e237404982b1010a08040008c0508160b12049caa300822a844648aa513aa20542f7408f954213ec02081c511922a9440183f5010a275455188150bdd02265508aaf09f623240e28aa5100613641fa8085154620544374085803614245c5407f808226d455088c9015a071455287f5102a30ca026caa10036071412780ad15560cdc27f83b900e21cec04483610096024401482d080832a8400d81c5049e02b40208aab066e13fc1dc86ad00e21cec1e08089009a180a020c04100fe2a840208cd5092101fe55180e080fb0dd4061404f822a03fc557813f02822a8c32782550add0106550801b119201fc55088c900820fb42438c6480832a8402083bb049e02b40e28be704d209ec1d983bd068602dc0d6814b009e2064042804f154201f4464408595460644244816300762eea03fcaaf01260fb45628c6480fb20640538b44809f)) (q (ReplayFast.packedGroup 6 0x1c4938aa11122223c59c8bed0d2e165c062803b1255001e55682ed05d629e455088fb00f62dec03981d8800b01245508021154a1cd45518aad00822ac40038287004e0144555806100d628444ff807d000a21c40e9805507e22aba002c021154a1cd45518007050e01445508049155a0104558806b179e00e400d8cf5123a2aac50889ff00fa01a400280ad036233dc0db824f003213d41d288ed07a2036c111816c80fb043c0868b7680d7008455287351546001c1438aad00c201445558027123a01045588aa1015a01ac087810d02022abc4388a39121a13d447680ee80d7008455287351546001c1438aad00922a840568027097e04fc03480411562093c00d821b0f0201ac28881f104522c5a035caad00822ac45508021154a1cd45518a59009202b401384bf0c2101560108aa50e6a2a8c013813f1542093c55680ad0092006c003828704361e040208ab114b212fc03481c103ae07ec33882290e9101460108aa50e6a2a8c0138aad03662a841dc8007050e02b40d88cf719ea06dc196869f00c213d40cd83d110e22aec2828102804f00845528007155a2a840568a63004e2ab434f8815086e28a2013c021154a009c3538aa513aa2f7a013c021154a001c48e803915561f84550801b155a01045588049171229c4535873515460a1c03480ad19ee33d437c86ff049e01cc0e38a59003e2abc086802715622a944478891022227545ef40278c2212e428889710c762bbc43b80d7106d007e55889b514721db4447889102220222003caad00822ac455080ad00422a9439a8aa3009233dc0038aaf003e29dc5c4802700422a9455680411562012400f8007155e2e24353825a804f01cc2aa8be5038e1efc52c874b0d92096a00fcaad00aa0cb400f80550a0a00845528735154604fc0138cf719ea06dc0288aa1155a02b431f82750a16066c124405580422a9439a8aa3155a01445fd804900822ac409f8aa1004e2f145398a6d0f261e0c0038aaf003e14440568cf719ea1be437f8aab03a61f9c38d805515562ab45e785dd10e21e9c2cd88f900f901563d18587040e168a028c021154a012439a8aa3027e2ab45508027178a1e0c05684bf00822ac452c866d0e95009e55681c1038621c404381c3155a070443881b900922a840568021154a1cd455184bf027e001c557801f0a222aac3f3806a800f007c174819d155a0084552873515462a842868aab004e04fc245848f00a206e40e081c314f221c439882a3000d01465508021154a1cd45518027027e0124556804100e62ac2013caad00422a945508027015a1fd44ea8bde804f2ab40208ab100920084552801f0a1a2aac28881c714b21844447889100a204444c08bde803f0ba40ce8aad1542007c00c8027155e01545578021154a1cd45518aa1049e006c09f848b00560fbc3988a790a11015602a807107720aa4399405580fe023467b8cf500422a9437c8aad00822ac40248a6b15561bfc538871b14ee1cd45518027155e0434174819d154202b4127801b055a0a8c0488085140227dc5188055116e18ec2aa87ab0f7e07a203fc02700fe01240108981130e2f7a03fcaad00822ac40248a77155e2a840568021154a1cd45518095155a01045588049171229dc0108aa50e6a2a8c0138aaf021a0ba455080ad003233dc229808900fe1a9c35286cb09aa06e465a4095810a003402a88b7101215540e387bf14b219b43a5408595422ab40568021154a1cd45518be314f20212046caad00822ac40248021154a2aac4478891022201444c08bde80a301245568041156220544488021154a223c0888b8913aa269a013caad00822ac40108aa519ee33d437c86ff0092009c0288aab011a014455587e7004e044c556804115622a840568021154a1cd45518cf719ea1be437f8049027e12fc0e9809500922a8455680ad00422a9439a8aa3097e04fc5558041156218c4127801b19ea21c417682eb0386018c047843103e607d43c18a6d14e6057417980df04ee28145e787c90bd207fc3a3409580d62fec18e87830f2629b4539871b075223e40f5859a811b29ac538871b155a01045588049171226d455587e7154202b40108aa50e6a2a8c1278cf514b20234308827702b2329a048caab041a30d431d81f3038e12e2046c88f11220444044406b95562ab40208ab1154202b40108aa5049e29643c081e909ea23b42fd8205147901460138aa100422a9439a8aa3020601440248aa1155a02b40108aa50e6a2a8c25f813f00822ac44cb8a7700d5021e5508aad015a0ee427a406b812a21c452c83ae80a32ab40208ab100422a9402489b517120144353825a80a32ab40208ab100922e2453b8aa1015a00845528735154633dc0398be50aaa071c3df8a590e960ebc36486cd0251009e174819d155a01045588aa1147231dc55583b9065a0242010caa100922ab40358aad00822ac455080ad004e008467a8cf70bda2a8c3838197034201443818039049e012415c878317e2275c257805514f2047c0468a6b074e134447683bd076623e41e880ff1576044c17d8327152e0e72035c06b038e1e2c4eb406b955a01045588aa1015a009c0108cf519ee17b455187070072093c024806b00aa2be453b8a6b14e22c8c25789db134a047c04683a709a2296447688f90a3603fa035caa100922ab403580ad0aaa) (ReplayFast.packedGroup 6 0x2a820c1c18b1541053e00d814e8277010409d4181849e14aa071c815137a038a0bdc7bb139a2fc2081c15d020505b60b6837c82f32d0c5e64175827e2f12081c10312f505ce67181d11a3a0c9200dc01b154105b603d825e82c72ac43978a5682bf2b14558405b80b62ac202cc0591561000e0018ab080a301445584137826e2ac204cc099156101ce0398ab0800f001c558415d94b22ac20adc4751561056653b8ab082af0d64558409b81362ac20a3c1751561050e0d48ab0827b0774558413b93522ac209cc93b156104d62968ab082672314558412d99562ac2094c1cd156104861138ab081e303c4558411f837a2ac208ec8fd1561045e5628ab0822b1bdc558411398422ac2083c6891561040e5de8ab081ff2b0455840ef96722ac2076cb23156103a658b8ab081cb289c55840e38a7e2ac206fc5691561036e3418ab081b3173455840d7896a2ac2069c521156103165c48ab0816f284455840b191222ac2055ca35156102a63958ab0812f2dec5584095911e2ac2048c90d1561023648b8ab081172854558408794d62ac2042ca711561020e4938ab080ff01ec1b4407d9542006c55781c30a11014e2ed80530e8d01ee0208aac80d7176c463874680d326f4340405b833e016a032c8c3151e1052030caa50cc232a202dcaa50b3a189202ccaa50d120eec0d688fd0116061c5834055801e004417684008097016c025402b95422a8c12e802a80a7083c2d14051955e271425e404f93d2145a026c33502f101263608408807b2e9c5584037815600f2013c03715450066071865510d61322003ca590a321daa001c88f1122000c55281110951000e0038891111e000c53b8309022d000e003888915422ab40568e651122223c5e789d7095e07043908815001600645d8800319c604444ee85690a7e2a8c4df81f9026205dc07240039aba2a8400d8d1d155a0c9401f893715422ab44eb81b91a62006c68e803f131e06ac35c8df91bca070405684af1aba00146248003137a18244e9853e80072a8c6678ae70006316c024872880332f3c444800700322a8455689d70356205405684af03821c840dc8d311aba006c68e8e43000a009c62d89f301422a8c6668e31073615a418b8ce301461dd409c83d70805009e35c8df91bca091c05180fb0a6e202c01a8cbf07060f7c09a830c8033399432c8007102a00645508aad049e27cc15f8aa3029a26f44e9853e80330064003800b11122a845e78e4300f622444478c5b004d012666383e0807f00141ef877518b60c5c4f98ccc80730c9402b838280070f2c00140358d7237e46f28e4318920ff401a839100a5009e55689d7123203445358a7106f22ab44eb81ab102a02b425781c10e4206e46988d5d049e2a8c66781f902620c3413d8023198e338c0bb864100c9008e5518131006e1ae440a8df91bca006c68e824f1cca2ab4002821f18f62a0401184c9032a063c64e85671c8e2e641f18e310bb22564132833307920882011cde510d621a41a3865508c50066003800b11122a845e78aad13ae06ac40a80ad095e070439081b914b2379469881c71aba006c68e824f1cca390c03d8891000a113c75283f71232274c23981670636007c3168aa3199e00dc5358a71052e338c0a68ae706fa316c12f8cc7082231ec08e8019114622740118e311caa1834203828510721afa00ccbbb01da04842d68b3904322d52005c88915422ab44eb81ab015a12bc5e781c10e421ae46fc81b914b2379469881c71aba006c68e8e651c8601ec5bd8aaf1d462a14486801f19c6002c29b880b003206b4451889d165e38c46258e55081e01340498831008a2a0401f8b991762391c2b38370803301ec5508aad13ae2abc48680d114e229ac52c81ab038e2dec00c816d01da2a8c2d681f90bb62f72010c63d0a020b4c4df809702bd001e003803915422ab4056824f004e23bc52c8021069a052c5f88499179e0e94448888f102a012447c824304fe274c137404995422f3c44f8815155a02b4127802711de29641a6814b17e2008424c83a511f213d4476885b00f622444478aa3137a01242cb8b3906260bdc2468c1480930e6c056824f11de052c5f889d914b21264476861f0a02110c05a866514d6016201ccaad11122f3c5508007074a0f4447c80ad069a13d447689ed10b6227c0cd807b16f6224444780190072296403d872514ee24642f8403995462ab455080ad09ea23b409f8bf10da20c740e38a5900722a8c09f8aa1155a02b42aa84f511da020c0bb8ce31cca3a8c6fc86b91bca316c1238aa1003634740518299000a1dd41c18357101638c47218d5d197e0114201883102962ab40568499155e074c047824f11de34c44c78a5917e21f9c27a83bd11da2a8c66780831232331c001819501c630fc63d821f176208844a78a8106662e642718e470d7e159c20382fd04da21f4246895c80732a942cd861f02d9009e448888f154a0444254402180f629643928a77123217c200cc62b155d001e5508aad015a093c03d82ed05d629e40038aaf0032001c5578565179e2a8444f8aaf0fce2ab417682eb14f22064056824f16f604644eb823b13b62a8c0a88b430f7e0bd44e289e90162018c3e4804f1672034c2f485990b020e5431780230c31006655281650e4a296453b890d0be1001e2418aad05da0bac550881911f6)))) (q (q (ReplayFast.packedGroup 6 0x6ba025caa1015a093c00d8071077205644818483179a01cc04d877100950606557808f16ed05de3a78b29066505ce5508aad0022005c1758a5c82d719ac08f82ce810705a404180b680572a8c09f802a80f3110416b807900b900d6020803482c701040b1401d80820072071c04101c5057e020815e823f010408f416980821c02041c0410105059e0208b9a8207010408140598082016206fc04101bd045e020811680b7010402d40038082000a005c04100162ac2028c04100a1057602081d282b701040ea40998082026201ec041007901ce0208072800f01040034159808205720abc04102d5032e02080ca828f01040c2414580820eda0a1c0410a762ac209ec04102b1048e0208122826f010425c4135808224345584133808204d2096c041025904a6020812882430104090412780820c12078c04101e10476020811c822b010408a41078082041a07fc04101fd046e02084ef1561044e020837e81df010407740ed808203b207ac041089903a602080e881cf01044cc40e58082039206dc04105422ac206cc04104fe2ac2069c0410c21031602080da817f010406c40b7808217c205ac0410b162ac2058c04101a502ae02080b68153010445440a1808202c204ec0410155026e02084ac812f010405440958082025a048c0410129023e0208090811b0104046408b80822eda043c0410ed90216020876881030104045407b8082021a037c0410109019e020858480bf10f40b6404180822ab2026c67f009a0f8c7188b0a809b0fcc026405d85ba0c1c5554057954a338c2f684c0806b00243808091176e0762018c66f00bd009e03d800906d1007e00f8009004e0da45508aad13ae007c55089d5015a1fd45ef401f9542002401383691736034455680ad010a021c0e3824f02ba19b400f80df102a2abc551810d006204c4532812702ee16b40c74031804e00240dc811f0285009e0208aac8047100c35d805e80332ab402b8aa3155e0434020800302462a840e88aaf11263794551825d021a3a9468e8ccf062e028c14c85ed1aba046c098802700ae14dc02e82bf011e316c1868383197e15ec03381c7038a06e40018087155a02146988e65015a090c0fc8bf104f61ae440a815b046206040188df9092e312400c8aa1102a071c0e28aa3037204c455680ad17e2051c47985ad1391006600c89131c8600d40bb883119c6331c10f8a810e5227d45d8818d0ace008c723832d071d017602e80411559019e098807b00e501765568057154202b40ae80b480af2aac0338008809b391c040403f88962ab2004c009009a00fc55189bd02ad01360208aac803b26f45508b9b196604cc0da4009801201045564009807e2a8c02b8aa10e022ab40568009095e01342aa8089038e2aac00e8aaf00ba05742868aa100e2093c1778183021607c41d88195044a03d202ecaa1155a02b4127801d155e2aac55083b900dd015e55280de809b2a84127801d155e2aac038814f029201340a2401d807e2a8c00e805701220b1a00ec05d19c600fc66683171546015c09e80050eea2a940e88d1d136e0274698898f1aba05cc1c18cbf056e2a841278aab00e238cc0a68aad1cca0ee405680a1010a021c039899b013612642aa808f0496070462d87bf04f6331c24985a50356379435c866f07220cb400e869f00be37e40cf8a8117320c1c5d883db02d60dc41ad850d083a2c5420d82ad037e039c0cc80bf10da134c2518eb4814300fc5518057136e2054089409d8372022655089d71559017602b8091007e2a8c4db868f0111015e0208aac807f2ab40208aa115560674556809d014201740ce8aa115561c045688aad12b22c6c6fc88f9103202b40048d1d049e00146ae80c5010e02140b38aa519c603b42ac8a8d1a62379401f898f026e2a046258056826f067402e8085010e1c046ae8e651542093c555895900122ab41dc80ad15a220640388b1b1bf202844da80c511f2059c55280ed0ab204c424c8a8d17e20684671803f1a3a34c44c7819f18b604dc6f28c49048e028c14c85370af638cc02286b907f62e641838bb107b605a41b8409d955e16fc04e419f9bca1ae47198aab034a379435c8e33055a0d740ef8d4718522a045cc819e834b039c21a85ad10d20d1c0a38c290691068602e819d15422aac3808ad1155a093c0568085010e031440c895911f22c6c0508167154a03b45468de5001215640988bf10932338c4da8d1d18b6091c05186b91bf201c41dc80051cca35747198ccf061a0e0c1eb8cbf198e087c0228cdd15022e641838bb103422aac03883b9013a043420e818083430fec1ed8371033f2aac24a81470b5a0dbc1b280e682cf2a84056824f13ba096c0b3804109c22ac20b3cb910d4e16b43c084d502ba24ba050caa101422aaa02ec167154201740ce8aaf013a2ab202ecaa1033e2abc086805d02ad067e4da8156833b2ab41968aaa832f15dc0028c7a832709740c98c94832b274c4ae41918f6601ac300848c831f2b4c2648aa08097012c1ae40a5814a00544f8418d80f60612047c013011d03460e280d080130024550416d82da01ec20f418b82da01ec14b415b85162ab2010c0211541030605280c080df01bc55040cb82ba056a01ccce30071015e02b80ca80cb230403241898e422ab202ac055155905860b08aac830b113c1b8406780ce) (q (ReplayFast.packedGroup 6 0x1e4c3008112805b2a84008800b0cd61994338802913a60034056817b0006056455580f5023e2abc0198b410b2e0b3c16c8731005a25740c88815004900ce55080290cda2a940ac8003155603d4557801107d6002c332849f0ce2274c00680ad02f600cc555866b0cca176c2f0843700da05ac583885d0afe183c4be898d0b1900ce3a38031005e23e430f895c80632a8400d8439015a093c00a81c300c60d1405c86d703360872017caa10e62019c1d2802d9542243c194815d04b22aba014c47b001d0046001812315420b94056800d000e0eb2007caa1038e026c5e6400d811a0204007800d0022004c0488aa1015a0bb41e784cb00522a840a9859f10a221340198acd005a2a8c01d89bd12f900a600680110026054c16a800b02f60564148804704a208c401d8aa3006a26f440a80b512fa0424423861e801f2a840468081001a004400982ed02a6003c056801b1a3a002c62d8247014634c407d80051bf239941f584bb09ea379471886b90052167c2cd8acd005a338c666802f018e01a41ef8cc7050a19546378c4b155e3a944c7866903ce065c1ec835706a6010c5408031009a19fc03c883100921afc17e840706d61014233805e80532a8417680ad05aa00340088013011a13d40d6800f0976000c0208029154200340088013011a0164550815305da00340088013011a0fac35c80ad09ea06b400784bb1c6237947328df90102002c0bd801b1a3a316c12380a31a6203ec002803700d20a1432a8aaf1d4a25dc24583571016103c418846700fe357405d8cbf008a27d45d8830300c202c407482030129018667183df131e30a40218e470ace0bf40b6843d00ee101475a84070a261afc66680af09c50166552804105da02b40a984f5035a0fac00784bb010205ec001815909162774030808f022a0162047caa1001605ec0ac8153154a2774030848b0006023c30f85db03d223dc4788745067e1d643b0809d157a039c3764029955e00a40c3811c8133000c0ac80d281232a840a9800302b20242020caa105aa054c176800d0022004c04683eb001601a4557848b015a05ec0ac805309ea06b4001811f01ce20544de8167182a010414f8a428083010406b4095954205fc336802d007620545a38bd4812303d4070848b155d023e5508aa502a605ec0ac8aaf091626f44ee8061102a18f2046caa100220bb400784bb1555020655082ed0022003c03d84bb155501ee550800d002203f407b80f90026054c001815901a6022c557848b07d60322034c00302b2022c069403f937a0152005c03f0016007c552403f8016009c550800b049e0afc573814d1546274c071402b9542093c7188645115e18d429c400b954200fc556800b13ce005c015406785d621c45a1825880ab2a8421b897d182a0f1c54c400b807e2ab4005815100572a8404f83d3046e0ca401587a714f202ca015c54f1541002e550809f046e2ab4005803f154200ac0af88fa80572a84552809f0006006c1278159154604fc09d878100562a8404f8aa3027e08dc53c80728057051403380b7155e144448f810d0056108c0744051872a014201fc03f155901460458003024e03cc04c403f80162a8400680110026054c001815901ea2abc245815f0346038201ac2ed137a0c64436881512f900a600181590116056c046808680272a840e3809b02f1002e5508aab013e00fa003caa10026005c0e0817880072ab40148aab012a000c0878007021a0602003caa3154202b45e780291556001c001800b0156043c0288105012a0284048805500d205a42578871074e06b43d388f9133e267403d806f049e05ec01a80c3029602040ac848d032a302433280d901de2d541f284710b0216b44f54069821e06040868aa3137a1824097405580522aac001810f012a2a9402a80291556000c0478aa1154a001c055800b00522aac001810f0122028404a80ad179e1f9c053818102220e9c086812d035a2a8c03480ee811f2abc08680e1154501560c0810d1546037a003c0291556000c0878091014202540c08007021a2074551805500522aac001810f012a0604550810d15462aac08b89d702ce034202ac11b154900d642d8aa080172a840148aab00060244050809507d60154551810d155e00d4047800b154200a455583eb00062f3c04a80a101220154551810d155e00d4056820b0776093c0ac808117d2012c3d78b2f035608fc55288f9180e1efc4ee859b0181002e0038823183a002c55240c18c3e0a5202ac05500962a841f580070c1203ac020813880ab2a841f5801f1549012e55080ad049e0152003c0a9000d00a655080ad179e093c1dc80710096002445188a5012a000c08780c100522a8405683b900e2012c00488a3114a02540018155018100a655181210556042c014845881832a84087824f030204345518a9901a901560d580ec80972a841dc80ad179e093c02588a3114a000c234832f15a21ebc02a817311f229e4092816503062a8404d80ad02f620641dc8159021a1cf40808aaf00a621c405280c10bd200ec32e8a8f086d060e5518635137a14e2092caa1015a05ec53c881902b22a942cd81850136187c0c18aa30e7a040409241859542120c47d404b954202b45e7805502e629e4568816100962aba0c1c1c9070d013e34b809b138a056429886bd0a2e013c32485910fba) (ReplayFast.packedGroup 5 0x2a84056800d000e0cb41a2815d10e213d2003caa1001a02b400382ed09e9001e550800d000202b4007809b000e13d43d7887106ee0292007caa1001a02b400580011c860d9c2f3824f02f6000c0ac80e5028a2fa4007800302b203d2007caab00e2003c55080ad17d205ec00180bd0f2605cc012847d11f5003e0358aa712b60b4c0678aa5019a00ec025829d0536262441e400d95420eec0068aa3138a000c1dc81ad15561f9c0008e43017e234408a80ad02f6003c0a0814b154a041c14083930022025c583899300a1004645f88d10016179c06280650da626cc008400f95420ee4555800f00d10046188842e801b2a841dc8aab0116000c0ac813f001e04d4043400195420004551813f001e0044557800302b20514006801514f201ca00acaa100222abc0008aa3027e003c05681731556022c04c401180022a8c09f8029091e004417583ef09090046550800102c202b40f08011154200340568001154604fc21881e114f204ac0b0800f000600540a5800f00d100560b7813d0b8608b403e4011823e016a000caa1001a00042cd8aa5029600c4550801102c2002c000859b154a052c007859707d602b4127817b000605641a083ef102a00940b48103007a014c2f0822f151e00fa008caa10002166c552814b001e02b4557801102e601a455540118002166c552814b001e2abc0088aa1001602b4127817b0002166c552814b001e05640018aaf028a003447d879300a61dec3c88a7907d627142cb8b410b220ee4196863509ea133428b804f151e03c432785e90bc203fc052812910e100460348aaa80032a840068011154a052c056800102e623ec0af400195420044552814b001a00c4550802d15560044552814b001e0fac00580ad02f6000c0ac80150002005c1a082eb07de1e9c27a89bd11f206b440a839b0c3e18f40128a8f0106178403a403182be23ea016c011154a052c0168aae80231a3c3368010805b003c555808b013100465508011015a05ec0ac89e101c20e2c0a586e70dd6003c3a58815057500a65508011006a2d0447c8033155600a40ac80ad02f600b43a4874b13a60034001881501ea2abc01b8aa1015a052c24f8031005e05f40b8855502be04aa01bc93501c208d40a0812b04260aea01acaa100520564056817b005a1d2c4e98011006a056400180e7095500d640a80d9138100ce5508159005202b4127817b005a1d042f489d3002200340018071077205cc1d8833901ba133447d82cd10ae053c557814502861e44255402d954200a44e9800d001602b40bd800302b219b4552814b0cca00b41dc8173065a0ec44ac84cd11f6295430f80530b2e))) (q (q (ReplayFast.packedGroup 4 0x40548009058e047c30440179546333c00c8027021a04c41868eb51aba064c334801f197e0f5c02b8ce3008a010c663802300ba31ec4188bb118b2055c1b581a70316138c0bb8410802b001c001815902ce012c0424013954200040568bf1029a0b1a007c001102a003c55080030002040c3d989bd102a001c00480ad049e05642f08163151e08bc02a400f8d2e04ca006caa10002003400889bd001202b440a800f0002047c004400f801e0b8c34a80e3109612bc0c4897d14f60ca401d8ba8801f000440a800d002226f4004800f0bc20b3c304858104e2038a007caa1001a0044056824f0026070c076800e80272a840068001102a0f3c00481590006001c069809d026e02b412789bd001e01bc07681c114f6132c1d68a4d02922ea4120803b17ba109c165897c80232a840568aa3026208c41d18be2801f0004001801c801b000401340078136071c0008089003e2a92000caa1015a00040e3809b02ea2c840708aa280032a840008e4311e6001c557816115420004721800d001e216c2c88478801f2a840008e43015a05ec07285e70006056420a88cd0ff5003655080011c86179c056817b06820cb41a2801315560394479800d154200047218b25000e2abc1a2832d015a05ec1a08013018a19c4017807b155500363fd80ca800f) (ReplayFast.packedGroup 3 0x38c403881590002000c00380d30a22093c004808b155e0034551810d03e2006409888150c8a02b41d880db17e21834179891b10fe176c010400d954202b44de802a8017000400f8aa4800b0004002801f1549001600a8aa1000200240ac8003000e034c0458ea5155e006c68e800b18b6091c05180051a620034732801700020094550800d1cca000400481590006001c069808b1d4a37e435c8d310016316c12380fb1bca006c68e80df00720d5c405800f1aba32fc02280231062338c1cd8815013a17846258093008601745d88167003a004c0a3806f151e1d1c2dd85ad0ace1f7c3554025804a1a6c4e980e2804b)) (q (ReplayFast.packedGroup 1 0x2a8c0704005803e275c552400380022a84556802711021242000caad0002009c0058015000200240ac8003000e034c002800b001a0044550801b000a) (ReplayFast.packedGroup 0 0xaa100022ab40dc8003000a00045508aad000602b40dc88810232))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8800400a000008000009000000004000000008000000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8800400a000008000009000000004000000008000000820000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8800400a000008000009000000004000000008000000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 87, 122, 156, 159, 183, 205, 207, 218, 231, 235] 0x8800400a000008000009000000004000000008000000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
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
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j2.mp hpred)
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
