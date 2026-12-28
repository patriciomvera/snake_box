import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfe1ec3583b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xb155b2b4)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1298a2)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1aa2744a815) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xce12423843) (leaf 0xd159b244)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xf61cc1d833)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x103e00260)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19e2444788b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x11e88c)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xf85e925a)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x17627c4d88b) (leaf 0x145683504))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xdedb624c)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x17e2dc578a7)) (.fork (leaf 0x17e2c45782f) (leaf 0x63e))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1348b8)) (leaf 0x3e86f0dc1b63486505a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 9 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(inc h 23 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 13 3 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(finish h)⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1da3a4728c5)) (.fork (leaf 0x11e23445883) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xb956b236)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x79072)) (.fork (leaf 0x1c22844f89d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xf05d9256)) (leaf 0x1d636c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1de3ac678af)) (.fork (leaf 0x1722844c889) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd85a9248)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x2023fc4087f)) (.fork (leaf 0x1d62ec5588b) (leaf 0x15687c))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x10a60d264)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1d239454869)) (.fork (leaf 0x16224447889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x120890)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x7a0d416825)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xfedf625e)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x17a2844e81d) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xe3dc024e)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ee39c6b8c7)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x114621440)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 18 3 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 25 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 14 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(prev h 28 5 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d639c718a3)) (.fork (leaf 0x18624c41803) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xb5563234)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x5b036)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1498e2))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xecdd2254)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xb214424809) (leaf 0xd4da2246)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x20238440861)) (.fork (leaf 0x1762bc558a3) (leaf 0x1548f8))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x106e06262)) (leaf 0x3d86f0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d239c728a9)) (.fork (leaf 0x19e27c4780f) (leaf 0x13d84a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x11f88e)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x13e25c0f817)) (.fork (leaf 0x16e2a4538a3) (leaf 0x168eca592))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xfbdf025c)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x17a2844e89b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xe0dba372)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1722dc5a8b3)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x111e1c268)) (leaf 0x1ba36c6a85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 17 3 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 24 6 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 21 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 13 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(inc h 27 7 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x15a2744688b) (leaf 0x126645274))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x11d80a)) (leaf 0x1ee2dc598a7))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x12620c09803)) (.fork (leaf 0x14e29451883) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xf45e1258)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b62744d893) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xdbdb035e)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xf61cc31853) (leaf 0x10ce12422)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16626c49883) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xca13422843) (leaf 0xcd593242)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622a452889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0x1308b0)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xe65c5388)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1be36c6b8d3)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x10c177) (leaf 0x11762726c)) (leaf 0x2023846e8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 19 4 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 41] (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 15 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(bitC h 58 0 5 (by decide)),(inc h 29 4 (by decide))⟩,(up h 112 [110, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e6394718c3)) (.fork (leaf 0x12622c41803) (leaf 0x138840))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xb355f2bc)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x87)) (.fork (leaf 0x1be27c4781f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xeadce252)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16e27c4b893) (leaf 0x140850))) (.fork (.fork (leaf 0xd212423809) (leaf 0xd2d9e33a)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xda19426845)) (.fork (leaf 0x1762b45588b) (leaf 0x1538f6))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x105603262)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x15e27c4788b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xc3d802fe)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xba1540e815)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12e8ac)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1b627c4d81b) (leaf 0x146685508))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xdfdb836e)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x17a2ec568ab)) (leaf 0x1de2bc5582f)) (.fork (.fork (leaf 0xf21d439835) (leaf 0x110e1a268)) (leaf 0x1c23746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 24 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 5 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 13 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(inc h 27 5 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19623c45883) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xbc5712e0)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x640a813024043084)) (.fork (leaf 0x1822844f891) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf25dd256)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1de33c5786f)) (.fork (leaf 0x17627c4e89b) (leaf 0x142854))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x12581a)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1de33c5788f)) (.fork (leaf 0x1da2c45682d) (leaf 0x15787e))) (.fork (.fork (leaf 0x1021c437851) (leaf 0x133836)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d638c5586b)) (.fork (leaf 0x16228448889) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xcb58f240)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0xde19c17827)) (.fork (leaf 0x15229c52889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xffdf825e)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x14d693524))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x128820)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1be36c678cb)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x115623444)) (leaf 0x1fe37c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 22 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(prev h 28 7 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e63ac718c3)) (.fork (leaf 0x19224444809) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x11b806)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x6b056)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xee5d53a8)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1de3ac738af)) (.fork (leaf 0x1722644b889) (leaf 0x13be70280))) (.fork (.fork (leaf 0xd613425843) (leaf 0xd65a5348)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xf61cc35863)) (.fork (leaf 0x1762bc5582b) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x10960b264)) (leaf 0x3786c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1e23a472869)) (.fork (leaf 0x11018f) (leaf 0x13065927a))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xc758730c)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xfcdf23e2)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ba2844e895) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xe2dbe24e)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee3cc5b8b3)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x11361f26a)) (leaf 0x1ba3544e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(filled h 42 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 17 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 25 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 21 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 28 3 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ee39c71867)) (.fork (leaf 0x19a2b44e88d) (leaf 0x128649276))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xc05792f0)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1322240c809)) (.fork (leaf 0x1662ac51883) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x12d82a)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1762744d81b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xdcdb2362)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x2b9))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10de14426)) (leaf 0x3e86e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1aa2d44a893) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xca15424845) (leaf 0xcf597242)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x720dc1a833)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x102dfe260)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x2023f46e8bd)) (.fork (leaf 0x14227c4d897) (leaf 0x1478de))) (.fork (.fork (leaf 0xce19431823) (leaf 0xe75c738c)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ea3cc728e3)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xfa1ec3983b) (leaf 0x118e2a26c)) (leaf 0x1e639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(prev h 4 5 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 26 6 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 8 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 15 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 61 [62, 57, 29] (by decide)),(inc h 29 7 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d6394718a3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xb255d2b8)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x85)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe619431843) (leaf 0xe9dcc252)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13866927e))) (.fork (.fork (leaf 0xa212423809) (leaf 0xd1d9c336)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x20230440841)) (.fork (leaf 0x1762b4558a3) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x131832)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19e27c4888f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xc357f23c)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf95eb25a)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xdf5b736c)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ee39c5b8a7)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x110619268)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 16 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 9 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 5 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 20 7 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 13 4 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 27 4 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1da3a472865)) (.fork (leaf 0x13623c45883) (leaf 0x13a844))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xba56d236)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x610a212422843084)) (.fork (leaf 0x1822844f899) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf15db256)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1de39c678af)) (.fork (leaf 0x13e2744d893) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd95ab248)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x17a2b45582d) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x10ae0e264)) (leaf 0x1c23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1de3ac7186b)) (.fork (leaf 0x14224446889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xca58d240)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x15a29416825)) (.fork (leaf 0x1ce2bc53827) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xff5f725e)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ba2f44e895) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xe45c124e)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ba36c668cb)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x114e22442)) (leaf 0x1be36c6b85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 2 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 25 7 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 14 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(prev h 28 6 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e639c718c3)) (.fork (leaf 0x13224444809) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0xb6565234)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x6704e)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xeddd4254)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x13225c4a889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xd216424809) (leaf 0xd5da4246)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xea1cc32863)) (.fork (leaf 0x1762bc5588b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x1328b4)) (leaf 0x3d86c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1d239c64869)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xc6d8623e)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xfc5f13e0)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x13a26c4681d) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12789e)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ea3cc5a8b3)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x13583a)) (leaf 0x1fa3746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 17 5 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x15a2744888d) (leaf 0x13b846))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xbf57723a)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x18620c21803)) (.fork (leaf 0x15629c51883) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xee1a433827) (leaf 0xf55e3258)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1b62744d88b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xdc5b1360)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x2b5))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x10d613424)) (leaf 0x1b634c6589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x16a2744a893) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xce595242)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1622b41882d)) (.fork (leaf 0x1722c454889) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x1025fd260)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x2023e4748d9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xe6dc638a)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1d239c728e3)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x1021e42c839) (leaf 0x117e2826c)) (leaf 0x2023846c8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 4 3 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(inc h 19 6 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 8 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 15 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 60 [64, 44, 28] (by decide)),(inc h 29 5 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e63ac738e3)) (.fork (leaf 0x18622c41803) (leaf 0x11de34270))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xb4561234)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x5602c)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x12a824)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1da3945686d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xb212422809) (leaf 0x123896)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xda1ac2684b)) (.fork (leaf 0x1762b45582b) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x105e04406)) (leaf 0x1ae34c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12d653278))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xc4d82302)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xea1541a815)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xfb5ef25c)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe05b9370)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x17e2ec578ab)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x11161b268)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 24 4 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 21 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 13 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 27 6 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13a2444688b) (leaf 0x125643484))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xbd5732e4)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1422744c821) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x12c8a8)) (leaf 0x1d636c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x2023c4748d1)) (.fork (leaf 0x13e2744d81b) (leaf 0x14167b284))) (.fork (.fork (leaf 0xc214426849) (leaf 0xdb5af24a)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1da2f45682d) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xf61d439863) (leaf 0x10c611266)) (leaf 0x1f23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1a22c448889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x121812)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x620bc1682b)) (.fork (leaf 0x1722a453889) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x1005f93f0)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xe5dc4250)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1b235c6a8d3)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x1368bc)) (leaf 0x1be35c6785f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 49] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(prev h 22 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 15 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e63ac71863)) (.fork (leaf 0x19226444809) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xb8569236)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x72064)) (.fork (leaf 0x14227c4e891) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x12b826)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1422644a889) (leaf 0x141852))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x124898)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x2023e440879)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x109e0c264)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f23a472869)) (.fork (leaf 0x12223c46889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xc8589310)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1422741081d)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x12f8ae)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14585a))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xe35bf24e)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1be35c678c7)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x113e2043e)) (leaf 0x1c237c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 25 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(prev h 28 4 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x12964b276))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xc157b2f4)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x19222424809)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xf75e725a)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x17627c4d893) (leaf 0x144e82286))) (.fork (.fork (leaf 0xe615429843) (leaf 0xdd5b3364)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1da394568a5)) (.fork (leaf 0x1622bc5388f) (leaf 0x2bd))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10e615428)) (leaf 0x3e86f0dc1b63484d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13766727e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x122894)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1762bc568ab) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0x1035ff260)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xe7dc838e)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ee3cc738e3)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xfe1ec3986b) (leaf 0x1378be)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 4 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 20 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 26 7 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 15 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d6394718c3)) (.fork (leaf 0xf61cc3583b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xb1d5c2b6)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x148860))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xe95cb252)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1da3ac728cd)) (.fork (leaf 0x16e27c4c897) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xd1d9c244)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1722dc1c837)) (.fork (leaf 0x15e2b45582b) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x103e003fe)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x15e27c4888f) (leaf 0x13c848))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xc2d7e23c)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xda1341680d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xf8dea25a)) (leaf 0x1de37c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xdf5b724c)) (leaf 0x1141bf))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1de39c578a7)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10fe18268)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 9 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(prev h 23 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 5 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 20 6 (by decide))⟩,(up h 103 [99, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 13 4 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 27 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1da3a4728a5)) (.fork (leaf 0x13623445883) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xb9d6c236)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x2102202402803004)) (.fork (leaf 0x14227c4e821) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf0dda256)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1b22844c889) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd8daa248)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x10a60d418)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1a224447889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xc611421803) (leaf 0xc9d8c240)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xda19416825)) (.fork (leaf 0x16e2bc53827) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xfedf63ea)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xe3dc037e)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1a233c668cb)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x114e2226a)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 25 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 28 6 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d639c71863)) (.fork (leaf 0x18628c41803) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xb5d64234)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x5d03a)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x159eac292))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xed5d3254)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xd214424809) (leaf 0xd55a3246)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xd219c32863)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x107607262)) (leaf 0x3d86f0d81ae3184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1d239c72869)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xc658523e)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xfbdf03de)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ba2744d895) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12781e)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x17a2ec5a8b3)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x111e1c436)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 17 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 24 7 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(prev h 27 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19a2744688b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x11d88a)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x14620c11803)) (.fork (leaf 0x1c629451883) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xee1a433847) (leaf 0xf4de2258)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1762744d88b) (leaf 0x14267d284))) (.fork (.fork (leaf 0xc214426811) (leaf 0xdc5b124a)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x14227c4e89b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x2b3))) (.fork (.fork (leaf 0xf61cc31833) (leaf 0x10d613266)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13f84e))) (.fork (.fork (leaf 0xca15422843) (leaf 0xcdd94242)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1d22a452889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x101dfc260)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x2023e47b8f5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15069928c))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe6dc6250)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ee3cc6b8d3)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0x1021e43b839) (leaf 0x11762744c)) (leaf 0x2023846e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 19 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 25] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 15 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 60 [59, 64, 28] (by decide)),(prev h 29 4 (by decide))⟩,(up h 112 [110, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e6394718a3)) (.fork (leaf 0x14622c41803) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x11a804)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x4f01e)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xeb5cf252)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da394668ad)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1408d0))) (.fork (.fork (leaf 0xa212422809) (leaf 0x123816)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xea1942a845)) (.fork (leaf 0x1d62ec568ab) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x105e04262)) (leaf 0x1be35c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19e27c4788b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xc4581300)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x13a2540e815)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14d86a))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xfadee25c)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1b62ec4d893) (leaf 0x144858))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe05b924c)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1da3ac568ab)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x110e1a432)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 16 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 24 4 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 5 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 21 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 13 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(prev h 27 5 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x125643274))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xbcd722e2)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1c22844f891) (leaf 0x14b866))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12c828)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x114a27)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x12589a)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ba3544e895)) (.fork (leaf 0x17a2b45282d) (leaf 0x1578fe))) (.fork (.fork (leaf 0xee1d439863) (leaf 0x1338b6)) (leaf 0x1f23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d632c5586b)) (.fork (leaf 0x1a228448889) (leaf 0x13466127c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xcbd9031e)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xee19c1b827)) (.fork (leaf 0x1622a453889) (leaf 0x150870))) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0xffdf83ee)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ba2744681d) (leaf 0x14685c))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1288a0)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1de3ac678cb)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x13683c)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(prev h 22 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e63ac718a3)) (.fork (leaf 0x15226444809) (leaf 0x12163b272))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xb7d68236)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x6d05a)) (.fork (leaf 0x14227c4e899) (leaf 0x14a864))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xeedd63aa)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1b22644b889) (leaf 0x13be704de))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x124818)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x2023c440871)) (.fork (leaf 0x1d62bc5588b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x10960b414)) (leaf 0x3d86f0d81ae34863056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1f23a4728c9)) (.fork (leaf 0x11318f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x10ca17) (leaf 0xc7d8830e)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x13e26c0f81b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x12f82e)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17a2844e88d) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xe2dbe37a)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ea3946a8c5)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x113e2026a)) (leaf 0x1c237c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 17 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 25 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(inc h 28 4 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ce31c53867)) (.fork (leaf 0x15a2744680d) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xc0d7a2f2)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x15222414809)) (.fork (leaf 0x1c62cc51883) (leaf 0x14c868))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x12d8aa)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b62744d81b) (leaf 0x143856))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xdd5b324a)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1be36c4f89b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x2bb))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10e615266)) (leaf 0x3e86f0dc1b63284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1aa2744c895) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xca15426845) (leaf 0x122814)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x7a0ec1a833)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x102dfe3fa)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1be2844f88f) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0xe7dc8250)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1de3ac738e3)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x13783e)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 4 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 26 7 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 15 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d639471863)) (.fork (leaf 0x1021fc3b83f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xb2d5e2ba)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x7)) (.fork (leaf 0x17e27c4781f) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xe619431823) (leaf 0xea5cd252)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xb212423809) (leaf 0xd259d338)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xba15426845)) (.fork (leaf 0x1d62b4558a3) (leaf 0x153876))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x1318b2)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19e2bc4888f) (leaf 0x12be50278))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xc357f2fc)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12e82c)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17627c4d81b) (leaf 0x146685286))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xdfdb824c)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1622bc568ab)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x110619430)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(prev h 5 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 13 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(prev h 27 4 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1d239462865)) (.fork (leaf 0x15623c45883) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xbbd702de)) (leaf 0x1722dc59897))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2402803004003004)) (.fork (leaf 0x1c22844f899) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xf1ddc256)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1de39c6786f)) (.fork (leaf 0x13e2744d88b) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xd9dac248)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17a2c45682d) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x10ae0e41a)) (leaf 0x1c23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1de3ac5586b)) (.fork (leaf 0x16224446889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xcad8e240)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0xea1941a825)) (.fork (leaf 0x1ce2dc53827) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xff5f73ec)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xe45c1380)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1da3ac668cb)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x11562326a)) (leaf 0x1be36c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(prev h 25 7 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(prev h 22 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 14 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 28 7 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e639c718a3)) (.fork (leaf 0x15224444809) (leaf 0x139842))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xb6d66234)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x6a054)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xee5d5254)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1422644b889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xd5da4346)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xee1cc33863)) (.fork (leaf 0x1d62ec578ab) (leaf 0x15587a))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x108e0a264)) (leaf 0x3d86f0d81ae3484b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1d239c54869)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xc758723e)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14e86c))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xfcdf225c)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ea3545a875)) (.fork (leaf 0x17a2744d81d) (leaf 0x14968b514))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xe25bd24e)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x17e2ec5b8b3)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0x1358ba)) (leaf 0x1fa3746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 17 6 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 25 3 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d239c638a7)) (.fork (leaf 0x19a2b44888d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xbfd782ee)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x12222408809)) (.fork (leaf 0x1c629c51883) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xf5de4258)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xe214426811) (leaf 0xdcdb224a)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2b7))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10de14266)) (leaf 0x3e86f0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1aa2744a893) (leaf 0x13666527e))) (.fork (.fork (leaf 0xca13424845) (leaf 0xced96242)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1622bc1882f)) (.fork (leaf 0x1d22c454889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x1025fd3f8)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x110a1f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14785e))) (.fork (.fork (leaf 0xce19431843) (leaf 0xe75c7250)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1da3ac728e3)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xfa1ec3986b) (leaf 0x11862926c)) (leaf 0x1d639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 4 4 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 19 7 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 26 6 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 8 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 15 6 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 61 [62, 57, 53] (by decide)),(inc h 29 6 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d639c718c3)) (.fork (leaf 0x14624c41803) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xb4d62234)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x5702e)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x149862))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x12a8a4)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xd212422809) (leaf 0xd45a1246)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xea1cc2a853)) (.fork (leaf 0x1d62b45588b) (leaf 0x154878))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x106605262)) (leaf 0x1ee35c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1d239c728c9)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x12de54278))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x11f80e)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ca2b452825) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xfb5ef3dc)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1422744d895) (leaf 0x148689288))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xe0dba24c)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1de3ac578ab)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x11161b434)) (leaf 0x1ba36c6a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 24 5 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 21 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 13 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 27 6 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x15a2444688b) (leaf 0x125e44274))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xbdd742e6)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x11620c05803)) (.fork (leaf 0x14227448821) (leaf 0x160eba296))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xf3de0258)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1762744d893) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xe214426849) (leaf 0xdbdb024a)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1be35c4f897)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xf61d439833) (leaf 0x10ce12266)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x13625c49883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x121892)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1d22a453889) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x130830)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xe65c5250)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ba36c6a8d3)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x116e2626c)) (leaf 0x1fe37c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 19 3 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 25] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 15 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 29 3 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1da39471865)) (.fork (leaf 0x1922a444809) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xb8d6a236)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x73066)) (.fork (leaf 0x1822844f89d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x12b8a6)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1b22644a889) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xd7da8248)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x2023f44087d)) (.fork (leaf 0x1d62ec558a3) (leaf 0x185703604))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x109e0c416)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d239464869)) (.fork (leaf 0x14224447889) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x120810)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x14227c1081f)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xfe5f525e)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xe35bf37c)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1de39c678c7)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x1ea1d432835) (leaf 0x11462126a)) (leaf 0x1be36c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(prev h 25 5 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 14 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 58 [50, 26, 122] (by decide)),(inc h 28 5 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x10f18d) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x11e80c)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xba1340e80d)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1646c1298))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xf7de825a)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1b627c4d893) (leaf 0x145683286))) (.fork (.fork (leaf 0xe615429813) (leaf 0x12681c)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1de2fc588af) (leaf 0x2bf))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x134838)) (leaf 0x3786e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xd0d9a244)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xee1cc1b833)) (.fork (leaf 0x15e2b45588b) (leaf 0x152874))) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0x1035ff3fc)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x17e27c4b88f) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xd619431843) (leaf 0x129822)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xb0d5a2b2)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xfe1ec3983b) (leaf 0x11a62d26e)) (leaf 0x1ce39471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 9 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(prev h 23 6 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 61 [63, 57, 29] (by decide)),(inc h 30 3 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bcc3c8449b8f3227843cb449982de243a24bc815102e0a3224ac9150e4e225c3a34491861212061f483b688e31f6c3f0892c87d70fac478891088df1e74237426584ca1e14237c7a1052111b614c828a88d724441f4807703d911a606180c5051d119e46b88c7077d11963af87630519118e48881f712d607ca132c9170f0209943c244618ab6157448883e9123d117e15f82bd05150ec648d875d076111763ae87bc88af36c46e0437b86f6308a22ac37b184110f61bd8c1e886f0dec60e442986f6306a176c2ed166d109e1768b34884b0bb4599442385da2cc2210c2ed165d043e0878b28883f043c593441d821e2c9220dc10f164510660878b2082230444585441782222c2220ac111160d104e0888b0488230444581440f80162bea206c34f1549102e1a78aa288130d3c5504407869e2a7a200c31f15050cee19d8a7287f70cec5384341868229921adc34114c50c6e52a835b0636291a1fac35b14850fce484845687e3242422a43ef920a10f21f2c7d1123509fe13f86e312390f2e48d87b913d21ef21e3c6f510790ed648d876f07631f7c3db43a9921e177c4d485dc8723131434243878a5214ac4964383852a11e43b4847286f7305c0008c1886ef05ac4874351912e24521a1c06500b90ce640c881b0519012e150804b05510cc648685b7134616d218eca7b14fa01c62408071122d0bc6248891882232bfc14b8b00821f2c7458f810d821a158c2b289110222247a086c90f021a043c4888567123d0bbe5868965161d0bb659582af165902ce5758ae912ba2afa054cad301522b52005c00b15ca2b4c56a82e900160d241a78ae501662a545528ab700160d3c18f8ae501662b9c5658acd157e2acc551837715250ba6554895b155502ce56a8ad315162544546400b86f602cc1a78aa706922a641a18a89067629e417782ed05e20c7419882e9001636fc6de8a088017002c50b42e985d22892198c331145d0c7618e8a3c85e30bc452642ed85da2972177c33914d502ce1a78349063e0cec1a08abb157a2aa45558aa5152a2a5c5458a8d150a29cc53280b306360bbc5228a47148228d40e68a32816729545278a5101660d421bdc34f06920c7c5678ad1157e0d7455b8aa5152e0dde5418a7b129629f21aecabf1552255c555435b86b628c41498a3286b70bbc51a435189fa242a1a7ca9b055a2a721a4c31f06862a1a18fc349069e0c7c18d82ef14ae29645288a45148e290451a81cb14650d3e1a08a6686930cec53a434386860d0419c8a6886870cec53b434194be000c530433b94da0a54537433985da0c7c52d42ed85e20bb452542f1863a0bc451d431d86620c74516433186620ce46de8dbb140d0ce60058a1486630ba4511431f85da0c6c52442ed85e20bb451c42f1863a0bc4515431d863a0c7c6dd8db914090c7e0058a12863b0ba4510431b85da0bbc51b42ed85e20bb451442f185e20c6c6dc8db714050c6e0058a1085e30ba450f42ef85da289c17782f11b6a36cc4ff42f180162832177c2e914350bb617682ef1b6e36d450042ef8016283a176ca1d05d3241c50c400b9206282a004c0091342002a16fc009133e002a16bc009133a002a15bc0091336002a159c0091322002a003c009130a002a002c005127a001a157c0051276001a156c0051272001a001c005126e001a000c001126a000a14bc0011266000a14ac0011262000a149c001125e000a148c909120a24a2147c9071206249a146c90512122492145c903120e248a144c8ff00150a1e47e800a850b23e400542838fe6002a139c7f1001509ae382800684cf1c0c00342658e02001a131c6fb000d0986368800284bf1b2c001425d8d92002a12dc6c700150956362800a849f15dc00342358ade001a119c56b000d08c629d8002845f14e4001422d8a6a000a115c49b000d086e24b8006841711b4003420188d6001a0f4c467000d079e231800683cb117c00341e388ba001a0f0c4290005077e2138002839b108c00141cb8842000a0e4c007083e00120e1c007083a00120e0c007083600120dfc007083200120d8c007082e00120d2c007082a00120d0c003082600020cfc003082200020b4c003081e00020abc003081a000209cc00308160002098c00308120002091c3a9001104861778008823f0bb4004411d852a001208dc293000904661488004822f0a3c0024115851a0012089c28b00090426144800482070a1c00240f9850a001207bc28300090376133800081b7099400040d984c6000206ac25f0001034e09180048173048400240b7823e001205ac11d000902be08d8004815b046400240ab822e0012051c115000902860898004813f0374000408b81b60002044c0d90001021e0458004810b02240024083810e0012040c085000901fe041800480fb0204002407b80fe0012035c07d0009016e03d800480b3016c000405780ae000202ac0550001014e029800080a30144002404f809e0012026c04d0009012e0258004809301240024047808e0012022c045000900ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2bcc0598ae915d62bd42918ad515b22b0c1a08aa909722aaa174caa91556132448d40958e36102456a8ad305d21024569871b012a0d045628aad080e05bc18e83fb06b61c241fa8a3f12822902174cabf15860ba41a0409595520254555473f832a1cf612682368e77332c2f78ccc8e7319ec4e6867e82b7056c486473792361f3c25b83ca8e63243c07f817902e91cbe5b785eb16e10c06180828a8e131c24529440988122b721e9c3d31b091c9e1e98d828e37102456f431d863a29fa0b7c16f151d1c56447887480a300dc02882a283bb07644b381dc8cab358444d8d628bff2efc32a8bc08a17332c3d18ccc817b09642ff850b0179198603b89190fc6242a12fc91b0f72097c33047138542044c151470d800a0a3a385cbfd04b22fea35bcbcd179e2efc5e08bb313062eaa359cc890eaa322a31fc63f1221161e357867889f3131433c43a3922a229c1d1891e899f042c1a6408b855224fc1524089811602241bb448184f60b0a228c27b122d010e0218451121510ae44286dc82e705cc487440f923a09ec1ed8322881712044904401923a09ec1e7832283f724440fd81f486bb161c2c7828c84b30d7412c86b3121d0d7635b890a869f06e40db828a8693123c286431f921e15842ea42ef85aa1e8c48b42ed8b3e16841464111923a0bf41c48322821f0a4c21540f58b36164c14640f381e603d448640a98ed21d9414640a792361eec4f787b680170bbc38582ed021e0cec58d811108161004005831f06920d3c57d8ae915fa2aa41ae80a715562bac2678a7c814f2a0c54b80a915562aa45758ae915162a3405384f9121502a65528a9315462ae456580a915c110062008ab3081e02cc563440b881e02cc2058acb15c6002c57e470b8b462d12177cb5916ae1c2c5a382ef16911c2e19d8b17083e109c20bc5a316850cee20b870b08122b8c19d840b15991c2e57c840915ba2b4c56a8af715d6257c574440986762b24563835d06830c6c557433b8636100455a431b88121c2c386833b06821c2418d470d863a2a02385c16f15211c2648a87091216293c2288a508e13293c0218a508e0f30240038c0a8e0b310c0028c448e07246c628872d18a50f7648d8cf90bfe33da1ebc3dd07ae24746ab888d1ab10f764868d57073a35621ebcd57073235621e9c3d31b020f5c6bf43d3923a0f746c083d31afd0f761ee89208e03368416f8da2881b36a40048daa8817100455c840d02de0d2454a440188161c0418e84008e0305bc54945a39672168c59d46ff9232245461a86f7186d1bf60ff81d900da1f3c48b41ed83da244237dc91b09260a3438e87b68df304040bc81728ddb243c0be803f093105be5458079151905ae5748aeb0a5e14b414840a1921e05ac050816e8dc70a44156828e8dc310d42dc46dd90ea27ac43744a7894e10c4215420b921e176436e820b05211b7648785d50466176236bc2bb05620a3a368c03705760a8a0fbc1f712211b3e43789cf10ed0f4e1e986cd87ae24721dec3bd12411b2e49088e1101a22c2364c90d026e0e340ae46c79006201414645b38b662432362c76b12350f5e46283d712411afe48585110cc6147628e82908d7b0aa4025891d06560c8c08d80b5051d1a4e349824512191aee07c828e8d4f1bd43cd469d921a04b434bc90d01d605e40b0445388d20a3c01a80a486ab066402e42858e3e1c94146404388a6010c487428386aa0d5c147425d85060974142892c812f025c04c828a8ce70c6418b828a8ccb245c3c289db0f0d198e485851104361432330c781122d196e415891c8cb31ef448d465783da07cc051864983fe0a3a31ecd3b10a634f2318c7c112350bee43686310c7a0bec436463d90da204c48f4631900e2472317c1d7128e076a279c0ed09e517562ea890e88a7114c48a44938efa124a30ec71305190f766bf8d8107ba232448b45ff8fca24622f9c6910cf517be3d787a90521177e1ed82c28bbb1e5448c45d79022203c14645c396ea2e2a2dfcbbf04062f022dac789122d16be3cd89b10f3115b648d87d30ad916b6487817512d212622d5c84113be21122d4c90b04a203022d3c5450a7916962ae883c856f35ac15b8d6c8b3b242c12680c08b331c3c3df449b92321f8c24d458385ea2472178c58110e501e603c82f1121515ee6538cb68567340c1598d048aef228443c456b9b1615aa2bac7f707760f4448e40bf9216094405f4573931e0efa2b8c649122115be17e83b88adb12dc38787ba8a7714ec6ca456b8a76364a2b4c84d109624b22b3c843123d134e26984d90a25129625284728acb0f540cd83bc8ac7182429e453191d614c22a9c91b096e1ef22a7cd3b06b234f21eecd7f07ba360229fc74f13521d3229dcd8f05ae3642287c50f121514e648d87d30a4114de48d87d30e1e148229ac6230c420a32299c497116114c62b0863e8a531ddc294450f8a1a26cc287452b8b0221e2294c775051905d60ba890e8a43246c25587e70f7513f6377874689e70c9c4c5832884cb099448b44f192361dbc3ef87c089ab1abc33e44938ef60a3207ac0f50a9e247203cc0791222124c48c44c7921a1a442c584c689a30eec49044c7921a10e444485b089772474191832b016a0d5414744ad921e042c1d0837688db0a6c23644a382160d12250c90f0aba175224fc2970a86161c29e449d9232) (ReplayFast.packedGroup 6 0x6cc145485b84b2092c33c484d86260c441454159921a0e5c078815912da056a425c17902fa0a3a423c06f0585211613d83970541210e1e783c28eef243401b817d0eed10ae2c5842a9083243412180e502b520fe01781470059202e25e847290132024405828c907b1bbc3d9483b8e561dd23e8c7d105ce245a41cc57d0d161a0241ac595099a19e221bcd3f086d20ce68f8d2e8847344c67784228f83333c66f47b9995a33023dbccad19791c2e6468ca08e13318c63c470798c631fa381c7070e051c165e28bda8e032f145f045638ac62eba37fcb99175d1b8e5cc8bb488b7116c5c5441188222d9a370cb4d16cd10a62088b60880f2d345b0435b86b61c2c647435b86b61c1463d435b8dc20d6c203842918591b8637f8c6486b71b4c1ad87b917e51b4e36087b717b91b062d18709178d168e2b187011761158e2b186e11735158e22d86d31719116e21085a316ed1086208842116c50d0e14a801308be0d0a208c3d308222d3a158c2bb0eb21d6c15886e288b316443fe82970aba151c2b144579156116a20cc8f708b10c6e18d87c0861f0c6c56c830f0d822bc21e9c31b0832115c56d42b7856e0f4a3ddc7bb07a520c669b8d48905f34e46a3482d9a6e351a415cd191a5120a668c8d26904f339c21248259992336a40cccc719b520566638cd8901f329c65c4807990a32623ffcc8719351fd620e8c6e86f72f9c1bd47f397d20dea3f8cbbd17a11fb65dd8bd08fcb2ef45e947db97262e92005c00b17051f1e0058b808f832b6420c431b8f820c6c55847c1955a2b121ebcd9907ad109e6cb83d6883f36646ce44179b2e367204ac09516d50cee04a8b68801702540058b6c863b0c745a840958f82105c213841f012a0cec58c47c1863a2d523dfc31d16a50f5e6cd83d68a77363429d43d39af60f4a393cd790e4d1ef66bb8726856f355415b47bb9aa60ada22acd5108a910f66a78454886f353421e442599ea10da1eeccf308490ace67882b307ba33f2159c2b31a111c2e63b87058dfe318220ecc330839106e618841a882730bc20947039856101a37fc4290e061c1461486ff18711c163828c468e071c0c62a437b97f20dea1fdcbf707f50fd65fa83f48e0f2fc41ad44298f7210a43838bef0e162ffa383c70718191ee65ec87b797861c265d68701972e1b865c486d396e6168e5af842188222d2a20ccaef061d104636085a3084210645888aed0821168e2d18b3c8d832b5c22bcaad158105be520816e881b28fc0b743d787ae10343808da6881b10346d743d788ae0f5c3808da487af10346d642b7856e35a41eb8d5e856f0adc6b9445588aa359c1eb8d5c88ab0adc6b8443d887a35941eb8d5a887b0adc6b74437886e0f74680443785663432212c42507ba33fa212c2b31a15108e21183dd19f5108e1598d06883b107421186ff1881108e3828c4e883b1c0c62e441b8836107437f8c3e883b1c14626441b8e06316a209c41308361bfc61e441b8e0a312a209c70318b1101e20384130dfe30ea209c7051891101e3818c5686f70dec203870b180d101e3838c1487f711541fd870b18090fee3838c1287eb10f41fa870b18050fd63838c1086b710dc1ad870b18010d6e3838c0e863b0c742128095162a107218ec5a316810c3e18784230836104c589430f8b462cfa0b7c40702de0c741fd835b07ea1c22181c30f123e0c0c3ff891c87cb33b467583e519d60b9c67643e587ca245a35dc9150fda2462134c0010552012c35d82688caf195c4884355852a01dc1aa40df852e04fc08280de88a3000438e86f10da50cae461891d1196231c228832a8b4f24342f386e080bb0a54047807700b9129e14984a689e70a5c2d344d3923a0d5c27944a5852a1292248c4d312150a7614e83b512290f0612c86c08707124449040c18996182c1c1404d9216013402280c082bf246c3dc89bb0f810576486815d12c2057a1ddc921078226041dd453f8a7e2452046c2ad011917662ec890e877f0efc49043b7876e24823dac3c112410d161a2891e8c8f191c48846438c862442322c6451221190632089108bb7176c48745b98b722432161c2c3122d1ece00086d28f6320b448e47af907e247a3d5c847123d1ea6420891e8f4b20f448f4747908a247a202c74712290b7e16f84048f271e4c48c479b8f3624623c1c783122d1e7e00082688e9f1d3c48a474d8e9a24523a4c74912291d2e3a589148f331f0448d47978f72246a3cac7bb12350c8e191891c8f230a5c06f42c18582245a162c2c5122d0b1e163891685970b2c48b42c98592245a2bcc2af0af11e2614a805c805b0a4c016417182e2243a3c3c7bf12351e16195891c86430c8448e4327864e2472192c32512390ca6194891c8f030d1c48f434d869a247a1a5c34b123d0496157812482db05b4487416382c624323bcc15d121905660ac890c8eef057c486416182c2243229ec2970a7907c60f8891083e707cc48841ef83de24420fac1f512211dd63db891a8ed720bc48e4755906224722dbc5b7121916c62d8890c8ea70b7c47d47518f2e24623a2c79112311d0e45a89208e3722e449040098012240228bc8b11241145645d89208a2722dc49045119166248205dc0bb12150ee61dc89208a1b144c4854473852a11ca264c51712151056286890a8813145448543418a22242a04ac415012a))) (q (ReplayFast.packedGroup 6 0x7d44a781f082e3243c0b8894502e503960728a0784860752502c2e511bd280e0748322940309f436c82c293ff1834345873893df222443c49eb8fbe1a9a26ac57d09a927a601f89e784ae0dda4f2c57d0b6d24be354883491df1fe447088bc82671aa441c40fd81fa04cc3c8451d98e624546488c930d66317c38444bf897e23ba0c9c921125e24643b78512831b2dbc5b8818d03260a3a28dc51b0a39278e13d8389054102b60ad80ad0ef1277e48d870f13bb1f4c3ca40af83aa02bc0ec49db84ea0aa24ecc44f0681274608e828e939b24341c4891d0a9a22342d8498d921a153444285b0920b1c843c1456f92420f3c2b7404380862452471c91d0712103a09ac031026a056a299c92111c614ca37bc6f71229209e14f898d054d1efe1ea82c28f071f9c262877489ab131426a4655855e0a422dac9170b6a1e0a21bc4b70e710c7632a8b5d121e24345a4893f063a2d945bc43e587ca209a211c90507ca108a206c40d086d0ace1f282b28e0719543df46c192461c0a209c923082505be32a816f0d822f8220dc92308351fd649187f48677195419d49c98caa0c72208c16f0caa104204ac6550129158e32a816f0ac5168e32a816f0b450d6e0b7865512460d6c650442982de195421446d38caa05bc36949c782de19543608bda88b719540b7845a884319540b7842087a719540b783d2816719540b780b28fb7002c3ed47bb881a1eea15bc40d056d11562068454887b103421e482b920a20aa414c90510510f761f283dc884b0f9467484249387241468a49bf920a345a4dec4af09660a324ddc68d135504f609e8141051524be49789189367042c0fa414b8296053414546bf8b7e2f322d9c87b110224b22d3c90b037e110c35f4435921a169c21a85e70b6526b6390891493571abc2cb868493530e840838376934f24342dc85b3937a16ca4b8c16d12e205d20acc90d0072090c0ac49a599120ac464549a3922a113c452840493432efc1098bc0933f248430c88e50a2d2676575852315d1266e486843113271a642d8485f9a76217c69e499182de195421085c308b61cbc5ae498f8fbe1f0a4bec0f112f9262e487824b130b042c0b9493787b624da4bec039072e05924bdc53b0f7a15ac4bd49738c82274431f47c790a60d8448f400b8caa1f1c4be8b5b12ba25cc005497d8676002a4aec93f168d241668783151a21195658680f3161d103648a8655123e358c482895c82df25f40b7843b081925f6486840d007a05ba4bdcd9f07ad25ce18e8094891312fc244847290c31cbc5a4485f90c2217c14843a7874e0e84438489f82f2227a4b7c4c30892043a24fc28d0bae157c24f48ff91fe24424b5c801117925a64508404839b07340e584148b6b26ac2da496592160a4422286be8417245448788a1089e03d410544839216146c241850c92bf0e841c244a5891212924aec8a1121d256e37a884892b30e6448e47d9922a2284227840485cf0b9c3ec89168a4f047416d828e8a1f242c247850e878b0f141e145258a4e149449643a9921e178c2aa83a892af123c325495587d20f0a135c5e3052108ae3a2826b0f3608ac1484953891e1d124a8cd431a8a153c6958d3092970aec14f493780de24da1eccb6f03122dc21cacbbf0cba2f0218dc72f16ba101a187c39507b20b7a059c31b01660c3a4a3cc6718f917e65b785f916e1250669d88611a7924fe5b7818116e124264848914927b3484698493b96de17c45b84939972a2e7249bc0f103a9197e5df865f178106b61d3890e835706ac0d6828a926b01d4046493396de17b45b84931807e05b2497c8e107da247a47ec8fd1231194e3cd822b0e891936326865291b3113c48540d79222193c46c40d181a2035c14749298a7a0a32493c90b04a202ea329c653125924966618cd480bf017c3c44923984a09f4613426b922a2464374879b04d61d3a47ec8fd08de1d4247ec9191362121c47e41e98b6207a42db49139a4634cc6a149098dea225c3a7490785de0a3a482cd61074e358a481c6510521240623c847291ff1944243864491f7242c3f588fa91fb246423782910dd21e6a47dc90b091e113c20a48f988ea11ca323c9110aaa193c32348f79216146c242850c91eb24840d188f387aa0ee2477c48b08e51b364888561091e23ac31f43df8d22232a13fc3df0d9909f613f827d122d1b6e3e487d50ad10e8e1d1840488a31b6c22848df871a00e415048d98ab2191a46bc89d0011232e2be868491932434389884b0ef1231633c89c90cfd2076241851b0a3109c6486838d01e209c409d815a84e324341c680f104e21d2c0ad44338866043a409c5950b220a323a5c133051516ae2d5891e84c7092c11b420b880a1d2c131820a85f316242c2828c85ef0be417b828a862b207449083151026247a45fc0e5020e1e4245dc0e5024e1e4232dc597114221b2279c58509e5099e3aa82670cb522e63fd87fd051922de345858b0d0922d60a1812d121a1a2c2c6868286031fec18048b3909e214414848b1828604b4486858d0be50c0e18182f3061224744618510915b0964125867e915724340be803702b9229e2c5888510f10c0636c845085ff0bfc1804321923a03c41cb827b081e264c190489f81da058244dc91707aa019c16145658aca2482445c67b0d0a06bc443c6ab122121f61db8873836a) (q (ReplayFast.packedGroup 6 0x24e23e3c8050855176e1ed81d486bf0d7c3e3828e87330e6440f83150645111e48784470bb50fae1f583e90f5d17f65b785fd16e11d6e644875b191529360f48a4d0b6d23ee47d86b9121527d6391844d08091f2e48f87a513ea1eba2f3c91b0f961c3c31841338c0204ca2ecc4470bce17622f4c91b027204c4266894484cb099448b44718bca17a42384a89800a0a42525c069014911ee48e8111071202d605a8784882b122c20a426588f609923cec069149516d648b879d0b69166648d87df0b312a1e48c891b122a1c84278461192361cac54342eb8c22184c14642e185d60b82460c8c112d52a1e48d84c3145d0d9e0d6836710e92a1648d872107610e761cc839d123a22144864a83921e092c0a184ac91e32fb41228bea812b23c404a897716c9025604a8b7c92ef2dbc5b88b5d12ee2d6a0d6c1ad122a2a0644b891e94ff12a448549798b2e26d20e9c06f048607544bc81d2910f096411b8195110d0b2607b8103059129f608e811705910a06140879e91e72434345898c8947247c1f484a28983248422f88f2868728741a144bd897a13041464a7b82fe05ec49549ed92321d144f68792939701f40418a59011921de43b89cb10d9181e5a486e1121a2de45bd893f16b6101a299c91b0152181a0d5c001033e0d3c0d589210a662442131c19504c529e625486848bc724342f185490b6d1bde37b891894ef247c2b088990f4929d603781d48dbf1d9c48d45b58dbe16d2515c157145528fe6a084548a1f242c3f5850e945f246c3b787e30ee928ae1ae84a6937f10c427a4983977e083c5e0494d922e0b244a682ca8fe301540c847e58fe21f945df8bc1176e2eac4c18ba8924708f4415c1a3046d1ec625c867a85d3242c56982e90165109648e8569125a233c3d84413884a20aa1fac3f508250cee19d8b7c91e302545bf482b937e20aa20ec9bf1a49106e20d8923083a31c2454c41b18d91a7e20d8c6a87bb33941ee43ed923223c41f68910835b245445481ac848b091434f890c939b28bc48d460f8c1e162c345888a8dcf1b9c51f49bb82ae04c43958a2a920305a44804935804224d24d4c4a913750f1e1e3891e908f245c1ed884683270fa40c9497d871a2732239c473123503f607080fc920b241448d47838f06246a44fc89f1219169e0d885a692e3090c4be47fb827e26a2228c7fb08a1202e1c48397073224342c586dc88f3182c23c880a917f049c45f483f853620fa267c91f07d2133a1a1c00d0685127e0d0849e897f1dc425f46558eb21b5c3ad8654929f0d944a7434792e2243a187c2e3061d03e648f80f902360d1a180c76506011b8638186e094e7246c3e784ab0cb125ce4b989108d4f1cac394828c8a2b238428a446391ca144a091c123125507ce48c81f308c6247c47686a694e3248433983b894df248420183b894db1bd448f4a6b896e1aa430c83de8b5f16bc48c4a6999c60f72533c315101a0ee240dc5d71036247c1f4892094cb2434218898c94c7151c29e420b921e24543ec86ef0415176e2f385da92ab06bc4aa4a61860a0c1c1454a5f909a247a24fc1690272180c24f445d92361f3c22e48298136027414546cf8d8e1b3a1f2c3e51051297616e892a9493317c63347c18c7a247a15cc7c1057224aa22dc42108b6170c49f8b5a8a17292448c850b122d296e48d8a3b08be246448b87e30f9e196252cc05b00d6076252bc71d0e46293a52ac7f7112e229a4e1ccd10567270c67082b294a71a44521485990b234f20c5cb6f03162dc2041c081010e076203ec07d01060762135c5e704d529462c586910d0a293e30b86150519293612782909497008400f80190c9224d2524cccb05b63332064caeb15d203244ce890a948f246c51d87750fc62462522c91b0e421f9c3ba48d191a21d4a349c693148719f44eb867a94831c844db42b999120ae46454a3f91721b543d947c199160ad464444238f82108a51ec91b0eea28ee3b9891894731ca4176461d8e32187251bc4cd0996175a51ac6a10d1219fa519c90b0fce1052518c59f102221b224ac7cf0f85058e48a86f5092905864868163128605824dac679136a1a02517ca23051a1ca43ba43c7912e0f1a516c4b108ea18140a64a2b913203d4436490188ca2402514c119051d264e4888ba90bfe2ecc5e44439921a10e44c94913937e244a513cd4308791be637c890e936f289c48d44f192360ed44db84f084ef09dc4254a278f3226dc3ba493588d224d2324c1fd0c9128961a28109069914c6298891094471db43b8828c88e71ca43b68796829b1dc42468472805b0534006829b005e00b235bc02f0541025e5e786b717522eca016c28b012e00b22bfc44d0afe2886218810e943f0e5432f82908c0f1f3c3cb45338c0e14ca240c90d047e1de2151c2a5130e0a8a0c8c7d10f9e120448b418f831e06444954a1d811e0244145494f86b20d8c48f828f10aa253a170c2e1125501463898051051d286e3e88658943326fc6914a17930e0b1a23dc47b05210d7e1af8853123d285626684cb051928362668a0c94271f7c3a248bd91ca22f24a4c917059625241624a0d82ae04c4506463f8d5618fa508c68d08fe13ba507c90d071a282a506c68b05f219ea4f4c9e9121d282e01c815a941300fc147494f80060a42379c6f30f65251648d83b50fbe1c8c37d41f19222) (ReplayFast.packedGroup 6 0x1bd43584b1583be0a32520c91b0fbe2902127c24f0f5d2c4e2e186e296231f7c39089b68f0f1f3c2558786961f1cb40904acb922a1c845654b0d8fee2472585c8db0b652b2e48a86f5159525ce2b0897296131afc48d431d863a2b7a303c60715bd2b8e6498ae294e7165c5394b07921e2d7449f835a8fb324543f387d892c72bac0658ae88fbb24743c2896306491f1648d87c50fba1e62067c251046d033657480cd019d213e22685d68e0b1c1436046eb923e213c37587aa907f1c8433244f98d5613e220ec41d1a650fce02183f28eb708e411b47058e4e1c12301c603107d1d666448c8b0eb61d62582cb49121a2c0e4878b5d127e2bda28ec51d15c52ad663e8af89287250c2df8bc88493243401c8ab483f7244412481fa96032f8c1fd435f9a760d7c69e4aff8c021a3433f4afd85da293c35589b495f70bd4141832c93ef2de456f466590e227dc436447788ee199257ccc9115c52bde20385c295eb069c0d4828a8e5b1cb448d436386c634f22bcc55910a2152c327857892c3075c4b081d895e7170c5cf4399873221c2393c5c30dfd15ae393856a95e331a463e4aef99222b8c6574aed921a08ec094816095cf083c572c005143d250e5cf894295b706740cd81a3122225e63548978959b00140b54575943235d42ba4135826a2432561c3f5173e2f7c4a1cba913262ecc561478997be0fd2030c0610f1115d66998d43087a25ea067c0cf12550aa618a880d0ae90a9e1548943054d1b4e36986c086cb0c543fb891d072e1c421b1c36306ca0a3a1d4c90f0d520ea2564ca15150917662ec890e907f157c53140918082024441f4483897a0a34225810e887f162c2414419883210fa501c91f0ab2215c3d746318fbe1c84318473f812608f439f49ef923a0f445014479891611e22c3c6af0b0e274c33e420b9216243c48a820b089e1fac20a4711959a24721e4c3c9077d084e38482128d630a1456d40098d620022241c71113dd07060e08482955f068c33d4327864e2472551ca9b153129de46d892c94e71aa43424a3f8b1619ea4d7c7f7114d26460ce81af0cf51fbe11d86928b572d6c3f7890e890716ac24143e387c6247a4b2c6f514ed1fbe21487ee907b113408746d98db220f22f8c82d143217c2105c20b12292186441871110f11fbe2e1886108b51ef63f780088f4b1d7456445ab837e070c2d54483890625922f8cd331a4217b66a18d31147e25ea0e0c1b1038216aa2d3c5b504c913262f685f10521076e122869103b5083e5df820f1781110e28d85a7088626bc26447878d4e1f8c3e145ab923e22cc3d585ab0dd61564148420b850a082a1f1c8eb078d082e48a890f089e1fac331820a878b0f8c1e244338e2e166c2194605923e1e9414644a58c0a12923acc75905210a9648d875d0fbe1e1a091c7bd0ad5048615082a50242048a35fc75d0fc629ca22dc6bf1546116a385c6bf15462642109c2130e1505be55186bf02dd203e109880e8af7084c2bd4411954610422b1caa30d7e158a2d1caa30d7e168a214caa308511b4e55186bf0da5271e55186bf138d1086551842081672a8c05945c38d7e170a3edc6bf0fb5002e35f800b17262e9a29dcaaf0a7515ae557856a95c7084c6514ae18d7e2e4256fc6bf171d2b761098ca495931c84564432d81e20f4419647a58bae157c3d24adb922a1fac22584048f6b1e1419787b495b304341e34ad792421ed44bf83b895a3247c2ab88510e8d240e3278902959f246c3e784b70f2d29de4758a76959b03c41e8832295971fac3ec4ac98f9e12dc4c74ac7896e1a121adc6bf04262a8c639835a92f72abc15b897a958b16fc5d441db921a03ac0b080b703b5001e003892a95872f2c5ca86fe958322142c5886e94170e744428a0b12192af63f38abb8e421e52380c70107e9039e486803901cd2ae61ce886e956f010c1bb40e7921a039c55ac39702b5176e07485da95670474558c0d3051d22de3558601116d013e042804f14512abe48c8aaf123e361c4768d88955f361c1f68d888427327448d8a3b193d025e5dc8096841f084c107828e8d7f2e140ce8b868c3724445d58bb70d7d067630d819d12212a761a084dd021d259e4908a9d076d0c9e3c28967064d2ab613d8a61004a0a82553ca191a65215638e872305191d2e0e181bf1166215448e8389154d1ade17286b68223247413d8110827704ec3a54aab8e0a1b0221dc91d04f62aaa01ec43b007a2432555c3cf0f091c6625a87d30e321e52554c27b055115fe25a87230afd2a9e1e7827b05fa1e12103cbbf040e2f02552c24d026e08fc0498403046d177648c85dd13e21e4a4f0c4b713c11ece1468a230f650f4e1e98aa395522aac25c415f8152057a550c69f19012a7e1e782fd0ade25fc3da4a9d932a0ef254dc6090c160a321e9c3d30166267456a49e18d2219f229ec59f0a791d1e2b389e10e8d1b3648886b90d9910ce22684b508652a663468738952f183439c4a9599121b5c6454a9387ea2f245ef46559912195464548f1816e0a3a040c2c301020b2a1fac8f107e91b0647886c087f723c41fd47f391e21fca1bdc8f106f50d6e478835a952324741e782f50f090f36172891685bf0f3416f48bd8ede22f2547c23b04c52a36490876f0a2d2a2e254868d0d0924e64028a628653247407783570651207e5e680970bfe)))) (q (q (ReplayFast.packedGroup 6 0x1cc02f48ef81021af23a3c9151232246c3b78a408413230c47742058e8e0814104892a91df1dbc47749298aba24a2192c3251241273e4fd886e82bf246c353815e8b070c5443b89cf11321b042c1891e96ef243c0948b76942f245c50b82c4971f245c0438a17171d2da6381890f16ba2d945b44b97973a186c5dc881e93bb246c38b89dc95a3247c4528ad09727016c03d82c4972324543ef87210dea10125c7c08700fe0b1258dc4ab16350856122819d042a19ea5c6c27b05992dd65ba891a97170a14241497b887a25ea503c90f02e6289442546c1910a21ba2f3c92107a20bd41dc45038bce246a1eccbab0d8106360318a06822f2dbc5b8818d121a1cbc48783d9022d02ee03c850301752e260ce860d12c12b16490876f0d95234649088e115191f361ae88788f33246c48c87d3096e28ec2cc47019242100c47a46e387961e6438e8a148b871f34468416f87a61c0c5b289f7080e170c3718b950b4605bc5628700964306740d188c48297052c39f4357898a2c82192c3e909a103be077835706492e1e5aa89ca970b1abc1ef4a0781e2281a5c1c75d12312e06074862e816b02d4191406180c20a2a2f3c75d0bcd018657a8a1d00c12d463488b50916312dc458421184b208425bfc0db0b99275e07f89d696af2d5c48d4b218d562c8245bc4c5116d2df6355861908c52abe0ce8aae96f72bd42604b79880619f25bbca7b02e517ee42581768bc31a2c2a685b684d709ac2f045e58bf617940b8499b93360a32526ca4d0ea929e614289ae939719244e5828e88c71a4453c4185924218642314117830a0a3a07bc11701ed20262f4880881ef03dc3c04b758fce21540534b7382861a025b6c25709592d5e42a83b0916b131430086ab116917360a38b56815702ac05c8170842304342e68376841b0844106828e87930c241e44b6b9222095c5af48bf834e22fa5b4c31b12ba27da4ebc185068d1906320864313ae244242cc8591a752d9e35387c2939701a44e54b638e4229525b0c1150c912d7e48883e9021607b24d9c91107d226ca5acc68b153619ea18dc6e113ee0c6c44543498d560d22491c4030126248a5aac1fd16a92d5e09f828a96ab03bc31749238286094449149fd8c1a1a2c4dc45138a2627f428849b98cf626e434047b184521ec25a9c68d16a312dc33d49c597920fea31fc31510d9159e3d589c50acd106648888eb0c7d0fce20c83f2969f06c42a58426969b12a457f4b4b85da201436381cd92161aac0e647658eca1da45a2c2ed107d2af655e891a8c0b23ac37a8604968732544074add955617fc56e4a3395ba158c5194ae58d66317a548c0b30a422b52519c5ff15550e661cc886c8dbf100c36f8920941f24341218a0e883f207c20f893b13ed10ce21980a8883f2f34572841e91b31aa42cb8b4086b30d64548464791b228ca20fcbcd103e268432343d7883e0f5a5a0c68d158d0e8e02183a28d070d3c59a41b98d1a12dc34141b7837206da2aac9110d5218042aa40cd819a2baa4d1c9150dea1fac4d14b3f889e198a59ec6af0b22204c25e841487bb33441ee4b3b83462cd60498b34872b0e540b54b39915232022b8ccd307b901760da805c8aab24442aa864f0ae10c7e18f890e836f06dc2364929902624a218fc813051a1134354831e884f18044818624882f105c2134ad1923e15844a144378c1a1a3421b49b18aae1eba341c6010d521a0a323c18d13ed033e0d1823b1052033a1fac90b123e2b443f1871907ea23dc45945718ae226c4323499393261e220e6c90b091e1fac0e68482966f265c1dc46d990061b62489cd1b12252cd611f8129019d2cce0598406966332545524b2f99761eda2a8c3d500de07621e4c3e10791150640286150a82154429e4b2d8c022a2a570c90b089e1ae428745e792361f7c2f34943923e23ac37a87ca8dc72e545ce86e312850746486824303a2283a56ecb950b462aac56286c0959306d423548e98c0225e246bc8e911ad25ae48d87e3098a19623f9cac9123511ae488825708d51b9e25b872b0e522a8a264c8e512d50d0e5b784c916e1004e0098015068500b60ab819f0dcd003e008800f0059106e3f9841a86f70dec20d47f58fe61fd229dc37b0fe9107e29d841e882f14ec20b480f95ba203a56fcadd19692a9656e8cb286770cec5704095812a2b821fdcbe507f5222e5bd8ade8357055c0d5475f833a222a36cc75f0db118c6318891a953f06bc5524a2b953e24824fac9f5122924d60988a2a920304c44804747803e24d2301c7fd0c05129623a84a48d7f1afc48d47198e8e247a1b3c71912350c361ce836681fb0c3407e47fb8ff6243a279c6150ffa157c27943f180860fc240dc1690272206a559c087156507ae0f581748a63244430b848d0d5214c20e9c3d503a518fe2af863e9657018c02e463f9222123c31f4b29848a08fc33d435580ce0d52593c91f0abe0f8a4a5c0371295018603980608faf1f5c4684a8f82522a3a4e3c12b024e0a2a360c9c70d812c9634a86890ad10d8e1b18d3a96471c844364973922223ac3548972964318043424b1f83da01ac0fa400991ce00224b2c965123d2c765e48700888732ec65f420b921e242c357820a87eb242c0df844282df05bc1fa4b1b8fc6196258cc8b30f551b0e1e88a610771115e22b86c2962f1f7c48446b1922a) (q (ReplayFast.packedGroup 6 0x247c1a8886d0b42288c520891489a7134c49044578412297c26943058e5a12e458487e3145e245c3ba892114761dc43b682ed16821a9435a83d50609015e426805716bd0c1648e89850782245217bc4b917be246417b8921060a265418388291236242c3f18457062a202c48a445788ae1cb44d88a470fe21e5222bc4b917be246417b8921060a0c1c48d882912162c243f189dd08ae0b9c55e891488af245c13d8995155a016402a82c285ff187c66642f7923212e417b805900aa026c48d890b0ede1f8c35f86590fa2115a17bc91917be246c3b782f71232246c3b7890512290bde485809d05ee298448f86cb0cea2f7c18a809d05fe24545f4c89716452626390898897cf162c23149b181ba00a41454249921a03c41244785923e26c42ab88390f092f4e2cb889910d922263ef8a3c8e6b22245e947338e6a1ccc2d84be3947a029c2b7891697bf2f7c48b83db17c52f9606485f9159a045a4afc38912bd2f8e48d8229044224543908be1077213c448c4be1923628ec52089188a2309fc1e78510908b0b9401c884493af246c3b789d688eb11d425f4bdf922a246c3d2891897bb246c3908bc297b71cac087487d92161abc26286468cc70fb4470887d124117ce2c585f289030a3c425803309010806331834104020a42181c303123d2f663968782850334cc14046e38fa21b8a462c403118a131448d4bd78e3a13f2420c8411219259e1f688e112cd26c642b89b097a71c5c5e743bf92420fb447583bf035e24425e8c91f11d61bd43d7462f833618ba5e7c58b139d05c648c848f11d605c25e4c90b091e1f8c35584c50a192f1e3b785148acf159c48f44fd89fa2452178c397073a0bc44864bc5851a1bbc3d94b9b833a18342054b8b8d8e229a269c80109a51bae48f88970dd52e1639d80030a1514d629a8101051d1ba648c846f0dd21d745da4b6d896e246a5a7c3ed11ca15ca5a5c49711a12cf603780a089a7230c28841fd89a607f21a7c921069e261259bc38d08da16aa0b2c4b7123503b60bc80ed02c92cbe396870f071a00e43894267923a15344428266965b24841e782f5064915de3908576961b0e744e7887907122c32217c42f0883110408749d5896a04e409889449313203428bc89710d90cfe19f83768a2b238428a89d50a2d1c7e1598b2f19a51b6638f86d8930b248459b83bc8507247417a81fd923a0a3c14181fc845f08bc33f4937921a0be42d8482b847620aa250c90f089e229425048ed921e0e844c2403d807a13d2385c243126d16ae096895e88b70f4c2d543298e16116c48640ef923a0ca44c480ee87db0fb448f88ed123125d62df865f12210cee19d8b6f012a27245a48b4712ea2dc21f7c03d07dd076e34681da9657200c5a54929827224a2067c129019d1e1e3ae878696370bb45c546e38dc6246a361c6c312412c560e48b4e96172cf448544c98ede1322116c1a104591ac609886b093e72db448749d79636246a077c0ef123923664eb890e914712a45c243c9879224821a4c34912151df630088d88013228c004471b8d562cb22b9c9210ae60eda288c9210e3627cc288405d857e017202fc08f00bd12263be84888177096405d476383322caa23cc76308f1142e2858cca86370c6c303498b810601b450b45158a2a24824a9c01d0032045a0e6c1cd0519210601c8840920f243c094898a91f3096435581ec91e31df447c4861912e2182207c91d01e20e5c207404b8712012a3c6c6910bc5150e2a189168bdb162c5ac45df923223ac4a942af855e1cea2d5c5ab146514d60b9804511e1144e289892088af245c13d85de87e31c8448a430b862e0c2c490891f0a6a2b121e0c91f0fee1c8455e86f5112e1b6c3e4887916161eaa140c91d1a3617b213cc3c108ae0fc2116c90d06ba222414041ef845a2c5203fc07f00b607ba043c08700f607ba0fec2790fb904960fe81790249142e666850b120d1e2e3c5878d081117b669085ec93b701e43c941db8d22076c5cd45a58b4a247a423c91704ea276c08c894c8ddb245c13d88468bdb247c695863d0bd9150e13782c28873243c12886ec8503150c21c426d84da0a02358c915112e1ac2151c38d054507ee488819b03f526e63468a9b137107e6043807b03f125664068958808b05cc02283769787246c26287e7014d2ef644b8a371645274e33e89d30cf1273e4e7887092db08440b6c96d02d92eee08683769763221401c890c96d32da430349f9921a1a442be84348bc724342be85e2933f24843bdc76f030a27e44cf47438c1a230c3a1405d80ca0172241c4a9090610c437d448392362ec442a877b09052aa61c48aa8977301b44b04af792361dc45204959912e1c8443b488d911a256253ac27f11862b5a519cb5b121e24345a3872f15ed1e9e11e83d5034629d2050c1a307aa02ba026c0a10932013414745a5902222642d2461f8f4e1eb4496439594660e5455544898c3e122241cc91f114a1f2a419c60d10711036419840c976b24643ef85ae89fb1f7c27e4bb1923621543c14a6d922a0e84536447b923a09ec23d49eb93d6246232bca1705860454147801900f6195a0b8c7e30939028e487828f1096028c0b84b8f80da2e3c4b04baf848629d25d6c90f10960a3c0808170974f042c12b81f8974b246c482859f0b42124a5cdc8ab051d2e6603f8b8e80bf) (ReplayFast.packedGroup 6 0x245c1688a4112290b463b7877311e9001e6658ccd05a2001c30f43c18d2a1f5a1d5c91b0fa616621b4c691069d079e0f3874e869f162c563430d8522240c243864a860b28b41768b408607156448f88510fee1ea2112c551122d08863558956842f246c3908a41076a1dcc205420b92420fa42b941d9949e29ca0eac105117504d63538a9b08e903663c6890c813b332c1688ccc804b009448d4027862a0da455c4025804a24843b78a41122900960ea83d503b2009c06c891b062a12e410b820b109a0c24149809d12160c0c0128135073a1b7448a420b83aa0f540ec802701b2246c18a8217123e082c3b8876d05da088448d820b0eda1dc417681d507aa07640138315013a19cc5f489148443242c012822106d204d43394221923e2fa448a420b948224520ecc4b9150a24520eac4b9122e2a1448a40d9923603643908914804f009c110821700aa026c0ea8025121503662c582f7123a221448d831510de0c2448f8b63122902863558a50813f008c00f890d01d6212c5764025804a246a02bc90d110a10c449b4025813e015c012809d013620a400080a1062a2134339891f122a2bdc04640a192421dbc5208914804b0094490876f14822452046c2ed17d1016648b808300da2e6404640578fc612e44ee4025897200943e88abd1229009648b802707aa03cc02b831505ee24741148225044212e410b8025001a005414a805900aa226c05081d9142e09f413a8b99051e000c185876b01b2000c02c8015001a1f8c18a82f7123a08a411084b90416000c02c8015001a1f8c17b891d045212e4182876f06190c1652089148417275c1a783bd123e0fb442888b30bde23dc242866d0f2620dc29e40d98fc627343538611061a0a9a012c027013e015c17b891d0452089411084b9042e26c406c8293004a082c5f089148417245c1ea87e3062a082c13e89150e422bdc55e8a2f178a26142cf8b27123e244444b8b630dfa2c34464420b862a0a841b4839d122a2bdc36e859f1399036604f891707aa0c5417b891d0972117c1458673109a000406c8543123e253403883ab060a1f8c3b8848b097e25ac33686750faa1f24286851f09361eb4105861e87570bb45f48914861b0d3c48f83050db622cc35288f686170e7444288aa86071f8c33786750b3e2734511848b097e12444b5420b8b661c520f6c91700de0f542a1405780ae246c3b78a4112290466390865a80af015c48f82290442248418983111052242c584891707aa26145f0891480af246c25c811903da243c2cb8057062a0c245f4891483db24845628621128a245208cc057097205a414a8303109a0274105405780ae2bdc48a40579236243c44c8597062a0bdc48e84b900ae19b435788d11216027404d81190ce606842ae892903da21d202bc2f7123a246c4878597062a12e402b809d0136046409c81a1052e20a41858be912290c0e4908623158907b641187188233246c4878597062a2264353886d0ce624844a2891480af246c44c83f50aba0462013c3150972009c33686750c1a1824305892103da015c487830306260c4441481188607247c5e986a71235087602181ad0ba60dda02bc057004e182448d8a231482245202bc1ed004e182c3048675062a0c3410e8221004e180430689210526015c181430d90da1a9c48d4303923e225c48a42a78f2a27c43cb41ed804e1834490860b0c1219d433684b906320c5c414891b12161f8c0f686a70eea288c54e844b122907de2a685ba83db246c35387948233246c48587e3139a1a9c2248a9d0f2900a618a892111a21dbc181402792360bdc48e84d30232009c48f8029062a12e40f6891f1682096c48e8305078224520f6c90b013a026c3398be91229009e18a8225044208741898309062220a448589a90e36243c48880570216009c1bb8915035a2c8a08cc91b0b42167c5118a41122900a648d80290b3e168403d89148053246c014890b062a0bdc48e84d3013a026c339884d123e2fa448a407b9446290202dc59f0c0500a648d84b90fc611d4014807b0e3500a648d87e305ee24742698315097200a45f3854d110a1a9435a805b12361c8448a405b9582229c3ca83090f921f5448f8569111e016a03dc59f03ed016e3aa88cf125900a625c891b0fc626a4487847505ee24742698221043a00a404e809b00ae247c339831506a207b451881f710d900a625c80290972246c3f189a9121e24344888b09122e11d417b891d09a60c541128221043a09f413a845700b60434085891f00f6151c35889cc80f7247c18284750fc6247429e86a7139a1e542d087c90faa2d04352856900f61092014c02905ce2af448a40298972246c3f189dd135211d417b891d09a600a418a8225043a04645238a390d4e0a5c5318a5b021a009c0128377061a0a8208cc02912360bdc1128217123a134c5848917097226a448787e313ba243415383d5023107de2d089cc83db1c8448a407b911e1c6202dc7e3121e016c425817302ea24540d6804314821c843c5840480b72c240f6805b00d60eac0fa405b80f6016c35f89171726261c16341ed83da07dc1d58b9888af2f8448a4119921a0b0c16580810232212c0e78160860b239c35a88950f7903765318459177500a648d802901ba0bdc48e822904420c14485809b1052115c1bc83150e5a0a5c0148921109a))) (q (ReplayFast.packedGroup 6 0x1cbc3f682e90e0505065d188e681732e54498858b0f5a06545ca8915049a2a1c490893512361c840a082270172245448d8a3b11ee246205cc0b912361bb45c188f7123102e648e8b63110a2b0429a88f9123e0e9c18a803f02160fa40b984cf064a289405c81c712060a3a0a0c91b0126065411e82630282085c51d8a411231085e48d84b70e421d8c361891d16c62b0448f8315042e246249ac91b0efa243a498c90b116e246a481c075174d23e6390858b16c6221429a891f074e1ad247bcb111235239e5cf809691972004215464b972a22ec325891a9193112c49a47ed92462a7c3978b471391192e2ff88b715aa02cc3818b69012a002c3f287ed17422eac3be8b9487231804345839116d2059432543919236180434580b30c5a2b5435583910fce16142c48493094a1bea3d6cb9517aa14ec45d85090f5a02cc56a86ab16991eb65ca813316d1166e4888bab0b7e147a1a7c911175217fc28f422589d6166a053c1a301662b54355862d047a0d3c30a86170d4e1eb405381ff04491eb60598ad5047a029c523891705ca01bc3d683d5117f09d416146cf9246243c5ad872f16ca243420f8a9f17522eda284cbab1222002c2df87ec8893246c2c5809506761c0c5ae80b30c5a11243678ad4814f029c2998509126922ee0058ba30fc9207e0058ba30fca1fd45cb861b172a1864014891881db0e5c076472b97462edc40f427784ee25c2367c8a30142185430b8729148e14cc376891d110a1b3a253c469014911260598ad508921cac25348798d562d323b0c33b172a002c5d087e48b471a9c43c40f98ec2246207bc0f901ee0a7a1ecc5a307b122be48d87d3096e0a9a44dc4b7123522564878259021a25b2115c1e704551f660f6828a81cb01bc1ea81a701c90c1e18389ee87b32b741ec4751922e2114348890c831b00540068af5031900ce5d7824301d60a3c23480328e1b03244b1870d02d515ae48788a5063d1036206856a83bb09fc45782c105b61d42034c021003208f43248069032a077207dc90f031203ea1aac90f049606bc0a183548f23162c4fe40fb921e095c49840e381c603ec18c8790807700ec01c85b08d0f1f6449044858c021a1c24241e783ce1012447c92107a20bd40cd83248e8f0f543a348758eba18c23a3c7470eb5052e201814a8e132b8c6398708906f01bc05747d78fae245a376c91705ca1bb2414c9170fae2bd21e6c3cd0a8520762c88a8a8e87162c310452791c21d0a001c81d0006149a411c8c3130920762f7891890170b4c1678a7a8cbb293c27c43a382ea0e8c0b94441825a008c00f801b07422eb2216c42d0881188625b8a528bb312dc50844638c421abc23144478bb227042234355921e244448f83a10211026e04d83548cab0fb447085728a5b2bac57480c90a5a1952101c65d040624423ffc1ad07421992198c90d110a0cc23dec6650f7a21b21bbc2e7157905b60b683768fe30c2443747d98612082a140cd2b105a0a02317c0eb0c5d1f5e17281ec8f7b0c542074033806602923d9c8010db9030e0618a4a8b37166c395896e8d731ae43d944d789ae24623d9c44f0fce20723d7c9ad0fb11eb61e98abf05ca01bc0598ad301262cf422944d792360c6c1e98abf09da135c3f18abb12291cbe4878b5b0e5e1a923d4cb9716011e7e30d881f176e1cfc5d446df8dbe1cda3b9c75d0ee6245c1ea875a8f27244448f830902111d6e1de899909a102360ab81310119064e326819311ad091e123875a8a7b185429e445b88b61bfa212c42512190abe157850a8f1b243421889a68737245437a88a513e90426487891f099e128c084804485ff0bfc66542df92321bd4509424184820fe41cd82de8f17245c15f889a86270c4c45f476b924226141dc891f062a0bf428b47558ffe31cc640471593b2242a203c3d3080d1bf6346847f11aa2c52372c19d130219fa36dc4b715fd18ce25b8a988b7716ec0cd89108b77068c56d831d0c662c140598ad507a612a455f819d0b7613b42548abd12291b5625b87df13bd1b2e55d8a4115ee13b43b682ed158d1ade55d891a8d6b243c08589e6837b106451141bb835e19fa0adc1bb037a056a24ac75d09291a965b289f68d2b2c040d18bd48c67068c0cd8bd5158518b605984ab15a9175631686330ba919d635385d717a5196e14c879e8c971aa4465464785361ada0c9c6ad0c99044e4618193123e082448c404f809e11a408982c085070084011801d123a0f3c141461f85ea2552308c91b142a0ed2301c91f0f5227ec3d745bb8d5619fa2ccc8a10e4221c22b4c6e50daa1eca152c7cf0549151e3ea82a68a6b228441f451f976e2f3228ac96315cd13de53284bf8d8e1b02250c91b054e19643b886a689371c5c15340f58eda03d2248c921035e082a21cc4391759122e0128918819b03342b1426b8afa09aa242c6a10d09115e13788de888b1f3c19fc47f09ed070644b81c0867b0cf419f44099236029c3e7872b015219621a0c90b0682102403c88f886070c0c48f4201922a242c0df844504021d22168c90b0fc6243c35789151346191c22787230e3a122c58584a1051901ae3ae82d1122d0116488810b008a26cc5af806b0a69109601b817d0ef10fd60858043043a12b433242298a2a2482012c91b004a08a425c83f5054e1c8448a440b873a0e3443a43f58f9e) (q (ReplayFast.packedGroup 6 0x120435ccc7318f91916360891c8c8304dc11d82368423191410886408d6303cc2a6891d079e044234fc84b051e011c0ae464b862a0bd4593437b86f627dc4458977080d05b60b6890e859329f416487808c5b202c42546278fbe08aa311c3ed07d21eaa303c89b152d17865898a9307be17562df84d685670acc5c28cd08b2b242c569899d085116164fb895d0165160e393895d065115a6488887316d5154e48d861d115d151e2f0890c8a770f4c30d45379242100c248450f87d2066c3a34509880e1c9a16fc9190ee20b7a276c91b0fbe1dc43ba44d797521c9a252c43b016a2742249cbb3138912263908968816702cc4fb888b12ee2cca058c7db016102e61df83d30fca186c05c40dd8ffa0372241c9170cf219f44e9819d048a262a208c5430821120664b8aa488c7325c56f4449992e203a223c8a90ea911064548c82883f1a7c3aa43fb8d3e320a1facbcb07f50f7e5e5878886770cec5d1400b8676002a04ac09517410f4e04a8ba2877f0254005432986521bfa1c8c329173d0dee1e986e086af0f4c38140b381661b821aac3f5121d04c62b4828c8213042448840578262015a182c60106090116022890e868704a4240414982922dca195c60910390c7e3b98920840306c4100431b96962482178c2f312bd0ba630b8615063d0b8e42a8bc48343068449442a786aa2442071c13f01c50a96223890e84ef151c48d4249854a246a120c1c90dd108fe47083be845b1fdc430421787120bc20eecbc712410756220890e83a31d6c49041c785c609020c2c19703a905ce153891a82b704e4358415982d208b20a0c7e314461f0a09ec70f131d02c63f280b081732c041bd40b18f520dea034c91500d22d244e4809503a201a45a489c9012a245405c853b0fea2f540e38069121a02e429d8bd5047e1fd45a489c9007224540b9813d026e0e34507815b039e05040ac860701662b545698093166a246c25486b9046e2d6c0588b65014a27dc172893b12660d0c374891682b324341c68039026e056c0a086a91692272404a8ba30f3e242c227850f123104f648a806901721fd40c2891b0efa243c0ac813d1239061648a8069017214ec3fa817317aa24840c2877d1235071e5ca8ba1172e0c7430380b315aa2b4c26b84a9038e1b3c49086191355071e22781dd0b2e2284486823f042e089c12481c71235085e2cb8b491392243459d8b5b16ca107c5db8ba90baa29ca0eec9210c3226aa0e8c9110a1214ec3fa82170c362f545a489c9012a24345d1831d0c0e02cc56a84a904ee2d244e4809517460c7430380b315aa1abc26b8ad3121a08fc01c8137071a1b2450781d1153e1cfc05681c5039e24845c481dc84ef22842cb89a90c1618245ba82850f7a245a10bcb951742166a0eec38d01662b542548ad3012608fc01c85370dbe1a1448d89170b2a1644172849301862f6402841c78a6a24720a0cb4913920254486890f063a2cd40a041859692272404a890d121e0c7459d814182822b4c0598b0282e724345ea823f044e092448e891b02e624345ea823f044e092448e891b080624843bd891882e7059448d8601121a2d244e48095063a050458180b3094a18b456a866f0fce1b2c48c41658b2e14d209ec91b1692272404a890d1002046418e8141160602cc2528ba515a902e60348b491392025400588bb0fca0c743038ba1172a02cc56a8601135101a6034809506761c0c5ae80b315aa04f403480b9122904f6348857d0d5e12a433e40b9812a1c0c0598ad315aa0cec5ad8b5d01720594490892302790596451857d12361f9c2318623090502e604a870301662b4c56a833b16b612244908923089101a648a800b00d224543d68165172a192c3fa8173122a246c05c87df123102e65ca87ad0c9602e448a87f5038e246c10b892105d2242c1ab83910d16061410b891b124219dc2c285890df628b448c41859236085c0c280931242180411e827f1186231c48e8917071209ec172806f103e0cac48c82c1016a2394546811d08a612dc0ee86390d0906160c2891882e72ea4361872a82cb244428487f50b362e8c3b1892102e6246c390858b027a02cc18d8b69168e22843de891717061cda034cba10fca14ec3fa8069172d029e39288c880d3166c2a9859b12362f54034817317522edc5e68bc10fda02cc3818b690d9e1aa443e81650c4e0f7a034c91b0e42162c2cd8bd5117e246c390858b0d8601a40598a9115a613b405340698e060c6c5b4872f168e166429a85830252223448e871100d209da45fcba9176e2f344d087ed01661c0c18d8b690e5e2d1c2cc85350b0604a4446891d04ee1c422a9c91b1242154c490848915a9154e0598a6b16d1122648d87e7098a2df42c285890df6124c24484e70aa51fb64c189a112361c845ea823d15aa2b4c5ee84c50fce2af40498917147a1f4403783d5117e114a0b9c21702e5150e0598702827b246c390858b1222065456a8ad317ba13143f38abd049a245c51e87d100de0f5402e86ed0a86247441f853508562d8c0d6890f062a04f408447639232246c39084f08d87162c2528b690efa246a252c0b30e362b521abc76f12310ba6490891b0d1613143f383570b0a162437d84930949085e0a1823d0806122c13141c79236071c48d8a6b121d071e49088b712162b543f68a9f01662e8c51988e682e7) (ReplayFast.packedGroup 6 0x350c6998a1914d233546618c7315422cc454a81830571000e32989190ba2096402189110006245410a891f021608e212ac27510160b2a11ccaf7038e05440d6816c842b245400186531232225c0e341e392222be46448c8b134a2a5415d88510c460f540cd806d0cad071e48d8a4115ee1db45a240038ba2246448e81c712222454001891a838f247c48a81e31222247417a83e90d1a071c48d41e392221a3448d8a4115ee096c25b8be10ede1db448b82ed13222cb20e3c4b70f4a1c8451f8917076a1d9a0bdcc8b0f01000e48e865312321e9448b83cf0e42079425b8be1112e1a3452084ed076a1db451182ed0cf6023417d80030ecd05d63cf86ed157d0216042891a822717dc39d40859232245404281df0b3e288c5204085923202140898653145a24540a883ef04b22d4c012882a82a7230c2644151921a22142a6842b0f8e200c17c4113810a194c48c85d104b2010c48881510226054c1f789150e422f840ba831512321f7c39082590412225c37a808d067a07940f38a2308ba0fb42b24175923e0d540ef859f144629020aac27b079e02020a9c15102260c540428653121a10ac48a4151896e021448c85d10d1a245c23f88d50eba1f3c2da81e304ca152c312825504f1044e2e88911010a194c48c8259122a1c8408983ef02a2246439087f7011a07945118a4082a3247c1aa81df0b3e288c520414f8e42162c5b18355123d044e5f084b70d1a24342c5899107aa2b5c08983c2810b246c042891d0ca624640a7831505ea247c48a87df0c960f8c04686f5144618d20a7c15107de24741cb80850d7e246448a84b717c21f7c3908a2d123a245c1e7827b14820ed435b814f0eda0ee417382ed042a0fcc04084250949054648e8653121a162c0a8831505ea247c5f4891482a3243448c8915029f12dc3468a3f00d62902090ca2d096e24741e7849f0d4e05cc5e78191073a073c20040859236246404281df0b3e288c5208914810b247404282f5123e0c543298be9122902f648b82e500ca086a042c911038e246c35f8917123a0e5c20083cf04f61f7448c85d104b2010c25b83ef024202145f08914810b010c2e889190ca6247435f8917072e10041f7815316a6167c0ef8a230d1a096425b8155079e2b5c470880d017a242c042817d0b5a05d456c89148243247c085828306a616b448a816d02f6212c0a7815117c20e943da8081061e04843b78724838f246c34686bf122e24342c58911123a0f3c32984b7147e26442ec8914817b167c48c81df1446141427f8475093a0bb2042c91d122e0f3c13d80430a0e0fac16284a5010201d404280bd1435054e1cb83cf04f609643378025035e071c11b8239029e054c24c83c517c224521e2c1ad07860f1453383e7161e21b20aac58b02aa1d6c51f8991046d0b6666582d9199917662c5872117c21dac30f85d8888b319c361425b896e1f3c0f1868d161209e41f5825b08891afe35f891a8f3f2bcc5f283908d7f24643d289148ca72464329840312362d4c0ef859f1446290448a46538ca622c448d46538ca6246a140ca69195e286465f89c30501194e48a8653121a246457b8a410eda0bb45a9802504b220aa329c65312322d8c48f8309096e17cc0358a408ca7246448a891b15ee290432986638eda0bb2329c4b70f4a1c845a987df17c206de48e8917079e09ec17e83890d6e0ed41738be3036e23ba316c91704f60f3c1f980810c59012e48b827b07e62aa40258081145118de5798b128c6b18d431b874485f3243417c899a8bef17dc17f445d923e194c58c4289923e1bd44a187cb0cc6244213cc91b0eba12dc39b86bf08ba0a2413c478995aa141c569403d807200f233dc67b146226f23c0cc7315691dee44b8a7887d7072c1f546c388821b0a3aacbd50ea91dce1d088948647224443f8870811323bc1918371011211b22ecc959123d079644b8a30818f1f3c25b868d018e17620f1c1e503c60682342c7fb08d90fae0f183ea87df04bc1f743f3922e09ec1e782ca87df04a45a943eb87e60fba10dc91704f60f3c16140bb80f2242c05d892715fd000e51b87f70cf624643ef872113f62044406831512fe29bc438839d150a12843ba89170fa2288c3b9867b123a0f3c56b82270d0a246437a83ed087609ec20080b501020b0c1658071094a1dec08683eb10ae253c00185dd04361bb44df477b81e6096448c87df01e215fc2188405121e16e4021818902e91dce207890c8ecf0f3c1dd8763911224623adc2f7097228fa38ac6af0e291c164888bab0b7e1c12159c2b31a41031e06384448eb30f445c347558b7e2a4a379cb950bc1055e0ab819f13c60a8448e827d11721bca378c9150de2079a2c3c4c50b0d1d1e03787be89df28ec48d42c585962524162807105ce1a34277473f912e2e42397c0c9022d1cae2cf886e8e4b1cb43e8879687f70d3c5ca8b96867f319c1fd41a18d1a0cfa0b4c169027222e40d043a98afa0ea21adc4070e4e2aac6398915042614b41ad45df92321fac2ef413d8fa604f2388c91512361c7448a84f11231189e48a862712311b161c58710876f1b143b383b68e07247c3c089970695041e08581071222117c4cf89188dff09fc41146fb921a04b41c688aa8dd334ec42e8d3c8dc31d6448a46b98d721122367c37b0e5e2d22365cb330e4d1b260ff8bb88d87))))) (q (q (q (ReplayFast.packedGroup 6 0x8c0108a94834b06940d886e08393070c0e486e084b7006400d8a94849f2cc45728444846f248430684d2846b2a2408b421d922e069c22f8828842b34ec69e885910be2174292421186122cda0f7c68f1102170a0f5c91f11961e4418482a683c715644ad41e18c021a2c2a686810c5218920efcb171229057e0af8bb28397244430084870ca208420e3c8eb091a0b7a0a8c91b099613b20a2c315100215ca097c043035a174c0b640bf963e17ea02bc91d121a162c442854d04ce2932026c91b00ae000c02686011682077c48a81bb1231015e48d84b700ae072c48c405780ae24743468003123612dc48881470092042c0268917122a1c845f081450c1a182c5cd868702a204bc05f81df037624620a2c0491222042c48d84b700061a34021867f168222b42e38145043a2a0c0e3891883972a1448a41bb9236288c52040bf93a60bec125821c80af1a34001891b096e24440a3804907d2013417a80bf122e11fc3e78057076e119c3cb890b04be07843538b6b1536246403c8900817f012417a868d000612dc0a383e910862f8448a40b7921a2d1c2fc86ca808f011c48d87cf096e000c02680b70c161a9c05f40b79236000c05b8721122902fe0b98918808f246402389111236000c182876d14822452023c91b008e247406084b7122e0124001868d028e1a1c48a8897038d011e0908917122a02fc02340579236013402b41b792421fe4294852683431c2465741898466093a097c129025e274a024c91902420122063c1af018d05ee48f86f5112e1eac11a83c682bf0e444ae8af2828f06740dd40d78e8205ea024c049123e246c490860d158a246205bc91b1682077c48d84b7009a14ca024c049122a246c25b8a8512310126001891b009202dc4888601122a245c48f89190fbe1bd44758a2d01ae23fc0a3815f05221c8444b81e682bf247c3a5891f123223ac37a87df0e42225c5e88567045609840f74147816e244430080031682246a063c24b004a08da05bc919123602dc06387710eda0bb2063c91514822462060c60d041102de05b891b096e000c4e940bf85fa0f3c5f0808515ad02e62c589d2816f246401280490806245448d87df096e247c001804d0e422f8457b81b70ef62a3c4864089921a17144f240499236247c02480031236013425b891f0086245444b872101121cdc20480570a661d9435d890b03be072c48e89d3018e0bdc05f4089923e24540238918809324843068ac51231011e48b891b096e2f8439088970006013402187df0dea2bdc4a28a41038e05cc4e6876d123a0b9c0ef844d08960c141e7827b02aa0fcc4e982fb161a242c48880250ece2b5c2528251044e1d3c15d829f008e01240f5859c80af246c25b84090f9e13ec28081a10182072c0af40558c1611d2026c6090b3e2d02001c0030c12182c48d804d0c3a22bc48c404d808609642e88003033a1834300891103fa015449083e902162c7c1a389b3016e24542568147025a2d7c18487fb0cd619a430586090d1a246c42a804d1236244400085cd0cc226dc3b68918809b2a6c0e5844b12fa242c23589190d0a2d5c3ef8173122e28f4026845f1222042c225878d12160624235828f04da0a2a02ac00300aa182c30485531231015602a8915000619ac305860916ae246202ac915123232ec0fe80030cda18346ba89210c02244433586690c1618240ce87890ba2096434680431236337442a87df02e628f44db82e714460a4c0e5844b12fa015c0968731009a015414c891f06fe225c1bc8375112a0a2202ac911025a1cc449f854316ba2d942c2821500a9015e00186690d1a07f430489191236245430588550fbe26dc51181cb12fa112c3b6866b02e618344908a3d0ba2180448b8911033a0964021890d0d6216e446c80570099015668d891f0c7a31cc37a854317aa02e429d8b0118be107c655857b122e2eac4888b5d112e29543fb890916921b44599850b15e620545d983e50eaa319c3618c7d1986078c66a8280809b0b9c48b8921123a0bf41e7827b0ade05540c883f3042a10ec044805306e20df408e8055009908e61438a76842b245c1e7804a83fb24640018601122207f4085866b0cd2182c304860d033a174412c868d0086246c35381730f9e245c10a87ff02da13dc4864215922224745968be1122907f648a80030c16247c3348609050a225c4368665062a273c1ce860d0cd6247449083b102e62f8448b82e70802073c10d41938daa246a0c1c4b3095e1b1a0bacaf908c5000e00189190243246c38b88ae800724640018921010a245208fc08103f902ee1c084ac810b246c39084f08017223c1fd4003922a000c35686a10d5602143298c5f1232174412c868d0086246c66e8a4115ee12dc39087df0ede1db40b9827705da0b9c3e487b116a6088c10c822707f20ffc005891b096e1c840b982e715ee29043b682ed0f4a245c5f08897038e2c3417d891d087604840aa83f3113e0474212828e8017247c69685ad0016071c11c815106aa22440868193125a0b5c46e8a7b0c8601e405d811f0b51002e02185d104b216b46ba89190f4a32ac48b84b717c21c8435686a10bfe352c65d8b5d00161e242a18b650b0a0cec3f2891d1a3a0bd42a7876702aa2cb431683e117520d3c4868b470fea0c8c599817505fe2ecc4e2841f0af620541f2882d12f6) (q (ReplayFast.packedGroup 6 0x2445bd40138702015c488891b122a2434345858d0a9a004c442803b03d201a446a824108fe109a034c299122e0b94137836d0541004e00980b901222bd2009c90d00ae04fc05c809100260054000888506e22434345858d0a9a07a42a3891912362454488860111aa0904213847d052208cc49c87f28027050c5ea8057168e2724488891b116a2b5405983d3069e2c0462f8c7315422454034841f121a04cc5ae8b33027e1804023891f061202e40488d2d19ba24642e6829501a60434080816716de2bcc4c98c670d7231f4009814300ae244448d890d01a6043448c89150d1618042c68a3f12721b6450a4013922e32ac009845f169e02ac132807900e632ec37f80bd066a330c3218a950112346c69d88250c9e2be46ba83e5170a32bc66a8cbf14d20b5a069c5cd052a04fc05c89150286015c488890d0d1618040a4858d008e247c18480910742246406e8295122a2444300890d123e0c2406d8295123624543ef86010a9a1a2c48f86f7066602ac48b88d50eba034c3128bb50efe18c206dc34501b6245c22f86ff0112130206ec34b069a1bdc1f680dd1232246c48a87df1222243446a875d13da1e6c0f0877f0c61037648b845f0dfe022426040db92361f7c3ae83ed121a1534345888503d21bf447e40898112246a069c6290c561d12055c6011236117c2b986ff0113202445e4057808e247c1d0830907d2042c51284cf0172128c486891b00ae246448d89150fbe011c486868b017204fc044860101ba0522044c04701720e04486858d123e0c241d084a30d1603ec044819d029222140ab4089828624342c68131106622140ab405780ae100c04481330156066c12b891f07d2042c0fc879c8113066c04440ab93d202ac1474089923e0e8418483e9021628942678257121a07c40848b1f01a615f4147803f02ee17ac442854680af246448a87df0dee095c1f4810b121a1534345809107422214390808913d202ac0a7828f080a0ab44328163121a1a2c18481b5036621cc23680db05e229d402b416383f21e72044c9150112122206ec63b0c72247c18483a109461bdc4f680dc82af17042a340fb923e0c241d083e902162894267819b121a163412b83e902160e840f88b1f01a6221414780fb0a8d04c6085838308d62dfa05cc919046e245448d890b098a2464390817302ae246448d890b098a2454023891f061202e4390812d1786245c51783a102160fa429b80fd0261055e48884e3179104c651284c5123e161c4e982590d5601140ce8b52817324340ab8911122a246c48584c5123202e454289168173011c48f83a10612128c37b890d02ae246c485891f0612245426287af0c1e07ac153868701720e0409841579232246c48587e3068e0bec026413184b21e4a082c4030d0503f648d84c50fc6167c43585a114461dd206ec091122e01741b840479232246c0608921122a1f7c1bc890d00720df448b80dd0fee011c390840302a204140ab80fd11d6058c4758601122a1bd43ef86a90ac224bc45288490262079c428830c82c7075444b837f12120a8c158885103c503f604889150e420b9401c812d0dea1f7c488810b07d2095c02e80e103662c7c07e8163073614fc511828d0dae1144413416392220fa40858257163e27cc1ba8043104e1b5c3a64157820a246448d8379121a0374096845900b60e1a082c91912362454390890b0f06041448c891b121613141bc890d025a037448a87210c12116420c89150b3e1cfc42d8354820b056c51140479232246c060892106120e3448a87df0b56011c0b140dd86fa245c1bc890d025a246448a86f512361f7c060892101ba055c56888eb07620e94082891512361f7c3918855144612343a24105839624340488039025a245437a825700ba038408281b30746005c06f81810af20dfc1db89088397225c3fb83730e7e0c0c37581e70086072c14843b785620a8a1d8c9190fbe01241a3415781ba0df448b82e506f224341c680391232246c48a80c1124224441d8809101c204141d28157122a1c8448d415782a2055c4888257121a04b448c891512361f7c1cd8373156e1cfa0abca23051a0dfc0ab43b181ba246448a891b12160ec4390891a87631e0c0ad8a22874b246448a86f512361f7c0608921008e0fc41c8c897080903761be891706f2243448c89151236030449082970ffa037404880e1164e244206ec379121a182448c890b0832246c48a84c5025a0e442cf83730e7e216c02180dc8723246448d891501822484023873e870f245448889f300861cfa1bec9151232246c3ae873686f3246c5b1891486eb0e8413782750b9a01121b8c91705ca117c3ec4347921613141a4433d922a219c43584050dde0bb2065c90b007e032c2d442c992222ea42ff849280a724441f4810b10e62d7c0848045109a014c16441358e5204d219dc47904f21e1a191c27b0c8d0c3e2c48a20842b2164374838704290bee30086ab11890b7e5e1870f12350b5e4e185f081c30174172846d08ae0a2a06fc28b0ce6038406f42c58e5217b211ac5f90bfa08d2144c5970b0d0a1e575852f15d10a1642c86e912590a0e3fb842a8503165c450866484f318242cf8b5284db2b54633853918bd099e01f85ac84cb31cc48a8b39049d098648d87210f89097e6348c7d0a39080e0d2821283632f041018bbe8047) (ReplayFast.packedGroup 6 0x247c37a891707aa07441f6883908c206ea126c917010a248448d891512320934487814d12222f84287414d8fbe12dc354814d0fbe12dc52b86170c2a1e544db876d1446204c41e84e91485053641a89b50e72164451187750cb22154272814c849b021449089170346093448c890b095224842018915121e2b84488891b0d0e0b4448f424d922e0214490890f0222246c20181a3122a2464012824d0fbe12dc49081a307aa2b444c28721147909364888687049a247c3208b631219021648a8085123101ce39d80730a920cc217dc7050425072612f8af9155606940e48a1e85e3350c31e81ec85af22844008721110a14aa0b5c16b065108c62a787c08223245c48a890f123a0f6c1788921046203c42078111062a046448d423185ae2454487890d0afa08c448a82f105f2248448d84b712321f7c390808a8463228448d857f164608c40dd89188117247448b827b0712022c17e83db02e628f417388ef0f1611b217cc193123107be0f782ae85e32454167891885af247448b8915121e09ec16b892105e22f842cb82f917c224741ed891b096e046418a840f07762434348857f14e6244440d81bb12310be64bc8911111e247c48d811916a20d9448642f19242247448a890f05fa103c486857d05e2100c5a8891a85e3247449082fd081e2434348891b096e28fc48c892105fa01ac52042d7922a0b3c48c42d390aa189a167c91b0ede290215bc5e1152610a415ac963041d0ace5ca8aab0a2a0f62158c3570d9d099e44287cc82fb05f4128826684530d7436e41f992421dbc4068228822f2dbc5b8818b022e061c0fc42ad87261de20d9c1b306f50a9e6a5843c85471c8428b417192321db40b84295898620ea13ec76f14762cb2130c7270e5e160a0aacd1b1279053e6968831123e053c08f8d1b02aa105a120c1ad1142042211bc31505ea1912119c45f1309081648f810b07d2133c5128ab084072d0c35c86b3149105562a7815483fb160429a414f997624646968cbf026229a4553883103da053a0fcc2cf05a624aa0f7c2030f6d07b6696891f1a86351469d8d3d128234c41b082b283d71ab446b41e99a3a247448f8d2d0a9e054a0f1c3cf171907862c58be9177a10bc2eb40139232004c48d87a51229052609783e5197e04c45348aa7106205dc08f8d3d07ae215c0868b850291072e3778610836b1bd42ef41b392ba1a920c0c10d07ad053e08f814e82ff32ec0bbc12f197e0f94098815682cf0f5c22a840c82c71c843ef8bbd1479004e0098be11229004e00986ed123901d6059895d00e9055e4168a690ae9053e0a7841682ab289c0864153826615d20a7c43d021905264e1843d1a42254209fcc73122a201c572841e826728644174131998a335a097ccc31031048e1df87e4823f35d43dd41139aea0ada086cd750245014e029891e820b047c48b41018d3e243207dcb7b124101f61a1890c80b3296403e805881c7055448b40e181661e7a06fc6c51239037638a890a81b712c447840d58e8e245a069c6af065502fe3b7831e817312cc18740ab8752243a045c307123902260d380e2810f06fc120407780c6114a03ac41113ed01ce39d85f5022501a639f89148027004c090891880af060424c404d81fa13e201ec90b0fc61052009c91b002600f40b28914808f24440858ac8807b00f42d089191236167c5118a41122900f648d803d0e42245201ec0130cca015c009891b0cca011c4888919046e042c1f484b70d1a05cc4c884eb09c6139c4c6803d00d2246c48c84b702e61f44488810b035a095c0978351122a2f6c0268279037501a648587e3068207f4097824b0cf9015e48f88971229013648883e9021604a412581af0212011401380f6808f011c2d0859f123206ec48a4047808e180448d8013123212dc3468b4107de121459481fd0d5a01343908914809b246c516827702e613ac3e484e717b61b1c437887b141616cc32680f3119e1892023c91b0026243448c858b110a153448a87210dba1f1c0a8880305f1004e48c8237008e247c48d8013061202e404883a1123224543ef872102a201341fe83f700d2013448d8013122a246439081510fbe015c1bf886905da167c2d082e30eda1b8c03940699222128c08583e90dee2894043806900ea000400b80e1122e12243f985cf00ed021e48f83a10612244408583e9144a128c37b8257071a04b4048804513e623b450381b5036621cc021817f00fe021c23680d50e9a022410240778c1224e203ac91104ae0fa4085812d074215a4439807500ee02fc06f8a0881130ad4045407384fa237a034c8130b8e172427e40578c0201342018b5312350136023891f1236004c096838d122a2464184872102a21f7c05c8091074216ac14c804d067a015c48d8013008e247c30080b901220c241c685ab053204145a940579222128c12b88730dee12240844013921a162c009840300ae244448686211235004e48c89150026015c488890d0a9a1a2c023891f01720e842c588850a8e07a4034891b0e420544300858b0fbe1d7454281ef04c21b643f984cd127215045c5810d112222742f2892d11ba23f2034c91700d20b9415e81ec80d3246c023891f122a243402b89110c0202e40348369121a162c14b891b12321c840a8860111e61f7c5a989190ce210c44e64069922e246430081530612))) (q (ReplayFast.packedGroup 6 0x2f8466e890f127e0f540388d2d123e097c1fc83ff04a208ec0be812900b212dc0b989dd05ce317c0a9888506ba0e9c25f8439086209d4087894d0086202c2d6426d921e0f54488804703360c942878311109a271c02086b5035a2d120abc1310f72055a0a9cabf06ae2e5404a890f16ba06cc5cb83210fea0b9c038835f195624fc5ce8b49013e101c1478a950a160ccc13a880719762a844a6857b1662202c40a892515da29a4078815284bf352c639891b14821db41868cab0e422bdc66e8abf06ae2e5404a890f16ba06cc5cb8b9d00e234b45ea87430272048425b81eb05da2d140588b0116922b5462f817304ee290c448813f080e137c344857b0de62bac17f83d904be32ec0b84183849a060c215413985da1fac355848f09522bf433e813908962c6c26d85188393072412f8c7d04da0442130c90d0d2210d42f185a683c32afc0f041538826346c0a94259923224541868916846b21ec44985a28333019c0cc80ca80e701cc48642319232248416789148443243434c822084532214114407580ea0ac2110c58f14c905fe68e8d2d195632bc0bf41eb8fd207aa107c25904ae29fc0a3413d896e0c143b6813c840f15644758851112e1fdc4ad41c3921e2d740e141ef840e2a4a0f0c40701c10766489811f087a06020aac23102a9070e49f850882e311140928caf02e1053e098812514d2104c6968149083a053a0ddcb07029106de2e38b0a81ff0abc49240ef81fe03ba0d8c459036d02de5ca8ad516ba02dc48740238046070a0c8c93f1219062e300864f0ab208820c4c8050e5505f6094817c830f1aa436d417785da1c6a0b8c925197e055e534841302ad05ae426820a82af270c20e8831023e0f5c086843d1a860bc41188d1a82931ee438f4131888604c2092ccbb025d03be0758124819725841638b61058503261ee81ef0ae1031e11d8129018d02d656a890b172a2afc15b85e1030e2a4a050c23b004a1cf2045c9a1065501c648a81b1124201c44868919123a03c41e8891b024229043ef84b70e421e943b68771122e022c176827b061e2a041cc40718362248403881a30d22067448d84b7147d01c648c891d122a06c403880c9123602d42558a45014e1db405040b5922a246c66e891d010a06c403880b51752032449083d105ea03bc55f8357172a0c840c5872101960c3457b8a410e86245c6558a3b0eda100c1fc83ff061e0eec1ae8d4b168e0f84059841b029234b43488121096e086462f8059083e045c2bd815702de2d742bf81d882af2a5465d891d0a9e3474633844502ee32bc57c8c7318f9052648e82f5112e0cdc586843a8197245448d81b100e224742f38a3b148103264888919016b223c48d8a3b148101c648a8071061a2462038c17119ba246c48f891d036224841e88915122e32ac13d8721112e162c58680b5123a06c449083d1123624545f087210b161dac48f8897161a1a4425b891704f6021417b8403043228c443b863f07320164154836501e60fb448c86f50fbe2bdc0dd817303c2029c21882e7032216e44a680710312032a05acbd5016a246c25b892105f224643ef808a816b352c39a8a3110ee18fc62f8365016a10ec5a389190376029c55f8357172a02542cd83211602106c20f857b197624645d58d2b123e06c448a80851a3a24741078445025e05241f28caf122216fc5d58b9506f62e745d98a9318ce242c56a816b0e0e2aac19480c912c6055a0b8c2351236247c48a80a7112e24640e381710c0908d648d89150e4208d41818918846b24540d889211236247c5f08721112e12dc126891d07a2162c3b5840310ee0aa41f6863f043228c417b8b0d0d22021448b805904f610ec48c81c70dea1f7c0b981bb03c2280c17381910862253403880cb894a17bc27a89db0195083655f8ad3063e160a0b5cad515f21474011852d084205aa0e1c25b041a0ae20d8c915059e24620b5cb9512222eac2df8234816f06c40e18975163a2d1c55f80b702d508d61308aaa836b06d448c4187830e10a20d8cb47157e101c5ca837b173a2ecc4868ad502de254c2fe823515ce00841308b1c82df2afc2038b9506f62e745d9816e83172b544858abf06ae2e5404a8b970a3e0ad403a818783622b320abccbb1232347448e850b02ad045e48b8b6f16e2062c08b818714ba0fca195c97504690ad61ab8b95012a2e5c28f82b500e905be393816e849b1a442c58a4281672e5456a80b3173a2ea45d98911157e0d5c04a8b97121627141fa824d0651083e5ca8ad501662e745d9890b157e0cac54983df000a083c4b1832886672e54199433d8eda0d720abc92506c6055a199cb1305650cae0598b9d157e2ecc54983df036205aa0b7cad512162afc58e824d02dd0c8604a8122860f2afc183431f957e1652187c91d07b60c82088cb95157e101c3938110861b246c3ae8a40810b021448a891912361d74520430792162b4c4ce845a8607246c25b8248849f31cc48a8b011542093c5988a9303622692159c9c50baa0fd2152c90f114216041524287859e2462126c2870a2906fe55f840717522e54393891118e60d6c0d8865f0dc2084c088c395037e0aca042c111122a243c04288a10b2e20fc48d4085810a24840888915121e0934181819b12222b4448c4303810a0444126891f1236245448789190fbe0e6c5f089191242) (q (ReplayFast.packedGroup 6 0x26dc3b68176812f029c363822880f701ec48a8231123e0f5448c8097000e242c25589150fce1c8402b807b123208c41ea89b707f20ffc1868be10a422774276876d19ba01cc62f8b8f00ae243c094891500f62f843908d4b18e6001c69682ed16561b0436e830b02a5025e4c284ef148101ee003890b0956245439089170492246202bc007121621e448a84ab049a243c486893f04be2462025c4ab148613e426f86150281001e0038915059e246201fca2300171f7c42a8774800f001c11881a3007e001c0058071033a162c5a9891a807f0964005890d061e247a003c2590462247c005891d000e0f3c4c284ef1232290448a400b8016245201bc7d511021d4a005c00b000e0964118891f07aa068c5f089848017245400580070462247c01b803f1222246c023c59717c22d4c29a8309173500fe01b8597001606e448d4037921e2464005800704b208c448f891b1482032413c8a23033a18041498911008e05aa005c00b17c22452005c91504b2247c003891b046212dc1ea898515b6243c0ce85f3121a24fc0cd8abf06ae2e5404a831d07f62e745a48b5d080e0ccc2dd8bd50162111c48c87a5195615ec39081a7035208446a58ba903862444639826519ba064c0a88a410392317c3b68caf05da053c27c8ad5037d001e48a800704b200fc48f8057123a08c448d898100962f8459689110ef9001e48a8231009600fc12c891f00ae247448c83f907fe0f3c17a8be1061a2604268803700f6317c118803f04b2247c02b891d12320c346558abf06ae243c5ae81b307a62f84005812313022cb402583f907fe246c00383cf05ea13441f08037168e02e4164841b027e15ec6398ba912221f7c65d8cdd0806352c55080cd013a025a03dc91b0fbe05641b3807a819b2ea45d989110bfe32ac48f891d0a9e254c12d8963166205fc57c8c7d18ce2c742b188b715a902e65ae8abf080e2f844878357036609ec1e78af301c2045c56a808109560dda04ec5ff16ba243c48e827b079e246c55f84b7116e1adc56a82e703c20b2c0718bb3094a045c58e838f0199025e6398cab123e24742a78d1d04ca319c092817f18fa0f9457c81e9034a03fc5344037923a09ec3ee8335065e00da02bc915000e08c401f891b0806012c39080570442246457b8a41067a12fa02bc03f0462246c003840303fa243c1288721110a012c34c891f0252246457b8a410eda0d741d384bf096a10c408781f70086015a003c0071229010630589cc800f243412c891f061e08c401f8007016e246201bc91d04f61f741a98397121e05f4128810505ba2dda003c90d007e243c094823112361c8412c8be11302247c48c8af714821db417687ff000e1ad40208036800f0964025890f123208c401f83f907fe0864128890d0252247c48d872115ee29043b682ed0ffe1be425b827708062d1444e8891000e2afc1ab8b4906f60f4c49f8b5d080e2bcc04b81230136317c3fa81730f920b9c5428cab0d1a05f45f08cdd1a9634b44888ba9059217fc38d84851766107c56a8285125a15ec4678cbb102a02744928445163a158c575870d09b22c5204eca690826027441680e303b100fe48a804b046200fc4748597123e244412c88a117c2246c3738adb165a24742878664807f245401f858b0096243c48c891b0e4209e403d89e1000602e201fc9150096246412c891f17c2035c4888111123200fc2cf85a101e9044648e8b2d033a032207ac07b123500fe48f890f01ae2444085825704620fa4023890d0096246448d8a4101921c8413c8a23033a1ffc14989b3163e05b4426803f0409035e02589190c02032648d8af71482198c5a9404b8096245204ec35f105a047c1eb810d087a350c5538d1b04f60e5c57d409b92361f4c24d403787aa0c9404d884c800f243404e82d90a16001c0c78037055902ce402855b0a79012e118804b12320964038891f11422f8405b80b30b2e2444287883f123502de201891b15ee290407a85348167053448d404b92320964025891500e7246c4868231123e2f8457b8a410e421db41ae80b5122224341188af7123629043b6835d061a32ac39087df17c233740388885168e2afc1ab8b95012a243c5ae81b3172e0c841ea8d2d123e1d0c4c084031a9621c425f8237113a12d4053842d08620d9c0878325197609dc0598c5f175201cc20d813f01922afc5a3837b172a2e745d980b6819315ec63380d702e102d61ea819b064a143c11b404b922a246c48c823104b201c448f8be115ee29043b6826d18e6246448d823114821db41868cab0e422bdc12c8be119ba243c49f8abf06ae2e5404a8b5d03662e5c5ce83d500e234b448f80b506fe100c1b583810a1e07540c98bd50e8604e44558ba9096e07ac176850b18be02c45808b4915aa2ecc0b9827714862a84127813f02de070c0df811105ce1f243448203024a0724658804b050a32ec65f81310292346c3db80c9083a0f946908423106207b469881131a82059a05acc731232246c1188a410eda0c34655872115ee3374487893f157e0d5c5ca809516ba06cc5cb8b9d064201c46968d4b047606740cd81a30d2a2ea45ea87430272106c09f8bb3024212dc0f58b45016a2d2456a857b18be09dc51a889104ca070c0df82ff024a072465881568477352c6398919123608c4520876d0e421f7c57b830d04b2) (ReplayFast.packedGroup 6 0xa3400784030046015c0d5805d0ce61952011c9150fbe243c48f88a51222155429889730ac22f4442a856b090e1d2c011410f922a245c48d89190eba290204dc8a1123a09ec10b809a80a311b4028407f821a247c48a88a5124206bc201838905fa09ec2b9891907da1bd403f410d92420c2429b410592161f9c59f40f792420f540d1898481df275424b40759232001c0fc80ef1216012c20180a1121a1ac4025840301422434003891500ea24745b140a19232012c09b80a081df2464565800680ff245417e83cf0ade01fc51d87850c4d01d6486804b035e0bf40038919079e08fc1c4807501de10ea03ac007122a229448c86f5012e08fc13d804b07121c8403a86270aae215c3c28849101a124207ac91900920d2201bc69b006d03be48a89190096001c3fb80690b020b5c19886870b7a0f1a06dc0ef051d033658080cc81af122c54740cd84ca07bc12740b78e220baa058c6e7159d02361ea83130465016e3e7875d0cb1014e5ea875509ae0f7a025c9151236012c48c800700e21fdc390808d03ca03d2004c7e10011012e00389191236012c3be8601121e014c1b4800300d1014e48680b7123a0e5c48c891b0096016c3be890f000e07e425b891500d2077c3ef8be10f4a07940018049122e04f417a827b079e014c4a5810480b71c8448a404b922202dc48e891b1232245402582cf121e001c0fc84b70d1a24540348be10f4a000c02480b1122d00b6516800700b61a9c4858bc901ae05dc28d876d005902de48c800712361fdc48a808d0e42079407a40b1828e2cb204dc91d0ac22264475896506b2256a04bc9150fbe0e6a03fc2f5041501d6277827d1446259c2d2405782f608aa029c7d10941012e003891500d2012c57b884e8097001c4dd82a30b2603d2011c6f10521001e003891f0462008c02589110a1e2f8448a4007800e242c48b8b091231008e48c80530046247c118804b1222001c485891b16121f8c1448917035e015c02589110462014c003890b0046246c14481af1612245c48f83e9122a02dc0a2811880af247413e89b70e422452020c91b0fc612ac4d480d30081014e011859700e2246c29a89148047008c48d404582ea2bbc088813100ad008e48c80750046001c48584ab0096244411887e3019a008c003890b0956247c0258911121e042c11883e9008a09e4346809700a6026c058819d07660ebc372875f041e11d41f780030b42245435382ed09fa1b1c1bb81ad05c6281c03f8a00816308c4003890b00460114025890f122212ac13c87e3123e042c1f489150e4202c2066c91d0d1a03340ce81af0ebe11d413c85a1139903360258911000e242c48f80db0462001c485804b019a2c2448b40db8676026c5968916819b24440d7891f165a2f8448a403791a600da058c90b094203d42d0844b021e13741a0409b84f21f8c2558a3b147a02c409a4053921a0884029858b10062d6204bc00712161f8c03a804b0956247c118891107d204fc48a4053921a08841628ac0808b001c48584ab121e012c4888231123e06bc125805307fe0fe45848917044e24543908be114822bdc1bb876d05da2d1404b87ff01b624344838045075a0952029c9150e42012c488890f049608c40d78075000e242c255891f02160fa4584891709220514188812102a22f842158a4106ee24343b6812905da1ffc0138053008a00c407b407592320b3c48a402392322afc0038ad312162674487804b17562d7418f812f122216fc5ca80cd163a008c5ea8aab046204cc48f819b00e224546398be10f4a2bc444789171956346c1ea8325062a10ac4868b49157e001c569890b133a243c0258bab16ba0c7c097835700ea0f4c30d89c5019a2c74555811f0902048c20d84470222337409083e518be0684098804b1756001c485899d15a634b455f8cdd024229a462f81bb021901ce2c589e080472464118804b1222066c48f890f02160fa412581f502820fe40fd83ff004633740998abf06ae001c485899d15a601d41e9861b02462eac5ae831f025e16fc4e2841b172a033458e844700e212ac6968b090136245c6558c5f067e111448a8c7300e62f845208af7128e24fc447876d012e2bbc0888d1b169204c41f286d314d2084c08941419232012c4888133123e001c485823109560fa43f18915027f1c845f084950aca245a099c9190ede290448a404b809624641678914825f01d40af411199760442092c6a71479015e1f28a6900ad045e53481138292043620e8831022e0f5c086812502aa04ba02bcaa70266044c09281808097050448f823100ae0c2409f804b122a2f8447a404b800e242c48d89150fce015c48c83471792112c0254141800e242c48d89150fce08c402b840312320d1c5e4844b0097246c39080fd009504fe48b800712162c2448c4057922a001c02b8ae1123104e6201814c825f351415341139a86044a092cd43054d047e6348440822f352c08f4111889204ba029c053121d03fe0cc89168143065405040e182c6246a06dc897048100fe01f891a8017002c48d40d791d6062a066c20d060d02e6184823681630a5448d40a7838e246204ec61301b5015e02b8915059e246202bc057123501ee20d813e80af015c48c8071145a2454390800712161f9c4db876d02ed015e02b82310346245448c800712161f9c03d8a2d0e42)))) (q (q (ReplayFast.packedGroup 6 0x100c48a891b007600bc01f403b94e2246451d87df0076199c3908774807703cc442803a807f003c0378073012608f459e8055122a0b94052846904ea246401f807305ca003c1ea806f047a2cf448c89151236013c3d2403f904e246c38783030f32035201bc00f047a068c039809300aa243401b83d500de039401f805500e624544868b6d08062a7c4888923121e246c48c8ad1061201ac1d5403f80720e34172846d0e26030c019403780aa01cc491890f121a2a7c4888137122a246c48b8a0f01e601fc02a8073121a04dc024846d141e03cc1c68039122e100c0d180930c82094c54f8911048e248c487823d122a246c184838501660e7c01b803f0c3203e4460403787920b840618737086600da03fc91f0602229417481690ad61da439b407380e62454167891880e701cc48b890b16122462039c073010901e651d81b480eb244448c81bd036901ce1ea81a300aa050c48a891b12161f9c201872100e608f403a8403013212e451e8a7080eb098c4438783098a244451d80f7077a23d448f83ed062a0702039c91b122a1c843f38403000e24645f089b715ee1fdc44b815b01ee288c3b68267164e243406b891080ab012c00781a3047a246c48a872102ca243c0398055123101ce48b83d500de2cf4039883f112e247c48c87df004a054403a800f047a245c59e806f07aa068c48d839d110a2ec448689b705ca04a451d80d5014a2e3c13a810080eb06243d986dd062a200c50a8173147a1f4419280d5058e2444041811508a60732039c91b0e4216842cf8677123201c648d8a2302a2002a02ac30d1229011e5ca804680a327e448680d90b6e11bc2a2846508ee0a32024c90d071a2102009c0130005011e02381910565011e5ca89c501160aca01fc8e5123100de486824300720e3442080ad00a20572016c3d1031900a600180708047029c0034003923612dc48a89190fbe000c48b875d0f9e1c843e14003896e246400381f90006245448c804b000e100c0118097007d008e02580030806245448c8023122218040644023921e000c0118257121e2464025800700d2010c05d80488047246448580551216012c0018403122a24643ef800704f2056c4e64003800600a4001802300e900a649080071232025c039804b03621834014840e8047000c0168003086e245402580790006001c48c80970046067c55140238006008c0038459123201fc04b88b914461a3448a87df0dea165c5b38047006e15dc33e82350f92208435185cb0472180a03cc91d17c228aa016c1871221008e48a8007114a246404b80231545000e48c800703f2243c03c802d122a24644ea80b70006020203cc90f005a243c03c89110c02000c0038069123100b60d18073122a24643ef804b004a031c320891104a203d4016830e80071a34001867e8103245448c87df000e1bd4390839080f32464040877100f10206039890f01022474025812d122a246400380790eda026c12b80690e420bb41aa8048813724643b680071216056c17689b880f32454520891880e712dc0258073122a24643ef80070136100c111821f0dbe24840ee856d0c1a1dbc060829d062a205c07785130dc624744718a2d013a09fc1c4827b038a073c03c86bd05820b6c0f9409b9232001c0fc804b00e6245448c809b05fa01ac520409b921a24540038b63123901ce48a8919000e01cc04b803f807e18ca040c91500962f845154073921a243c48c800700d2000c03940758efa01d44884065921a090c01c827080bb24640908057922a2f8448d8057001e24443008013121e165c5a940579236015c48c800f0026243c3ae80b080af246c009890f00ca165c02e8915122e0b94151898902ca16643908315124224741ce827b079e0fcc07184a500ae077c48c40659236020448b82e500ca2484037821a8103246402e8013121e247422c89150102182c42a87df012e288c4db40819232245c02e891d0026243c22c89150fbe025c5118081122a01745b1891c810324340408a050e5a26da040c00f0026243c04b8459144624542288a150d1a1ce203fc915012e22e417140659236183402e8915122e01fc040806500ba01fc040800f0026243c30689ff141a132c18d891880cb2434422872d00ca2462040c00f0026243c30380bd048a1a2c3a8890d053211b409d80e680ff183402e891d04122462032c8d102a203ba02ec6ed00ba2454009890f123a059448d405d923e0174490850f122d00fe304860b007d017648d89150026243c48c85e900fe246402e8065123d01fe08c872102a20ce2032c2f30712246c48a87df0bd2245c13d860d05ca004c487872102a20ce428882c30102019403f84bb11de015c236853f052e072a03fc60d09a6245c172806f0435017648a8013121e246c48e81650c1a247c48b89190a1e134a02bc03505760a7a020c90b098a0b42007c919001e0b3c48a402397ae2452007c91b0026243c00784c512321f8c0698041044a1282007c00f021e248448d8013121e24542cb80230a6a247402b81af17c22cb202bc91b0026243c3be89108047246c009890f001e043c086877d1221003e48f810f1242246c009890f122a22940078459123a1c844088a311232026c03f8910801f004c487891f122a2294485810f1242246c3908919012e1f7c37a806902a2288c02186750bae) (q (ReplayFast.packedGroup 6 0x2462015c91b0056000c486858b0c4100ae48b8003121a244448a828308561f1c48f83151006246c50a872107aa066c3b1808a8007246c0018717115e2462007c91701ca117c019828a8007245400180a71231000e015804b00ae090c48b8039008e243c00780eb02f203b400181d302c2247448881831229003e48a8be100ae003c025891701ca005c1ea824300de0b9401c80370102246c0cd81a31222242c48a804b043a0a4c0ce84b709f21c842cf891500e22462007c0570096245c1ea824300a6016403782e5006e0a3c48d84b7001e2462029cbe11229011e56d8915122e015c025870b123a246c0b2402b8096015c48b805301ca011c48780550e5a00ac22f86ed123a0a0448a40558096245c023890f108a247448d81651229014e48d84b70031011e48d812b024e012c48b84b70032117c10e804b00ae245c0378243096e006417283d5006e02bc02c828f001e2462022c67d09c2143201dc9151232009e00c87210fbe2a1435b8a3d122e1f441ea806f006d007648a803b003a247c00c805d0336011400e891f122a225c01d801900ba090c013891d107e023c48c4045921a2d8c48e83d116aa0a3c48c8a8500e500ee00c805d0c92066c2cf85a100ee154448b80a90e6e2452013c19b0eb1007600c83e900ba1924485819b122a1c8400e810b03e224643ef8151150a1dd448b876d0aa20bb4027401d922a1c8400c890f114224641f4819b0fbe05443ba803b0eda02fc5a2891c8033006448a401b8102242a00cc9190e42021a007c9150e42021c0078911013201a400e801b003224543ef8721150a1dd40a88173147a245c3b687d10dda01bc176891d000a247c013890d0172011422980930e85011617687df0e42242c59583490856112c05a865c804f017448b806f07aa1f4400e801b01ca020c2718bc8801f01745ca809900d2096c4a9801d0036006448a87df0e4231cc0cd8cdd150a1dd40a88173147a245c655876d0fa21bb41ea806f05da247468d8043011a247c696890d1692143c04580e5010627245a2853500aa009c4858ad3012a22744878b5d001e0c744418881166601f45cb8c5f0c6e014c0238bd51542251c066807b15de0444022813107ca08540568bc905f502660348245047a01dc52189110486243404689150e42021a046c9150fbe1c845428a3d122e1bb4055808c811f24543ef8721150a28f448b86ed0a1e023648e8043123d01de2c58243121901a648a8007009600a40428b630df5010e48a8a85000900ee51e809a800b245444b805d122e0f543908665135e08b43fb890d081612dc48c808517c21f7c03486f5121205cc37d804303ce1f4413980770e42225c33289af121a245c02e84b7123205cc3e886fb0dea2f843fb840b07aa1fbc10388eb0d3a023405e828f000a00ec14884870bb901de488819b0d9201dc07f809908da188c423885301b5023647581eb0dea1fdc44b819d03462abc56d8679164a256c3b9856680e7017448b83d5122a1f7c0cd872103fe01b4364869103ae03cc04783e9123e2d8c44b8909123a00a4039808d087e1ccc51b8794811f245c48a8721011e245c02e806d03360f540ff81d701e61a4436489150fbe1c845b18897121224740148073011a1cd421f8733017e28dc32c408f923e2f84055408d912e245c17280e3161a0384033c32308bd019648a87df0e4226da028c0511231017e486806501bd014648d87cf0175004e096801307aa06a4033896100be0bf41c580f10eee09ec0288a1680bf004c1ea81a900ce258400a812d1236247448c84b70df602f402f891b0fbe1f4435b405f81961e2c488827500be2b4409c808c80bf028c1b9836f01410146559832c806706a402f808f00ce0f5401b8032807f245c3c68050802f004400b803e800708f40018b3c80c328740304045950e011205ecb8f122d02ee43a891a80b7016c48d40b791020f0205aca870e0102ce0d18a8714dd011e00980468163000c3d3400f96ba243c00987608007003c001405780ae000a046ca87011902b6543811681572a1c05a40a7859e2482050ca8701f50276543868681372a1c4474099950e0742045ca870649021e1da892080ef0c640c240618516018403b4083879a00e4040ca1d094d00de01b82c680d701740cd890d0df62cbc035405d80ba000a03fc4bd082a0a32024c94311d60122039c197170101ae32482430c5e272a010c5230149007e00c801f0042272a02ac3150fe1013e11e8692807f245c22f87d6806f045406a400b806e001c48c803f11d6015448a86f512361f7c201804f123600dc003803f122a029c48c80550806021425b8073062e0c6433980cf052624342798a230015013e03588970e42081c1154049922a029c2ac855f05a500fe01b8055000e01cc201891512362444050890d16c500ee48b891904ea0bbc165403780aa01cc491890f006e00ec48b89151232012448d891500aa01cc49180370076245c04380ab009e015448a891900e6248c487891b006e00ec48b875d0fbe1e842d786ef007d013e1528290809324440a58001007f246c39088a10fe62014453403b807600fc00781a3047a154403783d5006e01cc02a82e5005e00d433980490296192415e826f0cb6040c16640499236248c4878a6b122100ee02a8073001e248c48780370afa1e9c01f81a307aa) (ReplayFast.packedGroup 5 0x560058917123601bc00983d50006243c008801514760b9413a82c105aa040c08e8bb50dea247c0838702802b002c48b806f07aa0b9401b4013922a002c48b891b003224440cd8003121e004c48f83090742143c51d82bf057a17340848257120a242a009c00b1236246400880050eda2902006c00b122e0afc00680190006243c009890c8017014448a40098006243c008891b035a0e84536804680072464005890b1612002c485891b0956246c48b83d51232002c48587e30006004400b82e5003600543578009122a268c0208097089e23ec45286f510fa0374082871d036e00f401589110e92080445988b90aba01ac4ad871904d6236c3c7809d0eae196412e8b788037002c485891b0006247c48c891511f624440cd83e9017e241200bc91b0016242c0038acb1231002e00b8003010a248c00d890d1236002c34884d48017005c00180851246002c00dc003010a0244029800e802f2464008891b000e12dc2cb8042802b24640ce819b0d99002e48d84b7121a000c48c8011002a1d0c17289110016007200ac90d0afa1a4448d84b7122e1f3c48c875d0022016c00a80b708e6098400d803e801f017448b801705ca003a001c91900060c3448a401b919a11c200ac01910c62b3a008c05d123a00a4008890d005a006417e805e8023246448a8011061a245a008c91d00320bf447180e904f60e2419383d108f600a4172805500de00cc48a801500220a6c017832305560b7c08d801a802b006402a891d05fa238c074827b07120c9c1e8847b00520b94037803308be078c08e801f002a0184024401f80520b94037891d00320bf447180e908be078c02a891504f60f4423d8389051611b432d89190dee247448d801905fa00cc02e83d100521d743d18503176a09a400f891080ab246c25b869100aa2474014891b00ba01bc01985db00ae1bb451d89190756245202bc003005224741c480670dd901560ce81a3147d00ce01480550066005a02ac91d0052006417e8389048600cc48b86ed05ca238c13d82bf01e603a4145829b005e131c150405380a22452026c3d5106d007e0cd801e8033246448a830d0005002e48a804d16c6247c3ef87210b1612dc3488019001628f4521850f122101363d28916801708f404980c5006a0294031800a807701bc17280a4803b00ec00e404b92360132019c91912362e0c0194049922a2f744854047923e24640248914800b246c48a800515ee0bb2019c065123500ae03f890a8007012c48a8003123a2f8437640039236000c00c891b096d000e001890d0b1622140258917005602c448d80f3096e1a442d884eb00661c8448a403382e6))) (q (ReplayFast.packedGroup 4 0x342c58000801b013c026828f01a200d434880151485001648f80070016017448b80190612000400983d5000a246c00084b71236001c51d89190026003400c80070026000c4878923049900364858bc909c625aa002cb990166001448d84b6800b001400c800700160174001890f0026245c048821d0aa2162c027400592161aac590848300ee1542000c9190026002c48b891b121a24543ef84b70036245400b800117c2246c009800b122e01b448c88eb07aa004450b82db13d61db40024001921a003c48d8019071a12dc001890f0df604b4004801310960a3c0ae80890d2e00c4006828b0046000417687ee802f0064001890f0df62434004890b002e242c48c891b00261f7c1a3844b0016245c03c805d07aa02f40ce819b00e9005e147809f002d006e003806f04860b94007803912162f241a3802109c61aac247844b004a138402283cb045e288a00bc91b00320e3402e800b122e12dc001890f025a2464004801307aa1f8c07e804b0fde290c0ce86150c2e076c0928058802b002c48b848b047a00ea004c919122a246c00a8009098a009a00ac015122900260048915002b246c003800b002229043b6800480132454485800b122e246c037801307aa0064001890f05ca024401b801514760022007c00b0032000c4878091001d) (q (ReplayFast.packedGroup 1 0xc5b189148007246c25b8001000e00142c5891b0032000c48789230c42004a002c005000e002c48d805d122e000448c80090026242c5e486ab1642) (ReplayFast.packedGroup 0 0x245400082871241000648d80110002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080000000000080000002000000000000000044060000020000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080000000000080000002000000000000000044060000020000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080000000000080000002000000000000000044060000020000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 77, 78, 86, 90, 157, 187, 235, 250] 0x400080000000000080000002000000000000000044060000020000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j3.mp hpred)
