import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x6a054)) (.fork (leaf 0x1aa2744a893) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xf95eb25a)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xc357f23c)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x12be50278)) (leaf 0x1e639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1c629451883) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x110619268)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0xdf5b724c)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x1021e434859) (leaf 0x144e82286)) (leaf 0x1e638c69873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x14227c1081f)) (.fork (leaf 0x17627c4d893) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x131832)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xd1d9c336)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x140850)) (leaf 0x1e23a4728c9)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xb255d2b8)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11c63126e)) (leaf 0x3e86f0dc1b63284d05a))) (.fork (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xe95cb252)) (leaf 0x1ce35c638c3)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x14785e)) (leaf 0x1ee39c6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(filled h 41 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 20 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 5 4 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 35 3 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 27 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 60 [64, 52, 44] (by decide)),(inc h 42 4 (by decide))⟩,(up h 121 [113, 105, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(prev h 0 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 30 7 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 16 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1322240c809)) (.fork (leaf 0x16e27c4b817) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xff5f725e)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xca58d240)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0x1021c436869) (leaf 0x133e6027c)) (leaf 0x1de39c71867)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ea3946a8c5)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x11562326a)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0xe3dc037e)) (leaf 0x19a324628c3)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x149e8c288)) (leaf 0x1ea3cc6a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0xb215c2a853)) (.fork (leaf 0x14227c4d897) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x10a60d418)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0xd95ab248)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x13e675282)) (leaf 0x3dc3f8780ef1d43985706e)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xba56d236)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x13a8c4)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xf0dda256)) (leaf 0x1b633c6588b)) (.fork (.fork (leaf 0x14224446889) (leaf 0x15aeae292)) (leaf 0x2023fc78881))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 7 4 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(inc h 37 5 (by decide))⟩,(up h 115 [113, 119, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 43 7 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 25 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 11 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 40 5 (by decide))⟩,(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(inc h 48 6 (by decide))⟩,(up h 128 [127, 120, 64] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x640a813024043084)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xfc5f13e0)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xc6d8623e)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x12fe5827a)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x63e))) (.fork (.fork (leaf 0xd619431843) (leaf 0x13583a)) (leaf 0x1f23646b859))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0x12781e)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0x1f61ec3585b) (leaf 0x144858)) (leaf 0x3e87b0f41e638869072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1722dc1c837)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x132834)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xd5da4246)) (leaf 0x1f62fc5e8bb)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13b66f4dc)) (leaf 0x1fa3b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0xb6565234)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x139842)) (leaf 0x1ba36c6a89d))) (.fork (.fork (.fork (leaf 0xc214427811) (leaf 0xed5d3254)) (leaf 0x1d234464889)) (.fork (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1566a5290)) (leaf 0x1fe3ec798db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 21 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 6 4 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 36 4 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(finish h)⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 39 6 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 17 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 47 4 (by decide))⟩,(up h 125 [127, 121, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x13a2540e815)) (.fork (leaf 0x1b22e44c889) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1025fd260)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xce595242)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x136e6627e)) (leaf 0x1f23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1be36c6b8d3)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11862926c)) (leaf 0x1f637c6d85b))) (.fork (.fork (.fork (leaf 0xd616c25843) (leaf 0xe6dc6250)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x14d69328a)) (leaf 0x1ea3545a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x2023e440879)) (.fork (leaf 0x14227c4e821) (leaf 0x15687c))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x10d613424)) (leaf 0x1ee3646b857))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xdc5b1360)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x141e7c284)) (leaf 0x1ea3cc71873)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xbf57723a)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x13b8c6)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0xb615c29813) (leaf 0xf4de2258)) (leaf 0x19a3144684d)) (.fork (.fork (leaf 0x1a625449883) (leaf 0x15e6b5568)) (leaf 0x7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 8 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 38 4 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 29 6 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 44 7 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 26 5 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(inc h 41 5 (by decide))⟩,(up h 121 [122, 113, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 34 1 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 19 5 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩,⟨⟨(up h 73 [74, 65, 105] (by decide)),(prev h 49 6 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x79072)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14c868))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xfb5ef25c)) (leaf 0x1be3446784f))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xc4d82302)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x12de54278)) (leaf 0x1ea39471865)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x1da394568a5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x2b9))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x11161b268)) (leaf 0x1c23646b859))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xe05b924c)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0x145e84286)) (leaf 0x3e87a0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xde1ac1782b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x105e04406)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x123896)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13a66d4d8)) (leaf 0x1d239454869)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xb4561234)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x11e635270)) (leaf 0x3e86f0dc1b63486509a))) (.fork (.fork (.fork (leaf 0xa213c26811) (leaf 0xeb5cf252)) (leaf 0x1a232462889)) (.fork (.fork (leaf 0x19a2b44680d) (leaf 0x153ea028e)) (leaf 0x3e47b0f41d03605c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(filled h 56 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 21 4 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(prev h 5 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 35 7 (by decide))⟩,(up h 114 [113, 122, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(inc h 42 6 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 39 4 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 1 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 31 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨⟨(up h 70 [86, 102, 6] (by decide)),(inc h 46 6 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x13a2340e80d)) (.fork (leaf 0x1422644a889) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x1005f93f0)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x121812)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xee1d439863) (leaf 0x134e6227c)) (leaf 0x3d8770e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ba36c668cb)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x116e2626c)) (leaf 0x1f63746d85b))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0x1288a0)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0x19224444809) (leaf 0x14c69128a)) (leaf 0x1fa3d4728b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xea1cc32863)) (.fork (leaf 0x1be2fc4f897) (leaf 0x1558fa))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x10c611266)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xdb5af24a)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x1428d4)) (leaf 0x2023c4778b1)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xbd5732e4)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x125e44274)) (leaf 0x1fe37c6d8cf))) (.fork (.fork (.fork (leaf 0xe615429843) (leaf 0x12c828)) (leaf 0x1ba3446688d)) (.fork (.fork (leaf 0x1a228448889) (leaf 0x15d6b3294)) (leaf 0x2023e470881))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(inc h 37 7 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 29 3 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(inc h 44 5 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 26 3 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 12 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 120 [119, 128, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 33 5 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(inc h 49 4 (by decide))⟩,(up h 128 [124, 112, 64] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x12620c09803)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x12f8ae)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xc8589310)) (leaf 0x1722dc4b837)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x13e84c)) (leaf 0x3d0760e81ca38852064)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ee3cc5b8b3)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x11462126a)) (leaf 0x1c23646a859))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0xe2dbe37a)) (leaf 0x2023045c8a1)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x148e8a288)) (leaf 0x1fa3d4798b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0xde19c27847)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x10960b414)) (leaf 0x1ba3544a855))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x124898)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x1418d2)) (leaf 0x1fa3b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xb8569236)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x12263d272)) (leaf 0x1c23746689d))) (.fork (.fork (.fork (leaf 0xb615c2a853) (leaf 0xeedd63aa)) (leaf 0x19e3346588b)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x149862)) (leaf 0x1f636c5d87b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(prev h 6 7 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 37 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 14 4 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 43 5 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 25 4 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(pinD h 11 1 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 32 5 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 17 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 125 [109, 93, 61] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762744d88b) (leaf 0x150870))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1035ff260)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x122894)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x137e6827e)) (leaf 0x1e23a473869)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee3cc738e3)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x11a62d26e)) (leaf 0x1f636c6585b))) (.fork (.fork (.fork (leaf 0x19a1742684b) (leaf 0xe7dc8250)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x14f69728c)) (leaf 0x1fe3dc798b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1c22844e891) (leaf 0x15787e))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x10e615428)) (leaf 0x1ee35c69857))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0xdd5b3364)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x142e7e284)) (leaf 0x1ee3cc71873)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xc157b2f4)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x129e4c276)) (leaf 0x1ce394718a3))) (.fork (.fork (.fork (leaf 0xe616c29813) (leaf 0xf75e725a)) (leaf 0x3b06e0cd1943104604c)) (.fork (.fork (leaf 0x3485909a12c25049812) (leaf 0x14b8e6)) (leaf 0x5602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(inc h 38 6 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 30 3 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 15 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(inc h 45 4 (by decide))⟩,(up h 123 [121, 127, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 26 7 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 12 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 41 7 (by decide))⟩,(up h 121 [123, 113, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 34 6 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 20 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 50 1 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x73066)) (.fork (leaf 0x16a2744c895) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12e8ac)) (leaf 0x1be344678c7))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0xc3d802fe)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x12ce52278)) (leaf 0x1ea3b4728e3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1f636c5d89b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x2b5))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x110e1a268)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0xdfdb824c)) (leaf 0x17a2d45683d)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x145683286)) (leaf 0x1e634c59873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0xde19c17827)) (.fork (leaf 0x17627c4d88b) (leaf 0x1518f2))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x105603262)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xd2d9e33a)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x139e6c280)) (leaf 0x1f23a472869)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xb355f2bc)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1388c0)) (leaf 0x3786e0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xea5cd252)) (leaf 0x1ce33c63847)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x152e9e28e)) (leaf 0x1ee35c5b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(filled h 50 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(prev h 5 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 35 5 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(inc h 42 5 (by decide))⟩,(up h 121 [105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(inc h 39 3 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(prev h 0 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(inc h 46 4 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x19222424809)) (.fork (leaf 0x10d197) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xffdf825e)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xcb58f240)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13466127c)) (leaf 0x1ce38c63867)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1de39c678c7)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x13683c)) (leaf 0x1f63746d8d3))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0xe45c1380)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x14585a)) (leaf 0x1f23d4728b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0xee1cc2b853)) (.fork (leaf 0x17e2844f88f) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x10ae0e41a)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x12581a)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x13f677282)) (leaf 0x1161ef)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xbc5712e0)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x125643274)) (leaf 0x1be36c6b8cf))) (.fork (.fork (.fork (leaf 0xe616c2a853) (leaf 0xf1ddc256)) (leaf 0x1ba344668c5)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x14a864)) (leaf 0x2023f478881))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 7 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 37 6 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 25 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 40 7 (by decide))⟩,(bitC h 54 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 33 4 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 18 6 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 128 [126, 120, 64] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e2644b893) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xfcdf23e2)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xc758730c)) (leaf 0x1ee2e45b8a7)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x130e5a27a)) (leaf 0x3d0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ea3cc5a8b3)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x113e2026a)) (leaf 0x1c23646a8c9))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0xe25bd24e)) (leaf 0x2023045f8b1)) (.fork (.fork (leaf 0x1021fc3d85f) (leaf 0x148689288)) (leaf 0x1f23d4798b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0xba15426845)) (.fork (leaf 0x1422744d895) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x108e0a264)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xd65a5348)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13be704de)) (leaf 0x1da3946686d)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x11b806)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x12163b272)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x1a214426849) (leaf 0xee5d5254)) (leaf 0x19e334658c3)) (.fork (.fork (leaf 0x11518f) (leaf 0x1576a7290)) (leaf 0x1fe3ec6d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 21 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(prev h 6 5 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 36 6 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 14 3 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩,⟨⟨(up h 63 [64, 61, 47] (by decide)),(inc h 43 4 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 25 3 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 39 7 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 32 3 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 17 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨⟨(bitC h 6 1 4 (by decide)),(inc h 47 6 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0xbe15c0f817)) (.fork (leaf 0x1762744d893) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x102dfe260)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x10b133) (leaf 0xcf597242)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x13766727e)) (leaf 0x1d239c728a9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d239c728e3)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x13783e)) (leaf 0x1f636c6985b))) (.fork (.fork (.fork (leaf 0x19a1442684b) (leaf 0xe75c7250)) (leaf 0x1ca33462845)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x14685c)) (leaf 0x1f23dc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x2023fc4087f)) (.fork (leaf 0x1c22844e899) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x10de14426)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0xdcdb2362)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x14267d284)) (leaf 0x1ea3cc59873)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xc05792f0)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0x128e4a276)) (leaf 0x1e639c728e3))) (.fork (.fork (.fork (leaf 0xe615c29813) (leaf 0xf5de4258)) (leaf 0x1ba3344684d)) (.fork (.fork (leaf 0x16625c49883) (leaf 0x15eeb656a)) (leaf 0x4e01c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 5 (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(inc h 38 5 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 40, 102] (by decide)),(inc h 15 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 26 6 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 41 6 (by decide))⟩,(up h 121 [122, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(inc h 34 4 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 19 7 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩,⟨⟨(up h 73 [75, 65, 89] (by decide)),(prev h 49 7 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x610a212422843084)) (.fork (leaf 0x16a2744a815) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xfbdf025c)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x11f88e)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x13d8ca)) (leaf 0x1ea3a472865)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2bd))) (.fork (.fork (leaf 0xce19431843) (leaf 0x111e1c268)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0xe0dba24c)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x146685286)) (leaf 0x3e87b0f41e634859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0xee1cc1b833)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x106e06262)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xd4da2246)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13ae6e4da)) (leaf 0x1e23b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xb5563234)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x11f637270)) (leaf 0x1c23746d8cd))) (.fork (.fork (.fork (leaf 0xc214427849) (leaf 0x12a8a4)) (leaf 0x1d232462889)) (.fork (.fork (leaf 0x19e27c4788b) (leaf 0x148860)) (leaf 0x1fa3ec798bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 21 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 114 [116, 122, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(inc h 42 7 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 39 5 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 31 6 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 125 [126, 121, 93] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1b22644a889) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x1308b0)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xcd593242)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xf61d439853) (leaf 0x13f84e)) (leaf 0x3d8770e81ce38853066)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b235c6a8d3)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x11762744c)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0xe65c5250)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x19226444809) (leaf 0x14ce9228a)) (leaf 0x1ea3946a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xf61cc35863)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x10ce12422)) (leaf 0x1b235c63897))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xdbdb035e)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x14167b284)) (leaf 0x3c4770ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x11d80a)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xf61b43582b) (leaf 0x126e46274)) (leaf 0x1be35c6789f))) (.fork (.fork (.fork (leaf 0xb615c29843) (leaf 0xf3de0258)) (leaf 0x1ba3346284d)) (.fork (.fork (leaf 0x12e25449883) (leaf 0x15deb4566)) (leaf 0x5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 8 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(prev h 29 4 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 44 6 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 26 4 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 12 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 41 4 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(inc h 33 7 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 19 3 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩,⟨⟨(up h 73 [74, 75, 65] (by decide)),(prev h 49 5 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x18620c21803)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xfedf625e)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x120890)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x13365f27c)) (leaf 0x3d0760e81ca388620a4)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ba354668c5)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x114e2226a)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0xe35bf37c)) (leaf 0x1a632c61883)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x14968b288)) (leaf 0x1ea3cc728b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x109e0c416)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xd85a9248)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x13de74282)) (leaf 0x1fe3bc738cf)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xb956b236)) (leaf 0x10e1b1)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x12363f272)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0xe615c2a853) (leaf 0x12b8a6)) (leaf 0x1b63346588b)) (.fork (.fork (leaf 0x16224447889) (leaf 0x159eac292)) (leaf 0x3f47d0f41d83705e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 37 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 14 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 43 6 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 25 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 11 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 40 4 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 2 5 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 32 7 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(inc h 48 4 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x103e00260)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xd159b244)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x13866927e)) (leaf 0x1d239c64869)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xb155b2b4)) (leaf 0x1da2f45682d)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x11b62f26e)) (leaf 0x3e86f0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x129822)) (leaf 0x1ae33c638c3)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x15069928c)) (leaf 0x1ee3cc738b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ea3545a895)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1348b8)) (leaf 0x1be35c4b857))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x12689c)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x1438d6)) (leaf 0x1f63cc71873)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x11e88c)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x13c848)) (leaf 0x1e6394718c3))) (.fork (.fork (.fork (leaf 0xea1642a845) (leaf 0xf85e925a)) (leaf 0x3b0680cd1943104604c)) (.fork (.fork (leaf 0x1aa2644a893) (leaf 0x1616bb296)) (leaf 0x5a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(inc h 38 7 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(prev h 0 3 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 30 5 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 54, 102] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(inc h 45 6 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 121 [125, 113, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 20 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨⟨(up h 74 [73, 76, 106] (by decide)),(inc h 50 5 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x72064)) (.fork (leaf 0x1aa2d44a893) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12e82c)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0xc357f2fc)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x12c651278)) (leaf 0x1e639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1c629c51883) (leaf 0x2b3))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x110619430)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0xdf5b736c)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0xfa1ec3986b) (leaf 0x144e82502)) (leaf 0x1e638c59873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x15a29416825)) (.fork (leaf 0x1b627c4d893) (leaf 0x151872))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1318b2)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xd259d338)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x1408d0)) (leaf 0x1e23a472869)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0xb2d5e2ba)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x138840)) (leaf 0x3e86f0dc1b63484d05a))) (.fork (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe9dcc252)) (leaf 0x1ce35c678c7)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x1478de)) (leaf 0x1ee39c5b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(filled h 49 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(prev h 5 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 35 4 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(prev h 27 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 61 [62, 57, 53] (by decide)),(prev h 42 4 (by decide))⟩,(up h 121 [113, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(prev h 0 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 16 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x15222414809)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xff5f73ec)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xcad8e240)) (leaf 0x1ee2dc53837)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x133e604be)) (leaf 0x1ee39c71867)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be35c678c7)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x115623444)) (leaf 0x1be3746d85b))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0xe45c124e)) (leaf 0x1ca324628c3)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x149e8c516)) (leaf 0x1ea3cc5a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0xea1cc2a853)) (.fork (leaf 0x17e2844f897) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x10ae0e264)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0xd9dac248)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0x13ee76282)) (leaf 0x10d1ef)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xbbd702de)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x124e42274)) (leaf 0x1c237c6d8cf))) (.fork (.fork (.fork (leaf 0xb615429843) (leaf 0xf15db256)) (leaf 0x1b633c6584b)) (.fork (.fork (leaf 0x16224446889) (leaf 0x15b6af292)) (leaf 0x2023fc60881))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(inc h 7 5 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(prev h 37 5 (by decide))⟩,(up h 115 [113, 123, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 28 7 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(prev h 43 7 (by decide))⟩,(up h 122 [121, 90, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 25 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 11 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(inc h 40 6 (by decide))⟩,(bitC h 54 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 33 3 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(inc h 48 7 (by decide))⟩,(up h 128 [127, 96, 64] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x10e195) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xfcdf225c)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xc758723e)) (leaf 0x17e2e45b837)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x13065927a)) (leaf 0x3d0760e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x17a2ec5a8b3)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xd619431823) (leaf 0x11361f26a)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0x12789e)) (leaf 0x118a2f)) (.fork (.fork (leaf 0x1f61ec3583b) (leaf 0x1448d8)) (leaf 0x3e87b0f41e6388690b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x20230440841)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1328b4)) (leaf 0x1e636c69853))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xd5da4346)) (leaf 0x17a2ec5589b)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13be70280)) (leaf 0x1da394668ad)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0xb6d66234)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x1398c2)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0xe214427811) (leaf 0xeddd4254)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0x10d18f) (leaf 0x156ea6290)) (leaf 0x1fe3ec798bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 21 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 6 5 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 36 5 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 14 1 (by decide))⟩,(conC h 11 (by decide))⟩,⟨⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [109, 121, 41] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 39 7 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 17 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(bitC h 6 1 0 (by decide)),(inc h 47 5 (by decide))⟩,(up h 125 [127, 121, 93] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17627c4e89b) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1025fd3f8)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0xced96242)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x136e664ca)) (leaf 0x1d239c728c9)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ee3cc6b8d3)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x118e2a26c)) (leaf 0x1be36c4d85b))) (.fork (.fork (.fork (leaf 0xd616c2580b) (leaf 0xe6dc638a)) (leaf 0x1aa33462845)) (.fork (.fork (leaf 0x13623445883) (leaf 0x14d693524)) (leaf 0x1f23dc798b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2023f44087d)) (.fork (leaf 0x1822844e899) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x10de14266)) (leaf 0x1ee35c698c7))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0xdcdb224a)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x141e7c4f6)) (leaf 0x1ea3cc69873)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xbfd782ee)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x128649276)) (leaf 0x3846f0dc1b034050060))) (.fork (.fork (.fork (leaf 0xe615c29843) (leaf 0xf55e3258)) (leaf 0x1da3746684d)) (.fork (.fork (leaf 0x13625c49883) (leaf 0x15eeb6294)) (leaf 0x87))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(prev h 38 4 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 29 7 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 15 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(prev h 44 7 (by decide))⟩,(up h 123 [124, 121, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 26 6 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(prev h 41 5 (by decide))⟩,(up h 121 [122, 105, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 34 3 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 19 6 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩,⟨⟨(up h 73 [75, 77, 65] (by decide)),(inc h 49 7 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2102202402803004)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xfb5ef3dc)) (leaf 0x1be33c6388f))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x11f80e)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x10c16d) (leaf 0x13d84a)) (leaf 0x1ca38c62865)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x2bb))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x11161b434)) (leaf 0x1f23646b8c9))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0xe05b9370)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x145e84506)) (leaf 0x3d87a0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1622b41882d)) (.fork (leaf 0x17627c4d81b) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x106605262)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xd45a1246)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13ae6e280)) (leaf 0x1e23b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xb4d62234)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11ee36270)) (leaf 0x1c23746d8d5))) (.fork (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12a824)) (leaf 0x1b232462889)) (.fork (.fork (leaf 0x19e2444788b) (leaf 0x1546a128e)) (leaf 0x1fa3ec798db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 21 4 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(bitC h 53 0 5 (by decide)),(pinD h 36 0 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(prev h 42 6 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 39 5 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 1 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 31 5 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨⟨(up h 71 [72, 69, 103] (by decide)),(inc h 46 7 (by decide))⟩,(up h 125 [126, 121, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1722644a889) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x130830)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x121892)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xee1d439833) (leaf 0x134e624c2)) (leaf 0x3d8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1be36c678cb)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x11762726c)) (leaf 0x1ba36c4d85b))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0xe5dc4250)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x15226444809) (leaf 0x14c691520)) (leaf 0x1fa3d46a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xee1cc33863)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x10ce12266)) (leaf 0x1be3646b897))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xdbdb024a)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x140e7a284)) (leaf 0x2023c4688b1)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xbdd742e6)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x126645274)) (leaf 0x1be36c6789f))) (.fork (.fork (.fork (leaf 0xe615429813) (leaf 0x12c8a8)) (leaf 0x1a23344684d)) (.fork (.fork (leaf 0x1a22c448889) (leaf 0x15deb4294)) (leaf 0x2023c460881))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 57 [58, 59, 25] (by decide)),(prev h 37 7 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 29 4 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(prev h 44 5 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 26 4 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 12 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(inc h 41 3 (by decide))⟩,(up h 120 [128, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 33 6 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩,⟨⟨(up h 72 [68, 88, 104] (by decide)),(inc h 49 5 (by decide))⟩,(up h 128 [120, 96, 64] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x14620c11803)) (.fork (leaf 0x16e27c4b893) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xfe5f525e)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x120810)) (leaf 0x1ee2e45b837)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x132e5e27c)) (leaf 0x3d0760e81ca38862064)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f63cc5d8b3)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x114621440)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0xe35bf24e)) (leaf 0x1c631461883)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x148e8a512)) (leaf 0x1ea3cc728d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xee19c2b847)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x109e0c264)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x1021041e821) (leaf 0xd7da8248)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x13d673282)) (leaf 0x1e23bc738cf)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xb8d6a236)) (leaf 0x3603c0600b115c2a048030)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x122e3e272)) (leaf 0x1fa3746a8cd))) (.fork (.fork (.fork (leaf 0xae15429843) (leaf 0x12b826)) (leaf 0x1b6334658c3)) (.fork (.fork (leaf 0x14224447889) (leaf 0x1498e2)) (leaf 0x10ea1b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 37 3 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 14 5 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(prev h 43 5 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 25 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 16, 64] (by decide)),(inc h 11 3 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 40 3 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 2 4 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 32 6 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 48 1 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1b62744d88b) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1035ff3fc)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xd0d9a244)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x137e684ce)) (leaf 0x1f23a473869)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xb0d5a2b2)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x11ae2e26e)) (leaf 0x1f636c4d85b))) (.fork (.fork (.fork (leaf 0x19a1342580d) (leaf 0xe7dc838e)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x14fe9828c)) (leaf 0x1ee3cc738d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x17a2d44e895)) (.fork (leaf 0x14227448821) (leaf 0x1578fe))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x134838)) (leaf 0x1ae34c4b857))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0x12681c)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x142e7e4fa)) (leaf 0x1ee3cc59873)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x11e80c)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x12a64d276)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0xba1642a845) (leaf 0xf7de825a)) (leaf 0x3b06e0d019a3284604c)) (.fork (.fork (leaf 0x16a2644a893) (leaf 0x160eba296)) (leaf 0x5702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(prev h 38 6 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(prev h 0 2 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 30 4 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(inc h 45 5 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(prev h 41 7 (by decide))⟩,(up h 121 [123, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 34 7 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 20 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 74 [73, 76, 90] (by decide)),(inc h 50 4 (by decide))⟩,(filled h 22 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x7506a)) (.fork (leaf 0x1aa2744c895) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xfadee25c)) (leaf 0x1a233c6384f))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0xc4581300)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x12d653278)) (leaf 0x1ea394718c5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x17a2d4568a5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x2b7))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x110e1a432)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0xdfdb836e)) (leaf 0x17a2d44e83d)) (.fork (.fork (leaf 0xfe1ec3986b) (leaf 0x145683504)) (leaf 0x3e87b0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0xda1ac1682b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x105e04262)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x123816)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x13a66d280)) (leaf 0x1d239464869)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x11a804)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x11de34270)) (leaf 0x3e86f0dc1b63486505a))) (.fork (.fork (.fork (leaf 0xa213c26849) (leaf 0xeadce252)) (leaf 0x19231c62889)) (.fork (.fork (leaf 0x19a2744680d) (leaf 0x15369f28e)) (leaf 0x2023e47a8e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(filled h 52 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 21 3 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(prev h 5 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 35 6 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 27 5 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨⟨(up h 61 [63, 57, 53] (by decide)),(prev h 42 5 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 39 4 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 31 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨⟨(up h 70 [78, 102, 6] (by decide)),(inc h 46 5 (by decide))⟩,(up h 124 [122, 128, 116] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x13225c4a889) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xffdf83ee)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xcbd9031e)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xf61dc3a873) (leaf 0x1346614c0)) (leaf 0x1ce38c53867)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1a233c668cb)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x1368bc)) (leaf 0x1ba36c6989b))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0x128820)) (leaf 0x1ca334628c3)) (.fork (.fork (leaf 0x15224444809) (leaf 0x14be9028a)) (leaf 0x1f23d46a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x20238440861)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15587a))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x133836)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x12589a)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x142854)) (leaf 0x1181ef)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xbcd722e2)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x125643484)) (leaf 0x1be36c6b89f))) (.fork (.fork (.fork (leaf 0xb615429813) (leaf 0xf25dd256)) (leaf 0x1da374688cd)) (.fork (.fork (leaf 0x16228448889) (leaf 0x14a8e4)) (leaf 0x2023e478881))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 7 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 57 [58, 59, 61] (by decide)),(prev h 37 6 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 44 4 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 41 0 (by decide))⟩,(bitC h 54 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 33 4 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 18 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 128 [124, 120, 64] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x11620c05803)) (.fork (leaf 0x16e27c4c897) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x12f82e)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xc7d8830e)) (leaf 0x1722dc53837)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x13165b27a)) (leaf 0x3b0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x17e2ec5b8b3)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x113e2043e)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0xe2dbe24e)) (leaf 0x2023045f8a1)) (.fork (.fork (leaf 0x1021fc3d83f) (leaf 0x148689510)) (leaf 0x1fa3d4798d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0xea1942a845)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x153876))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x10960b264)) (leaf 0x1aa34c4a855))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x124818)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x141852)) (leaf 0x1da3945686d)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xb7d68236)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x121e3c272)) (leaf 0x1ba36c6685d))) (.fork (.fork (.fork (leaf 0x1a214426811) (leaf 0xee5d53a8)) (leaf 0x1b633c668cb)) (.fork (.fork (leaf 0x11718f) (leaf 0x157ea8290)) (leaf 0x1f63cc6d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(prev h 6 6 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 36 7 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 14 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨⟨(up h 63 [64, 61, 31] (by decide)),(prev h 43 4 (by decide))⟩,(up h 122 [121, 126, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 25 4 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 32 4 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 17 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨⟨(bitC h 6 1 5 (by decide)),(inc h 47 7 (by decide))⟩,(up h 125 [121, 109, 93] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x13e25c0f817)) (.fork (leaf 0x1b62744d893) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x102dfe3fa)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x122814)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x1376674cc)) (leaf 0x1d239c72869)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ea3cc728e3)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1378be)) (leaf 0x1b634c4d85b))) (.fork (.fork (.fork (leaf 0x19a13425845) (leaf 0xe75c738c)) (leaf 0x19e324638c3)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1468dc)) (leaf 0x1fe3dc798e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1da3345688d)) (.fork (leaf 0x1822844e891) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x10e615266)) (leaf 0x1ae34c63857))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0xdd5b324a)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x14267d4f8)) (leaf 0x1f63dc79873)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xc0d7a2f2)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x12964b276)) (leaf 0x1ce394718c3))) (.fork (.fork (.fork (leaf 0xe616c29843) (leaf 0x12d8aa)) (leaf 0x3b06e0d019a3104604c)) (.fork (.fork (leaf 0x1a625c49883) (leaf 0x14b866)) (leaf 0x4f01e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(prev h 38 5 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 34, 102] (by decide)),(prev h 15 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 26 7 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(prev h 41 6 (by decide))⟩,(up h 121 [123, 125, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 34 5 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 50 0 (by decide))⟩,(filled h 14 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2402803004003004)) (.fork (leaf 0x1aa2d44a815) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xfbdf03de)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xc658523e)) (leaf 0x17e2e45b897)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x12f65727a)) (leaf 0x1ea39462865)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x17a2ec568ab)) (.fork (leaf 0x16a2b4548a5) (leaf 0x2bf))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x111e1c436)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0xe0dba372)) (leaf 0x17e2ec4f83f)) (.fork (.fork (leaf 0x1f61ec3983b) (leaf 0x146685508)) (leaf 0x3e87b0f41e638859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0xf61cc1d833)) (.fork (leaf 0x1b62ec4d893) (leaf 0x152874))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x107607262)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xd55a3246)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13b66f280)) (leaf 0x1fa3b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xb5d64234)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x11fe38270)) (leaf 0x1ba36c6a8cd))) (.fork (.fork (.fork (leaf 0xe214427849) (leaf 0xecdd2254)) (leaf 0x1b234464889)) (.fork (.fork (leaf 0x19e27c4780f) (leaf 0x1488e0)) (leaf 0x1fa3ec6d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 21 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 6 3 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 36 3 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨⟨(up h 61 [57, 29, 125] (by decide)),(prev h 42 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 39 6 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 31 7 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 17 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0xba1540e815)) (.fork (leaf 0x1722844c889) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x101dfc260)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xcdd94242)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xf61d439833) (leaf 0x13666527e)) (leaf 0x1e23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ba36c6a8d3)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x117e2826c)) (leaf 0x1be36c6589b))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0xe65c5388)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x14ce92522)) (leaf 0x1ea3945a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x2023c440871)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x185703604))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x10d613266)) (leaf 0x1b235c63857))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xdc5b124a)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x14167b4f4)) (leaf 0x1f63d479873)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x11d88a)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0x13b846)) (leaf 0x1be33c4f85f))) (.fork (.fork (.fork (leaf 0xe616c2b853) (leaf 0xf45e1258)) (leaf 0x1da3346284d)) (.fork (.fork (leaf 0x13625449883) (leaf 0x15e6b5294)) (leaf 0x85))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 8 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 57 [58, 61, 25] (by decide)),(inc h 38 3 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 29 5 (by decide))⟩,(up h 109 [111, 101, 77] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 15 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(prev h 44 6 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 26 5 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(prev h 41 4 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 19 4 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩,⟨⟨(up h 73 [74, 77, 65] (by decide)),(inc h 49 6 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x12222408809)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xfedf63ea)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xc9d8c240)) (leaf 0x17e2dc4b837)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x13365f4bc)) (leaf 0x1de3a4738e3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1da394668c5)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x114e22442)) (leaf 0x1f23646a859))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0xe3dc024e)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x14968b514)) (leaf 0x1ea3cc6a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1a233c2884f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x154878))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x10a60d264)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xd8daa248)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x13de744e6)) (leaf 0x1de39c6786f)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xb9d6c236)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x13a844)) (leaf 0x1ba3546685d))) (.fork (.fork (.fork (leaf 0xae15429813) (leaf 0xf05d9256)) (leaf 0x1b633c658c3)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x15a6ad292)) (leaf 0x3fc7d0f61dc3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 7 3 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(prev h 37 4 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 14 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(prev h 43 6 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 25 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 40 4 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 18 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(inc h 48 5 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1422741081d)) (.fork (leaf 0x1762744d81b) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x103e003fe)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xd1d9c244)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0xf61cc29833) (leaf 0x1386694d0)) (leaf 0x1d239c54869)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0xb1d5c2b6)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11be3026e)) (leaf 0x3e86e0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1298a2)) (leaf 0x1ce33c638c3)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x150e9a28c)) (leaf 0x1ee3cc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x10e1a1) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x10fe18268)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0xdedb624c)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x144681286)) (leaf 0x1f63cc69873)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xc2d7e23c)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x13c8c8)) (leaf 0x1e6394718a3))) (.fork (.fork (.fork (leaf 0xb215422815) (leaf 0xf8dea25a)) (leaf 0x370680cd1943104604c)) (.fork (.fork (leaf 0x16a2744a893) (leaf 0x1616bb574)) (leaf 0x5d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 57 [61, 41, 25] (by decide)),(prev h 38 7 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(prev h 0 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 30 6 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(inc h 45 7 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 27 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(inc h 42 3 (by decide))⟩,(up h 121 [125, 105, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 5 3 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 20 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨⟨(up h 74 [73, 78, 90] (by decide)),(prev h 50 5 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa5c71ec373069138e63408e389c7707dc0fc8d7a9c731a0c6c04e37834a35ea71ac0510a0138be14b8805051e0a9c40187ad1c5d38ce05a80b71afd38c61ba83489c5f16bc39987149c5b18cc31b8d7c9c570d24714c1f503e635ea713c8010cba35843304e2586c61402711c7f504de013c04c4e2183d607a46bd4e1f838e07246bf4e1d990232426e9cdd315b9386e6e98ada9c33374c56c4e179ba62b5a70acdd315a9368e6d189f49c27368c4f94e119b4627c2707cda313dd38366d189ec9b3f367c4f34e0b9b3e2792704cd9f13c5381e6cf89e09c0b367c4ef4da59b4a2722701cda5138d38066d289c49bff36944e14dfd9b4a27026fdcdc5137137e66d689609bef36b44af4df59b5a25726f9cdad12b537c66dc893e9b6736cc4974def9b6624b26dacdb5124136a66da891e9b7f24446df8da9120537b66df88fe9bd71fbc2084de98fe60f426f3c6bf11561b0a6f2c27f0151378e0d082f69bc3191c37286bc9bbf11243eb856c9bbb07c46bd4ddb900616b439987169bb33614201863d07f1375e05687f69bab2bbc2e28af09ba72b446c48ad29ba3272c24b89cc9b9f1fdc0548cab015d37366c2863b0ca620046e5c04f0091372649b89391b8f10343fe4da5937a361c4df4d9f93b627746d0c7fb01c6128c4024daf9396210c4e64dab93ee369e07c87fa9b4727a46c789ea9b6310fc04587fe9b8726a44d3897b107e25f26dec991014a264a6e2cdc5134626444c98db71b8a36ec6d689a31b7a25444b089731b8a36b46dc89a31b7a26944c4898b12f625f44b7895f1b86253a6dbc965107a259a6dec9931322251c41b89489b8b37146de8dad12c636ec4aa8db7128a36cc49a8db11b46369c6d58daf1b42367c6478c8d1189367e6cf88d29b4336844704daf9b5e23aa6d5cdab11f1369e6d389089b47368c48c4db19b62249a6decdad1b7636e46d98db512ee25e44b2896712c225444a989471292250449789211b7a36a46d28901120623f44788d1111dd36f6488890b121a029c6de4dc59b5a36ec6dc898d131e25ec4be8dc112e625844a98dc3927e24dc41889389b8325f44bd89651076259a6dfcdbf11da360c4774dbf9b4a23c26dec4670fed36b64ab8d8d12b136ee6dc8db7128536e66dc8dbb1b5a36a46d28913122a2434480890311fa23c468788ee9b7736d44914db99b6624c26dbcdb71b6a36c44924db79b6624ca6dac91b1b1624726d9c9291b0a24aa6d8cda31b5a245a6d1cda71b46241a6d3cdab1b4e23da6d5cdaf1b5623a26d7cdaf1b62323464588c29b63367c4684daf9b42237a6d6cda31b5224126d1cda71b4623d26d3cdab1b4e239a6d5cdab1b5a322c64488c09b5b367c4674dab9b4223726d4cda31b4a23ca6d1cda71b4623926d3cda71b52322464388be9b53367c4664da79b42236a6d2cda311c636946d38c85190622ea6d3cd9f119136966d088d69b47368c6d28c87190a22f26d2cd9f1195368e46c8da18fe223526cfc7ed118d367600488750015366e00488730015366600488710015365e004886f0015365600488670015364e0048853001536460028825000d363e0028823000d36360028821000d362e002881f000d3626000881d0005361e000881b0005361600088190005360e0008817000536063f987ef102135fe3f887ed101d35f63f787f3101935ee3f687f1101535e600587eb001135de00587e9001135d600587e7001135ce00587e5001135c600587e3001135be00587e1001135b63e3800a9ad71dac0054d698ed2002a6b3c5d1000d35962e780069ac717340034d618b96001a6afc5c9000d35762e380069ab716740014d598b36000a6abc599001535562cb800a9aa716540054d518962001a6a7c4af000d353625680069a9712ac0034d498952001a6a3c4a7000d351625280069a87120c0014d418902000a69fc431000d34f621780069a7710b40034d398856001a69bc429000d34d621380069a670fdc0014d3187ea000a697c3f3000534b61f880029a570fbc0014d2987da000a693c3eb000d34961f480069a470f9c0034d2187ca001a68fc3e3000d34761f080069a370f7c0034d1987ba001a68bc3db000d34561ec80069a270ed40014d118766000a687c3b10005343600383af0009342e00383ad0009342600383ab0009341e00383a90009341600383a70009340e00183a50001340600183a3000133fe00183a1000133f6001839f000133ee001839d000133e6001839b000133de1cb800899eb0e540044cf387020022678c37f001133be191800899db0c840044ceb850e0022674c19b0009339e0cc800499cb065c0024ce3832a0012670c1930009337e0c8800499bb063c0024cdb831a001266cc18b0009335e0b2800099ab058c0004cd382c20002668c15f0001333e0ad8008999b039c0024ccb81ca0012664c0d50001331e0698000998b03440004cc380e20012660c06f000932fe0368004997b01ac0024cbb80d2001265cc047000132de0228000996b010c0004cb380820002658c03d000932be01d8004995b00e40024cab806e0012654c0230001329e0028021000d3296002801f000d328e002801d000d3286002801b000d327e0028019000d32760028017000d326e00080150005326600080130005325e000801100053256000800f0005324e000800d0005) (ReplayFast.packedGroup 6 0x3e563fa8577081639027c9c0f50ff53e4635e88a90d8539ae73588029f1f0a4c6bd4f8d815e1fda7c5c6970d3a2052657ccaf1afd3d5e7ab890e9b6736cc4cd4e879d0e31527c4ce8718a53e1e6d9899c9b93372449d4f459e8a252a7c2c7fd08123e0e3fe85370a093e065a081cb16853dfe53d853b14f93df63fe8535091e14227bdcb910d0a2e4a7bcc6d51db21afc2ee8d7c9eef373c6bf4f75956e37ec55a4f73951229ec4288a7c9ee32d043118b429edf1a6440a4f6d8aea158a7b5c75f063220127b4c18705913d9e07082c69e1f3c3c1e787f69ecb1b8c35e4f6384ce09cc7328de69e6f391c79b8d809ec31e643ca88149ebf200c3cf87a3100205d41584e3d9c7a20227aec80302ea0d7c1584dbf877a17e26fdcdfb1b7e055c3fd4dbf8b1e1fda6fdc7ff029a16443fb4dbd826204bc6bd4dc1883e11ba6d6c24d0d0a20026ddc803051e0bfc1584db98586201278cc31f1e3137166c183b69bef1ff4284888b0a0937e624f85350a51369631e86391af9367e3fb8dd7106a02ca6d1c243047e204a6d7c6c1115e1af27accf591b5e368c6cf8e0313b236946fc8df71b8a36e46dd8dad1372269c4dd89651b8236f44b389651352269c49b8939011a11543fa4dbd927e254c6de896712ca26a44d389471292028c23087f69b7b25844a7895f12ea26246de899e9bef37dc4b78dfb1b8626126fccdfb1b8637e44c489a11b8a26ea6d7cf4d14013d6650a8a131eb2280c6d78a049eb3380c4ea8e0b1c2636d67a689fe9c07380c6da8db313423d646fc898a9b6b26dc6d9899b1322264c4da89a91082269a6d9cf59130e26146e08f5b9bea25aa7accdf51bee25c26facdf51eb23d6c6d98db51eae36fa7adcdc912793d667a2894c9eaf3d5c3fb890b079e24327abc90b1e1e24327aacac31b262b127a9cafd1b222bfa7a8cb0b0bc62c327a7cf4f0fee2f0c1418bc09e9f2f043778bc29e3f3c7c4018c270eaa309278fcc251de2309a743ce8718a23c546274e8790063a1c6288f1f189d3a1e74388089be331c46cd8c729b5731e46ce8c7a9bf337dc4ba8df91e8a36ec4a84df79bee36ac6e48df09b573d144a74dc9926e1ff449c8dc91cba1fd27a6cf4d1b561ffc25b89f69e9b1fe44fb80f3100d37565788dd5100a06245774f4b9cca35f42ef86bc9cb7200c1448e5a9e931ff43ce8f47892a14027a2c9471d4e25227a1c80103b605a41064f418772115a79fcd811e7b36346bf4f3b8daa0f142ed85f89e7306040d581669e6f16ac3004f358a6e14d47234f339b12068c0b581669e63141c3fe4f2f892a141a796cc0905ca302a795c8030e2e228438c4f299e46151c7394f278cb62002792c4ff0ff93c8e2a4854d1c8d3c865c88b931d661a7c4004ddd83da37726f1c807062a378a78fc3611e2a200a78ec34f10113c6e1188cdd046d3c660c382be9e2f130c3fc4da79b4e12dc3ff4f158f5e1ff2789c2fb060a204a788c45d0fe93c3e01a87fa9e1b200c180829105613c2e16882d31afd3c2615282a31af53c1e316862f1b013c1640085b10d9e18ec3cd8f038cba2002780c35f051e0d5277fc71310053bf623b847910293bee39a87310e5e1ccc6c084731df311d440a4ef798121cdc6054ef58d361a846c04ef38d8a22143634ef18606201a777c7f700c202240574eed900a05fc1688eeb859221141614e8f83ba3a3a774c6e30dd22052773c0b31b0236447194ee58fae194422786bc9dc7100422b4ee189aa134440a4edf89a6136440a4e658ca2399276ec7ff096613ec2b14edb8bb635f276cc64f0bb61afa76bc4370ca21afa743cc4f18a23a1c3d088009d8f0c547634ed58ffe162c27b85669da715ec2b14ed18d261a346c04ecf8a862052766ce470bf53b2e5188a469d931bac3644ec7830e0712762c7fd08162002761c0b10fed3b0633288009d270a2c7494e998daa3a6275fc72b114a1cb275ec7f7029602ca75dc48b09093ae661c8d9718753ade14783529d6b175c3624eb39722091c5c94eb19812302c39e873f1b013abe3fb814f01653ab605987f69d571ecc3dc8e729d531fdc41980ac9d4f019c21087f69d4b2d945bc4ea3979a36545e74e9798b63a5a750c7f7029602b274fc29706913a7643183509d370a3c1a54e99887a1f5c2eb86c09d033a046324e979d02318a746ce8d10013a56398872f10293a4e1af83529d2305dc2da88029a8f1fe42618d4709813a3e1af834c9d1b082442b820a9ac334ec6b04e899b2e3a22745cc0905aa302a744c2f9059a0c341924e87989e0d946284e858bf2229c2fb4e838d1e2052740cc5f1b32318273fce490f0d39f62b2889b0ad539ee30f874d0bf539e621b84569cef0e3473687fe9ccf175c7334e759a7a35246c04e738c3a187c40a4e718b8a20126b0cd611b0139be30788a70c1939b63fa857b1cc139ae2d8879b0e2539a6162885b058d399e32386e50d8d39963278d7c9cc70d344044e618fea1b5421e84569cbf360472385b90c29397602a840f1001396e40182b1056e33341688d7e9c6f06a471b4e35809e38d43cf88009cb3038415f4e578f3e1e2272ac0d71ca709141208d7e9ca31f2c3cc87590fb9393e6ce87d10eba1edc3ef4e4d8a8a391a725c611114a1852724c7010e0635f2723c6210c363602722c3c30c4217f2721c28b06a9390622d87f49c7f)) (q (ReplayFast.packedGroup 6 0x37547ba8b489bab3d446ea8b329ea33d4470b8e111c2a2b9a7a8cf51163d385e8288e1720aa2ab2828d05120a62a5a828d04f20a22a0a827d04b209e29b2825d04b209a2962825cdfd209629226fece051bfa28ca702cf4d1c0a287a6e5cd85192e38846e54f4d9c1a3d345054f6d81ee1ffc07580fd1eda1fe279fc1d70c5218ac0ea8f3ea133160c6cd86db0eb21eac3ee50978b260f5a84ac6f107a93a1e3ed84dc9be31f6c23f4f1f8fb6104a6fac1590269380e7018df49e8b380c4cb8f451e3e26ba706ce031c1a37c44cc4eb99d723a1a831ceb920c5417e82f9062a127301c60b5091980a305a847cc07182942366028c14a1172f8c5fa508997c62fca843cbb11b5142165c78ba2a1072e345d15081971e2e8283fcb8d174141f65b28b7aa0f72cf45a95079967e2d4a83bcb3f16a941d66ff8b289ba72a846e950739546374a838ca79151941be53b8a8ca0db29e4547506b949e298a7accf59147d41a67ac8a3c9beb265c7064e039c0637d44b64e0392d2260a70ecc691c3938066338e1c9c1731a46364e1398ce31b2833d067144d36d68338a249eb3419c7ac8a289c1f383c5065067a0ce36d47098e0b1c02380c4eb50679c1e2842832ce0f141d38766358e1c9d0331747404e87989a3a1a831cc4b1d0d3e266248f88a0c3311c7c44eb998463ae282fcc211d713d5e60f8f569e9f30747ab4ded983637b26d4cbbf1b5137be5de8dee9d472eec7518f4f178d3a8e7518bd2a0bb2dfc82dcb6b20b32d6c82bcb451eeb2cbc6eacf51163537fe5768dfe9c0f2bac7034e0995d238227a9cae51c213d4670a8f511ea62b8c6ea8af29ea73d4c5804f519ea22c3a6e9cab31ba5386e5588e1a9c332abc70c4f559556385a70ad0551c2a3d545548f7515713d567aa8ac6a0ab2a4c829ca7f20a329a4827ca55209b2914825ca2f1bfb286c702cf4d140d38364d68f449e9b3c7c7a68e0d1c0a273c4d58dfc9e9b3d344fc4f1f932a37c64b4897e9be723f46f94dab91f637ca70ece1d1b5637c463b4dab9b5631fa70ece1d1e3e37c463a4f1f9b5631f275cceb9186e3c7c6164eb99d7231027abcf57186a3c7c6154f579d7230fa6f6cded18663c7c6144ded9d7230f26d4cda91e9e2f2a6d4cea317ad37be6f78f4f179137be7518bd49b9337247a78bc49b933a8c5e84dff9bfe37246ea8afa9b933d4c5844dff9ea22c5a703ce071bfe375457c4dff9ea62c1a703cf51162938267048e071baa2bda703cf53160938267a88b129c2338447048dd515e938267a98b029c233d445884dd39ba638447ba8ac09c233d545674e1b9c3638447ba8abe9c233d545664e199c3238447ba8abc9c233d545654e179c2e38447ba8aba9c233d545644e0f9c1e384470089d31c11383e7a689fc9e8b3d147078e071bfe27427a2cf4d13f537ce6f98f451b9237bc6d48ded1ead412624c87fca08f0a7440282950df6200a822cc2f1ed630c2821c6ff091a13bc7e750418dde0a0c3fb4ee7883e1fdc75384191dcd38ae40483711c553dbe40483751c553c865c88b931e423dba81fcd890bbe16fc2cf503d9b0a0ff41fc4f69900a0dc47b44f399b123ce277dcd8500ea017c0244f5f8f3a3d7a75bc80906be3ada747ce8f10113aee6c38eba9dfb1cbc3988efd1df540ee6c4816b051a059a81ccd85009e077c0244ee38fea10d4771503790121e7437e87889c7f38fc4045035846e216c11c5033889e13ac6ec5031847620d411a502f8d7e220c363502d8ffa142443e85069d533aa47614e7d9cfa1ffa815cd8d00e540a61a88808a04f0d24404502586a62022811c2bf1009408628287fca03f140c3fe501d8a121ff280dc4c90ff140661028800a02f36242cf4d979b2e1db280ac7151005404e39588049b3336643e450119b22174a807c7291009403604e87f4a017115c3fa500988b21fd2803c5670ffd40162b187fea007198c40050018cbe2002727c6e91c9d3ffe6c481669ffb3a9c3f984229ff719844004d959b2a1bca7fcc2b110053fde10188009feb081c4004ff3841220027f8c20d10013fbe10588009fdb36140244feb81421fd27f4c0990fe93f9e04d87f49fcb027c3fa4fe3856e200a7f0c2b310053f7e15a88029fbb0b044024fdb859220127ecc2c710093f5e16288049fab365c1924fd3821a1fea7e8cd8b007d3f3e6c384849b27364c0ae4fcd85ee201a7e5c71710053f2638c88029f8f13143fc4fc5897e1fe27e1c4c70ff13f0626087f89f7f1c6c4014fbd9b361f727ddc78b10113ee63c788089f6f1e1c4044fb58ad21ffa7d9c5010ff93ec638888029f5f1e444044fad8f1a20227d5c78910113ea605587f69f4f02a43fb4fa5869620227d1cd8507f13e7e2b587fe9f4315943ff4f5b8ac21ffa6cecd9d073136de16b82db10253e1e01483c90ff138067008f87136226cc4d489a71b8636dc7c389b11b86269c4d489b308e21fdc4c9899713023d6c4b28db112cd36de3fa80bd0fee26444cb89811eb636ce4b2844d12cd3e1e7c38db3132626446db8db313223e847c38f9f1eb6260c4b48df31e8a37246f78da91eae37b447d882911f93e866d989911f0e1fd44be89811f3e3d6a6dbc97b130236dc7ad4f9f92ca01f44b34f9d97223b445c94f9b8ffe15ec76e4f998da210f46f34f97835606bc6bd4f19900a0dec40280e11e31) (ReplayFast.packedGroup 6 0x3fee800889d1ff547e632086431af946763cd919ca3ef1fdc03d8f8c9e2f1fe480d88891e2d47d64248fd2a3e720040ec8e531d193cfe5a08f3f168547c607d8806a3571b448d54e5d9cba1ff28f7c80909ee1efc7db51ed9002099c74651eb935211c44d34dc390022da47598dc2a3d31ffc27b87ff1daa162c4478560a3cf30446098ef717f22ff28f2c5811f81478e60491c1181547866f99183143237f28efc6e50d9147762ee91db8d9e1afa8ecca2b22fa134c3fc51d7a08a300c8c8909320c63d3c8eace8123a7418474b91caa3a3149c4488524a39f17542ec8d7c9eb3139c3fe51c98e6e0b8440251618aea1ff2834d18320d2458450b8dd123923d628b0cdb51eb137468be8a029b57201c5ec904717b5460e4e59183139627346d58dd10ff936ae06c87f8a307200c82489cca08b41144034df39be6460c3fa83c71b5545768ae9161100143065db8bb52182473637087f4a39731bc70e51c99c1e419a8e3c805030e471618a9022a38720241b88e92a3831d243a38d80a37f09b41388812a37b45fc8828d7ea213442440151bb82fe090481851b9935202f44d351b780621bac3fb4d67900616b43008d671f6146d61338260a367169c77f51b18886111c6be51af8f7e1f1481251ad8f7e0df411d512b882e44aa8d5c40b1e0537ae8d4887b0ffa14d46f551a98ffa14d42498f309de31d547788802a34f05b48d24d5f8bf6357c2fc4d499f66352481051278ffa160489351a583063ffa8d1cf0b1cd1468602c9144a2af391c8ab513b96c22ddc5c4913aa33f391c6c085ad0c01467637a8fbaa2ab4554300519b883e14c28ccc37306a9465e17c8812a32b03dc3ff51939806424c89a91919822304c7458bf717f9463e5fe8c0ca31b28ac0908a2ca317201406d82d31cd1462650c9058a30f1ff429b8409203d3d163fe857f0a6640b26e1cb71170a2e6280fc7fd203e221c8104e039c06370c7a251858f3a1ff28c1cdab1f0e37ca8c0ca2b099e28b27f4cc090e92302a656d00d195a3fa28bfc80100a60914746517d9456044c516517b9722092c5c951799b2a20526dcc8051b7221647ec517794a6296a8bac0b70fed3bd65c88ef5172545ce69f8d391ff535162958d450a4945c67608d3b1e0545be0c29022a2db169480b516b824a049c6bd516980b640aa8b3c6111146184a8b2c4891af9458e4028bf91d1642346008c112269458656f8e9115c1457e6c48d7aa1832ed48608bb6a2bb2b7c2d98ae0a2670b3c899515b8b621c728acc4871f9d44ee84290b5210e2eb48448def227545262999148a2af360479b85ab22ab21dc2ff515389261cd47d851078a6a441a8a8c4950ff1453e4d489a70192033c6bf4d4b9a963cc28a5d14b0fed45366d387f8a297052c7d351498a7220528a3cb89173945160258feca2872e745d6514181ee1ffa89fc3151f9944f67238d810b72185a68fcfc11a3e3f0a89dd08d17c244d489ccbef226f30046084dad9b5a35fa89ad05f1e9e3a048308e131d2e3802899c2cd102544c629b8d809e233c4440250d1a1a2201a897c5fb113a17f2896c4031f4544ae29b852aa25310243335127891e3eca788c2cd06223f62692c537083214aa88ac7f5078217ec88a8d2510f63c42892c3c30bf6349c78b51238b6234862fc8d210c01448640085b10f5a3c0a88fc0f7100d44761e287530bf1446e3fa86dd078a44663fa840b0b02402a88bc0f7100d3c563d88f15100142c64008409216144566928d212011444e7d98d391e6143c640190dd21e1444603f80811af5443e2ba90f90ad944367b5831d0c19442e096812b217d442624987491f61441e24f852ca1ab0d7c86a5105900205cc1208ff0a177391c2a090baa2073d6c4479006a2030eec6e250ff81da35ea87ec5a30b6e405a87dc27900f6098275fcebf100943e625a84b31af943de1de8dc4a1eb200420187ad216143ce2598ebaa16320042d890b0a1e3200c7df8fc90b5a124c6c04d639f92358c77f4deb8926407a86cc80121b237aa877c6f70df235f2876c5a7202d43ae4008409204234fc7fd50e981ee03ac3fc85751b4e3e7a873c2ff21a1439620b853721c714bc446852aa1a71bdc86950e19e2a0d7c7d650df822a046c72950dd8e661cd46c04ed381ee03ac3fc8da71da5436e8238289052e200c3ce8faaa1b301546e3cdc70fe9435e6fd8149200d435678a8faaa1a716a481f50d190923f327c7c2911f1d433e0b48ffea19b06147ff4e939d262022865c80906ea409c864c12d025635ea863c16d1ffd4316150829f1af5430e08781111afd3bae77588049e2b3c541b28802a18309cc36f8800a17f06c40d98d7aa17b1bf437f8d7ca17739cc29e8e46a1731bf485bc5bd202d42d65ce8b9f1d6642ce5c28b6716e142c640086cf1e0542be17f88070512378a728c805059e0dac7ed4d9b8da6366c2c18e509fd71fd47f5882f1fcd42b65f48bfea1572fa45fd4dc997ba2ee46e450a9972a2e9a853d057170d42965b68b86a1472db45c050a1968e2d7284fcf511661427658e8b309ea72c7459b4f559eaa3d4a84dca81152941365408a9aa0a7412c535505594ae29aa70aca5714e137f66fe8a469e9b3d345114e119412288a70bcf4d143941665048a1ca0bb416c82e8b96a0b7415c82d8b82a0af415c82c8b6ea0af3dd482b8b5e9eeb))) (q (q (ReplayFast.packedGroup 6 0x4bd63fa80b724fe3f92979cf971af63e3c94550eba1d61ff26d5cdab0ffd496678a9258a477052c91d516d8baa45b26f5cdeb0ff94bc614691a6a5df03ac40350b98c9642e2976c4ed0ff9372e1468185218d439e40381a721cd3d9e40283731ecd324e6498dcaa34b06ac8d24ed9853e3b6290dc1a50532486a921c64f248549f6175927ca5d70a440ed816d1e713fee7fd8800a3eb47d43fd52e989c60fec20a8fa29e670a340f681851e65440e88187fea5cf13a424484b31f9d434e31c90d2a15f42bc40351d9a3b228b2708d0651c214b960ed823ca5c70e4c40352c789c64b1a970c7bb1f5d4b7e3cf8faca5bb1efc7d652db85320a6c6bd52d989da3eaa96bc3c10bfd4b567848ffea5a712247d952d1852e20128cec8090c6a1eec8ce51a585324692967cbad1bdd4b2e9658802a59b43148d252cba1ba124c80a52c9891a3f3a792c7fd1e4a3eca963c403252136c613d8260a45348a46d887f4a58b43e46d552c38fee3e344158ec2a583421c84452bf8fee3e344168eaca12f425c3b352bd97324aee9058ba91d454ae62bd92aca56f1d0c6054edf94563b7c5164ea18fee00cc75052b584522df2959c31710094ac66a78d80a3cf200c5f28beb1806424c82f8e8123963a5c83091e71e9d4a969538de70d9e4a92957c58b0fed4ab67d088972009450e5c491431bdd33d67458eb1100933de67b8cf51f1937265a0885f168542a68548dc8a55708945be52a98fee09fc0198ec2a3a72fb460191d721262f9482f90ad1d02304c8e952a78c7e077440051d39e9e474a952c1dd10014a8e9208edb8bba3b6a814c8091f4a219481452a181ee1fea94fc7ff0b1215cc803529d871e1f643ff529b8ffe3d6c43f8fb49e2b3c543fe5299886e0ffc2719290a01b40343fa4f2591223c9294bd133018e03347854ce799ce35fa7ecca671efe29bc54251e58ff20f148f252158fea25f490a51399e9e482489c51aba35620028b4ce3322d1337e8118cdf1fb14a5640184911dfd4a4e32286491af94a46324841d1f453b660f48169033a46926dbc0b9017636dc719528d88924a328cbc2fd232d3dce5458f7314ce29ba8eec6cf0c76477476c8d7ca51f07741ba8f00a51b191c3738f90a51706040ed90c6a50f1fd42c09286a3b718ec8ed5289853243326e2c3b91b894a1e3fa86d5078a4022942c6d10d7d4a0e0429280a3ff29ec8ff8a7c9e973d2c35e52359c9248d2824d049092e1fe2940c0611fd949fe03a80771af549f616a82e9100a35fc39e9246a4b31e7c92c527b973a30445d68c011bde49e69048beea4ef061c81852758af21d3c7de527390aa3fca938c805062e408a937c805062e3f62936c2df0e6e2012935c451089e35f2934c80102e64612933cfa710723ea2932c6d70d9e3fca931c7ff08a24942930c5751f65497e3df8792a4bb39c4818525b81ea1fea8c2c8011fe220bc7fa5259900249640ba918510054966400826f1fe1494667e8cf924a21ffa92bc6d70d7d493e9278802a4ab019411b523399c648ca6e3c5770816402a72ece5d1b8d494e8e08d8b1afd49462ba90f92009493e80a88891f7d493627b87bd0f25492e6c582491afd49263cf8fb2a48f362c6c052458b82405a7a5c5e11e9545d621e845322ea48f2921c6fd247d490621e86d50d7d48fe2ed90eca47b1fd4013826f1fc948ee3ff8dfb09ee440a8d9c8031afa42f48d9522fa45e1ff291cc4490fed39b63fa83c51cd948de37a92358f761e4a8bac43d089245d43fa523399ba33a47f186f51fb548c60328fa8a45f13b47a44cbb9bae32ec7d3504981b24124401522d88a23992915d2231b9e3c6c6bf522980fa11343fb52279ee22d2a6b2c6011a4235946c052258f7a3eda911c7f7016a01747c6522184fe0194118521f8bae1b54360521d817202ec409521b83b60614867521999d235fa81cc06320713a6e404835f1d3539fe40487bd1cfd485e13382730bae3bca90ace031c1a46e44c85213888a12d41e690f69fef20047fb88612031484637584490d79483e36b904104a21b1a89dcd8f1b0136ae7da88851f3d464e0a08f9f087e01f43fa50459d22473c80b5135a26a41148c9513590064114601909323ce44d2860d045218236ac5a88b63169644ea8b1d04522c548368229134a10f43048434dc99b5643046e44deda08a37b2751d0c11d4541968c190649eab45747aa4f51a30645746f98f51166d38268ae8e089c0f45747035075a2ba41d26dad1831b69383e8c18e0e9e9b37cc8c18f4ca0cf460c83350579be645748c19057170137568c1915d1be6375284fcdf32306457484f5053a30637cc829504fa30637cc827505b9be645748c1905a9eeb37cc8c1915d1eea2d7270bcdf32306385a828d1831be641426fed1831be637f2702d1831be63812706d1831be63832701d1831be6380a825d1831be6412c538506ba0d241aa853d18322ba37cc853505fa08a417a75cd0451d71418e82290629eaf41147ab4f4fa08a3d3a845cdab211542266d590889bdf43046f74da9a1822ecc6d4520b9b562f7a904cdab17c1481e21a84391af93a462d98e91100148161bb831304fa054c1c48d9ca407061411851f9900235f48fc85a51e05480607f81011af547fe2a7854b1b0147f63fe84df23f714dc6fb4e71831239c2806cfe5104e40328b6c5bf22d9) (ReplayFast.packedGroup 6 0x184c43c86169b6716a48d5539d8c621b94362534990120d5c1b39024a2c73acc5b351cb8a6e14d48a486271b014d164028bf717fa4d12830d0611d2d4e7e9cf91caa6cb4e7c9b25135a73e4bfc89a91632691474e9cf91d2a64b4c949ce8db31d45479e9cf91e6a7774e7c89a51d7a73e475a860d325273e43028f0d39d1b6647827a8d39f22c548369cf920ca1434c948505327a73a36cc9938f50a0fb4c9483e4ea5a64a3a927a6cdb31e99415e9928db3273a4c9c82b509f9b664e7484f50539b664e74829504f9b664e74827505ba64a4e746d9932720b5385e6d98e16a0a336cc9ce90509bfb36cc9ce8dfc9c0b36cc7024e039b66380a765d39d1d95412e9ce8db3209541ae9ce906aa0d34e748348a4f14c9429e992939d1b664c9c8534e81a73e3a0274bd39f1d2d4ee69928b60a76f4e7452653b5a73a292a9d8d32516c5448636e91209bef37dc9d84e4d90120d5c1b490249e533ca47268e72a7672024812884d1f4939d67138e74a26314d489853b1a04240b478a93409eeb41247d94dd5a73a4c946d98dd5214237247ba51d5a73e418c8ea53afa39236348e053ad950e294c82a53ab86f64cd29d4d39d1b66385c7658dd11bf941368268e18a74f1bac9a353a590121e7496c5361a6c218ec7f753a38b623b029d0c8090c764b7a6e4cdc916594e7e9cf880518ae1f0c62c539f98ae0df462c530394ea3dca86fd0df2606368a6a5c35f10123c5486a88b91f5935466a88d4a9ceb3ecc73a9020a73b29047ac8a42a737201c18390d0a6fb20240f7837526f94e66404838b03ca3a6a9bec80926fa409a7d4c0c11f514dbe5cc936ea2732e7489c5397a4f230029c6c5df0bc235f29cac809051e4e52683cd0b1a0e437439e880305fe4e329cac80906ea3a3a9c9c80302ea36ea87fc0f121fd4e4684d8f54a71f200c0ba835f1fc5493e4018733249d4e361af8175051e3f8a9c5ce5303ba083a9c4cdb30fee264c8dc8e04a70f201c147838b21cd48566be9293202d38366d98e0d242936ce4b289671b6648a43fb502f8d9e36948175385a4162ce2793c8010dba102c793538386be0a3c74d884d204944e69679138a7033c7c212537f9af6018c118537d90d23c728f5c4e909d635f2706ce0d1c0647ac4c94ec190021b3c760537b81ea03ec71d513b84921a6c89d4feb8fea02dc7f55221830e0dec9105379848a017481a53779c322a1454c5375a5f61b5c12a8de6a6e7076c6bd537183ba45729b7d2bb17d541761188861046537ce401828b1eb9457672991bb046e01746bf5183a03233047f84ea3a64e3a8c8c1915d1be641745d54e19a64e38627aad3271ea9386e9938e1aa0e74c9c8394dd3a64e374a6ead3271ba9427e993909e9eeb4c9c7ba536d900235fc729816f1fdd44ee89d8d7ea6d739747d184f10ff94da60bc8ffea6cf09bc400536597ee201497f8c01226a424c5f5920d17ce3bdc6085363900a061c7b48ccb20453fae3fa80251fd54d860f0863f10014d7e6b18d511b01497e323925ea6bb12846d092710ff54d6e11d8cbd04614d661b8837d1f714d5e1e287f89caf202431d8e56a6ab20243eb86471f6d472e5b88b8b210a4b04846905f1d02472c74b90611e9e30446009279259e3dee5ce90b51ef62df28bbca891ee63dfc8bb53538ffa3cd481653518fee00cc6cf534f901213dc3e987b91f5944be7238f37078644ba8e4d26d239235fa823d047100d4d3651584d714594d2e5a0862b16854d265f28beaa4a7472492952b19a3e4ac47e153478d9e175c7795345981a303c77b8be7215549f66048c0b0e7e49f289fc807108e44fa9a1d01b10ee3f0a9a0cff9209341243fe533f8ffa100c2788fb2a67b1b3c75a533b8ae215f440a5253a4da494a8e2c805238a0c546658fdaa673200c6dd82ff266f33347f151c5a38a201275dc6ff1d7549363eb924ca66b20140709270a51b1f5c9464eb58dca3ad2783cb411e0e2d0a999c4a11f9d4cbe9978804a663368425087fb100a0c7c811532f863e3962996c065265709e4118532988e611dc7585327954e4be45525067a0ce2864510532596b22d5c0f0863f100149f6604927d18154c8e3fe879d1f654c8621c9100a63f200c24a85b1263b3ec445a8efe9a47348c6c0525784ce495a66eccd919ba3fba672cce919ca3fba72cc80506e6396289fc297227d4c6e93f8c92a02b200c80a889f1f914c6607587faa62f11042228d7ca62b10047d15313902a14e43d390209b9f1fdc13c8dcea62312ec25e8fb2a61f2dd46088b8918022e749679278a50b3694942530d97322e6c7bd8b7d21453a0e3438e82a617078431d8800a613169c88e53078caa3bfa982cc0d1ead41b631d906ca607045c08f8e52a0db1e6c7d74d998f4a3662838d07120da29ec53e8a7310a2299a980c6cf0c761b22845c7fd0f3a444a704d0091a6e402a73ece7d1f424a744044faf90123eac44c8faea4134bdc8024f778fee377413c8f1b1eed421e84392089b5336a490450899b52422270cce191c1136d66da8a38a0cf419c51d5209a412422a97fd20917e137fe7518b951755381e703915d1bfe2caa97ece07164d482e7038b249d473a8c9054def975e37ba97dd229089a1fda97cd2f90ffa161c0a287f4a5f31fe42c287fca5ef48a422587f6a597341496552cd99324b328b4cca522d1)) (q (ReplayFast.packedGroup 6 0x3c9e4568f26a9132d3c9d85487a7223dfc3fe50538ffa414c7bf9390a90b2c647b88b21169e4ec48604e19965a299c58c8e18a90716c42fc54818b62180aa3fc5d70c0e1802850cb2d1ee242828e5c625239551f64428fb49eeb069c7ba4fd994b63f629f9ca6727e538768b192ba9d033a0470e547ba4fe38cc756524d9c924932a3cd08d16e248345c5927aa8d704c4a35540ba1122e14846940a9bef102c2bb8df6a8ef3c543cf93b29df704b472e8efaa65b39c42e1932c9d9311247645475973237baa39d1631bdd36c603d8db0a8e34bf459c546f973637baa36c12d1df5324e15182a51e1249fc0308c92a8d704bc71b51298d0644a2a34d0ef247e35f2a2cd08928b150a62039428a8cf1e6ca26542ba58250aaa32cea5276e50b292ac37524a9518e9c88b22a8c3137c898902c9e4b102c2bb8f24a8bf3854a0d545d825638faa2dc12d1c7d3b0e3fb80751d85380626f91310a1538e66a68e389c27384c70054599bde4f82a2bcfd927dd51563fa86dd0776371aa29c86b1f4951467019058a3ff2ce484ecb4f276d4d2e0f7934aa81748345cc940b18214d2e1b89026a773500c9dc934b213a47fc9c853f38ffa29447bf93f2a1572fb45fe8c131e9e3ae47408e1d27ea37b46068c0f1d162f94855544f9632400aa26c6f52499512e37293469d87018476153eda88a4fb2a24d0d324d5511e5c58b9ca0fb00b47854e0780ca4b0a801cf531ee2500a760c6cf1d8221f48015139971644e298ac4352629494e604925318154fa697f91e718023a2c608909327d14c6e64b8c9926354ff667c93fca0e741cc7034dd39ba6381a83ad07320e9382e6e990749d033a047054e139d02384a9d8d3b120f951169d88b76a76f4ec45ba4db59b6a4eda833d067276d386e54f8e1aa76b28dc9da512786fa1f0c4024e279c4e449a9eac34527a945ce8b9880099cf339c3ff53e3a7c61fda8b8d171100142de31990b6a7574eac4025383a7062022965cd0925954b3664a92cca0db41b44045169994645a2822cd011a064112a21cf5902655086a1087fea5931be49645121a2422002734ce691009484e2ec9212a88303d43fd543f89e61be425090f29b97076c6e55163a2c6370a794c7f7243a3ca4409543d8fee48748fb53bda77a302aa1dce331bad4f7e9ef8c08a8731ce4605543795224fbaa1ac4df0ad950ce542904c9df33024605873b18163ac499487391df14c3e83f920b25822ce48468b4f241a4ec49874dc79b8e1fd2a18c4a109c214a2a17c35f205150b683f8b8925822e74a15d2cf27c32fdc402880317ca3bdc9f05137a11a44daa14c68320053b2e7658e14a81b424ca065427a4f22fac6008bfd182230347c4cf4f1f1150963fb92232456367c6bf8061005635ea7f5cfeb1ca5508e93c8beb27754ee65a693b8a84310cc2c58ce6a83f37ec7da541d9c664b0a7a8d2791ea1506e7bf8a849d2f26a406089a69f133ae46f68e811f12382c74b8e1ca7e309fc9f853fd99fe4ff2a0cc6cb0dc61b1aa0bcf1506be3c0aa0acbe727c13d5687291071b0138667b88e18a6274c4c3fe509ba1363d5279ecc0918163ac417582e91e79504e93387f6a7a74f4c3fb541194f614ec53e540f829e3e9a933c065029e499a9f5cc0123ae424c5f58be71dee4faa6f4cf0f1bd1426e9fb909aa6df4e7c5b890b51812302c5c292cf05d61cfc93c924b26de475a964c4e125915036608920ca81730046f792789a3b34748055227a44e4ee2957cb3528055026a04807b255d502697b80831eb543065968f712181501e0659296a80b2a7470d51c9981247246054ce789be15dc803520386e235ec7149202996332c4673537f946a4ed26eecddd26fd3fa65f28b7d17124214960880316e242d45c292cf17ca4e7c93c8c0918163fa48f382e124964af29f8c1f527e1500e5a593b8a07b105481e54018d9e49ac6f353ffa082096477953fd886e4a129fdc4e31bb14fc60308230a7bf4f7c6054f3f96fa3cfc9258b4f20fe4ec49608b75211a2e249f853f99d9629729fbcecb20a944ee5c88b9322f644ea9facf891d2d44ee350913aa7e741549c84e1996fa29cc8bb8a9d1c36482c5378a8520f22ce454c8b4f1c324ec4590907d21832cd486053ad94ba4eb29f8d27b24194eb65338fd914de4eb29f7ca991c314d6e11d935b24314fb65c49085216a4b04967908d24f230049f5cc1127d33d3c8ea53e783023ffa9f2cceb102541468288f54a7c7021c0308fa6a7c3423493c9137a26e48329efc2e905d635fa9eec3c10bf545c62d8879b22e14f6e60493af18154a260f99288a2c72dcc5c2930d22c62e62964c4a125914f6602e92c29e53051c6eb4f239e463ca29ebc48f20594f5619a8e29198e3fe29e9c06524cd428684e90a0a2e71ff42049173203d4f462d7871ca79f499c3fb52d990121e7c96c4f478ffa1eb47a350eb94f614ec53e51278ffa160489390eb1b013dd60f7826921f53f867f18fe11e2a3dd2718c1ef1c614c5627a9314a79b1ff43d693cb892a3c929e4c73d2021347668e8e40a78f36f48135315883a4c5285bc5a9216d4c168469279260944862059120a78b45ec6bf93c3972209245c9530598022fac6088bfd260a4752925cb91172645ec9258ef4a783127c75f53bf9b1a36028fcc6dd23f1427e84f90a0a77b1ce439d88149d47) (ReplayFast.packedGroup 6 0xdc40c393f11f2d50d6224943499771d4ca4154ab80c23e5a750c3731cc54c7e98f87fd1d42411c72b4ea1a63e20243fe94c11d4218ec66c4ea19d42201498f88090ffa13b42ba94ab29820c7488d8cbb0ffa3a8498f8809298215d4a684cbb8fee00cc91d827f279e3a9c31d92df225a0df46dc8cbb00f201ec76e91dc99771fdc4028cbb1bae02dc71994d59e1650ee0be8fda9d433a8421e87f49d434bdc402931f10121ff42768575295653049d0844906fa1fdc6dc8eed04fe38cc6d38ea09cfb20243cd8e7ca7cf0184a4f4e7da17a3eaa98fd31f09be1ff298fd4c1263e1fd42bd843d1b4e447c802531fa63e03ec07a8e28a83f1fdc7198d7f00ae4afa98fd31f0ffa15d4a0f94ab051e39f46d387f700664f9ca1d531fa83e09fc3fb5337a66e3fe2a25c6312895334e7249332a297452c6695307891e3802a0fc44929823db43fe4ea18fee00cc750941f1bad534e21e8ed2a957530440187fd0aea12543d694ab101248bc99f94d30dfa43e4401875310061ff4a55880909da15d491787ad092a4cfca609307217a447c977931f2009534e40484ed10061eb424a8753260d4c7e6888fc0a60f4c1c7d554ab9b4e200c3fe87ad29560a5c98f8804a957200c3a987fd09be1ff42ba88030f5a1254889831d0b624c7c7d880eb1a3e52aaa1ac58b2869534688f8ed4a8cf18eca3354cd871618c47cc536382f607128e2cc971936528a71dc2691c7636c2657d44124fd41b60aa8d9c9f7b15f47de54c18fae2024a608297100a1ff414788030f5a4c7a75dc4031e8d3f0e2ba84951f85365e87c8d1ea9831ff42ba84df298206aca638da72986365c3fb54c18ffa1f5c4048e7d298e137c2ba8da723e203d4a618e290fee4f9c6cbc03304fe50ea770cee11b2d503660091e328194a562f186cf1de535962d8879b290635941de90bd252952867788fcca5531eb498f529b8ffa123c7e18d4d20593ebe2479460a27f12849734ddf88163d1a73ece911cfa20246ef85e3035a068431d86cf1de618248aa4ddf9cfa377c82387fd1caf202427687d71cad4c7e4018753263d336640484ed26b31e7ca4c4ddf9b4e377aa24c6dd078a3a126efcddf1cfa51249ac8cd9101213dca4c879f0ff9336618e87f704fe00cc66c8e7d289244fc3fb8033063a09fc4028187038a336473e880909ee51247488faf1006462c94d87f704fe00cc27b8e3328124aa49a8805d2476528435594c0a5371fd42bd80f7253544fe7cc87f5227e20140c3880909ee1e6c75d906d0dfa500289fc803231644fc7198ec3293d4a6e94d90051bf64bdc6574faf8fee20140c3880909ee1e6c75d8fad1f5e449c37e91c526c61fd4719940926a249ac91d53638af64d8a6efce7d101213dc2c58ddf0aea1ff29acce7d0c762022657ccbb195e375a75dcebb0dfe4d649ae502f90061d4c24586ff1cd5512673e87d710114b7640484f725b949be40280e124dd4d8e404879b1f56447c37f86fd240e4012a65c1191afd3ef636d8fbca5bf202427692de9f7b1f343cb8fbc9b7f17746df4cd3a83e3e9a73ece911cfa178c0d081ad0d9e455466984b3096a36943048ef299a739f43fe94c719a615d426f94c30fee00cc13f943b8fee51f4a4f8dfb00c24f3a73ecda7063a39f43fb803304fe50ec89f94cb071a1ff426f87f704fe00cc3ec8575292a3ed43fa8dfb279e0184a4f513f9d2233440b5913ea877200c6d387fd09be39f43fb827f0066532c436838d0fb21ff42ba831d292a40147da92090fea37eca1d93632592512273ed4cb071a0e2c3ec87fd089239f425a84b31b4a40bc7c88edb09d644b423491029cfb1124a65838d07161f643fe8575292e39f427484eb2999533e7458c0ca99b3b6c6d7902f08d643daa50cd7f1c3e00bc0e254cb8ffa3a44a659047051e200c3d684950ea63bfaa65c7fd1d22532ca6187fca997532c26f87f704fe00cc6d3857528fa37eca508061279e531aa50c0fb1d220c74a4f94a119a244fe36794c0a8fb03dca3e90e8a9970c746d387fd0aea200ca6594a70f5a12544028f691f621d1c26f9187227e4ac2a65c803294e1eb4a64c49526394b1e22792c69c7340b47e18d1f1c71463e4028bf91d16463aa63c7f5081639b2a61c44929854b4e27492d2a98b3bc47e654c389be162c874549f81f6527aa60c1c50bae188c8aa54bf8aea36aaa5ed189297737449bf5363900a0dc49b153d38fee00cc0a793d2a97316247da54b781b649baa5ac0db023247d2a59d43f1af952c629388970a514ade95b8c08a95f0db41b38f12a23b3b6c88e54ad900a0dc48e354aba3823da2a54c57523d64012670c6cf1db61b128c4ce1123124ed26e0c58b1b8150ee3fb943b19b3336467081c4a94f1d5c7e64db9900a036c1698db8a2b312748ac54a581f635ea9e9c7f704fe4f4aa51d1f1293d509e5be9163216a4aec6f79426a87350e460454a182d6527e07a8d7aa93b13b42ba9496a8bf294452d945f0ff9526e380916ca9333eb445c8faaa4571fdc03d87f7029e019413c922aa92f40144408fb4a413050c90454958aee10f48024f259e4a1ff2a49ca851c3550867018e0d132650844be51ffa41647faa42cb3916fa5212a2ac7f508725152a48cea721c5523e2c4852c9bef37dc3fe548d94b63862a45c8090fae4e827b5cf6b100d4e263fa897d2711)))) (q (q (q (ReplayFast.packedGroup 6 0x12246dd8e9119c6400481f86a10d36491ca5b4f499b121ffc3fe933f09da15d49358489249154569a390412a29334694e8cd10716546440095091fb54cfe6c487ff0ffa13b42ba92630f3e3b746be8403267e3d1c7bcd0491f37200c0b58dbaaa1f0e343ff84ed0ff933461c687ff19a213b43fe4cd1aa322004668879f0ff933461a183412a1221b4a7c87f9071a1ffc97d928101f60ce492d8d7b1c6e113c2288cd12512493440250f39ffe33466c4816b19a249ac401935d0dfe43caa8cd50929f21fe41c6838b253a54646c2950f1f3654641a194f69f371fd47cd8f78aa1f54641a1838d0ffe10f4a7b87f4aa33496ca7c87f906620e343ff886d2a3239748b0950f0ee21e0c7e78f492092542aa8cd50929f21fe41a08339071a1ffc1c5886d253a54649518fdb0d9e4d1c228844f0dca1abc27b8f631c924acca75843d0fea113c22492fb08a21dc43bc8e49217a201440191bb231652dc7198d8b22ea00b49618dd71d523a9c6fd85251a8a14ac6a1915724d634fc69c8d590ccd4a8ea8494f90ff20e343ff838b253a4a8ca84838b253a0e343ff886d06720cc41a094f90ff25464a89950d0f064ccc3b88fcf1a823332951c7f51cda4a8c3fe4ccd90060bb417a949f1092542c863816d1fea40647f18ccd208e48ca666cccd1c664dd4a8a4d418ffe1bfc37e926b1eda1ff2a89d049066221b4a89950aa96f20146bf8f0b296d544ea7c87f9092a1ff2a8cd50929f21fe41c687ff07164104a8c93471002544c1c5838d0ffe53e43fc950920824d1ca8c84fb253a3e4421e87f506820cc43b886ff1a82200c7e7951b01f635eaa89d50d0916544aa8dc80102da485c80c5519871a1ffc1c59509253a41047c8926b1b12527a7b1d50d29f21fe4a8984950ff9544e43683312a1a4124a855133828e44caa87c7fb10da0cc4a86904929f21fe41c687ff1cba39b402787fd29fa542a7edc6cf1bcd542e40182ed2a16527a999c7ff08923e4423691029f9f39748b08fb2aa2345d46bf550daa120e343ff838b253a54343fa86d5087a379aa86c3432a1a5444a7b949f0ff54a8e3ff843d1f360ffc9515511871a1ffc3fb929d0716542422486eb1f21545e40181752671492692487fcaa1b53e43fc838d0ffe4a746c4950d2a2e0e343ff84ed0ff9545e881844f21f23ed42ba87fcaa1b4a741c595092a1a545c94e838d0ffe5424a8695111b1249ac2aa85571f9e14743c955178d9e379a6b6d4fd0ff954463cf87fcaa1b5434a88816d10061e743fe55118ff654343ba8d892a1253e43fc834106620e343ff838b253a5444a8687751b1253e43fc834106620e343ff843d25f61124227926b0fea43e47e791851ada3f3ca848339071a1ffc43692172a2e41043728c9f26663f6a6b6d0191cba45846d5850d203954468818de70dae406472e9161200a43e4a888fa2a01f201475f900f1ada1d6c40a55119cba1dd4287901caa1b53e43fc838d0ffe54342ba87fcaa1b53e43fc950d1b1254241a08331071a1ffc1c5929d2a22543c3c99513089e49ac87c8fcf0a3a36aaa89c7ff1dba401425a95131ec64062a88c7f92a1a1ffc3fa843d2a22544c80c86d71bcd545e3fb921720820904719935d2a2b086496155139cba3ecaa88c7ff09da1ff2a87c4ed0ff95436748816d1dfe1d4c401550b82da3fe2a84c38d0ffe53e43fc864f0ca243e43b987850f024a743fe92630aea39946d5848925ce143479855078fee49fc6bd80311b3d541607587fa9d2b205474a87451ed1540e070814f026d40fe7248d7d1cca40faa80c63b1f314036029900ca28b015c8a254ff8f3a42f43c94f8980c23e22a7ec4ed0aea3d22a7dce710b7a4172a7cc0eb0ff553de030931aa70343649c08ffc9f13496c6bd52378f3a48da8b4d169027204f440952378c8e48da665c7ff0ade16248034e4f8b1a393a8e8c58b23a13f6e1a0833910da2014944818505de408c7ed8ccb26b54d165fb8bed17fa4d146098f88a9eb175c9804d51a22635446c054f38ffa1eb499f90bc9d433a8440454f18fae202494e87d7276553be2eb912e9e730a8c79c5273900249cc7fa54bda0ca1fec50c8a21297953b652d8a7522ed53ae6518c9d00ba394c11b53cb8ffa16049e554e982321fea815c24500ba02d481554e7a9861ffaa0dc175041d4cee6d084f70fee4f647198d7f258600b47538d9f1bf6042c7da85251fa21ecc3dc802526761fe2825ce0d20ca28849bf8a5d2096506c3fe53ab900a061414c93aaa9cb30448eacf4f23a9538e1e28753099536c61338db09ff739740278ffaa90b2cb497e9484a5af188496b53d98fee02d49ec53bda77a3022a07c7f700be503aa70d047051e3eea860cb7d2181537e3fb89932372385a771c7f50dba3b8aa6ec53f2175536e58c90a0a3ab418c8ea90610fb2384aa6cc297100d43d6400863d21e9473613591cca1db16fc87654cb8ffa100c9e6518d945628b43fd918d2995489640484f72449535e40487bb26a947767299184a2971fdc7859133005a051c05f8dd6a983379c36385df24d54fa65fc93e910094c7e98f81a10ffa06b4a6085e30d9e452c35f8575252a137c8ee85a50c124552a55c79f24994aa69548802a2974c7c31c94c10ffa15d426f8f6d23bb11248ee84490fee00cc22792f721f249ac8a58d872955477613f87f6a9a3) (ReplayFast.packedGroup 6 0x95c12d825f0bc642fc6c280631fda397498087f72586503c0a78cbf1e1e32aca1290391b9a200478287fd100613b43cf8ffb25da32a422886b31bba48d43378671100a44349d094e126b537766ee8f77046e39c46c786a119e532a67b687faa84b1fec0318fed1cba39b407587f8a6b73c2c7b34cf39c8e1852976d12706ea4e82980c7d70dd61124980880120724bb4a6987f49d833b04400533f9ce63ba47254e758fee01946e754599712500ca2c4d1d9a3a39d2a4dc807108e3f32674c8030dea1e748784e2f9c5e2002a2ccbe528b13e263ff857509be401286ad3ab293d52a6a5487fea6c3363c7ce545996fa42d46e19458a027526440451938ffe43e4a544d5d9d2240626d6cb9322f636b2927c0eb0ff13e3e276879d1f7138be0b490189f073e0c3fe52298ffa1e74821848d1963143479854079e2a3cc294bd297280e03147854d078ff212248f2547b9d22455266ecce519ba3f5a66dc80104ce013c80c4f83880a3e0a720c16923493d6e22486eb1b5d3e867d088931eb540262bb90091c820f0420290dca9d309147f95283809e4a0a81dc1852075496e92d805d100e03ac3fc8a2b145a53a492d8109020e03ec07a8cdb28f6201482380f70ffe369c9a691811b1a3604683880701d61fe45158a2d29d2496c084810701ea03dc6d38ca519621fd47198ead245249fc6c48ea90ff9341e40490ab1c423c246838803009a1ff424a85751c5e3e3c0268329048a49ca7c7cf8f1e2a0ccc9278fed1aba137c8c98f310a2214348094f8f9e3a49cc65c8cc31d593aa63ff87d709da498ca54547b81ea329414b82991012527c02b8cb128f61fd2658c0f70ffe1f5c21e8ed309da1ff266dc1bd21a147be40487d70c8e4b7445b91eea4b746346c8925b100e03ac3fc934d230246346c88d8119b605bc5158a2d29d232c413780fb1d524fcc71092d50ffa013c1078fef1e2a461c26f91409d53201c07d826f231a05bc5158a2d29d232c44048ea91f1e201c07587f9269a46048c68d911b0220248458ea89f1f200c17f90d1208e3e3c02787d726c2077c97690d5041d3eee276879d1f75496e40380eb0ff24d348c08d8122821fd440380eb0ff21ff42028e6ca7e703d440350ab900e0bfc14790d0a1171ff427687fd092a15d484552d5a5aa35ea9d6c04f28d93aa640380f70ffd54063eb9500a45f397491755159132146c798524d8fb21ffa871d14909be438a8b8cb8b210a4b04846905f1d0241847a7902f9822300493c92cf1ee73acc5ce4ebb9d761ff2940cf150f3a4ecaa8cc6890d222052922c5a7248954263fb80bb04ea3e32a1dce331b6e50eaa7cd4f90fee54241c687ff07164a742eb9210a7df0ae47f154d5900a53546bf54f9a9f21fea825d04b27dd53e6a8494f91406383c83390690ff20ce41c68a910ffe0e2c5d2886d253a54644008b67263e2cb4a8087f512fa46e4706918914c241c49408b191fb64d1c2eb8f71274e512c70592fb089e410483d899316fa4f6475291e114ba29d47b9940524162ce45a793b7171242148179171089e1144926879f0ff945c64028bf9062e05fc8b88e8b231652dc719802d2a2a3aa45c893ad173a4fbc9678b211b52306459a908d28062dc45c28b9925764bfc60090ab2152428c9f990a0a05f4a74436838b071a0e1c1c18339068253e43fc95092a322004940902f0ffe3f6c97d944b274e54043fa93472082496c227845104623e24674949b267e49aa674c031206220149388eeb01b633a46798db726b650946548147021633bc7e8517190021b3c401879b0ea64e8c8b88d6499df33bc9f2502f8ffe3f6c97d944b274e54043fa934720824f64371844f08a2175c3678d8924d643e4817925d229606144028e49227e1ff28a5c23100ca4cfc40292711dd63bb4a5b914b01b636dc0168ceb1bae4cec0858f491cf5497627b86e30dd24104879925d206249547538185100a493472484a10f7a1e5c2928589201d3d267c38fd0a67f392489f87fca5035464400929d29f21fe41c6928106624cfc1c59509071a1ffca8c88011e924a749408e5d19a254043fa80fb06820ce47c48f7921e6361c7a584030ff943ce82086e5046d3de61a083431af63e2493f8feca5030e347a49519100221b4a7c87f906820cc419c834324b61ffc27b92fb1cba03ec9408e5d01f63de2940d2811af638dc8794f7989ee113c97d8451250235ec6c4818524d643e440294671ef2334a7a4d29d071a546440094f90ff20cc47a4950ea68b4fd49a290ad299e37b2a87d4f90ff20e343ff8d6d071a1ffca8c880129f21fe4a8783311b764a741c5838d0ffe546440095010fea03ec1a083431e0603d46bd927f228936ee6dd90490ffa15d49244f039d224a741c5838d0ffe5464400886d29f21fe407d950f19a254241a0833106720e0c1c3925b1af63614781903f2a021fd492c87fca07f1ff42ba92631f66122481f4f038ffe2004a8087f5100605c4a5b8027100a03ec6bd8e9105fe3c0c92c87fc9e0700b43fa80b724fe200c78186d725ea3f9c65992f90ffa3ecca73904925863ab47ef82752265334694e838b071a1ffca8c880110da53e43fc95010fea03eca8483310672334472e8cc124b653f46688e5d253a0e34a8c880129f21fe41988f48a9fb543c6bd8d850ffa53f42ba8e3524c61e7c4018d492092)) (q (ReplayFast.packedGroup 6 0x35ec6de9282a0ef41dc83c8dc916714dc61b89370aa3f2944a764ce38ff21fec0758806a6d305e49b48ce3206141667069058aa3b025c6cf50bb9eb24a7442790069d9f06940d494369ae3187c30e8d711d9e42eaa8dc1b1036650da9bac43d19cd48ce21e86e5243d33367198db702fe3baa9eece4727ba467a653cca7194247744004fd9900616b43998fbea0134a4c9514efd9dfa4022a1bcdbd286e43247ec4d4194424dfa9f2cda5268d386ea028e1b27ca2a427dfcfbf10054cce0d28ffea32b465487d542796fa2da45b88b8b1ee642246e18def24f2423ca13531da63a200aa86c7fb00fe4eaca4f4de1a4d637829cec6d12739544e5398a88a55f2cb47b892aea38720240ee91c29ab320240949000a77f4d349df54659632482ca324d3f8da23516205845e9eab449c7aa545996d22df458c8f7116422d3c59a93b728b151965f28b2d1ee22ce483d94649d3f3a7c40452b390120dc474e4f638302433a718ce311011349e6938f16a5471b5475a50eba1d61fe268dcd1b0c2d542e72e901ca48f1b9474c519b8b16466a800c80906e63a72a7ec7fd09da3cc2677cd7d1db633ba660c5ad1b013efe7df888b1f9544ce36088b10d7d3de624a84caa9af3c24823880929ae1f5c3238f78a8cb2d3ca325519aa322e4a987cea5261d3f7e3fc90f929cf1d4c24a91e49f531fdc0168fa8a85f50bc4044cb38bd2179c7e04fe79d36200292cc35f1c85441640081d9220940fe3fc84b31a0d4b8672492e0a09b4b4c6d250eb878a3f02a2fd1e114a24154706918928be1ff4875904ca5a74b4c3fe52498ff603ac6d387f8a28b1d4c7d84f038ffa15d475d53e9a59e4aec6d493e89b6f36dc16c82dd243936ee67c8cfb271a1b94306514da9364532a69c0f729a61ffaa67c80106be46f2a74c80100a653a28b7d16f100942b624a90d6aa1f193c3ff8ea9227e49aa754c64f0ca21ffc87c8ea89e97535c4024f79a1b620129dccb3528064ee45a154e59802423ca724cd1911e3f12807c0fb0ff549561c6929d0ffe11248814f4980f64bdc35e533b8fee1bb46e04f69900a0c5414b8f689c870dc47214dd79b4a500274fc3711d3d33ae07b8806a2970ef465d50f799f23b6c87b525d88321a0c33f54bf89be52fa9dfd181277e46329f2c1291fb31ff45288fd89acb3d642768e3c9eef3ddc40453a5a17a4e927e8cd251c8d33be949924499e70dc40ee91ba9b9f1fdc0308dce9eef42f43ce8fb8a5bb3c541af92dca6b7449c4598eb6a9c32014144831723161fdc77694b71c66410e0168d9ea35b43840bf91aca46b1ff43ce848d246a410a72ace551011443644f85fea46b14547984ddd861e0c6c4094e55852e0e340d881b31b7a4d2a786c8031002076c0b68f0d1caa4612786c80302da3c3273ec8090c7639f2a83c16d2a0d520e3679482a347201414491a2995320241af828b1d413ede98f80eb0ff13e0e7c18d80a8572f945c590851ee650aa906cb71205f2e2c84292c1211a40bc90652e18f764b8444a8fb6a773500c9dc862916814bb620c8e830cfd3c1678287ff100e03dc3fd4ffb9d662e62782c8071e0a03dc3fd50f7896a43da782c4510bc21fec78284b521ee11446898cfd1d521ff2782c80701d61fe26e6ce490bae3b92a29c80928a63c7281cc97d012625eaa12c18704fe08f2a40c6dd078a1d4ca404cab9c6e42aaa4cc43d0faa1ba490f50d78ff243e47e0540f900e39d498f87f89f2b07946d84d1d90021fd421e86d10aee102c68e8f94a9eb1baca7a500d8fea38cc8068d7e99930e246644edd90120e2c9c14cc984ee36728b5c12b025a3e5a880c5d9220153761e2857b08bd48be7238e4a9e0353e47804db59b6a28ac8338e0f140a280c4258a2ca0973bc41844e3b833e38ea914c4f92451334e67d8cd29bfb37f4825529ba5361fe2892d1250ff1528ea518806a8c351843fe5161a2c248ba6b8cd7129b9476e3eb91daa1db1bdc87652458dee49128e2d1c5100d5276a4e87fea52b06b494a4dc19b821fdaa4ad4950ffd39d60758806a8b7516c4045153a2a6200aa2ed45d101150a6a148800a6974d2c40453a3a74620027b5cf6b0ec13a764048e9d204d3ee64048fb911663eaa7d0cfa10ffd4eb60f593aca057014c8154f3983e63ce27dec7591f794ab695687fea4131f649045497a92e1ffa98ac637262936b66d68b90a5c34b844044cbf8716201a656cca1193a4632811cca71946463266bcd7f02fe0b2aa6cc80529b23d9a8cad195100d335666a8cd720453d464018be71ea1381e70387f69fdb188c7ea51958ff646540d981b104ba096c7f682f321954be697c857719593fb67f687fd1eb21f5c3fd825f197e39d42248f6c9ceb1fdc0a78e74997f32fc3fc80eb0ff532fe7f68f59197e06cc0d88fed0ffa15d48b5910b1eb21f5c3fd825704a6096c12f87f700ca4b0c66490bf1b0a32d476e940f0ff606cc0d88fed22d61ff47ac8cc9217e361488582f30fae498c86b94990fae39faa07d1f30c764b64a639047281d32fe3eb87fd08923db43fd4edda4c6200c3ce8753092a42f47d591b30d6e3b72a4cc7d70c9e1adc87c8f88999333247f6540f9c66503c66c94991e2a46f2a07c80506f63bb2980c6a322a9435e6538ca3100a0deca5b4fed8ff603d47f65239829e48e486b4fed8fae06cc0d881ad0ff6) (ReplayFast.packedGroup 6 0x554439287230e42411c87a8e21030a48843fd8f1529e23db2910d2211d260bd4863522180ca20248078e210bae1fec0a780e106e648841ae900f1c421fec0a780e106e601949728f3903fa5092910d0252a8253c41c1955324424b927e9d0ef1fa64c643fc4fd38ea60ef498c90aca5cb061471087fb25ca091caaa920320820a0473790df1fa54b962eb90f320624b9430b8d1b0c9209e47d1867f1d6a34ec2f385e522a644f27e9cf0f1fa5555637286490cfd554e37286490d79554640383170ff54f2e3fe840b0f5a4f2a90cc3c50daa17ea76ac7ff08923b5299bd38f266e48629c0ca6f29253eee89383731f7547e68fc88009c07380c9da8a1928a1448650194509e4f3c9c40055439c224fe4aa18a029e4f16c43d68f2722413cae8358f2aa41f38546bc90712a26483aa13d427100150eea1d88049e9b41147a653b796a24edaa22cb51288941de5a79444a5fb4bf483b5323a5fa2cea905d20b20ed36d66da8a5e9bbb36d453050699b6a41a2833d06714bd35e68338a609c2b419c83451e1a3c2385282ad1e120a938468f08a5c9c1b383470850659c1a4192701ce031c21496e92d87f6a2ef1d4c8bb519990ba466296dcc9925b551f607e947c9adf03dc4034d739ae635bc6bc8e730bae4552964cc99259138f671e8808a5c34b8440454bfa97e1ffa655ccab100d48d644c92349a3b34743fe4ddf9bbe1ff26cac6d91b294d5e17f93569ba703ac403528fa51e4e529bad3750ffd46560ec91949f1f3e3c404525983ba496293ac7a924e943de67d90f69f773eec4044e6390120dd409681f51cc54c6e07587fa99a7398c40450ed8baa43b28c4d189143236d28c4d18919a62a4498d8a5114b54c6e98d8a611ba64c0ca0251898ff6201c8c480eb100d462650191891c06530c4c94cd38ff603dc40353a98bea17cc7e04ec98bae1b3c6d28ec8a97b2a44706906520ce52f498d8dd3280a4ea46695177892a43742d887ad0e3950862ed92458c8a49128efc5d723bd3dd61c58f74a15b1fe42ba90aca75328643fd87f7132646e49d4554f952228646da8a672a9e50846e994bd22ed499e13c92669e5741c4795520fa80a374a795cf2b1ba545de8bb9404a08b380c8324cd394c22974981551394ce3dfca894cff89be33fc259848919a54c6e8348a6120e145de5308a7322ed543e3fb899323723d327b1c1db1ec5553e533906920de41c47bf8a5314bd334666887f8a49f4c7c92752c9a18a4332941c80529570dc4a705521aa423f32a43d19721a1413e82794869ea32cb459a9226a2872f9c84092c122863d42899c6d5087a44ca6cac61d08ea36529a1d3430ff14f7673988150eb6185a8ccd10b23314d1607587faa0371ff43fc8575091e40b46a6901aa1c716248714c97992e11243fb4c97992e201a8c8c80317ce2fac8c88f4f1d724d147405269a4d2200264bcc97087a1fd2886ce47221a4f729abcef106024d5c7425269848249a264bc7fb01f6325a7f5c1031fd5325e64b94ab089e114472487fd227e49ac6c4949f0ff5325e3fc80eb0ff552ae22784511c921ff4a5588010f7a325c64c93ad25064b24aa7950f0ff6113c2288e49227e3b6c935880329562004030931b066e0d1c02784490fae077497b90451002018498d833d066e013c0ee94f905fa0be42df90171d223fdc7fa826d241e090c6ee50458b7e4114991554faa9e1fea991cca71fee4cdc907941c9bbb4b0c05c921d1bba41b2964c451087a113c22487d70ffa13dc91b94ff0f3a48b425092c9091a154c2ab932322264e04292554f81d61fe26cec31b1b3952ae22794ab0ff94c36852930caa9b46049a69156a9571144a55519584ce4652757c02d1d5d552ea7c87d919b1552607b87faa2db178c0d386c49bc31f5c6f054f588921f5ca7a51dd900207748ee4d5b96fa370a800d00110114fb636a83c50c05390e0f78e42a90b3ed44428f9ea78f4f1c4044ffb96d220048528ffaa7633dc45968b1924162ce45a793b116fa52145908b3528064fb43ec83930ffd4b2e401879d0dea33a46c0889f259542de37b90b71ab645b268dcd1b0c19551e3fe8409279955163fa83c51c11439626f858b21c949b66048c0b0e8e49b49df87f92a8745f43fd528fa9f24a3aaa0c80903de0e2c812553f8212041c7d3553d81d61fea953d2a726162022900d201100d38be73194f9052e0d529b3ce5d08064d9c717553b9eda201a997c80503064cba7e3c6dd25ad33466688fc6aa731e74a2955378b5a404434d8247100154d62d38d7ca91f03ac4034d719ae2523c73953bb97ca2fac8f387d9277552b63fa84051cd94ae63ff843d25714b4696894ac9b8f1fd421e8dc6a95718eca5555339012395c45c948aaa6306c46e5552f8ffe3aa4973922caa5b4eb4784552ba63e4fcc7108800aa531fe467e8cf90ea60ef486b54098fee09e4a0493d89e5f1ff42c08f2eaa4f202431a92dea0030a5c80054e5a4f25392a92c1531b393caea769404a6bf4d7c795552387164a743614e639e3a21b4731507d8fee0b441698e3304f2367c911907c9c7b432471e5521861a0c4c4094ed78daa3b5a6d6d0410dd64f3a96dc31725b606141654e2b9e2a1e748144c9599363254404829f1c55454640194a12936454498e52158b8248529b0d3611b595466a8c8b90a0f3343c6dd528383ba))) (q (q (ReplayFast.packedGroup 6 0x1c8c39295512a92338ca4d86f9271a201c87990ef0dea202439386f7116a411c3728dbb20f2185c68990ad071a4a743ff86bd1f424ab426f86690b1a143c2bc8d991ae154f690190410c1a343c856838d253a1ffc26f8f6ca15b434497791171de242b43ff50f3a1e6445c3fd50f3aaa243cc3ff880709be1fec28f90e8a937201c17a87fb29362004aa888070dea202437c86f7208e0dc40ee92b3204a3d6478a80f70ffe54f4694926126361fe2a9ec7fd1eb21ffc9358d53291e1fe2a4dd551100e1bd440486f90dee411ca4d81a9034a54f41b893c705ea201a9e3d3c70ffe49ac69987f9291e1fea699c7ff0ffa137c3fe87ad0ffe3c0c6a9553d8dea2024403949b035238a49f987faa1e7201c37c86f724d645043fd549b8bc65524aa888070dea2024367949b06e20774879914b2a7a1fe2a4dc5e3293543ce75386f510121be482390ef1b4a34bc35f86c5253a43cc1009024a937526c87786cf22961fe4a4787faa93743d43fe4ce399c6526c6718801100e34cc0d086cf0356178c90086f51012452c3fc90ff19c6200469985e3100e0684aa486cf22961fe467c85b12aa21be43189483100218c438280ef27461ffc3359294a907520c6888ce10cd63b043fe50ffa7e243faa4dd0ef21ea1ff2699cce3100234cc4038315208e526c3fc8dbf208e201c18a8d3301fe04047e68ef129361fe437a880906e238a4a644dbf8ffe4c7c3fd4ce399c61bd469990472565338e3fe8ce31b7e554437a88091d4e4804966841d21de360c40386f7208e1fe4a9b84950ea61ffc6de81ab030607a497891511ffd36fea4787fa9aa71ffc24a857521f23e7c2878f3099c7338c38287071eb2554437a88091d4e4804966841d21de360c40386f90dee354c2f181ab034236f46df87fd0ffe0ef436686d30f4a498c2ba926b21f217f43ea8f9f1ad63de26a9d5510dea20247539201259a10748778d33100e0c5437b90472936354c88b87fa9aa71ff4a9b87fe9ad735ac6a98814a2673b6c89953f186e2061c9f84d339a6643bc37b86f51012201c1c687ff219a1fec0758806a19b54dc3fe4d33aaa234cc37b86f92a921bd44048807071a1ffc935929d1d4e3e44820867d06e2061c82e90f50ff94b361b8827f030e4172995c80906e2201ca4f949b03e649843fc52018fee48043ff88070ffa530c3fd5201a22e1feaaa4c8070dea55249008e550ffd480640386f70ffa1fec9009549100e06c43fd8d85293d480687780eb2a6f1fe43a99536aa93552497787faaa935524aa88ea70dea202490082bb057a107420d81ef26561fda900c7f90dea20240f788070dea20241c59047294e3f34aa895491a5234c46c283712a8249843fe8f15055e1ffc24a91512401552640386f510120e2c8239549062e1feaaa4d49b2a91532637a8809208e40949e387fd1e2a0abca6492cca2a33a4498e5549aa921ffc3fe87f9092a43bc2ba9528aa93445c3fd5261a04a1ff478a849524c13d06903857b1e81532674894c8a3633c5498e4fc39f861fe29fdc809071a3562aa8c8070dea2024aa893fb071a1ffc3fd86f70df21fdc8d8929d0ffa03ac7b687f9242647aaaa8d3fb0fee554440386f510121c9c39186f90dee411c8d8954906e245449fd87f72a921bdc37c90cd23621bac2f18dd9254e1b3c3624dd98bc61bd440487230e4a4fec3fb95490dee1be48d886eb100e1c9c3908e9f1eb21ff46ec90ef20620f343ff860d22d647428a8d49b1f9a1fe477891511d3e40947ac87fd1e2a0abc6ec849521de4c746c190311d224b2486591d10ffd45460f981f5293e1feaaa4c8072a924fec37a9047101220040ee8371204a3c543fe91c325663d643fb90cd0dd6554440387250e4e1c8c39091d10ff6516c8a885e322d63a8c30683cd21de38fc78a8575092a1d4c712931d1a5a17947794e3f81d61fe2aa4d5490ffd45464039151293d43368668e3f10024fec3fb9551100e1bd440487270e46411c3fe87ad23a23b7437a93fb0fee1c9c39187fd23a2201c8238e309dbb3f343fd80fb26f64ecc71e82af22a143363ff9549100d45468a88e91219938fe9fd87f72aa2201c37a88090e4e1c8c82381e50ffa474471f910b29361fe440390470dea1c8c39393fb0fee1ff440481e523a2125476e92812aa2529c3fd80fb1c7a4c7474892889c6306cc0d888090716432471853fba7f63a4c3ff5201900e4a249004e93900e03dc3fd5031a23e1feaa92c2812a4932566d28f98a7f74fec3fd86f51012201c64a86f50dee1be4403880924d64a743fd87fd09be3db264acc951d3e07d4a4f4cd1900e202464a8e9f03ea527aa9bc3bd215937960198de4a397472c8984fd399723e9a9fdd3fb21de1be43918f590e4e3f4c29287fb0dee49ac40387fd01d63db43fc8551092a54a2910c5b10d9e18029fdc7fd0e463d643938fd30a521bdc37c926b100e4feca2088011b0a1fec7ac8807293e1bd440481dd06e236143fd88070e4a1c8445a81850bae3cd49108f970c26185c82086e504765414a9b87f919a244c2910c8072436175c0c286f5101207741b886f70df249ac39288b52512372c74892211e6a1d4c24a8e45263a44c427e9537252240c2910c0eb0ff133463a98495078634646684fd38ffa201c37b8fd30dea2024403900f21921ff4095812d06e63d6437b86f924d6) (ReplayFast.packedGroup 6 0xf146a4953d10062f9c147835f1d6e4e0c74d91c32a26483c70d880517ee16246898b1924163a9407d80f510923f4c5968f7125ae53743fb87f904f24f8ca8e90bf29423b32a6ed4dd174a40ba7e9c7f704fe4bcc0308fd2a05f2da49c2909d205d3b366a38ecca05f2004759908106be07745b4902f25822dc489b940324f22cd49678b21173a50dc5c4816d16fa087c80554dda77a3ac4202847529b94b5e8928d1925ae3bc49a18e912681344e85581b91f8d54f6a9e87f89cc310f47b688069a2f1e74754944caa3b54749e7821d1d193e9e109821d1f4d525e368840b25f21fe421e949708ca5372a4bc807087a525c3fb843d0da2345c97c87f91bf615dc787911b078a34fc6cf807b1cc21f643e785591a2610f43fc911b0fee37ec1e28d3f1b3e01ec403807529321b4420594dd1aaa15dc07a8cab2035344ea9e88029cc315dc20583c51cc210f468992852929525e40487d71ed954f624a90eaa0371fe473d901b262611d48ab528589664a12689c5771a260eec73094949b8f4a9c36486c50fae07bc4044d3f8da210f42bb8d3f1b8d345e68b8d151a89538e24a94e2aa3b024ca8e519990120dc414b9024a5f303ac4034dbb90121bd47c74ce3900205d41af8ff09b0720247c78fad0ca242f2730c6d5087a37ec7878e6108be11943fb80bd00f2367a6a4c6d5087a37ec7878e5d1cc2117c047809508ca367a9cfcf51273d3f1e400817506be4062965cd051a12343496551f9988a325c62150178fee016c05a8eac9d8b1ff426f853b20593abe9c385d70d7932866508c9f0fee38cc03d8eae9e83175485c51df8c8e477a67dccfb19fa3d028d0c63b0f2534fe05e8d3ea9cb4ca467a8479277949ee93d91d4a73f2fe483b939f17123acca725111971253968408b9d25824b3ca72527197ca4c36852930d173e37bc9dbd08929c93d2e82382891e95402e7f891851fea1fd472e86e10aee402a7a9cb191ea6400c9db920ca74b4e944044d1d9f5a404c89394e0a09b413468e4d53aa26294ca764d458aee3512747c35f276548fe6be92930b8248fa8a2d14510053c060ee828f1e023a3a680c7f71bf63792666cccd1009390e7218d010fea0d7c40087fd066e3c547eb8805052e0dc43fd8eed03de36246e987f91aa639c42db927101be13948c3949f2222468407b94b70ffe362c7628d809aa7390c1af8d530ff620042d2863b0baa405c3c180f706be200478a87ff1d8a374c3fc91871c8e1b3c8aa4e439fae201414b87fb062e462c1b88eed1aa653e472191f91f8e1fd46a48131196e32e43ff94f52a9147e6a7c8fd7100a390c7ac87fb1aa647e46c187fb19c6201414b87fb062e462c0f7880104ce46f4a7c8e431b1236ec13394f9100a390c3fd81ef1b1207fc97c8d8b1d2253e44028e431eb20a5c3fd831723160dc477681ef0baa36240d991991b7a1ff43ff85752a7a32dc65c932b2a9252742c594970ede1df43bf912b1d8a43cc80b52f9a1f61fdca4f813119721ffc3fe92f91da936ee8f68cb5293d360e3fa8d83026232dc65a8cb91b761ff43ff85771d2220044028297062e462c1b881ef0baa53e483c8dcf239a093c0fd915525ae53ec81a861b0c96405c3b88ec51f05373e8f9843d21d237ec2c58dcea0f30f14a6286d50bf136ee6e987f89b071fec6c4949ea3f31fec0f78d8923f2336ca4f51f99fae20143fd8d891aa61754a7c8e430fea47e47eb88050ff63624a7c8e4303de094c80c8cb5293d47e607587f923f21b546c14d499b12527a7e3c5a50baa3624a4f8fc70dba3d6409887ff0ffa15dc3cf840b1f0a35248ab80eb0ff13b563eb8ed4a1e716dc6c055498fee09e4a0e553da93e1fea671d48f0ff1360ea7c88050ff60c5c14b87f9298a1fd41e285fb1b0604c43ff87fd1b4e351ca568e469b07527c3fd51f98b021ff2661ccc325853b166e987f90ffa123c2ba853529f9340667e8d011a063c541af8ec523f1354e9c387fa9d9b551476651df8daa477aa4bc7770ef6525a7ebc7fb1fae325c3eb84f71eda1ff27ebc7fb01ee1ffa986d30d1ff53f764028fdd10d63f5aa90c0df26e7077c9b94f13900e3c4ca904d118dae099436255399e2a54e285cc5a721714cae07e87faa92746e47a691e7280a524c5488a6f01d2280c70850ad98121d146054d31a13a4edc6e4cdc9166934be82a9390a76b18ec9538e9e99631ff42448cb125cd52c6824849510060d7c9c950eb8ff21d4c87550438fee02dc8214d39839e35fa69acd351a7252c2706ce0d276a286482c539f96ce20045fc939e9a531ff47bf93769e3b3c543ce8f1ca7a3360486e93d0997f1bd465f8808a93736a495d93eaa3cf4dfc6e88e02a7d74bfc9f591e699374fdc6e89054a187430c6bf8119268548c63fb814f246152363fe8a511efe52328adc75322b555463fe91178ff6445c3fd95511936526c37a9047100e0c5c6948d2f1a62361440490ad253a4caa856cf6d100d445e88b87fe99371fec64d90ef2936554437a86f7208e42b440386f90dea202437b838d253a1ffc93584df1ed942b64038809293e4bbc88b90ad0ff21ffc68884df06e207d48128f151aa5326e877949b100e1bd440486f90dee411c3fd8c9b24d634443ff838d2159326e64d8c9921de360c37c8ce3271a526caa88ea7100e1bd440487250e421bdc823953d0e42)) (q (ReplayFast.packedGroup 6 0x3d643d686311a421fd43fb88071f423dd4a254d218ea6175c36785b11a4244a48d48f369f434c7424a8575165a25f483289930fea543c8f38d792a2638548388e2b1c3641cc7bf8a670fee30644038b7d1f42280c687880116d23acc0ee8e9d1a1e20040ee8eb316d2299c3fa87f72372264c4be90652a1e479c7d08a031c2229bc5be931d165a35e4a898e1520e238ac70d90731efe30644038f75174a3d144028a511fae415462294331ee24bf4a389489213a41fc5c48b9d259e36a46ad93e1280651ac59a8a9128c53a7658c87531ee254a490593851f8a522484e8de9143241fc5c483d328be2e7478f8b21166a500c6e18b711bde36a474e8b7d10023acc596899312fa1fd4832950f23ce35e4a898e1b16324e1470a907120e6482c7b8948920fe2da484e8b89173a1fdca2f8b21166a500c6e18def1b52503274ec805287e51346228d5b28b22e941af807b04f2099c87d926927b206cc8c68e9c99d350fca26540d8ea620040ee84950aea30644038f59281a201c7ac87d71ada422c86c844f1ed95036622919923863c545f28cc1222649e45fc940c9e8b12542ba87f7100e38ac7ac87f51e1e4fcc679921b265651f493f8dfb2086367c05a8e3301b6430c8fa4d0fa63a12542ba8e2b1eb2343c3fa87f71f424c744038e2b1eb23dd47a288070fee1fd47ba8ba50f5a46e44c9897d20ca543c8f38fa1140638445be931d092a15d45968d792a2638548388e2b1c3641cc7bf8a6718323d6409f947d1522515c97e947114a23e14781902d235241542888f07272233a4a448b231ea22cd4a228b89210a3dec9678da90ea63f148f18ef5290643027a2c80521a63d12687c5d70d9e16c49a991549e8b50fc93587ad092a15d47c28f451e0640b49c68d7d0a72343c1e590d728c243743a587510b5e16ec7748daf0faa45248e58695202143066228b7d17f244d486092bb17ca2e648e190b299d318ec3eb926329fd3e860758806a63b201c07587f89d3b25f43fa87f72372264c74e880103ca099c5b48b2d1eea3acc87d8b1929b606c47fd8dbd14a237bc5488da926ca416c6ff52758da649d26adcc451002356c95d92ff263a4d9274eca5120a14c768e193ba9e3b35ec65a92f4aa3f35e4a8f8e1aa8f33a9496b9081258251e2a59c4030a1543d6287850a9e2f4fe450c8e169a2b201c68a8d191cea1fe42ba932b1e2d519e6fd947c992703ec6494d639a32345478b549d8fae5272715ce2b100d45de87791769c5738ac6b1880521a6519c87a80eb0ff254dca5954679ac638ac402946703ba3a6c95480eb0ff138ae07587f90aea1d4c24a8fc52a5238ac4008d63100a07741ba928f1e3a4c742d391eb1d3a411c7d04e9d86ea1d4c74e908b19d13e8678e8fa09c5720046b188050fea03ac3fc85750ea61254a1f8fc52a5207747159047051e43943fb94f701f63c22715c4df1c564be40ee942f1f4a330678a931d2352444c66050f194ce4fdc50c8e169b9f4a4c6e750e5a1ca137c2c590f09ac7201c6b1953909be03ac3fc8575092a54a42eb93b5268e182c66891db0fae490c227940121f248d4a7f5539900e358c2eb880103ba54e492c84df1d3e03ac3fc85750ea612548458d9b1f8a54a48d494fd1f42360485e85390a6616b47728fb10e823ba26f0c5d72172378492f523fa27e48fa6f0c6ff1bc1554e2279552a78f41949bf8a191441497e26f879d0fae497a6b1d48f0ff212542ba95290ea63f144038d63278e16c43d68297062e137c1b881ef269638bc87a90bd1dfe390c15691a9230e35f49e890ff25cd520eaa89176a1ff3684734545f92fa1fd48dc8a6728bd480672390109a674fe450c8e16a78f358c4038297291e1fe42ba8753092a54a49a5925929e639aa695d187279a46a432c8f369ac7200492c8801100e0a5c9a581e52a72137ca4787f91ac615d424a8d6d0efa1bf437f95291afa34ac7b64d638ff215d43a984951f8a40546b18d50a4c349ac7b64d71900e07946d894c30fed36c60d68db09f4340546b18d50a60f341468693069f07169490354fba1d2201a933d2670fed47368298b22a0f310f483c509ba8a2426a6e7d2e91af941e626f949721d2201a765cecb1a513d5699580eb2a7943c640190f11fb23d5478e4cc38fee200402b804d19863a32879c7c1220d538e2bb94e2a25719148764efd8f9e1f5436a843d1df94c262bb930929c743e4a715285a54e4e0a80dc49f0a614d067088dd127f137766ee9390a0170a3c8558cab034a06a40fa90caa89b39943ce944caa5b03eca96523789da1f5c91b549ba59e526aa4bc4df292d40be6c7811909b540862899020a3bf10f43eb91de9abb4e14a388ecf16313efe7df8f151ab9535697b8141200936e66dc94d49d9b2944a764f9d8a2640b2a8cd5191f3952866cc8814aa3b05d41af9182a7c72004137804f1f8d53769fc9456a5af2c846985021851651dc8104d498fae534aa8cc4cd2a3151ae40390ab28d63a6a7e2cd191a2a3f12730c37105164092698d3231a613f2e87785a71f95351636e8d44a4f7423493d4ddd94a24fdaa4bc5d7292d48364008b6924194be6732944ca92f525c40487d7087a3db440354978b1630644039497100207745b492f91406383c3fc843d143237ec2bb8f0f1326380c6ee8e610fb21f543e785590aba1f5c5488c450daa) (ReplayFast.packedGroup 6 0x302c5cc873f05d6492aa05cb7d16e242d4a05536f96fa2e2484192c116ce4dbc4004e538fee394c0168fa69a1b15d46828d0d1f5d358e97e8e1b1ac551ce93c94db28e544ee89d927a9c372cb4a388e1aaa931fdc03d9548a81b37ec821508ba722489a9cfcb23273d489e5918b35244d358e7529142a97315bca5c515d83b209e48ae5105a09e536a8d6c80103b209048d69104a8574c74a15880701d64cac3fc85751ac6202431d80f709da1f5c328949d24c6422aa15d31d1f55456e3a9880522b639ac16a828924dd3eae40388090f3a13b43eb8f6d1f5640dc37f926aa46f20144048fad21b6449c66f4fd790121e7427687d70c8e1efc7d652db901219347bb4f81a2fe468a70dcf712139422e6f483d31e3e422c86c8d6ca2ef36c44004dbb90121ef46dd542d97ca2df4759942c9f231f5c7548f909e071eb42ba84951e06444c8bb54bba976383298ed31d2986201a715cf7f14ce4fe4537943314a24fda98ec7f5263a4f4c715931d0252264c4be87f520ca543c8f38d7914a253b470d8a911e56296c3fb91b91e1e2cb4a478a0323c234a497e8f81100a4b6c4008b691d4a3f5c91b942b1f023c3c3fa8e2b263a25f483289932a1e479c6bc81291522294479594ed1c36523c96d8fd710021fe424a812b025a1fdc4038f5901f638dca96826f21923884867928102d23f3c10d8feea8572c647b88b2125ae2cd4a018b71188a30644039267282608945d2938328553f5e5b48801100a1fe442687f7100e2df4933941303ba3acc5d2944d1fae5192a26c80103ba1254095812d1eb203ec71b952d04de4324867928102d208447e78feea5b73e044028e2b263a3d64094948f0ff212542ba8f03205a434c87c851329093e06a4787f9092a15d498e8e2b025604a44038f59052e369ca42900f1f02523c3d68e2b263a04b4403949f201e03843fc8495109a4eac96d95510e6e456a7c0c8011c424a042898f30a8cb30644038c451d6e519298ece2b1e1e4c747c0944d01d6201aa26c7f90aea12543a995291f8a37a41e98f1f289a286440387f9263e20042ba84952a521d4c5018f59281a35c440387d724be1bfc37e926b1ed935c66b89551287e48fc3e09293089e10749748df91b02470c6ed4d718fea1fe42ba8807263e20046b88ba5052e47c450187f71326517c4be90652a1e479c6bc95131c362c64590932316d24b5c70a907120e6482c7528f7f14ce46e460c8f59238a2fe46228b6910022c640d58dbd14a22a4482a9391289e2dc45c58f73210a4b3c6d4913525763fec6ea926d1a2a3d4a8e2d1c5223e4344a3e8dfb1c421fdc13f8f69238646649e78ced06ba32dc82594431bea0c2aa06c7f5100e4c7c4008d71174a2c644c9897d20ca543c8f38d792a26386c5b487f728be4b5c70a907120e6482c7528b7d1d6641fc5c48b9d259e36a4403931f281951364028a671efe280c40387f9263e25f483289930fea543c8f38d792a2638548388e1b20e62c649058b691d4a1fdca2f8b2125ae15d424a9529287e51349f088010ea63d6407a80fb28fa38846fd827f1fa64f3c6608cb7045e535c81253e1988a20043fa87f72372264c60c880712fa2df40ee8eb3171236c48408b9d174a4b3c6d48d5b27c2513c97591f11a5d34568e18be49a5f36f45488a511a5d3e06403931d12fa41944c987f52a1e479c6bc95131c2a41c47158e1b20e63dfc53387f7237230647ac8f81034203ec68a940f1cea4fcc8558e3b10022da43fc8a031c422f945d28a5104de15d424a8e1123c24154a1992fd1d4a447c548939114322c8c6988f45241a39d43fc85750fea503c400826f0fee201c07d93f31c4206847158f591e1e0a5c7208de328fa527c93f81c1060a06fc6fd8cb7196a388c7f28fef279e406466780bb19e20a14789520d900a2fdc77b9237188a4834a019327195a408c3a98cc129d23e827a2cbe50ff230645be8f451d66201483f92c117122e7496793e1188a47e468b4fa1a3ba05bc8c6531d9c563d643fa931d0aea12547d086e51a4220043a985d71d5a2014a1f85c30f82491493590b92a523f149498d7d03ba485c20e9555252237e41238e5d1ac23fcc74691b0a17303ac4034ead9a422da45968e2b132625f43fa90652a1e479c6bc95131c363cdc58c93851ee2427470a907120e6482ca44931d0ea620047d084950aea3dfc53387f71832201c7ac948f140654a47e28de907a6517c78f8b21166a500c5b88b8b210a3ab42eb88070fae497c85c86ff24d63db2756cead174a1fd413381e5188a1fdc8dc899312fa470c87d919917ca39545288f1519822a4482a911317f2343a756cb69165a264c4be87f520ca543c8f38d792a26386c58c93851ee2427470a907120e6482ca4487f728be2c8459a940316e22e2c84288011ee64b3c6d4940c9d3b03dc4034d0fa722478ca6d930c9e6f34847d0931d092a15d471588071e6e343c3fa8d211002201c07d8fa1263a15d47158f591e1e4fcca3e8e211bf60c5c14b880104de1fdc1b88e9d196e32e465a93cf1d5a410c1158215050202d49b6927301b60d746db82ca9d3b03ec90d94411af5343e40292370f82170ca1f87f5100209bc7ac81dd1a1e1d4c2eb9529248a3f14660926b1afa107494895551cba091c9394d0f9002077475b821f19c53cde07588069a433e8498e85751c56))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4abc5be8f711efe299c7078e1520de382c6bc9513280a482c5969385291246d45b3909d1712420c3fb925f09be498c60c85d70d9e46e45fb8c4514a2339c4be8dd517ce1d4c8918f029c3b2e9482a93fd17ce25f470894571c322c84a228c0918164abc960873d05d242d49df92cf209e4faca6d8e1ca36b1fdc13c925f00f64f6440481ef1bb6201426f8807263e498c60c89932966280c50c94512552526414785d71ee22a4458c8f7f14ce383c70a906f1c16380c6bc9513280a482c596938529121b3c8dc8bf7188a2df4759942f236a41fca8d8a5116424abc85a8ce712fa326c9c894db22c637bc6d493eb1bfe415c656934d27be3c0ca0a4ce7a132137c402857520f2102c21e8ce7253e0f142c68e7b262635dc99f549995222c647bf8a672966280c7078e1520de382c4c98e031af2544ca02920b29322da47528b7d10023acc83f8809100e0e2c5d2949b17ca4b045fb880510063bdc8468c45183247546088c0124f24b3c5ce8b8925ae515c5288a5aa9372a4458c8f7f14ce52cc5018e0f1c2a41bc70589931c0635e4a899405241652645b48ea516fa2004759907f1012077494e880707164c246ed8ba507060e1c5fb8805188a497c1af9269183251eca4d925f1012376c403838707060e2ca4c880106be07749348b192966280ca3d8805253a30645488f7f14ce383c70a906f1c16264c7018d792a2650149058b691d4a2df4759907f26122e943fb8bf7188a09fc81c945716424b5c5c48b9d259e36a49f592bb1b86513c5488f7f27224c2452893f6a9374fe48758b2d16424e149578dc3216a526aa3dc5d7100207745158cad20464efc8c690df23ba186c029926528f540e640081dd06be49a43fb91b913264fe49a08cad20464634a67903927b152666ed8809253a137c403838b24c62e945488b191efe299ca598a031c1e38548378e0b1326380c6bc9513280a482c92f87f723722fdc4028c45263e4aa482a8b2d17ce3dc42eb9385183252249fe897d1c22515ca2293b125823024605873d05d24efc6ed880509be202494e88070716498c98f8c1916322a44a598a031c1e264c7018d792a26501459693850bae41545f39099261228645d28f7f14ce38548378e0b2416497c3fb91b917ee31145be93f921d62c849d892af1812302ca1c90b50e764b3c9f592bb22c6536c829897d20f210f4a4c929f267d4ff621e93fd25d23e62a59c0eb100d472e26f8575092a1d4c3d6943f21a6448c8a592211afa472ca59532992fa41e41e28d4526524cfa943cb21255d49562c59254a0ab50fc8698dd69bb7201c07587f8a613264c50c9450a6fb2024885937c9a9b2c8495d92af1b854e6e40481dd01f654b49cd81a5219541b6140906ca4eb1f3c93a4f2fa53a0e2c2eb8f5aa21b20240ee8eb6a76f2c8c83b504f94a2413a83bcf71255e2df4a449077216a2e249679083276d4136864928ea1d729447654cfb8b1a39caa63c8030ea612cc25a91b29bfb28646fe5403900a4b047d38f71280536761bc8d9ca23b4efc6fe4ed3988a20045b48eb31a02444292fc80724be13b46a487f4a4bf137c404925f100e3b4c3ec8805223a1fd42bb94c727e603ec07580fd1c52466478a8cfb1002470ca5890eb100533ee3fa85770da2102c67d8fb329624132a63c8090fea531c73694ad0daa0f142eb880107fe07748e1919910063c548868f2f1a9a4c22769c4df0fea201c21e8ed2a23b201c07587f8a4bf201c92f88090fea13b46a4525f9522497c50c911d1bb641543fa90791cda1fd41ff8405100610f4943875321ee3bf48778d0309d212cc7ec91591a46538a7e5cddf19f647aa77ec803092a1fd421e875321ee3bf47e58d7c9b8b35f487c8dc4a1db43dc8768d7ca0ab25ec8328a21297641543fa929d20f207749c1943f2a6a4f2c7368e5d1a254e0e4bd90651af24a743eb880703ba4e0ca899405241e470c5fb8eb3188a1f3c3ea8b2d0fea10f45be8be7261e1f5c94e91c317ee201c0ee8eb706de449c1478e4d09be4e0ca178eb30bae1fd421e9079183231143e787d5165a2df435893871c962c64310861d0c36531c73694ad250e3dc490593851df236045b48e5d07fe522484e8d8f1bf2441c83f8b891d4e118c6fd8d5528161fdc7fe940304f2109459a8fa91be22c848f9847d2a36098c0619486a61f2e947368e5d081610145b48c190fea4a1c7b88d1329ca41ec58c930ea0ab531c4004c95a5724e1c2598c94a38b143c80e4ddb900e1fd421e84df1da54ba631c9192a23b201c07587f89a0329447654ddd9bfe428c6ee94daa4bf1fd421e925f1a0220243eb84ed1d52498c40487d709da1fd473f83ff1cd934066808803100e1fd42bb8f54aa6b1fd421e8e6d0daa43dc1ff95352239340668087d725d1340692f8807263e200497581dd0fea10f426f92e9253a3a6ca4f90e9298632dc65c8d009bcb37943fb52e989be201c3fa843d1ed9497e40380eb0ff142d65be90b49ae30abc1549024a16b42d46e48b88a88b2df4841907f17123acc5b392d69c0b381464d4dc9a0ee3724a225325935211ec4d34dd596fa42d48448dd522c637bc9f58f712649444697e8e1b1d4a444293dcecb23c337448f0513b97ca200c9ed913a9b5f36bc22893e49f5f41046d6803124053e9e5fb8b7d16e242d45c292cf24f24d9489b92bb1812) (ReplayFast.packedGroup 6 0x489c9c890f127da25f27c4c80116ce325482a8ea512fa2f9ca6f934128ae386c9b792272722294464d53b79bb6387440388092962497c8dc84df1efe2fdc4028575188a2a445288ec5205a326c8158537272249f49db528b851e4c7c0d088012516527c0ee93e29b8f4f8ca4f4e1d9c3a530c40352139bb6201c4048375221a2004909828f0aea175c22486cf0dd6371c26f94771f121f543e78f23100e20241ba910d10021b3c147857526fa1ad486891731de20c04a778da725353c8e9d393e509124b4c81686551e4645527c4c44924263e242598ec89c3b387440494b306ea2c644028ddb24be2a445be87f713264f4c8228e1528ca264c82284df236a479c50c8a20a36b2df4403880929660dd470e910d16ce497c9e98f71165a2a4458c8993208a3854528906720e2382c83d8ea529da50149c2909d1712420c52d88010d9e175c4028ddb188a46d45f38ce7110a3064aa08ba525823e9c9578b2124be2024403828f06ea443440086cf0bae1fdc032814f1bb615d45488d0d14324c446e38dad236e4dda988c99328ee3e14aa6912f21d65144a6f8a0312fa102c9884ce79bb6201470e94b324be20244038375221a200436793d30bae46d45f38b7d16ce3dc45968a911632264c8228e1514a2419c8388e0b20f63a94a769405270a42745c4908314b6311460c9541174a4b047d392af16421b3c2eb8a510fee46e44c98a911efe339c50c897d29be49eaa32d2a910022da475981dd232a29445d2906720e2382ca32940529da479c50c8a20a6ef03d4714527ba4f64ddaaa0c809051e1fdc032814f06ea07bc9be954104f23934868835b1b3a0be4a1e4e1d9bb6202440392551c3a3dc45968809100e0e2c5d28b1917ee20146ed8c4515222df44c990451c2a52eca8788011d662df45b48e1d1ee22cb45488b191326411470a880729662024528906720e2382c83d8ea520fe376c402929d07164a3c60c925f070e38645d28bf7188a286451091e714b6547c9c2909d17122e749678da927d64aec6e192af16423404a2880eb140552ee4018be525523bdc4008b6918323acc528906720e2382c83d8ea520fe4b0484691d51822300493c92cf173a2e2484e9385280a53b48f38a191441543e26f8993208a497c6ed8809253a201c1c58e1d0bae498c9fe897d2a1e52ec6bc8f71165a52f483d8805183252cc3fb91b9174a2c645fb8c451522415450c8be729be4d049819405270a522485d8b67213a4dbc9578b211a5243ac52891e0a177376c404929d100e0e2c9318065029e175c2ba925f251e42ec032814f0bae15d440385130a3e40b481984891b5d42ee85d8dab089e12cc6d7cd7d1b5e36246d691b72099387640488072966376c92f93d324ab137c92a54b3a9665266a618806a9672a4458c8f7f14ce52cc5018e0f1c2a41bc7058c4516fa264c7018d792a26501490594991c3a20045b48eb31d4a41fc9b2945926ca264ca598a0324be52643fb8e1d10022a4458c8f7f14ce383c70a906f1c16380c6bc9513280a482c5b48ea51012077462288071b622e9460c942d25ae515c5288a5aa8b32cb49c28c1928b2515c5288a5aa6cb264ca598a031bb6497ca4c8e1d10022864a288a9116323dfc5338e0f1c2a41bc7058e031af2544ca02920b16d23a945be8eb320fe20246228807221a0dbc9b288091c3a20040ee925f06be49a44039499221a0dbc4c994b31406376c3fb8a1928a22a4458c8f7f14ce383c70a906f1c16380c6bc9513280a482c5b48ea516fa3acc83f827f1b6240e45d2945716424b5c5c48b9d259e36a460c8d5b289e29449c891cb27ed4d965968f71270a42745c48b9d1c324fe48758b21255e370c6f78da9183237749b24e19900207741af9269239732b4811947b04e2533a70ec8071bb62014954931f0fee52643678a9116323dfc53394b31406383c70a906f1c16264c7018d7924be46e45fb8c450bae286470e87d50f9e221460c91cb17ce38644038ddb100a4c7c70e87cf255252642eb87f70d9e1f548e58be71832264ca598a03143251447b88a9116323dfc5338e0f1c2a41bc7058e031af2544ca02920b165a4e14a44925f2372137c5fb8575188a2df43588a5114b6515c5909445255e42d48449491226e49e46f7916329b64e449fb8c9b145628b48ec954d12fa13647c584091b2a4c4a70ccba51c3232b49a68f3d29193866a288805100e4c7c2eb8f7116323dfc5338e0f1c2a41bc7058e031af2544ca02920b165a4e14a448bf7188a2df49fc94571c322c84a228c09181650e495792c10e7642d496793652576458ca6d9329209d46d63a9912322963c0aa48c7f704f201ec9ec8c0918164f7c93e82e905d6410c29b95491bf6524270ecddb143220149548807263e52642eb8f7115222c647bf8a672966280c7078e1520de382c4c98e031af2544ca02920b165a4e14a44925f0fee46e426f8bf7188a2df49318c191c3a376c40284df100e4c7c9318c19132652cc5018a1928a24aa4a4c85d71ee22a4458c8f7f14ce383c70a906f1c16380c6bc9513280a482c596938529121fdc367925f23722fdc6228b7d00f609e49ec91b516ce42745c4908314a2339c6ea8a5b12fa32b4811934d28ae326c9e293df1e062c849dc8be7281537566ed8807263e2c645488805132652cc5018a1928a2380c9fc90eb1642)) (q (ReplayFast.packedGroup 6 0x4434954552d90020774137952d27364a0452890cb204e409426f8a0320ce06949b48169289a0d741ac8fcf1e62380c8688fef1b3a53aca768a5b05f6437c6d1918d280a487409d8d931da6381c0489388a6cf40b475d851321f25212803c8071c3a202492f87f71eea2e944c99045100a44344018ef717ca46245fb8c4515222df450c8a2123ce35e4a899405200e20045b48eb326ce2024803880103ba2da45488993208a201c70e925f0fee3dd46ed8a191442479c6bc9513280a137c7bf8a67174a3dbc88691890aea311418e81a1006609fca1687f724920cec64952498fee09fc01981a124923d8ca428dfb279e0184a51542da9d6294452d8c191cea515c50192fd28a23a94a168d3116464e449fb925b26c646329b3cc192222515c5288a5aa00f376c402910d25513dbe6ed8809100e49543fb8f6f00ca053c404837524be387440380fb253a376c8868803092a20142ba84df287e4a2c931880103ba4eb47cd8d8924d635f480385131e62407478a93669f3720248648d7b19a6037478a81370a763cc27b7c993208a2024403838b174a4a74402910d10063bdc6ed8be524be46245fb8575188a2a445be8a671efe4a2c4008b6914323acc51091e71af2544ca028a5114b6515c97e8ea520fe4b048468c1923aa30446009279259e2e745c48d3116464e448458f5512f9398e404880701f6376c7318f6f09be15d46c48f9b209240b428c851320664b127b7c0f51af54a2e24a84df24c615d43d690d3287e49ac8c990f5a206100c87a9032a21b201c07d910d251620241478f6f1c3a201c886928b101204ac8054f6f81ea3dba886c80729864a2c70e880710120a3c92f910d1522264c8228ddb100e3874404925f0fee3dd450c8a2123ce35e4a8994050bae2e947b884df1efe299c94582ff051e46244028575188a2df47db86cf165a41eca178b671d4a41543ea87cf110a306485581b714a2343452d94571c362e2484194cb17ce40a45be8f7124be38748c48809100e0a3c9458fb7165a41eca178b671d4a2a444c990451bb61fdc7ba8a191442479c6bc9513280a03ec82a90ab14a2296ca2b8e1b1712420ca388d0d036e306444287cf0faa2e9426f8f7f14ce0bfc5fb8805188a2f9c9ea9403166a2c8c9c8908b12fa0f146a28df721ee34f419594e526723cfa87bc8071c3a202492f87f71eea41544428ddb14ce28649458a5115223dfc4c990451442479c52d9457051e3edc5968b7d1af2544ca02942f16ce386c5c48ba523123dc483d8ea52106311460c8be728062cd45919391211625f483c90f7204a3c547928ddb2516497c70e88070fee20247ba90ab034a0a3c8128f1515223dfc4c99045143228848f38a5114b6515c7db8b2d16fa35e4a899405285e2d9c70d8b89174a46247b8907b1d4a420c6228c1917ce500c59a8b23272246e424493e51b4a410407a8cab24fe361403093d91afa3c6c2d2918d235625f48785029a80640a459a8f1516463e149c88e47211625f483c840b078a35146fb8e4b1fc2355c29c86e30d5a3ba4713874d0eb61ce4770510d900207741378175221a4f8c67182172666527aa65c5752796532c79b943f21ee3694876508b8fee46e44c994df193541567b8925f1c3a462440488071f6e2cb483d942f16ce3a945488993208a376c3fb8f75143228848f38d792a2650142eb8ba52372137c7bf8a6717ee2014622926320aa4ff45f3897d1832537c9a0945714a2386c64d908b26dd50be4048807051e38749458fb724be175c26f88051bb615d488694b1285e35744429353271652047a394cb1e6e50fc32b90ec9abb2024403828f251650bc7b8925f1c3a46247db8b2d20f62a444c990451bb61fdc7ba8a191442479c6bc9513280a175c5d284df14ce2014931905527fa2f9c4be8c192156537c6ae8ecf276d4e2e1af817504de07743fb82ff051e545c7ae8cc71956013c9c5941b016e00b41098ec2a517201c404929d25163d0c2248f2f10024a3c7ac8f6c9e87137c6ed8809253a201c1c592631e862004945925f1c3a1fdc07d806506ea201482a9377253a0e2c9318575065e43246c48f9b1bae4124259902d0a2652fa9bbd3771df7202494e838b24c6053c2ba8cd31e2a3bec8168ec51f66144c09b8e5d080636ac06e946d22be43e277dc6cf091203d46d28dd71b1216946bd8efb282d3d0e945880710120a3c92f8e1d0fee03ec6ed82ff0aea0774137817529620d7c947904d26663d647a18809100e4a3c7ac90bb0fed3d0e7a1951d1f8e084472e8fcf2826407401693370e1a1c2428b851b1d7d4a2e404880707162e9494e8e1d24be46245fb88051bb631145488a671efe137c92a926314321fdc4c991b9208a28848f38d792a2650147b88c1925162cb483d8f891c3a3dc492f9189100e20246ed8575100a137c1c5929d25162cb483d8c190bae2a4492a8993208a286451091e71af2544ca0287f723723dfc5d28bf7188a2df475981dd04de05d4a58835f27da202470e925f1ee246244038ddb100a137c1c5929d24c64a2c596907b18322a4492a8993208a286451091e71af2544ca0287f72372299c5d28c9520aa25f45f394df2682515ca3893b6a7db2da4a8e8fc7194e3a945288e5d1f9e463483f8a5b203a515c29b8f351c3649f45c49111173a2f9c96787530e1e36a49f592bb1b86) (ReplayFast.packedGroup 6 0x3a949918dc3216a41fc6f7908924f2428c40388011b622e9460c8d5aa147536c8518dff18324eea84ed4991dee201c8cc8f1509be376c2ba8d0d1f0a427440394c31ae1427640187530d9e53ba84cc6cf29dd35c66ed880729320c5c4048371052e3bdc68691991e2a15d426f8f85263e1b3c6b8909917ce2df45968a9116323dfc5338a5120d641bc7058f0720f6470c5b38ea5132641148339513280a4e1484e8b89210631142eb94ef0faa1f3c50c954d0e9a3064510948f28fa479c501858914b65144790945727ee2e74590939121124abca6d91631bde3774a115099a9323bdc6ed880714a234348cc8f150aea137c7c28be716fa376c403931f165a2a4458c8f7f14ce41ac8378e0b1e0e41eca4c8ef723862d9c7528993208a419ca899405270a42745c49083143228848f38a5b28ae2c8495790b5211242643fb86cf24be46e426f8575188a175ca77954d0e9a523c07e947d29a6280ca5c858d12fa427c82b8f2122c637fc6f78f6e9ae335c43a98fcd0bc644ba77bc80710123bdc0f981f5293d3bde54888071012376c92a8993208a4a7450c8a2123ce35e4a89940524be1fdcaa7838b174a3dfc5339499188a2df477b80fb1ff2200c5f2928b10022da4759921b14a2296ca2b92fd1d4a41fc9f88e1b17122e747a88ff917ca2024403838b174a4a2c4008eb316fa2a446ed92551326411494e8a191442479c6bc9513280a3bdc5288a5b28ae2da4a4c87f701f6486c9f88e1b17122e749679279165a553c97e8ea520fe4b047bf8a67188a30649dd92bb1b86489c9c88803222e33cc50c87531fb24efca8291209ea33d445fc88011d662df45b48ba509be10f494f8c1922224adc85692751dd2487a7a8c97d21164e445918f511b8630649f45121a2424fda9f8d3f101ea35ea945cff910062a4440388091bb649544c99045253a286451091e71af2544ca0284df0716553c5d28f7f14ce52642ba8c4524be4c7c9458b2d17f2494c5b38a511bbe3434aa38a5b12fa3c1ca2b908b20f6386c9c88ea516463d4460c8fe8a4a7376c403931f165a3fe4401880907164a74945849517ca497c92a87f71522264c8228a191442479c6bc9513280a137caa78ba51efe299c2ba8c4516fa29446ef8d0d2a8e3b1452d897d1e0e40aca2b908b20f6494ca389391183252249cf4ff9a4be201c4048ef729323fe4403925f293220246ed92550fee3bdc5288a911326411494e8a191442479c6bc9513280a46e426f838b24c6553c5d28f7f14ce0a5c18b8c4516fa4c7c64a897d29be4d04a2b92fd1e022d9c7528e1b1712420c9e1928b23163434845924b27222e745918f5116e22e145cc8c1927d14f0e5be8a91100e20246ed92551326411494e8a191442479c6bc9513280a553c92f87f723723bdc26f838b24c632544be94df2682515c97e8f0116ce3a9498f8e1b1712420c5969471174a3dfc5338c4517ce4b04528908b27222c8c7a890b516e24b3c5c28a1915223dc47b792bb22c62e648bd93c3231a4c6c501909e9ff320049f1921b293d40ee71b903a9e03201ca4c88091bb649543fb84df253a0e2c9318c9505fe497c07d829706e215d490d826f19e605d4a58835f1e023b148158ff90f5a4a2c9e68fcf296e196432b8e849ff33fe472d8cc7004e3c72742d1751bcd3bde77b8e851012201c1c58ba51dee2f9494e8ddb2a9e2a4492a8993208a286451091e71af2544ca028b19241651245b48ea516fa2004759907f258252643fb8cf310061d4c92f91b914ce0dc46229277006609fc122918d0bae03d4a688ec70c4648644be94df2682515c59092d717122e74967927901d6280c829944f1b864aec60c93ba9d0b29445f28809100e0e2c5d2944910023acc5be8b691ee22a446ed92551326411494e8a191442479c6bc9513280a2c645969385213a2e245ce92cf24f2553c9058ea520fe4b046228a5b28ae2c849578dc3257630649dd54499bb6200c3a9849517ca202494e954f1522201c92a8993208a286451091e71af2544ca028b192416497c3fb91b907162e942ba8c45263e4aa436787ad0b622cb45fc94491d0a175c9c2897d0786359ca6f93411c02515c2048b2123c6306483b4ef79bb6526440488071dee4d4c40092550fee44345288ddb0aea202494e8807071630644008eb316fa2da47b88a9124aa264c8228a191442479c6bc9513280a2c645969385213a2e245ce954f24163a9483f8ba5259e36a47bf8a67188a497c52d945716424abc6e192bb25fe474c85490a329b64e448458f5512f94d4e3a9849509be15d42eb935324413bdea4c8809253a376caa78a91100e49544c99045143228848f38d792a26501458c920b0fee0e2c5d28c4516fa2f9c77b8be710124a746ed954f1522201c92a8993208a286451091e71af2544ca028b192416497c3fb91b909be0e2c9318ba51efe299c6228b7d263e2cb42eb8f71270a4ff4a44897d29be4d04a2b8b21288a4abc96090b5259e3dbc95d916329b64e44528908a9def20045b48eb31d4a41fc960910d165a3dc49c2909d17122e749678f6f2576370c9578b2128ae294452d510da7e24baca4f4f6fa4f22fac60c91d6a93352647b78805221a200c77b8ddb092a2f9492f8e1d23122fdc2ba88091522201c5be87f713263dd407d9045174a401c1ba93d3029e3064a968ddb100a))) (q (q (ReplayFast.packedGroup 6 0x4d1c8208fdb25ee4f6427690330aea53846fd947ca917449c1b8948a9a3b40f4a4c879f09da347431d9037207a34743a9849529321e7c2ba86cf0bae46848a591231cd6359c85e84031c0140de81b92d90dfe39f268ec8032342201c3fb827924be01ec9ec903d29321e7c2ba84ed0c7634746fd947ca343438440387f704f2497c03d93d9207a52642ba84ed06e21b3c2eb91a129c237ec6d38fb4a7ff40f42ba94991daa201ca4c94f90fb21e7c81e84ed0c764b649ff90370dfe39f29ffca911326411481e87d9143228848f38d792a265014a4c880729f2497c9ff87f70c764b7c3d991272a962fe43cf934f09da438486d91b92a9e310c98f8b2d062e299c4018be71d16462c77690f501d6201a87aca0321ea1fdc79993e72a9143d65d2950112fa3064708945725fa51c49a386e320ed39f624a857524c639f493590f4a0ef3ef483b8edf23994ffe81e88070fb24ffc3a9949909da53e431d92d9092a1e7c2ba912d2a5242f420193070a1614dc84c53ffa07a52642ba8ed529321f6492f93ff207a201c3ec925f0fee200ca4c94f90f3e15d4276827900f64f646d38fb51bf618ec68e53ffaa0218ec36785d712fa3f6c9ff92f718324f6458c903d100e4c7c7b887d92a9e2cb483d8a911fee280c70789931c0635e4a899405270a522492f87f723723844a2b944517ce2c8495790b5211243844018e8b05122864a4c94f91886299c2768b7d20664e845fc9127211a3bb48ea918d1822414ca398c009fef03ac403503d900e03ac3fc512d81d6201aa54c7d929f236ea870d4990fae4384a4c84ed100a201c64b8f6ca1c3526427690e1100a33fc9318e651cfe113c7b68806a34313b43de879f23421c042ba8c970c76440c92894a91c92100c896903d260e143c7fb912ea06713b43de879f23421c0467f85750c761b3c931926b1c92440ca548403206640f4983850f29de3fde25c850aa1c31fe40758806a02733fc2ba8dbb10061ef427693a124c62004732826f02ea489480990e11cfe3fdc8238f5f089e39749b59049238a440a65dc97d29be4d0276bc5d71dad526640394c3293232ec400880903ba201c6ed85751e5e20243fb929d1f3620244038ef7197620040ee94991b9632a27cdc8031bb612544048ef71976200492f93ad00ca053c0ee880729320dc42ba84df201e3e6c6c493ab287e4982797c4df238646644018f15092a3cc477b88071bb615d4289947c9b97403c86482f51b9532eea4c8ef7100e20246ed8cbb1e5e3d6c81d81f303ea527a81dc8072076200c3d6849510120a5c18b857528ba516c6b28e3701d640b48898da7294e347c9af911721a93cbe65d8ddb100e3bdc4049499052e0dc42ba8f2f274e3594a3b92a9100e202465d8f2f24263bda954c803255212543a985b124de444c8849098a077202407d903b27e638a27adc575253a0e2c7ad85df0bc211248f58da720094e9e0f7863f274d32ee4038cbb01f6526477b8efb10120a5c6ed857509be4d9c4048ea120754d9e401849526ce4fcc7145367a6ce38f281dc809052e5174a2d903b1c7932ee6ed880729323bdc2eb88090d9e0a5c1b885751976201c80788091d42376c77b8efb100e2024a4c82971a1a1fdc92f900f0bae1b3c26f8065029e15d4a2e945b28ee3ebc9018f8504f2391c9a3915528fa19548104ea181ea38a277dc7f71df63bdc032880929320dc46ed85751d420cfc19695031cc612547624ea19bb62024403929d09be498c92f80fb1dee0194a4c829706e215d475084df0aea3c5419795030a763b1480f84891cba100c07a8d7d28da457a750cea11cc6432424a93669df71fdc6ed88071012175c3678ef729320a5c1b885751976201c404900f1df603d47144efb9dee201ca4c8809253a376c807838b09be498c032814f06e215d492f8efb025604b47d793e5096612247ce94bea6cf36249b34cbb90064aa424a87ad19761d4c2d8926f1ace0f0c8848e010812455a77bc8071012526414b8ddb0aea497c5488b7d14ce3dfc26f8ef7213a462495994c3100d4ace3fb899325663a7c5f288031522264c8228ddb100e4274404925f0fee3dd450c8a2123ce35e4a899405174a46e498f8b2d2312137c7bf8a670aea31145be8a511a1a377caa38a5b12fa3c1ca2b908b20f651c49c894891646489c85a8dc9259e2e2493c9083258230649dd80eb2576280c8b1909f255232b49a68bf922754ace7ba80fb208a20045b48ba51d66077490d92b3238652c4679919917ca294450c8f151b6a288479893f12a26479c7b8853b165a5014a1b907b2056386c752918d171241fc5ce92c1259e30646ad80eb244e280c84d4e9f900e202407d8e9f27e638a274fc807213a202492f87f71eea376c77b9499052e175c18b837120da137c2ba91991d3e4d2478a835b27e642ac07e947d195606e40da81bb1bf601d40308cb520864a5c3fb8575081641e41e28d3f26424b4c961904127c94a5e7f280b5252e48747448105022e335a84ec809213a201c0fa81f3293d427684e94c3100d427626f880729323bdc8cc8f151bb615d4404909d1002470c40191a9092a444c58c8e471e6214ec3a98be51d662da45488f7f14ce2944835906f1c163a7c622925f16fa1fdc4c991b919e640ac82285d72432463450c897d278e43c4a6f951f272238ac9058b23289e) (ReplayFast.packedGroup 6 0x353498251439886449c7d686b718322e948a153719f7a20047598b7d16d2526492f87f70fae553c5488993208a286451091e71af2544ca028b1924163a9483f880317ce46e49b88c4329d6410413f827923fe2e9474c8b89258225f45ce94df26824b3ca2b8d4d1edd53ae4018e7f2932497c3fb8fbd10021f5c81e857509da201c07a80fb1eda51f49b992f71bf653aca705371a6e2497c7de903d0fee2004763880721c20c5c83688031cfe38645fc8eb316fa2da4a4c87d72a9e2a444c99045143228848f38d792a26501458c920b1d4a41fc7458be7208209fc13c8e9923fe2e944be8b892582537c5ce908d1c564b3c5909279255e30046e18c1125762fac8c78f571d72384c9fa8c191bd94dc640390e1062e200c1448e7f2316526492f87f71f7a20043eb903d0aea13b49b88f6d28fa4bdca064e7fa07a52643eb84ed24c633fc73288071cfe201ca4c87d709da325c7b64e7f9cfe113c7b64ec7900e5264a7c87d9207a15d487084ed24c63b1c3ce8d831e52411c86d865121f13ca63fb8f291d8e32bc403925f2932438481e8fbd10021f648b0923b29f213b4931879d1b06449ca5480fb062e54846bf8c9f100e5264a7c84ed1d8e1f6481e92630f3a360c8938fbd1002497c8b094a91e521fdc8708389070a09e48dd9467200a436aa33d0e101b640f42ba8807293213b492f94671cd146ee3fb81d9237601ec8ae8e33247a410c6fd9374993f2e943fb87d91e525264763879d207a125440394a91f7a20048b094f909da498c6c18c9f224e3ef4400903d0aea201c8708317293213b492f828923163bb4798853b0a2240aca889102993f2f9460c912717f22a444c99045143228848f38d792a265014aa78c431d662da48708b7d193e328c81180db263647248e38a0322224c24a6e50f98c9e54bc87c851d1f6932be81e849529321e7492f8fbd100215d4815853b29f948ee90d87f722ea48ec6579042aa4346eca908cdea00b1adc7544ec7a4be3ef44008f2904de201c870921b0fee03ec5488993208a40f43ec8a191442479c6bc9513280a553ca4c94f918863acc5b48575062e13b45be880317ce0a2474582ff202629445fc918b14b6515c76387d90fee20040ec807b04f2369c8bf90051f6a1adc6fd91ac9d8f2e9460c9111034209fc0198da701ea527c763920926e6330c70f4f299522264c822903d0fb2286451091e71af2544ca02954f100e5264a7c8c4324be1fdc8dc8fbd10023acc5b490e114ce13b45be8b1924163a9483f8f29174a498c76b879d29521d4c6c18bf9224e3064761818704fe00cc82e92eb00c22f9496094411f2e175c7638623243225f4a6f934128ae2c8496b8b89173a4b3c9f492791b863004801909323aa3044936905301d6280a761d499207a201ca7c8f291dae13b43ec92630f3a360c60c87b90f6652a45d28fbd10023acc5be8b692a9e2a444c99045143228848f38d792a26501458c920b1d4a41fc621925f0fee46e48ff8b89173a4fa46e192af1642515c761843d19753b0e2eb8d9b1d523d949208edf12fa3c5a975c7f7006609fc18b828923163bb471992eb1d853b5e7948ba51f7a20047598b7d16d21f64aa78a911326411450c8a2123ce35e4a8994051632482c752907f100e5264a7c8c4321c2200c5f38e8b25823b5c5fc908d183247546088c0124f24b3c5ce8b8925ae515c5288a5a9d873b0ca4f51ff96322cb47b891fe9daf3ca45d28fbd10023acc5be8b690fb240f4aa78a911326411450c8a2123ce35e4a8994051632482c752907f17ce4b04401949909da498c40394f91886497c3fb91b91efe299c67f8e65183239fc76b897d29be4d04a2b8b2125ae2e245ce92cf24f2475c5f592bb1b86400c9c88a5119353ca681e87d9100e5264a7c87f71f7a20042ba90e109da497c1c4838503b201ec13c93d924c63ca43ce8495295245846c19127237640b440082670fee09e41c28389062e0a24a98918b23e6333407a802d1d865292816d02d208635fc06d82f11cd13ca63fb925f00f609e49ec8fbd1002201c1c2838910ba3acc5be8b690fb2553c5488993208a286451091e71af2544ca028b1924163a9483f949929f2310c870831710062f9c1448e8b18323ca4a4c84ed21c2201c81e8fbd0fb22004a98926329f233fc7328e7f1b0a527a794cbf923163ca4a2b8b2125ae2e245ce9089211a47546088c0124f237bc6e192af0066394476381d31a7139a63fb83171cd245bc6db8f6d1dde527a816cdfb2476521422794c69e53294452d4e51862e0a248c593d90fee061c0198e511d8e3ca40e881cd1afd46b682191ad1afd3ef681e857529323b54a4c87d71f7a526481e88070c76125427692630aea3db4a3e844f29fe14448164fbd900e526427690e124be1fdc7de863b21b64ffc5488993208a40f450c8a2123ce35e4a8994052a9e46e498f8b2d0f3e299c4018be71d16175c8738ba52a0250644be94df2682515c97e947125be40f4403925f0fee526487093ff1f7a13b431d90db1006439c17f948b0aea0c5c7e693f31eda51f40d2927f192e37eca70934720821bac91152df98864b7c9a795330f6630645fc80eb140641da7ded03d21c252642768fbd1a3a498c31d85d7268e3f6c227948b206e1d4ca7f92211d561814a5c924321f140de401925f207a526468e88070c76)) (q (ReplayFast.packedGroup 6 0x1f5c31d9346a5ef538497b8f6ca9c320043fb806529c25424703824500a6088c8b48e8c9caf52642768ce9207a1f5c9318ec7100e53e472b90470512436ca9788030f3a148c6c14e57900e5264a7c84ed19d215d481e87d724c63e4472b879d1b061484a3e4e57a07a3b1c1bd80e123d2200c7888807062e462c66f8e57293213b467485750fae48e49d5925f0fee38cc67b8993208a497ca4c950d24ae479c6bc88071d8e0c5c8f48803231640f4070837b19be1fdc719914f1d162f9c78c93351cae20047598b6929f2310c3eb8ba517f22a445be930b0446381c97b94111bce30645288a1929da296ca028e170daa25f267bccf701ea49fa7c8d4992a1a33a437584491f21385e4c98a91297a385c93d911099ef1fdc032880129c2542467b917f048a014c8b4c27122d1395e403949929f233a43eb84ed24c6395c83e923729ea526291bd1e9293213b481e8ec701c2201c3cf950d0fae53e418b863b246e497c86d880323161fdc7199347a68e3f6c82092f71c0d543681e925f2a1a200466491950fee33a4403949901fa5272664c80729323b1c67487d9199213b480290da9993201ca4c838524be40f4763831706f6332467491e924de4e946dbc7f7029e019403d8db6aa1b33a481e880723d23b1c1bd94990f3e54348238289100612548ad550da93233a4a86849523d240f44038ec706f6499c3cf85752a5253cc8ad4db784f236dc7c6507d892a15d4a79550da3d240f4763880706f649bca4c925f10065434a7a907ca4cf03ac4034cc982a2332283ec7f7029e41f2674c80701d61fe28f4d1e919d2201c07587f8a3d352643eb91e9100e200ca4c925f24ce0bfc7059012a4cf47a4a4c92672a6611243758f90aa67526427691e90aea40f4933923924c654cc40092591f5e113c7248cff245a48927d7d49909da3db44035259a07a497c3fb806523d2200c7639499100e53e464b93ad24b23e440958faea4cf54cc40091e9100e40f4763949909da497c93391e9293215d476a526783b2200c144837b062e1fdc9e992672456053c032920500f609e499691951e1e0b4c8fb9509206a40142eb83850172090c6a58da321be465c7f18fd50c463a449808614aa67201ca4c84ed2a66325c7b651e9900e03ac3fc522b83b248aa819d07928553b1e763844929321f5c819949923d23b1a75dcebb1b2e3c0a819c80701d61fe2763cec7100a33a4401880720660bfc92f94991d8e1f5c4028e0b202533a6a4c87d709da498c6744e0ba93213b44038c971ed940cea4c87d71d8e2014819903d24be4f4c7b88b2d15222c644c990451c2a526492b91e71af241c4705907b100a3b1c60c85d717ce200c3eb87f723722fdc4038b7d1d6646cc7548b6918863a9483f8ca1174a4b049209499100a3b1c3eb84ed24c633fc7325241a4824fac8be903d24be4f4c4c9949924ae479c40387f717ce32847548ec723721f5c2eb924112fa13b44028ba518863dc45968a911632411470a8d7920e2382c83d8c191b362fdc727922519fe34cc380926b14324c0c6658f651c2e50149de90eb27614fae4be8a031c224c0ca0291ff17122e74967927927d6300495d90931b8647549578c1116423024605873d05d2286488e5033a0662002650ceb316fa40f492f93d31ee22cb45488b191326411470a949924ae479c6bc90711c1641ec40388050fee46cc5b48ea520fe3aa46218ec718322f9c40187d709da01945fb807b04f232840ec93d927be40146a5918d01d6201a8c6d2691406463498493f9260650148ff8b89173a422484691d51822300493c8def1b864abc5908a511d95495e4c9904514322882754c80724be526481e88050fee4f4c8d98b691d8e30642eb8f7116322f9c40187d7165a264c8228065029e46e45fb8a9129f2077464b835f232a3aa492b8a1924d253a45d28f9124822884528918d1b5a25f48f3906714b653b4795802d0062385ca02907b27be413476591ff1d4a3c34590944514064abc8829426a3671f5c27695330c761b3ca7c8c97232a379a763c7f901d6201a81ed499207a15d476a8ec6a74b15d476a4ec7a93213b481e85750fae3b1c3ce8495274a1d4c93188071eda113c8d994c724523ed29d2d499207a1f5c27692631d8e1e742ba8807274a526481e925f0fee3ef440087d709da498c7638ce9092a1e742ba90e1100e0dc47b692f71cfe40aca708dfb28f94e966c18f6d089e4e9485e90f89cff14eca7e4ec79522264c822903d24be3ef44008ec7143228848f38d792a265014a4c87d72a9e3acc5b4880721c22df440182891cfe03ec90d82ff14a2296ca2b8d6310061f5c40090131be649640ee93e3198e32aa6b1cd63100620046f9925903ba4f8c6638d7a9ac7310c60c90af21ce2e946b14e7fa1c2200c7458be71522264c822925f0fee3ef44008a191442479c6bc9513280a52643eb954f23723acc5b48b7d1632482c752907f1cfe2fe49b8837118864de4820827f04f247fc5d28e9917124b044be8b9d29be4d0496794571a994de6870937106e2201c18b8803051239fc8c58fbd16d2526492f87f710023b1c3eb903d2a9e2a444c99045143228848f38d792a26501458c920b1d4a13b48dc8eb30aea2df407a80fb01d63db4a3e8d4926e6280c97b8dfb12fa4de49849043268235fca2b8173194e4b5c78a91429a9b) (ReplayFast.packedGroup 6 0x299c50c85d70dca30642ba84952a521d4c93a8ba52686347ca2f8e1b195a0e1c1c694bf29721634a8c917127523bcc9498d872932512c40087f9100e49545d28c19210a48cc4be8a1914ce3dfc6f08c4516d22cb47b88a031c1e38346bc95131c2a41c48dc89931c224e04839907b1d4a15d43a984951a3e517c70d8cad070e0e34a5f858d268649d426f94b92a3245c407d8e211bf64ab4a6a8fc1100a1b94a9482f522ce3c3c6f494b5212a4db43b28f6aa6db3e1c4038805052e20042eb85eb26da185c867949ea2cf5264a258801100e03ec7108b69165a3dc45018e0f246625f47068d792a26385483891b9132638449c0907320f63a9450c945f1c3642043fc857509be53547bf8a67100a0a5c18b85d70dca30645d2916716322c849578b7117163dcc9f48ffb2142414451593bf06e2041466f5171a1022fe45b4880114061fe458c8b21255e2dc45c58f7327d23fec850905124da38645f29170a19f39c48674f6b9ad23daa9b6c80104de013c8ba8fe5016a4db28b3cf870ff215d49a184df100e201418b9499289620042eb86e504de4ea42f58ef30c2a459c33a86731ce216e46b48f6b219e44c43b18d7b0a523a1c0278da1205e3f9466e8e32995b5264a25908524661fe42ba8753092a3f046f085d70dca2e94a158cad16324ea42f58ef30cee1852842d0852986201a807d00f1f25421640380fd210a53ec3ec87f90aea54f4a158753092a347c9a19529293250fc94987c109be1f5444292750dca175c89585c31d6a43b46e793d30d9a32cc20e95551bf218646c08d690d16438c40a54fb8fee1fe44039085263e20043eb880923e253ec7c9cf93275a4312a7dd4fb01fa201aa7dc4df100e22148748a031c1e264c7018d792a261fdc7bf8a670fae20243ec87f90aea54f44be9493100e28643a984951a3e517c442908509be20149a18fc129f62c645909323263e2da470a907120e64bf4752942b0bae5264372829723e22fe40198801188a1f5460c9275174a37ec2c494411c423a0ca4c87f9100e421498f88010fee1f5c4048805052e1f648f885752a7a50ac2c480331bf651048a28e211406383c4c98e031af2544c7bf8a6712fa524c3a984951a3e517c44284df26863f04a7d8b1916424c8c5b48e1520e241cc97e8ea517f20c743ea92750d4a478c6c68537083234dc738867328fe14a47488da1266246947ee91f506da0d9ca4f812302420474861804f237e33928f1c6a514ce175c26f8f7f0ff2201c842931f16d2200450c87d7188a1f643ea8c190ea6280c93a8ba52932467c8f191810a6a126c6a7905125ce3d4c5f2935b0e1614a48aa86691b3239ca8a2c7f90aea1d4c24a8d1f2686175c37287d5110a54a493a92931d6a1b34659952b099a35a430c85b90b7a4512741ceb50d9a32cca958d75099a4adc26c8d691dbe47d430c90511b4216e47a991311b022f9420c835f235e14a269bc5d70dca202414b85371a6e187c30e8e731d061ed474a8d989a6f18646b48e83203a3cc469b87a522f145166e78d80aa57137c24a8575229220543d28f30a9f73e1c4048807052e47c4019931f100215d49f990af1bc609bca7d952b0be23b640df8dfb294649fca5a804f1fca40647198f151b2235448a25085a10a530c40350858bae526437287d9110a1fe42ba84952a52137c84287c1287e44ac2e190092526373c6be942b1d6a107430a8f351966391c2ac901aa10b137ca4c944b100228643eb88090fb2221440387f9092a15d44028317052e42148008d59201e03841b9812b2192388466a9281229a3cc42898f9ea10b137c7bf8a031c1e38544c98e031af241c43fb91b92932512c5b488010bae1b947b88b2d0fae31143ec87d5110a30643fc8575092a54a493a8ba514ce544c84294990bae1b943ec8885100e1fe43a984950aea369c7aa8fc1275250ac2f58eb50cee1852842cb1920ea41ec7528cad0966157c2ac900925262a444be942b1d6a501470886cd23fe515c59092af16e22e2c7b99085259e421c89a92bb1ff642848289181269a3b7c72f87b51a4932b65b48f71165a280c7078e151326380c6bc90712a2641d483d8ea514ce2fe44028f7f0fee20046228c190ff21d4c24a953d1a3e25f4a2f94931c362c849578b7117163dcc84292cf210e44d495d8ffb21424144656926d26c23454a3c50518fee46e44c98a5120a14efe8c093bf1a16397a862c805218a4cbc6bd4fc98dce370292ad4990fee1b9c6e0925520f24c727dfcfbf1f9133a6aa984492422464e32291929b831fdc2248dc09a4f0efc6935285887a48cca2592a30fb24a14400538194ce3dfc9c04e8f901207947474ff1900205b486382111fe14796778830123c93b1e903911aa07b20149ec94aaa30f44bc78a9186a933526407b8806a933201ca4c84ed207a3b1c67487d723d2411c144829721b654bc40185231f1d47a6a4c84ed19d215d481e87d724c6201c8f493ab24be3e443fb8e570f3a1254a8a94990c7633a472b84951f221fdc2ba903d100e47a49d5949909da497c07a80fb293e3eac7148e3528d95456400949f275a54546c14e57900e3b1c18b8e57207a0dec7c887f72a4a47a40708cdf266a52642768ce90aea1f5c91c925f1006462c7888e3325ee497c7c887f723d240f476380e1100e0c5c1bd8cdf1006462c719950d2932)))) (q (q (q (ReplayFast.packedGroup 6 0x523c6dd931d0ff2175c2e186e51cde1d7424a857509be392c30e8f3521e616249ee8f30a91f523c07587f72a7a1fe42ba8da72869523ea47949923de3ddc40081e504ce43eaa47d48f1fa2137c3fc857528f93f460758fd10ff215d424a95290b16137ca9e8a030ea62da47b88b2d1efe299c50c906920de2c644c990451442479c6bc951320ea41ec75285890b1a3ddc2eb9275293230646e086ab089e10f42ad8557224a53fc4be8a911f863f04a2f94932a323e1c5908e1b21024abc5b88b8b01ea20044be826716d246e45fc8805188a06c485f804f14a24bd470293db2722536c98691c317c93706a9e84df1ed93f467bb94991eea47ba879c7c121e63f429eec7a50f524f7299ec7f90f5a15d426f91a8aa7b3ddc1c894990d761ac48f786a90d6a1ae4a9e931d267a37040d68f95249e200299ed4991eee4cf407585c30f8250848f784df0ff215d424a8753287e54a47e294691b9e10747ba8df9233d54f6a4c91ef1eee0e44a9e937b2986493c8bb87f6aa7b03aca9e94c31eee1fe43a9949923de1ad435489931d3a1eb42d891291eea3434a774e9d9d3a28647bb86bb09be2a4470790e8aa7b530c3fb4e0f96d23dc45968a031c1e380c907907b1d4a35e4a89940510023ddc8dc87f90ea612542ba949923de20145fc8c190fae311435c87cf0faa1ac41c884df1efe299c2ac85892a7a4d0c7e08d1f12fa50aca2f95191c36420496a8b1916424abc5b88b8b1ee62944702939129b63fec6f78da9226a37fc82d91c324da49c296ac80103ca0a5c0d393f301f617ac8688615037e39c42dc92d52262501c66d531da0f24c7299ed4c30fed3dde40380eb1eed3d4e6228ba514a24fdc9c88f5316d218c499e522f8dca175c9174f77a93247bc3fc8575092a54a4a4c8f77284247ac4039085287e49ac7b64f778ff2201c7bb931f1002528c8079254a947528c6d387f8a9ff1efc32394fea947201c7bb87f924aa15d424a953d210a50d426f94d5268600cc402829729464c741c38383071a52fc6fd94b51999528e84294990bae554c4038f770ff249542ba8753092a3f047c380fb09be5354a1a8d1f268654f40198805052e4c7c400831d2a5249d4a51838707060e34a5f92ad297237ec2c694b528823b64a6085b90b7a44c46be8ef30d9a1b5c6d091272876542c7f24da18ff2125468f91311b421fe424a8d1f22621064773866d25621334a504da18a5236849684ef39ce22004a208e21070e1b9414b8ef328fe19d43398e910a5246946d093311af647d41938367009e048c08e9018a98316342eb95530dca1fe42ba84df29aa50d424a93432a7a49d4a6092e70d4e3daa973c5d70dca1fe42ba8753092a3f047c38d1f2a7a201c77992e70b1a1fe43a992750c363cd47398d351b424b4269ac7f9092a137c2ba87a50a161ed42948d350cd24ac46cc52e79bf620044038ed90bae201c3a986010b5a44c49738da125a153062eb95530dca1fe42ba8495268654f426f952924ea4a4c7b594c0a9471fe42ba88072946163465992a10ff215d424a9529210a52642eb95530b7a35f43a98d1f0b7244c44038f77263e2004402829723e2495401994a31bf651047109343296a16346f08c4516d2280c707953d12fa38346bc91b9286a264c708930327022864a2f8f7f1c2a299c837907325fa3a947e084df29aa2fe460c9275174a4ab48578b1916424c8c6a186cd2a5635d426692b709b23b7c77391f520a236847a9852917ca0d7c8d74d43a93216e48988e71263e200492a8033100a37eca208e210bae1b9426f8297063a1d4c24a85751de651fc33a86731d2214a48d28da11a864cc4a4f91f51fba32c41b68367009e0484091811d275e1c3c8df8fbe9967201ca4c85d70dca1fe42ba8495210a4d0ca948cb3100e03dc3fc88071eee4c7c400880523e2361c71090852932175caa98de10dca15d43a984951f82137ca6a94351a3e4d0ca9e925500660c7493a92ad297252146fd94b5215e378c30c861b0bd23cd47398ef31a6e1ed4958919f1b32126c334852899674a4ca6086cd196618646b480f72a5533364028371199a4d4280cd1bf20314b9e26f84950aea4b9c3838f309db3201414b826f03423b646bd804f22ea3f94a0f80bb017250ec0e3816f295e070a7b5c6cd196618646b48f6b229220543b187a50f6a3c7c28592ed21b1528e26f947d100d54ae26f9275297254aa6f1c4df100e20142ba92751ad23dac3b18f1f1bc6175c3a984951a6e467c86c8f7c9bc71b34a9550af900e0a5c40090af1bc609bc2f88ed9037e528c02791752032507c78a8d911aa23ec27bbd0850ff215d424a95292932175caa98f77210a52642eb95530ff215d424a952920e243bc91f4f77901213b47bb5071a932512c40085d7210a201c3fc8575092a54a4402829720e237a494693fb19d137a640380fd20e220144039499052e0c5c72c8e71210a1fe42ba8753092a4d0c37285d71f8a2014a258801100e54a493a84df1bc24feca5c94850b1a144c6f48e730f4a3cc2838d0852932175caa987f909be41c4224910f242141c640380fd20e1443e2c58645221d37a630a86171bd2425c7b54fc58c423f1430a5071a932512c5b48b2d1ee2280c7079085246625f47068d792a26385483887f9100e49548dc89931c224e04839907b1d4a378462284df1efe) (ReplayFast.packedGroup 6 0x5d4671951d266e02dc01682f5293e3fc491853e3901220040ee93e30fb2201c404838d2a9e286426f926323322fdca4c86e5290a170c5968993208a1fdc8dc8d73174a54f4401880106be2da45f385d71ee248ccaa9907b12fa30647528f4d29be35e4aa194332a264e0470d8f2d193a328c6c6917b00a6420478592c116322c849578b71288e4b3c9cb90912a6e3a046be8f4f1822302c7588d1b0e3e44fc6a092149e5b2da44c990450fee46e4a4c93e30fb235cc919897d1e9a35e4a89880710120e3450c94df2a864e04a198e1b165a553c7b8907b1d4a521426f8c190bae498c1c183870f8246645fb86e5174a2004a9e8be710063cb43fb949927c61f646b99233100e2024a4284df0bae554c37285c32a7a200c147880106be15d413794b105fe05d49c995171f8e338c9c78e5d266e3df480e8d8b1da23cd489893c90bda17c42f785a10d82435c97d8fea9e5b2c6459092af1d662dc4840944725824b3c9cb90912a6e3a046be8f4f182230246058f2d24fa4f7c173921d083214dc692802d286237ec6cf92931e91350674891dc9ba337446a05193a5f6464c7a453e3900e54f440188011d6e52649f192c3193232aa961c7f7016a03d4a4f927f00ae08b496153e389be201c404953d100620042ba947d1bf64cac07a8eb729320d7c9f194d51012264c8228f7f2a7a200c40088071d3603ac5018e032a3e2cb4a4c80f527c62c649c28b6909be03dc60c8a91241e41bc7528a1928a215d4a3e8dfb01f63adc533919917ee1fdc6b98be7110a32ac64c8075286e2c841b78e1920864f7c7a954d5a9aa49a40b6821f230949a6404880310023a6c42485d71d6e1fdc1af949f009e32dc934821f045a0da41b790432a123a347fa9265258654fc6bf82711d2202e490e9155232e0b8c7f64cab901254f44018801100e3adc1af9499293e05b410f9184a7c7200c9f18caaa3331fdc4048807100246649d693ef03d2527a9f7c80923321fdc40093ad100e54f4401828f290a0d7c9d98803293e0bd417693eea333202440081dd23313b366be8e80a33354f44008807290a200c404828f06be466417a82ed27de2da440380f7152254f44018993208a03ac5018e031af23b34a028a1928a21fdc8dc932b1ae62e945338f7f241e41bc752880123321f6495c897d2a86515c70d880907060e1c7b88c191d162cb41af8be7293e4f8c58c8b21255e2dc4759926928f6511c8408a51214e4b3c960905b25794fbe0b693ef218d4af695e9279215246428ccc809100620041af9198a90b369ca424e139afa384a8d3c1ab234d5216404880103ba2024a9e8803290a20143fb880710020a3c6548f5906be15d49d99209062e39641b980e11e22053c7b382d319be38cc1c394e0a90b2024a4281dd100150ce5338a6f1efe1fdc8dc89932866294464d5485aa7a200c4048801290a137c40388050fee0a3c1af857529321b9475e87d9071a4824931837122fe4f648159217045614ec949867b0cf24d742945485aa7a200c4048807100a137c400835f0aea52143ec8e60a90b5354730838d290a37eca554ebda3322012785c80104de3f1a775c80505161fdc1b8821b0442085477592c3016e3c2a7a6ce031ba23d3265ec7f70066200402980b51d1a32f475e92be9cc3200c73088049ae735cca6188069ae7200440481e5100e0e2c6b987f71002099c87d4d73aa7a526440188070362201c4008267101207941c5835f051e409410f8e8d009e527a6e3c80103ca371a75ecebd1bf652128c8d19117d635ca9bfc807100a0c5c144937f1012201c4028289036206cc9bd8e3ca6ff4dfc7e6506f965a3dc483d537f900e201418b828910123d9c9bf82ab2765420e8418b85258241bc84692cf20be4e5c7408c111e9e418293cd279211d35ce93c8c02a1072e24841506f97122e7a70ace1520dd417e621905ea0c3310c8305537988a417a831cc4520c535f66229060a42b48546be54b989be52e2a8ed51d10013d2e1478f4a9cc339844044cf999f254da6bacd751ae54dfe9bd88069a1b34343fe5485a90a1ffa708ce0d1c2137163fb80b7005a367a903d2071b8936e6402831f1b71461e26f8d0d0d9e461c730553daa7a201a7a6cf4d26fd4a1e58c9286aa7b54f4a4c8f7725de0e2c40484ed07221e747dc86ff0dfa4c5c7b6553d81d654f47bb92ef29320e2c40484ed07221e747dc8cbf100a411c1c283890ff215d424a952925b63eb48938db724dd4bbea4c92ef263a3f5a977d2ef29321fdc224933aa5df4bbc8f78d1f10121fe424a85752a5254f4a4c84ed233a53cc40294990c6a12543d68fbb22b5347e3fc875323de16c424a87ad1a3e411c1478efe9a3f47bca4c8d1f216e3aea68fc7f923de54f47bb8da726f6347a75dc7f9092a15d4a9491eb0ea63aea68fc7f90ea615d424a8d1f100a0c5c72c8e710f5a53642d894991aca444c94d8e39291e4704900548f9a3e444c94d8d80a3df54f47bb9195100154f67bb94992a7a0e2c8f7553d81d65264a9e948f2a4e39143fb858b09be1fe42ba8da701ee3ed2a93c8090f7e549a722c0eb291e39147ba87f90ea61eb4a4c863121624cf484c4f759eea3dda722c5d701d6523c3fc85751eee1d4c2d887ad09be3dd47228d2aa91f3ddca4c8801291e3e543fb90331f913e560d68f9523dd523e07594992a7a)) (q (ReplayFast.packedGroup 6 0x15dc36a8f3b1cf23f7a675c0eb0ff55516aa287fa9e9f20243fa8f4f23be1ffc67587fa9e9f1ff47a794990ff53d3e3ff8ceb0ff554dea9b8f4f20c61f6476651418ff61fd48a08e0910121ff48ef94989adb1ff46b683ff1e813cee3a985a71e7545063ff87fb01ee201a7f3c581092a14028cdc4df0a6a127c8cd4e098ff638247f39141222a201c44287d70fea1b5494e87fd29323ad4a2592a69c131ff43fa88031fce15dc4038f550ff5357e6af8e08a22b3f9c8a087d70ffa4454403939910021fec88d8fe7087a1fd288dd11b01d61fe288ac7fd1fce200c3fa8577100e3d543fd4e099c1244527f3c8070ffe03dc3fd5115a22a36027a0cf411fbd4a9e9538fe6a283201c3fa87fd0ff6450421e84df2a7539e63fa83ff1cf1539ea7387f89d673acca2350819d6642029e0c8050e6a4f0267dc58919f54b8e971924caa8b03dc4034f83900e068485554298fea15ec40094291f0655129cec43d273953363ec94cc9d2f3a5c99293609ba337447065063a0c6384aa29c35f1c42514a9ebc53527ad53e640394c3293253e43188dd32a7a20243eb8cd8aa7b201ca9e80eb0ff154f640380eb100e526437294f90c6254f498f85751ba6170c3e0925d258e34342eb86cf245e391c8ab8d190796455499593430b4a4592a9ed4f9293254f440193872895374ea4c94f9289653e4a4c8dd310121f5ca934dd3900e54f44018dd30ff21fdc26f937b0aea01ec9958fb528124a0a9bdc7d726f6201c402953d1006374c3fc83170fee0e2c2ba828909be01ec7e6947d04ae37ec81e537baa7a200c6e993870ff253e42eb88071de20e2ca9e8803100a4dec8c34fb59bf6052c7da54f9a9f21fe40758806a9f353e49f184ed0aea162ca3e8806a9f3201c07b93e329f252643eb84ed100e498c7b686470fae113c64b54f9900e2004a7c80fb01ea4dcaa7cc57527c653e440384ed1bf651f2a7cd4990dca52649f18647100e1fdca7c88012a7a200c2768f4b100a469ca20927f0aea485c6d38cbd10021fdc7a58805234e49fc6e287f700664f3c6dc54f9900e03dca7c4c97992e4b82a7cd49927c613b440386470fae200493194f9297a4a94970844f1ed952f6a7c8b69165a3dc49f1949923be25f43eb94bd20f63a9454884ed0aea46f491c8993208a1fdc8dc8f4d1af21b9432385d71e92200490b953d1006201c7a58be7100a2fe47458317256a3e04a678ba518323d9c64e8ca3194a45ec80b900d20fe3c3c50192c11c224234981905f280a3a048308f4f18224e5c96791471c364d346fe4f67a7c6201c40291bd2a7a200c18b80e11ece468a952c1e5192e4a929a6d34d277d533e0f181e7293d3e060ee8800a9f34f8c27687d724c65264403864729f23e04970844f1ed93e069f19499100e2014a9e8803100246f407083170dca191c90b8f811ecf13b43eb85752472526437287f70c8e175c7a48dc4a9f34f8ca4c87d709da15d48de92390fee1b9432385d71e92200490b953d1006201c7a594f90d7a325c40283171ece0b4c6e294cea9f34f8c40394f9237a1fdc8ca8800a37b201c07b91bd27c61f5ca4c8647275a13b43df9355100254f44018f7f132641143fb91b923be25f47a68d792a26299c37285d71e923dc459688071e962da45f38a91297a498ca028a1920f63064a6f8ea52a86515c70d81d9174a554c724880517f23a2c18b92b521062dc49578b232722294464d52b58fee4ad495582271dda462ca0e51bda9324f8c27687bf275a4d5437286470fae2004a9e8803237a170c78292e11b9a113c948841d2aaa397412391eca37b1fdc8de814b100e4f8c3eb94990c8e13b4400953d10064b7437285d71e92485c7a58805062e410a8dec80727c6526427687bf275a4d543eb9263237a113c7248805062e54f440187f70c8e200496e86e50bae3d2490b8f4b0aea51f46fd9042a37b4f8c27687d71eda201a821d18b208646f29d6d3e3275a325c3fb9499100e191c400953d10061f5c96e86e50bae3d2490b80fb01ea3884721816d2309390ea4c93e3275a1f5c40386e50fee191c2eb8f491c86399c07d880101ea388464b953d10064b7490b949f009e499477588011c4245fa8c2d18523063baa721c80127c6325c402953d1006390c355926b2a6212249f184ed0aea51f42c680fb100203d471087d7265603dca5c94990c8e54f440192dd0bae371ca4f8cdb1d2245546ba861d1e6a3d84a7e53ada7c6201c3eb84ed1ed94f8e40394c3101220040ee84df100e15d49f18dfb28f94f8ea9e8801100620241af880727c61fdc01993ad2932334c40384df0aea4cac90480f501f654f440193e310024bcc65b8de499a74f3c66953ada9321fdc9f18033100e54f440188011d6e4f3e3fb827f045e4f3a9f1c801101207749f14dfd952237f29f1c7f727c6053c4048801275a201ca9e880306be338c64e8ca3016a4e548ee812b2a0d338e6718b1916d22cb47b8880710124f8ca9e880310020d7c14793b3071a53c4a4c8d73250a25f4a5e907b1d4a264c3fb91b91e9a175caa98a91070e053c8cc8bf70dca2e945f38eb3272a38647ac8a511e2e498c52d94052326286460c91ff2086537c84093df21d64b048468b212a6e4abc7408b71227235f278bd0451af23c5c9814ce3a7c654f4401880110120d7c403828f27661fdc9d6826f05fe) (ReplayFast.packedGroup 5 0x39e280ac7f5202a55148a087d9246633ac1c5880699d755143fa901523be20228a0c8070fea45043fe9545202a33ac7a7914d1f9a491c3fd8f27051e4a14747910b1002434436e8ef106024d5c3fc903f0b4a3b1a793d14119d645347a787f50ffa40547e688031e4e124c39a81dd2aa23d6482393c09eb3200c79381dd1eb24a046f553c18f824f02923d24722164b2c1a385770ff6434477883010ff20f146d38d469f9b4504675914d1e9e4054aa287fd0fea1fec7e6914119d645347a78805202a1fd43fe95451ada201a7e6c8071f9a4dfc9424fcd900a0a5c7ac88031e4e07749408dea9adb0d1c92387fb22160c5c07587f91ada123c7e68802a29b40543fa954523be20227e6cfcd229a47927a7c807202a1fd43fe8f4f1e4e200caa288012896515436e8e6d10121fec675857722824a74885828f1dc603ac3fd4ee38ff20f148688ee31de2473c81f912f1c5a50a27a7c8071e9e1fd4aa28e6d101207748a08ceb109a405494e8eb71e76200a7a7c80701d61fea736c7f5202a477caa24d6d9ada1fe2675c7fd2a8a1fec3fa880719d6200420580eb1cda1fe28e7c5e3239e4344778903e99d7201c67590152a8a1fd47a7929d8fb20e2c9194f4f9e9e1ff43fd9141202a55147ac87f5253a1f0483c92a30fea4d143fc8a030ff64a748fd92751eaa2f9c5fb8ceb051e40543e095450ffa3064a568d051a12466c2478cf50fee264c79a8f4f1ee22c643fe8f7f12f641945338e150ff628646e88d791aa641d48a08ceb2a3e482c5969385291241648c08e2b250e2c846e490811fbe40543fa95450aee3d640d981b114a24f5c6de93f716d22a449c88b7129b63acc8529089211a54dc608939728ea51bc74b905a9e6b434499591e4a95b4d143fa87f90ff64a74aa287fd20f252b2951d233087a175c37292a31c963cd487985592202402433d9430a95b4054aa28f4f0ffa52b49174f558fea55143fe85771ea949d67ef91c323f74a742eb87f52a8a1ff43fd90790aee200c80a87c11e9e45047ac91fb0dca49d49178e4b220e46a43d28cfaa53b3f7c40291c310061fec3fa87fd2a8a15dc7aa4fdf8fea40548ef954499d71fd480a954523be202280ac7fd2a8a52643fd5551aaa20a5c9409014a3f710148fd55458ffe1fec07b88069e9f201c3fe91411eb21fd47a795450ffe33ac3fc83c51fbe0e2c94e8e77292a0ffc25987fb226652627efcf4f2a8a33ac7ef87fd0fea1ffc21e828f22823d643fd831d298a06ac874949f298637ec65c8cb71bc953163fa87f9078a1b543fe85771cf2369ca628d471a0e3b6c6af4fdf99d655143ff88031e771fd43fc83c50ffa))) (q (q (ReplayFast.packedGroup 4 0x40543fd8f831006539e3fc87f529ce12cc73c52e3a5c639d43fd52e3a5c64054a7c87fb1f06200c7e587ff0ff233f42598e7899fb4b8c80a94f90ff63e0c40194e70fe939e63fc94991ade39e467e54f9a9f2202427687d70ff6201ca6987f4a9f33f2c3ff4cf999f21ffca7c87fa9ebb3d746628e2099f333e43fd4cfd99fa33ba9acc8090c764d6478292e099f303dc4035359901218ec9ac52e189e24b827e5c7fb01ee201a88cc7f50da24462a4cc8070ffa1feca4c80f70ffd36ce3fe87f50b0220046d986d108163f2a88cc43b2231514ea298808a7834f044024cfd99fa33e26b7c7fb100e35bc3fa80eb265603dc3fc87ff0fae4ae2949d2932a8935be4028d6f299a470c40387fb01d61ff43fa932b29cd470e8e188029adf1ff43fa8d6f100e0e343ff87fb253a5262aa2c6e5271a1af288cd1190fe953363fd87f5100e533440290151ade03dc3ff88012a8a4c5407587f90af603ec99593f3052e0dc4714843d255a409440380f70fae1ffa812d0250ffa4f2c78a840b10064b4c873938d2739551640380f70ffe52643fe54cd8ff620046b788070fea0e343ff94cd29321ff26d9c8010f5a18e46d94d6f9ade1ff2903d38d240d35be4048d6f09da1fec4038d490fe935be3ff8d6f0ff544661dc91189cf31fd42c083c50daa) (ReplayFast.packedGroup 3 0x1fec3ff94e726721fd46b787f90b0250fca7c94990dca201c2eb8eaf09be1fd494c9015215606940d493f321d2527ca298e21292e32d49038fc70c8a3442a7cd4f9080a47f299cc7ff1d5e40541af8807051e05d499c84df215606940d482ff29863d74874949f1d6e3a6c6fd8cb9196a394c93954e79006539c3ff4d49900e1fd440484ed1a913abea4c86e5202a1f5c3238eaea9f353e43fa9499253235bc3fc943f271a1604372880720f2481c72586450dee43f49e08d812656349aa7cd4f91f961ffaa7cd4f91cea1feaa7cd4f90ff2201c7c1838b071a1fd421e92e329324a6426f92b924a212cc9494f83a9f2)) (q (ReplayFast.packedGroup 2 0x39d47e587fea15742ac4014e758ff639d48ef8db29ceb39d43fc51dfa3be201c07587faa3bf477c3fa843d1f961ffa8efcfcb0ffe1fd4a4c91df1a921ffc3fa9499253a201a8efd1df101135263fc87fb0ffe1fd4a4c86e51ade201c80a8d4929ce102c88c86d10c6245b485588030f5a434c8f58fe6a9cf) (ReplayFast.packedGroup 1 0x1ff467c87f5293210f47e587fea93352648ef88011ade548c40493590fae3f2c3ff5523a9321b9440391df100218c43fa86d12a4640548b687fb2156))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800a000008040000000000000000000008000000010080000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800a000008040000000000000000000008000000010080000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800a000008040000000000000000000008000000010080000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [43, 52, 87, 174, 183, 205, 207, 219, 234] 0x4000800a000008040000000000000000000008000000010080000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 21 ≠ false
    have hv : Q7.OrbitH7.ext p d 21 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mpr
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
    exact (j2.mp hpred)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
