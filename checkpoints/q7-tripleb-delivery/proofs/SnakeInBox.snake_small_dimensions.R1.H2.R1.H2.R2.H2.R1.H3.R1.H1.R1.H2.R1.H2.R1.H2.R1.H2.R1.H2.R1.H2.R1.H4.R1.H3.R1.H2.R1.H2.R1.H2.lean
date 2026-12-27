import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1b616c2984b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e6394718c3)) (.fork (leaf 0xda1942682d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xd212422809) (leaf 0x121892)) (leaf 0x1622bc5582f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1f23646b8d5)) (.fork (leaf 0xda19431825) (leaf 0x1378be))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1de3ac678cb)) (leaf 0x17a2844e88d))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1021e43b839) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe6dc638a)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfe17c2d81f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xa213c2684b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xdc5b124a)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ba36c6685d)) (.fork (leaf 0xe21a433865) (leaf 0x12964b276))) (.fork (.fork (leaf 0xa611421803) (leaf 0xbdd742e6)) (leaf 0x1822844f821))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14622c41803) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xb215422815) (leaf 0xf5de4258)) (leaf 0x1d6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 87 [88, 85, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 78 [80, 70, 94] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 3 7 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a233c66851)) (.fork (leaf 0xfa1742d84d) (leaf 0x10960b414))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xde19c17827)) (.fork (leaf 0x16626c49883) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1de3ac718cb)) (.fork (leaf 0xde19c2782f) (leaf 0x13be70280))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xd4da2246)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ba36c6585b)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xb4d62234)) (leaf 0x1be27c4d81f))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1f23dc798d7)) (.fork (leaf 0xf61ac2d83b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xeddd4254)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xce19431843) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1be33c4f88f)) (leaf 0x1b627c4e89b))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f63d4798d3)) (.fork (leaf 0xf21d42a835) (leaf 0x144858))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x12781e)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1d61ec3786b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x11f80e)) (leaf 0x15e2a4538a3))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x2402803004003004)) (.fork (leaf 0x15626c45883) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12f82e)) (leaf 0x19a32c6284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 10 4 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 1 3 (by decide))⟩,(up h 79 [77, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x105e04262))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x7e0dc0f817)) (.fork (leaf 0x14224446889) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfe1bc35867) (leaf 0x1408d0))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xd0d9a244)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b235c4c859)) (.fork (leaf 0xea1a432845) (leaf 0x11de34270))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xb0d5a2b2)) (leaf 0x3705e0a013a2504601c))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xfe1ec3985b) (leaf 0x14785e))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe9dcc252)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1e635c69853)) (.fork (leaf 0x1021842f851) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xea1cc32863)) (.fork (leaf 0x1722644a889) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e23bc678af)) (.fork (leaf 0xfa1d439865) (leaf 0x144e82286))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xdf5b724c)) (leaf 0x17a2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ba3544e85d)) (.fork (leaf 0xf21a432849) (leaf 0x12d653278))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x11e80c)) (leaf 0x16629c51883))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x5b036)) (.fork (leaf 0x15226444809) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12e8ac)) (leaf 0x1d633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 9 3 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(prev h 0 2 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 16 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 13 4 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1c234466851)) (.fork (leaf 0xfa1742a81d) (leaf 0x1338b6))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xea1cc1a833)) (.fork (leaf 0x1aa25449815) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1e61d439863) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xd85a9248)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1c23746d8d5)) (.fork (leaf 0xee1bc33847) (leaf 0x125643484))) (.fork (.fork (leaf 0x10ca17) (leaf 0xb8d6a236)) (leaf 0x3785f0a013e2684b08e))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1021fc3785f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xba15429845) (leaf 0xf1ddc256)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ee35c63897)) (.fork (leaf 0xd619c31843) (leaf 0x1368bc))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f63ac5d8ab)) (leaf 0x17627c4d88b))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1e638c69873)) (.fork (leaf 0xf21dc39837) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe45c124e)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1be35c4f85f)) (.fork (leaf 0xda1ac3282d) (leaf 0x13466127c))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x120810)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x12222408809)) (.fork (leaf 0x15e2444788b) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xffdf83ee)) (leaf 0x1da3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 11 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 2 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 18 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 22 6 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1be33c6584f)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x7a0d40e815)) (.fork (leaf 0x12223c46889) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e63ac71863)) (.fork (leaf 0xe21bc35867) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xced96242)) (leaf 0x17e2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1c23646b899)) (.fork (leaf 0xca18c22825) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ee3cc6b8d3)) (leaf 0x13a2544681d))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xe7dc838e)) (leaf 0x2023045f8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xba16c2a853)) (.fork (leaf 0x1422644b889) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xdd5b324a)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1d21a433865) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xbfd782ee)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x87)) (.fork (leaf 0x18628c41803) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xf7de825a)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 8 6 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 15 7 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 4 4 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e234467851)) (.fork (leaf 0x1ba1742d81d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x7e0ec1782b)) (.fork (leaf 0x16a2744a893) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1d638c6586b)) (.fork (leaf 0x1021c437851) (leaf 0x13d673282))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd65a5348)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f636c6585b)) (.fork (leaf 0xde1a433827) (leaf 0x13a844))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xb6d66234)) (leaf 0x3785f0a013e2684701e))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1021f43d86d) (leaf 0x149862))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x12b8a6)) (leaf 0x1ae33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xd619431823) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1be35c4f897)) (leaf 0x1b62744d88b))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f63dc79873)) (.fork (leaf 0xea1942a835) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xe2dbe37a)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xc758723e)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x11620c05803)) (.fork (leaf 0x19a2744688b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x102159) (leaf 0xfedf63ea)) (leaf 0x1da344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 10 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 1 7 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 14 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 6 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1a233c668c9)) (.fork (leaf 0xc21742d81d) (leaf 0x107607262))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x7a0d416825)) (.fork (leaf 0x1a22c448889) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1d239454869)) (.fork (leaf 0xfe1bc3584f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xd2d9e33a)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b235464859)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xb2d5e2ba)) (leaf 0x3705009d1342504601c))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1f23d4728d5)) (.fork (leaf 0xf61cc3585b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x12a824)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x10218428821) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x10a139) (leaf 0x2023f44087d)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1de33c5786f)) (.fork (leaf 0x1ea1d439865) (leaf 0x145e84286))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xe05b924c)) (leaf 0x1f62fc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1d61b435863) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xca13424845) (leaf 0xc357f2fc)) (leaf 0x16a2a4528a3))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x6b056)) (.fork (leaf 0x15623445883) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xfbdf025c)) (leaf 0x394368670cc1963084504a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 9 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(prev h 0 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 4 (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 13 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 5 4 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 21 5 (by decide))⟩,(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ae354698c3)) (.fork (leaf 0xc217c2d81f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x820e41b829) (leaf 0xba15426845)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1e61cc31853) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x12581a)) (leaf 0x1171b3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x13b846))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xbbd702de)) (leaf 0x1c22844f89d))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x110a1f)) (.fork (leaf 0x2022043e841) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xf3de0258)) (leaf 0x1b633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1c61cc33863) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ea3946a8c5)) (leaf 0x1b62ec4d88b))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0xee1cc33837) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe5dc4250)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xe21b43282d) (leaf 0x13f84e))) (.fork (.fork (leaf 0xb212423809) (leaf 0xcad8e240)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x7a0b40e80d)) (.fork (leaf 0x19e2bc4888f) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x101dfc260)) (leaf 0x1ba3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 12 0 (by decide))⟩,(bitC h 24 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(prev h 3 3 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 7 5 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 23 3 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xde13c1780f)) (.fork (leaf 0x19e27c4780f) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e63ac718c3)) (.fork (leaf 0xfa1b42682d) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xd214424809) (leaf 0xcdd94242)) (leaf 0x15e2ac4782f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b235c6a859)) (.fork (leaf 0xea19431825) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1b235c6a8d3)) (leaf 0x1422744681d))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1021e434839) (leaf 0x14685c))) (.fork (.fork (leaf 0xe214427811) (leaf 0xe75c738c)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e635469893)) (.fork (leaf 0xfe17c2781f) (leaf 0x134838))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ae27c4b817) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xdcdb224a)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c23746a89d)) (.fork (leaf 0xd219c32849) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x11d88a)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x85)) (.fork (leaf 0x14624c41803) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x12d8aa)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 8 4 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1c234467891)) (.fork (leaf 0x1ba1742d84d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x620bc1682b)) (.fork (leaf 0x16a2644a893) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1de1bc3382f) (leaf 0x141852))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xd5da4246)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1be36c6585b)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xb5d64234)) (leaf 0x3785f09f1342584701e))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xe615429813) (leaf 0xeedd63aa)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xe61ac32863) (leaf 0x114621440))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ba3544e895)) (leaf 0x1b62744d893))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ea3cc718b3)) (.fork (leaf 0xfa1d432835) (leaf 0x148689288))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xe25bd24e)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1d61bc3582b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xc658523e)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x13a2444688b) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xfe5f525e)) (leaf 0x1ba3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 10 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 1 5 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 14 3 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 6 3 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xc21742d855) (leaf 0x106605262))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1422741081d)) (.fork (leaf 0x16228448889) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1f23a4728a9)) (.fork (leaf 0xde1ac3382f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xd613425843) (leaf 0xd1d9c244)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c23646a899)) (.fork (leaf 0x1ca1d436865) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xb1d5c2b6)) (leaf 0x3705e0a013a2684601c))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ea3cc6a875)) (.fork (leaf 0xfe1ec3583b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xe214426811) (leaf 0xeadce252)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1e636c69893)) (.fork (leaf 0x1021842e851) (leaf 0x11161b434))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x2023c440871)) (.fork (leaf 0x1722844c889) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1fe3bc758af)) (.fork (leaf 0xea1cc32855) (leaf 0x145683286))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xdfdb824c)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1d21a432829) (leaf 0x13d84a))) (.fork (.fork (leaf 0xca15422843) (leaf 0xc2d7e23c)) (leaf 0x1662ac51883))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x6704e)) (.fork (leaf 0x1922a444809) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xfb5ef25c)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 9 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 0 4 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 16 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 13 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 5 3 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1a233448851)) (.fork (leaf 0xfa1742681d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1722d41c835)) (.fork (leaf 0x1aa2744c895) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1e61dc39853) (leaf 0x142854))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xd95ab248)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1c23746d89d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x126645274))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xb9d6c236)) (leaf 0x14227c4e891))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xea15429845) (leaf 0x12c828)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xe619c31843) (leaf 0x11762726c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f63cc5d8b3)) (leaf 0x1b62ec4f89b))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xfe1dc39867) (leaf 0x1458da))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x128820)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x2023846e8d1)) (.fork (leaf 0xfa1b43582d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xc9d8c240)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x15222414809)) (.fork (leaf 0x15e27c4888f) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x130830)) (leaf 0x19a3144684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 2 6 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 7 3 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x13a2540e815)) (.fork (leaf 0x16224447889) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ea3b472865)) (.fork (leaf 0xe21bc3384f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x122814)) (leaf 0x1de2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1b235c64859)) (.fork (leaf 0xea1b434865) (leaf 0x138840))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea3cc728e3)) (leaf 0x1ba2744a81d))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3d4798b5)) (.fork (leaf 0xfa1ec3585b) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1298a2)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e635c698c3)) (.fork (leaf 0x10aa13) (leaf 0x110619430))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x20238440861)) (.fork (leaf 0x1b22644b889) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e23bc758cf)) (.fork (leaf 0xf21d439855) (leaf 0x1438d6))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x12689c)) (leaf 0x17e2f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ba3546685d)) (.fork (leaf 0xf21a433849) (leaf 0x12c651278))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xc0d7a2f2)) (leaf 0x1c22844e821))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x4f01e)) (.fork (leaf 0x15224444809) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xf8dea25a)) (leaf 0x1d636c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 4 6 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1c2344668c9)) (.fork (leaf 0xba1542681d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x720dc1a833)) (.fork (leaf 0x1aa2d44a893) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f63ac658ab)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x124898)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f636c4d85b)) (.fork (leaf 0xee19c31847) (leaf 0x124e42274))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xb7d68236)) (leaf 0x3785009f1342584701e))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f63cc758db)) (.fork (leaf 0x1021fc3b85f) (leaf 0x159eac292))) (.fork (.fork (leaf 0xb215429815) (leaf 0xf0dda256)) (leaf 0x1101c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ee3646b897)) (.fork (leaf 0xe619431823) (leaf 0x115623444))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x17e2ec4f89b)) (leaf 0x17627c4d893))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ea1d432835) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xe35bf37c)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be35c6785f)) (.fork (leaf 0xfa1b435865) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0xc7d8830e)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x14620c11803)) (.fork (leaf 0x19a2744680d) (leaf 0x14e86c))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xff5f73ec)) (leaf 0x1ba3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 2 2 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 18 4 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(prev h 6 6 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e2344678cd)) (.fork (leaf 0xfa1742d855) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xea1941a825)) (.fork (leaf 0x16625449883) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1181e9)) (.fork (leaf 0xfe1bc3384f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x123896)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b23544c859)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1398c2))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x11a804)) (leaf 0x17e2844f88f))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xf61cc2d83b) (leaf 0x148860))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xecdd2254)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xd619c32863) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ba3344e88d)) (leaf 0x13e2744d88b))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x2023c4778d1)) (.fork (leaf 0xf21d432855) (leaf 0x146685286))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xe0dba24c)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1d61b43582b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xca15426845) (leaf 0xc4581300)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x2102202402803004)) (.fork (leaf 0x13623c45883) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xfc5f13e0)) (leaf 0x1a2334658c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(bitC h 51 1 5 (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 77 [78, 79, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 13 7 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 5 6 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ae35469893)) (.fork (leaf 0xfe17c2d84f) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1721041c837) (leaf 0xea1942a845)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1e61cc29833) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xdbdb024a)) (leaf 0x1ea2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x128649276))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xbcd722e2)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x20220438841) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xf4de2258)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1c23646b8d5)) (.fork (leaf 0xea1b432863) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1a233c668cb)) (leaf 0x1ba2744d81d))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xfe1dc33837) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe214427849) (leaf 0xe65c5388)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1d6394718c3)) (.fork (leaf 0xfa1b43284d) (leaf 0x13666527e))) (.fork (.fork (leaf 0xa212422809) (leaf 0xcbd9031e)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x13a2340e80d)) (.fork (leaf 0x19e27c4788b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x1025fd3f8)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 12 4 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 3 5 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 78 [77, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 7 7 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 23 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1b61ec2d853) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15e27c4780f) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e6394718a3)) (.fork (leaf 0x1da1b43284d) (leaf 0x13766727e))) (.fork (.fork (leaf 0xb214424809) (leaf 0xcd593242)) (leaf 0x17e2bc5582f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1b235c6a899)) (.fork (leaf 0xea19431845) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1f63ac6d8cb)) (leaf 0x1ba2844e88d))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1021e43a869) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xe75c7250)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e6354698c3)) (.fork (leaf 0x1be17c2d81f) (leaf 0x10e615428))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xba16c2684b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x14267d284))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xdc5b1360)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c23746a8cd)) (.fork (leaf 0xf21a433865) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x11d80a)) (leaf 0x1c22844f821))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x5)) (.fork (leaf 0x18622c41803) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x12d82a)) (leaf 0x1d636c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 8 3 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a233c64851)) (.fork (leaf 0xba16c2681d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xee19c1b827)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1de1bc3384f) (leaf 0x13be704de))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xd55a3246)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12263d272))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xb5563234)) (leaf 0x17e27c4b81f))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1f61ec3583b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xe615429843) (leaf 0xee5d53a8)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xce19431823) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1de33c5788f)) (leaf 0x1762744d893))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f63d479873)) (.fork (leaf 0xfa1d432855) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x12789e)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1d61bc3584b) (leaf 0x13e84c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x11f88e)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x640a813024043084)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x12f8ae)) (leaf 0x1da374668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 10 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 1 4 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x105e04406))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x13e25c0f817)) (.fork (leaf 0x16224446889) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1e23a4728a9)) (.fork (leaf 0xde1ac3384f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xb613425843) (leaf 0xd159b244)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c23646a8c9)) (.fork (leaf 0xea1a432825) (leaf 0x11e635270))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xb155b2b4)) (leaf 0x3705e09d1342504601c))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1478de))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xea5cd252)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1e636c698c3)) (.fork (leaf 0x1021842f821) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xee1cc33863)) (.fork (leaf 0x1b22644a889) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0xfa1d439835) (leaf 0x144e82502))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xdf5b736c)) (leaf 0x17a2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1fa3746689d)) (.fork (leaf 0x1d21a432849) (leaf 0x12de54278))) (.fork (.fork (leaf 0xca13422843) (leaf 0x11e88c)) (leaf 0x1c629c51883))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x6604c)) (.fork (leaf 0x19226444809) (leaf 0x14c868))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xfadee25c)) (leaf 0x1d633c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 9 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 0 3 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 16 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 13 4 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e234466851)) (.fork (leaf 0x1ba1742a81d) (leaf 0x10c611266))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x7e0ec1b833)) (.fork (leaf 0x16a2744c895) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1e61dc39863) (leaf 0x13f677282))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xd8daa248)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1c23746d8cd)) (.fork (leaf 0xde19c23827) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xb956b236)) (leaf 0x14227c4e899))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1021fc2f83f) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xf25dd256)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xd619c31823) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ea3cc5a8b3)) (leaf 0x1b627c4d88b))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1e638c59873)) (.fork (leaf 0xf21dc33837) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe45c1380)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be33c4f85f)) (.fork (leaf 0xfa1b43584d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x101147) (leaf 0x120890)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1322240c809)) (.fork (leaf 0x19e2444788b) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1005f93f0)) (leaf 0x1da3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 11 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 2 5 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 14 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(pinD h 7 1 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 22 7 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x131832))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xba1540e815)) (.fork (leaf 0x14224447889) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1da39471865)) (.fork (leaf 0xe21bc3584f) (leaf 0x13866927e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xcf597242)) (leaf 0x1de2fc5782f)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1ca19431825) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1da3ac728e3)) (leaf 0x17a2744a81d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3d4798d5)) (.fork (leaf 0xfa1ec3985b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xc214426849) (leaf 0x129822)) (leaf 0x2023045e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b635c69893)) (.fork (leaf 0x10115f) (leaf 0x110619268))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xf61cc2d853)) (.fork (leaf 0x1722644b889) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1da3ac6686d)) (.fork (leaf 0xf21d439865) (leaf 0x143856))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x12681c)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1ba3546689d)) (.fork (leaf 0xe21a433849) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc05792f0)) (leaf 0x1822844e821))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x4e01c)) (.fork (leaf 0x13224444809) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xf85e925a)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 8 7 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(bitC h 46 0 0 (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 4 5 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1a233c48851)) (.fork (leaf 0xc21742681d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1622bc1882f)) (.fork (leaf 0x1aa2744a893) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1d638c5586b)) (.fork (leaf 0x1021c428831) (leaf 0x13de74282))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x124818)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b632c4d85b)) (.fork (leaf 0xde19c31827) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x11b806)) (leaf 0x3785f0a013e2684b01e))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xf05d9256)) (leaf 0x38c398670c818e30843046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b235c63897)) (.fork (leaf 0xe619431843) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x14227c4e89b)) (leaf 0x1b62ec4e89b))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1ea1d432855) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xe35bf24e)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1be35c6789f)) (.fork (leaf 0xe21b43584d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xc758730c)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x12620c09803)) (.fork (leaf 0x19a2744888d) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xff5f725e)) (leaf 0x1da374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 18 3 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 14 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 6 5 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1c2344678cd)) (.fork (leaf 0xba16c2a84d) (leaf 0x1328b4))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0xda19416825)) (.fork (leaf 0x340580a012223846010) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3d03c0748e61c832054068)) (.fork (leaf 0xfe1bc3582f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x123816)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f23646a899)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x139842))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xb355f2bc)) (leaf 0x2f05009d1342504601c))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0xf61cc3583b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x12a8a4)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x2023fc4087f)) (leaf 0x13e2744d893))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x2023c4778ed)) (.fork (leaf 0xea1cc2a835) (leaf 0x145e84506))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xe05b9370)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1d61b43584b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xca15424845) (leaf 0xc3d802fe)) (leaf 0x1ca2a4528a3))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x79072)) (.fork (leaf 0x19623445883) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xfbdf03de)) (leaf 0x10f1cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 116 [115, 114, 120, 100, 84, 52] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 0 7 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 5 5 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 21 5 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xc217c2781f) (leaf 0x10d613424))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xda19426845)) (.fork (leaf 0x1aa2744a815) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1e61cc31833) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xdb5af24a)) (leaf 0x16a2cc4a835)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x398370680ce18823026) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x10210418821) (leaf 0xbc5712e0)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2023f4768dd)) (.fork (leaf 0x2022043c841) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xea15429815) (leaf 0xf45e1258)) (leaf 0x1d633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xd219431845) (leaf 0x11862926c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1be35c678c7)) (leaf 0x13a26c4a81d))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ee1dc39837) (leaf 0x14c691520))) (.fork (.fork (leaf 0xc214427849) (leaf 0xe65c5250)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e63ac728e3)) (.fork (leaf 0xe21b42682d) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xd212423809) (leaf 0xcb58f240)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0xba1340e80d)) (.fork (leaf 0x15e27c4788b) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1025fd260)) (leaf 0x1da3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 12 3 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(prev h 3 4 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 7 6 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 23 4 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x19e32c6384f)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x103e00260))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x420740c815)) (.fork (leaf 0x19e2bc4780f) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1da1b42682d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xd216424809) (leaf 0xce595242)) (leaf 0x1de2bc5388f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1ca1d432863) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ba2844e81d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1021e42c839) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xe7dc8250)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b635c698c3)) (.fork (leaf 0x1be17c2781f) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1a233c2884f)) (.fork (leaf 0x13225c4a889) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xdcdb2362)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1c23746689d)) (.fork (leaf 0xd219c32829) (leaf 0x13c848))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xbf57723a)) (leaf 0x1c22844e891))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x7)) (.fork (leaf 0x18624c41803) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xf75e725a)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 8 5 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 15 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 4 3 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1c234467851)) (.fork (leaf 0xfa1742d81d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1aa2644a893) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1021c437869) (leaf 0x1418d2))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xd5da4346)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b634c6585b)) (.fork (leaf 0xee1bc34867) (leaf 0x12363f272))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xb6565234)) (leaf 0x3785f0a013e2584701e))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x102a03) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x12b826)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1be3646b897)) (.fork (leaf 0xd619431843) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ea3545a895)) (leaf 0x1762744d88b))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ea3cc71873)) (.fork (leaf 0xfa1d42a835) (leaf 0x148689510))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xe2dbe24e)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1be36c6789f)) (.fork (leaf 0x1d61ac3182b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xce12423843) (leaf 0xc6d8623e)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x19a2444688b) (leaf 0x168eca592))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xfedf625e)) (leaf 0x19a32c4684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(prev h 10 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 1 6 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 14 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 6 4 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xc21742d84d) (leaf 0x106e06262))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x14227c1081f)) (.fork (leaf 0x1a228448889) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d239464869)) (.fork (leaf 0x1de1bc35867) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xd259d338)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1ca1d432845) (leaf 0x11f637270))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xb255d2b8)) (leaf 0x3705e0a013a2684a01c))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ea3cc5a875)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xeb5cf252)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021842c821) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x102139) (leaf 0x2023e440879)) (.fork (leaf 0x1b22844c889) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1de3ac678af)) (.fork (leaf 0xea1cc32835) (leaf 0x145683504))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xdfdb836e)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1d61bc3686b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xc357f23c)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x6a054)) (.fork (leaf 0x11e23445883) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xfb5ef3dc)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 9 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 0 5 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(prev h 13 5 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 5 4 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 21 4 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xc217c2d84f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x20230440841)) (.fork (leaf 0x1aa2d44c895) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1e61dc39833) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd9dac248)) (leaf 0x3642e85b0b416628849032)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xba56d236)) (leaf 0x1822844f89d))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x2022043f841) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x12c8a8)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xe619c31823) (leaf 0x11762744c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ba354668c5)) (leaf 0x1b62ec4d893))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xfe1dc39837) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1288a0)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x2023846e8a1)) (.fork (leaf 0xda1ac2682d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xa212423809) (leaf 0xca58d240)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x19222424809)) (.fork (leaf 0x19e27c4888f) (leaf 0x14f86e))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x1308b0)) (leaf 0x1da3746684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 11 7 (by decide))⟩,(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 2 7 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 7 4 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x105603262))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xea1541a815)) (.fork (leaf 0x1a224447889) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1da39462865)) (.fork (leaf 0xe21bc3382f) (leaf 0x140850))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x122894)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1f23646b899)) (.fork (leaf 0xda1a432825) (leaf 0x1388c0))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f63cc758e3)) (leaf 0x1ba2744681d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3cc728d5)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe95cb252)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e635c69893)) (.fork (leaf 0x10c15f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xd219c32863)) (.fork (leaf 0x1422644a889) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e23bc758af)) (.fork (leaf 0xf21d439835) (leaf 0x144681286))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xdedb624c)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1fa3746a89d)) (.fork (leaf 0xe21a432829) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xca12422843) (leaf 0xc157b2f4)) (leaf 0x14e29451883))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x5702e)) (.fork (leaf 0x19224444809) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf95eb25a)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 16 3 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 13 3 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 4 7 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1a233464851)) (.fork (leaf 0x1ba1742a84d) (leaf 0x133836))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x7a0ec1a833)) (.fork (leaf 0x16a25449815) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13e675282))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xd7da8248)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xce18c23827) (leaf 0x125643274))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xb8569236)) (leaf 0x2f85009f1342584701e))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1021fc3b83f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xf15db256)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ee37c6b897)) (.fork (leaf 0xe61ac33863) (leaf 0x13683c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1de3ac578ab)) (leaf 0x1b627c4d893))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1f63cc69873)) (.fork (leaf 0xf21dc39867) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe3dc037e)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xda1ac3284d) (leaf 0x133e604be))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xc8589310)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x18620c21803)) (.fork (leaf 0x13e2444788b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xffdf825e)) (leaf 0x1da3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 11 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 2 3 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 18 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(prev h 6 7 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 22 6 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a233c66891)) (.fork (leaf 0xba16c2a81d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x7e0dc17827)) (.fork (leaf 0x16625c49883) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1f63b4758cb)) (.fork (leaf 0xfe1bc3382f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xd45a1246)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1be3746d85b)) (.fork (leaf 0x390360680ca18822024) (leaf 0x12163b272))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xb4561234)) (leaf 0x17e27c4d81f))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ea3545a875)) (.fork (leaf 0x1f61ec3985b) (leaf 0x1488e0))) (.fork (.fork (leaf 0xb615429813) (leaf 0xed5d3254)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe619c32863) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x17e2bc4f88f)) (leaf 0x17627c4e89b))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x2023c4768d1)) (.fork (leaf 0xf21d432835) (leaf 0x146685508))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xe0dba372)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c237c6789f)) (.fork (leaf 0x1d61bc35863) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xc4d82302)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x610a212422843084)) (.fork (leaf 0x15623c45883) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xfcdf225c)) (leaf 0x1ba344668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 10 3 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 1 2 (by decide))⟩,(up h 79 [77, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 13 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 5 7 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ae35469853)) (.fork (leaf 0xbe16c2781f) (leaf 0x10de14426))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xde19c27847)) (.fork (leaf 0x13e2644b893) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xdbdb035e)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xbd5732e4)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x2023fc778bf)) (.fork (leaf 0x12622c41803) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xf55e3258)) (leaf 0x19e3346584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xda19431845) (leaf 0x13783e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1da3ac668cb)) (leaf 0x1422744a81d))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ee1dc33837) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe6dc6250)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1d6394718a3)) (.fork (leaf 0xfa1b43282d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x121812)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xda1341680d)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x102dfe260)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 12 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 3 6 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 23 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4084814c39f07363e32813c9cb085a409603f80baa04715e44e85021862e3f9280fc9cb085a023405d501d874a0e8c7c6501b86e20ddc7c850199c9239627eecfdd194d405e7ee8ca4a02b3f7465150139fba3282808cfdd193d3f3e7e78bc0a01f3f3c5df500d9f9e2ef2805cfcf177540267e78bb89f6b3ed45d950079f6a2ec2802cfb5175d400e7da8baca0033ed45d54fb99f722e5a7ffcfb917293ff67dc8b929ff73ee45c84ff99f722e3a7fbcfd1170d3efe7df8b349feb3efc5994ff39f7e2cc27f8cfbf165d3f2e7e58b149f8b3f145824fef9f8a2c0a7e3cfc715ed3eee7e38af49f6f2b9c7db8fbb15b13fb67db8ad49fd727243d54fe9938e0bc27f3c9c700ad3f8631e86391fc13f9620d84089fc719d44d9876a9fc3272c01e80ba9d4f3a9c7c64fdf81c627327eecc9b1f3632727edc1a7139d3f6603f80769faf24144838f8e9fab26b44994fb193a60cdc741833e9f672c345878fc18c76023c4eb4fbd8c8a27627dccb8b1f322e327dacba717523f0e09d89d09f932f0c0af8bc49f9f2ed47d08bb69fa72ddc5ba8b4b142a2d327e8cb391fa23f347df8b711fa62c9459a8b451fa23efc7e58b711fa62dcc5ac8b5b16962d345a08b331f9e2c8a7e9cb6316c22c6c5098b1c9fa33f447e98fbf166e3f345948fc916323f145858fc31f6a3ee47de8fc11f663ec472b8e5515353ec67d88aa89f673ecc55b4fc19f822b027decfbd159d3ee67dc8ade9f6b3ed45774fc39f862bf27e9cb3916913f467df8fcd1f962d745af8b4b169a2ce45a28b35164e3f3e58a8b0d141a2c3a7dbcfb715863e545624fb79f6e2b1a7dfcb2b1f3e2cb27e6cfcb1f922c5a7e5cfcb1f9a3efc7dd8fb715d22bac5718ad715b22b4c5638f2315893f367e38af89f973f145834fc99f923f1c7e18afa9f933f145844fc795e23e745794fc595fe3e5c5804fc39f6a3efc5764fb59f723ed456e4fb99f7a3ee45664fbd9f823ef455f4fc19f823f0c72a8e5315313f0e7d88aa69f833ecc55a4fbf9f6a3eec56d4fb59f723ed45654fb99f7a3ee455e4fbd9f7a3efc7298e51152d3efe7d88aa49f7b3ecc5594fbb9f6a3edc5644fb59f723ed455d4fb99f723eec7288e4f15293eee7d88aa29f733ecc5584fb79f6a2ae47db8fb91c9a392c5484fb99f622a7a7dbcfb315593ed67da8fb71c9e39345494fb79f622a827dacaaf1f67271c5554fb193862a727d7c00914b6002a7d6c00914b2002a7d5c00914ae002a7d4c00914aa002a7d3c009149a002a7d2c009146e002a7d1c00513ee001a7d0c00513ea001a7cfc00513e6001a7cec00513e2001a7cdc00113de000a7ccc00113da000a7cbc00113d6000a7cac00113d2000a7c9c9c9138a278a7c8c9c7138627827c7c9c51392277a7c6c9c3138e27727c5c9bf00153e264dd800a9f0f257c0054f8592ba002a7c1c95b00153e0647b800a9eff23d40054f7d8f6a001a7bdc7b3000d3de63d880069eef1ebc0034f758f26000a7b9c79100053dc63c780029edf1e2c0054f6d8f12002a7b5c6ed000d3da637580069ecf1ba40034f658dce001a7b1c6e5000d3d8637180069ebf1b540014f5d8da6000a7adc6d100053d6636780029eaf195c0034f558caa001a7a9c653000d3d4632880069e9f193c0034f4d8c9a001a7a5c64b000d3d2632480069e8f191c0034f458c42000a7a1c61f00053d0630e80029e7f18640034f3d8c2e001a79dc615000d3ce630980069e6f18440034f358c1e001a799c60d000d3cc630580069e5f18240034f2d8bc2000a795c5df00053ca62ee80029e4f176c0014f258bb2000a791c5d700053c8600385d500093c7e00385d300093c7600385d100093c6e00385cf00093c6600385cd00093c5e00385cb00093c5600185c900013c4e00185c700013c4600185c500013c3e00185c300013c3600185c100013c2e00185bf00013c2600485bd00153c1e00485bb00153c1600485b900153c0e00485b700153c062d980089dff16c40044efd8b5e002277dc5ad00113be62d480089def161c0044ef58b0a0022779c58300113bc62c080089ddf14ac0044eed8a520022775c52700113ba622c80089dcf115c0044ee588aa0022771c45300113b8622880089dbf0c1c0024edd860a001276dc30300093b6618080049daf0bfc0024ed585fa0012769c2fb00093b4617c80049d9f0bdc0024ecd85ea0012765c2c900013b2616380009d8f0b140004ec585860002761c2c100013b0615f80009d7f0aec0044ebd8572002275dc2b700113ae615a80089d6f0acc0044eb582920012759c14700093ac60a280049d5f050c0024ead82820012755c13f00093aa609e80049d4f04540004ea581560012751c0a900093a8605380049d3f02940024e9d8146001274dc0a100093a6604f80049d2f02740024e9581360012749c09900093a4603a80009d1f01cc0004e8d80e20002745c06f00013a2603680049d0f01ac0024e8580d20012741c06700093a0603280049cff018c0024e7d80c2001273dc05f000939e602e80049cef016c0024e75804e0002739c025000139c60028023000d39be0028021000d39b6002801f000d39ae002801d000d39a6002801b000d399e0028019000d399600080170005398e00080150005398600080130005397e000801100053976000800f0005396e000800d0005) (ReplayFast.packedGroup 6 0x3e542f14fcf8df21bc47c74fb79a1e0e2468851bba3763edc7e78fb51ffe2e947dc8fbf16723fd45a08ff71fa62d527dfcff71fa63efc5ac8b6f1fa22e227dbcfc9179d46ee5e88bde9f8f3f245e64fff9ffe3f1c7e28b6f23763efc5ad4fc7970a3f145b58b6116c62e0c5bb8a1716e93f168dd8b57167246fe7f98b3ca3773fcc7fa8b429fe73fcc8dd91bf1f8a3f1c8de8fb6a37f3ecc58951bba3522c828ded1bd23762734570860515c546f64ea91bd23762734571860315c146f64e78ae300aa2b828ddcae1222a2b8a8dccc8d1f4a323a8dbccc71f4633228daccd5236a335418d8cd6a36b274c8da8cd5064e335a8dac9d50f7e335a8d9d1b3139a36442218d92a36736448658d929f9737b48918deea16342c470c85591c2d42c685889daa36338e47d68e3a9f9b39047d78e429f7f3fd45a38fbf23523f345924ff59fea46c47d98fcaa36346a45914fb3961a3ecc4e5808b161d46be4ec91af19760bbc65c51af93aa32e43d48cbaa35b08844e851ab825e06d40d751a9963641f458e51a796ea2ddc36486c51f2546960408076a3473e4c7cf8f90a343232446189e6a33f24ec5408934a33b45a48c8519b908a18ac31151999f8641f411051978cb619747c751958f76251c49c5193872e20844e951918f9a1f4c204518f939e1c447b18f3f1f2546364eb9189150e217a7abc9cd1e9a3d5c353518ba30a1d0c84b518990ae275a8c3c1cd13c93d8e4e7911f1ec61c428c2c7450e9241628c1c399071e3e428c0c9d30a0e3ec289ac9d1026244d28bfc9cb0ef23e2484a517d8396061a8bdc9db12ea2a1c4be5179845627428bbc93514de24f28bac54513b545ce3c086a4a2e3275480d8f9122df0114840516d82ba13dc0c5516b91fa23fc7c751698f76108c4e9516780960d8a8b2c9cd0d523d248b1c6b51f25458621f840aa29f274c1178231046a3e441c5914f13c9457e0e881d31f1945762d0840aa2b73b3c7c8515993ca0a741178226a2af1a644e55155941e08228a9c2310242082a8a8d03b1f2200d4062514f93a613ac1c6833ea29b074c03b514b8f961f447c75115a22a01444e7514989e2119c24d514788c212748a2c4c5098e3e428a1d0cb1399450641788351f2544fe4eb87a1116e21044c79136a27b3e8c77b8ef5061144ee4eb885d14f2217a7a4c9cd0d523d243524eb59d523ad425d5139a0360ce289bc85913ad44d61188228a26708841138ea9226308cc7c8512f811202ea896c899113a3e4a895c9d71f26189c823885ea2531c7c4f35127928e1f0449a5125840a282410451238a06252c4e951218246423a88fc70f139d44762638123093d446e2638123094144660c68a27030d445e25f8a2109714456029860713a9444e4e8853d0a6a0882888cc45048e311a887c6cb0d9a279a886c62b0d25421e42a9086a217198445750b19c2e3864858899513ad442638a8a5f0e25441e448888d1f2544163e089051269440e2b483d0a203287c0d650ff90ea276287ec36713a943ee5fd8c10a1f3311411b8c46a1ef239c45750f594c21aba879c87b14d221d2878c0e7139943be43089d6a1db119484450eb8abe0822874c9cf2136288483150df905a437a873ce011f52380a872cf471e9e1ac2871ca3304dd43864e682a101d1427e14f909ea1bf1ae447c50dd81d2273286dcf930f3a218286cc9cd1422038a86bc97914ea25fa7dec40b1492101a83ed07d1f7a273286acd331a8d434e6ce8fa71b3d43464ab893ea19b388c86650cf939a0a9c07150aba15638b2866d0ab1c5542e685c89d6a19723c44ec50c988be42ea862d0c50d55431e1388a2f04d9431652f86aca18723cc30090a2a183196c31150bf8f4a21e285ec55b0a8942ee4ed8579211142e61ea8a3d07ad42de4ab8936a16b24e45478936a167374c2648dd4a163385c2b58e18a15f20545318812a15b223c4f350ab9c4e3eac71450a3a1462732850c9cd0c024282854c7e30fd6203a853c7350e663e3a84ec84f213942964d589c0a1471a9453586a6a14327343c0865f0d49425684a89caa13f079c136509d909a3e3a84dc1b1139d42660ed826ea12f206c40e89e6a12b1a4c5358690a12726844d189e6a1231e9c405508f893e28f4250508993b60754844508d988a08f4623508b93aa203453e880aa09341244eb50898aae151a843c8531f1d42164ab90838f7624da840c9d5210228fc1b3508186d6275283fcfab0b1141f604b89d0a0f70a9c13b50798a86276a83bc41513c941d6188830b1f1941ce4ea8f9320b21e944095071811a18f44eb4eaf8936128c75784c51f2141be4e781390a2a3f6a821c31d208541b609c84b4a0d7276c3979069932625da833c28103b609ca832c1cf04ed4186830878ca0c706ac4e750618e86417e3a09058a0bb264c4cb83d0a0b7272c0448281017d416640f88191f25415e34b89caa0ab15e429f505391ae238c4f350518af62742823c87f208d413e45c88b113cd4136211840920970e9c1d48f8ca0933dec42e904791063e4a822c69b1395410e18a8f8ca08327442bc903f812a088281ec63d0c72272c061903b81da03bc7c85039946a1cfa81bc99f1326151a81ac839107a3e3a819c9d10456288c1134fe18c723f8421189caa06302544e8502f9f8602542bf8220a05b20444ea4f7b93ae21647bd885ca057)) (q (ReplayFast.packedGroup 6 0x3f267e48bc69f972d948d8cb3b169d3fc65698ff09f9b2b447f85019a0323f348d88e3e9f9b3f347235019a0323f2c8d88e3c9f973f3472250e7a1ce37fc7e58df4a1cf439c70451bda37a37f47e58df2a37b439c7034fed9fda37ec7e58df09fdb439c7024fbb9f7646cc6cd4fbba1a6369a7f7cfef236636627f7d0d31b493ece7d991b31b293ece8698da09ff73fec7d991af19893ece8db8cd29ff746d46705003a0063fec8d78cc29ff746dc6685003a36a337a802d005200646bc6605003a36e333a802d1b519b940368069005235e32fa802d1b7199940368da8cda9fbb3f748069201191540368dc8c98a02f405c8069201191140368dc8c96a02b40548069201190d40368dc8c94a027404c8069201190940368dc8c92a017402c8068ffd17424012805cfc9179546a68d4900b20063fec5cf51a99f922f227f8cff123523ecc7f78fbb1fda46f298bcd87084a3612865d0cb139a111c4ea88ed13b1456e7cd89d3067e3ec48ad82caa0c3274c4e58039017a02ec19a8a07230544a6440887d2252411a7d2cfa50eda41828e6c5570ada15a48e65133a26627428a6cf97012a453298ac27f024e0822908c41f24214c4e20f89d7131e4842988cf970c62188a7d6cfad135226f28a1cf9700fa01da8f8c991132e264c8f884a2a61f4c3c2219142a61f227c206530da33e24ec29189d4a6173e64231811d022d4c267cb809500ed47864c891e0a3373e5c8cd5155846204848aa9152a60f078c15085a102d209e28bec03722f94c167cb914ca243131c89053039f360b4c23082caa6032384476840ea5ff3e640b18135022d42967d790a4a21b272c331910ca5fb3e5c86050a9a152275297dc9a520da2742861d0c313994be61409064a5ef1c740e18b7716ea1af435d9205020a272a7d4c50d1f52132c1be852ca5eb09bc5148272a5e710847d684f30b1a16aa76aced51dba127a978cfa1098e04bc0da812302954bbe0c58a1903194bb64ed85471496150a86cd0d921e142be85789d4a5d73e7c05652e98e22273a973c717139d4b962a389daa5c714fc4ed52e19f4a1e3296fc713139d4b7638a89cea5b70f444eb52d99f361e527d5cfab134d4b5e40589d4a5ab3eb42d552d3817e272a968c69313954b3e34a89caa59b3e7c32c52cb90be275a964c87913b14b1e43d89d8a58b216c4eb52c39f360b2a960c85d13ad4afe7ce861aa57b3e9c47c52bb900a274a95cc80313a54ade40a89d4a56b204c4ea52b3901a2752958c80f13a94abe7cc8116a55b0f3c4eb52ab87a6275a954c3d513ad4a9e1ec89d6a54b3e9c22d52a387ae275a950cf9700ed4a7e05c89caa53b030c4e5529b8176272a94cc0bd13954a5e06089caa52b0cdc4e952939f2a00a2948c1ad139d4a3e19a89d2a51b3e8c184528b9f42052a944cfa90a594a1e0d489cea50b3e6436b5283844a2742940c22713a149fe11189d0a4fb3e9415e527b8452274293cc36513a949de19f89d2a4eb0cf44e952738672274a938c7fd13a549be3ff89d2a4db3eb44de526b86da2752934c36313a9499e43b89d8a4cb21cc4ec526392f2276a930c97d13b5497e7d789c0a4bb25d44ed525b92fe276a92cc97b13b5495e4bb89daa4ab03844e6525381be2732928c54113b5493e35589cca49b3e5c311524b8d5e2732924c6a51399491e35689cca48b1a9c4e651bf8d522732921cfaf0b693f1626584cd13c93ff67fe8fc516fe2e045bb8b751fa6490c7e28b7f1fa62dd45bb8b810d762d8c5b38b51167246fa921c9cb01ea2d845b38b51167246fa7e2cfc5248649147e28b39237e2d4c59d8ff123523ecc7f78fbb237a3fb456889fd15a549167e28b4d16a22ce48df524396962d4459c91bea483073c91fc2a104f148f66b091071ac548ee4e587710c72415a91cc429116e102a91bc9cf025a06d484d523588d23e32919cfaf0b2a16d2918c0e5139948be7ca87bd0bfe178a916c9cb01e602f2915c8951136279a914ce871f21489e49d8a7f126546f68de8ae4a16342c470e5225a162386a7e2cfc516d93ece7d98b10a35346a458f5223837a1c9c4e7522193a600dc7448338a29f08cc11889d31f220b648a7833ea43f0c5c18d830d23b224ca90ec9d70f42233442c521b9002274a90cc1d92349485e6fb85231bf148561038a1d0415484e28e850d13c948464eb84230852274c907c7a110c1483668783791a2146967cb839f2349482e6b088851ac5482604a89d911ca2732903c9d3066e3b5419c52058e4a072c7c992039f463e42900cc81238a31fa8ffcc55186230e28fecd0f104234428fdc9db1246249c4bb51f98676274a8fbc139097947d64e9833f13f60cea8f9d04b0a9147c616e89d6a3df274411491ad097a3a5c8a251eda22a18144e651eb93aa204c25d87a913b147a62ce8278a3cf06bc4e751e5931a261c4f351e38c5a18bc31489d71396107c05d51e19326265c4eb82dd0935477e2068a43080d47764ea830d087e45c28edc957229624ca8ecc95713a9475e16e856909354756440887d13cd474e41d883f20ab41544ed51d185b2131424f51cf9396030c4fd80bea39b25ec8e5c83b13ad47264e8822f0451471e20a84370821471615289d0a3870a1413751c1850a09bc7e8c1f103de3e327fbc15d04dd3fd61f0888513ad3efe1b489d49f731bf437f8f8e9f6b) (q (ReplayFast.packedGroup 6 0x44b46b1546f8fd244daa36c127094151ae4a990a49ea743bc7a99136a8d31e5c96c54678a4a273aa32c325063e3e32a31c1e303ca3e32a30c29904e1517e0eb81d91f19517604992eaa05b27549588a7b2059516e2fb92b0a8b334dc69f545797ea1c745fb54239b8a42cc9ac8dcb1bb2508aa2acca905c632aaa29c2d51f1951466c293891b0d513e654937b195550862619420a89b40ec94c544ba4b22a3c93154499e664b72a23c601139951167ab92c0a0e341c431c929aa8872ddc5ba810502163e42a20d2851f1d50fe7c786d9250950f628789e4a87735646b6543980f24a82a1bcd6d1af950d678d8f171e6a463aa19c04d275150c64ea89d90f4a4b1c7be92b6a85f3bac4f2542d93aa41647c987a5256d50ae20f8408a82b50544ea54299b7a372c6ec5427887e101a7facff51f2150966fb85251bf1508e9b091b321564cbc80790cd1ff9508626089e4a83f1e9c3cc88fd25b150767e184b4a8370a844e65419881a29142045417984630e2a0ad41314f627542fc89572059504e4ea85f912ae4ac2a08c62d2499503e31b8862a81b1e947c9540b8982143c25e54098c524932a03c41f081950161368a2704e5500e2f38fb4a803492c53491bea1b7275c82490470c6e436a9ffc5eb0d6a455a9fed0471f261e7496553fb939a1acc320924ea7f3276c0ed93f78ab649429fac9d70f42267489b53f38c8649329f8c50b09d14fbe37d91c2a7db09f414b8272a7d727341509252a7d320a441389e6a7cf275c4ce921ca7cb4dec16f89d6a7c725344a0893ca7c3274c27b803925294f7e9418a1f25014f767c793cb1f694f6e0f681eb270d4f664828fd71f723ed27bfcf7f1f0a279a9ebc1e727213e167c28f87126d4f564a6894312794f4e0c58a1b03214f46087810d13c94f3e4c789db0ab207548ba53cd8bd23ed29e5c6f30dde3e3a9e4c1591f194f1e14f8278a78b4b5c9588f77231d4f0e23184611f194f06016912ea77f3e348af93baa77b242423c89daa777046c0a692aea7731bd49dbc95712654ed69398a3b24e94ece4eb87a126f14ec62b5855524b14ebe29893aea0c73f044e552ef837200dc9775101939e440483153af8ad6495a91ac467246944be4e5828d225d4eb6093850105ba475c5278498a7570b4496153a9805a054494953a783da07ac7c653a593960a3403e929aa747274c0189394a74304cc957539f88ee11d47c6539d8a02049c9cdc187144a06229ccc1b503723e429cbc08925b54e564e982dd0a024a529c9c5550a914e4614f8285029e09e2982c07d26094e3e01b81b903194e364ed898f11f6495a9c5c66d24994e2621988cd13ad4e1e195832d1f194e1604489d6a70724044818f8ea70324049bfc7a725b14df69be88bd085e275a9bec8c113a54dee17087a313a54de64eb88b7226d4dde4e5929d14164a629bac08525a54dce6db8dc89f6736b46c48fb2a6e335946bb536f9a76355a9b6cd3b1aa14dae68a8d2a9fb333a467f51b799d234128dcd1b9236d4c6e6258c5ea647312c6325319a63230d2808cc1f1869403660f8c3a9ff33fe46084fc99f922fb2809cbd517d94c9e7e48be6a6532f545f3532ba64a4cac6b35325a64a4ca46a95325a64a4c9c69e5325a4024c946965201a35e480468b51afa36a46bc68051b5a36a404c8069011196146d68da8ceaa0274c84809932318ed4c8698f932118c14c7e98e931f18994c7698c931d186d4c6698c931b18414c667fc931918254566518855313a2153c8ac4ff9a0023fe45fe50019f9240045f4501d9f2e398480e8fd89f9340247e48bd6a0eb397472d8f95009641d401450df918e3e9c86f5369a19611229b3cf9700fe079403b51a38732208c415838f2345481638e81c32409430642786291f2e1cc432190c0a6cb1e1c39c536393721eb2858c2b100b146c622681129f97169c1f44ff38b4e095a7ffcfff1fe546a67ff8b6723523f2c5be50099ffe40248d88b68a1cf439c858532da65a42c2998d0e726614d869969330a6bf37446ef535d9b9e377a9adcdd11bb94d666e78ddca6af36cc6e153559b6637029a9cd811f754d466af8d72a69f35746b9534d9abe35c29a5cd5d1ae14d266998d48a68f342c69053459a1a34829a1cd0d1a454d067fd8cf49fbb31ac7ee533f98da3f7299ecc4118ad4cee6218c58a673306461551bba376302299bd1bb180d3fce5b390089fff3ffc7f98b3e9fff2cec5a950199c6240627fece2f2031401e7188e34a01f38bc71a5335a66a2fc27e3d33517dd46ee99a91bb17e5402e8058bd8a66b4cd47e3900f200e3ff47ff8ba2a66b402c5ee5333a0162f6a80cce33203142ae71290aaa163385485853319c2642c2912ce1124494cbe7079224a1cf37ac873532d9bd2439a8decde7237946ce6f291bc9fdb378c7f64fbb9b1e3eea7f7cd8d1fdd434e6c590d32366365a869d0d31b454cae6a793299a724c9e69493259a26480667e91afa36a339a7fdccb71ff5400e65a9002a00b32cc80251b7995e40328dad011236a46dc65691af197946de8db8ccaa36b46d466c4fdd98fa3f7280bcc7b202d405663c9014a37331d48095011a64640448dc8c732402320a8dcd1b919214c8e62e932198924c7e619931d983a4c6e607931997f23fe65f290019f922f4a804cb7b23513f267e58fc9201240045ce8b791ff1) (ReplayFast.packedGroup 6 0x541686588e52a0a2732ae0c04521b156fe80d91f8ab7b1dc431c92d0a0c7022c83155bb80720622adcc88513b144e64e9830f22713d967b292deab6f274493d8a1125054a464e792911402479aadac11b2b670a3410155b1806a3e42ad7c0f124f956b61558fdaab5755544e855a98246131c25255a79fbe3a5492955a599f2275468c8d1b23fa33947ec55a38dea273aad0c9d3007213ec94a559f883e0e84a0c5385a7120a04a7f80c511964e12acec66f27e5566e4ed857f13b2212492c5599a5363a6c94c54a78b42529aacbcbf517ee070c0e58f90a2c71acc8b1559585ba4172ac9c9d305ba13bc94a559183123aac0c5558f84063ab4103558d93a60b5c93b558b8c0246faac4c0f101e627928f6c05523da2752ac3d1c50542493aa78cdc526b24d8485592171b9637648d9932f219a26c4a785585898a560e16c8498ab033a8474d8200aaff049cabec0312af7056c0c455798f520bbc4ea557783ee07d424d55759ffe4024a6b8b60aae7412cab8c557258d55be814942aaadb16749c6556ba38a49eaab4c55b25b5559e7d08f92aacb275c4c994c6a7cb4f944e94fb3a6f63fc496c535393aa254440e902ca847275ca6192c4a01750945f189cf17a252448058beb17fd485e90b9422a65b485c9965317a62e4d4aa5cd4b9262e3eca7f6d2171fd9434e98b90d2a667509499951b9a89e46e28dad425289e51548da8d04a00b513c802531fa84a515498f8c64a007513c8015341a89e4d02ab1d42520153f26a2a94251f914cd6a129334a35f5094a279455235d4c66a12945526314c76a12945526394c96a2a944f284a4c92900d455284a513c9008d2aa64f5154a129326a6435094a2a93209ff35094a2a8ff8a0035094a2a9000a0135094a2a90089fff5094a2a8ffea6734cdc99c5361a42e4d82873d21721cd4cc690b9330a37b485c8de51b3a42e46ca9abd4b926ad4d56a5c93549fdf4c5c7f74fbba62e360c7dd5561a97236baaafd4b91b61557633186671f1d556e469926ca6f74dec17189d6aab315f42888441055a164c92155578cc6199c7eb5555826e4abaaa9c2a125f1554626e91232169553e3b8952eaa9b3e448a282db0939552e0c48e81031d55260b181651f19551e26e91232169551609c927aaa87197437c8fb4aa83275c7c7952b0f2e44daa9fc65d0df24f32a9ec16902d63e32a9dc6fb23b554e687c8c52aa6f25044a289e6aa6b273478d85f522c954ce3a587471f2554c6142815d031154be3c086f50ed54a5e94b89f925a554b69628a77258154ae42188451f1d54a676b8f90aa4f00e4146939caa4b343c8d18d10aa47272c211802f2535531645d94c4aa43274c01793b4aa3f0c4c18c8f8caa3b0a0497a551b82ae470aa8cc9af2771545e4eb841f217154565bb86bb16e940862d09020aa27273c3c092e6aa234e0c7c7879b1221543e14f8274a9b7374ca6d8dd4aa1b0a84139550b91f626b492d550986e60dd44f2550791c222baa82c9d5046608c48b89503a0360ba49354fc1a6f60f2c7e09136aa0302240459136a9ff272c94c8a09252d520ea4189d8a9fb020c119820aa9f7273c14f94f98272479aa4fc569293d53de39689d103d20a7c13b54f5a41a340ca28cce319d93f3668c8d1b241a338c7ec549ba1564cbc86694f09fe31edc3de8f8ea377251c49e4fc7a19623847de5337a84a4cdc7e3949117c13f1e7e391baa97336a49de8daaa84b2e640948b9aa42f485c4ea8df9284a52e2a2ad4551fe2526c4e585ed1f9951564e98fcd007e3fc2a27d44f28aa275a98bcd871b0a53cc98b945113a553cea5689caa9e338dc80c53fda7fa275aa77c15b29a553b60ae94eb8a2613a2a74c9cb050a539e016929aa9cb00b427894e3824e0622a70c15b2999537e1df83b325355376020802b2525536e48c89171f25536629285151279535e5bb80f516e9535633786731f1d534e02594cca9a34b0ca5782ed13aa255c96b54cf878e0f3496954cd805a4a4a799cf331e764912a65d24f1e624922a64c6b70d72279a9ffd3ff1395531e4eb937b298b18e489b54c394ca43baa60cf7d1ef24b12a5fc9cd1f2617dc8b254bd93aa273c4ab86011f9e4f12a5dc51509d151fe4a3947ea973255c4e754b793aa52cc4e78139256a4adc8f685251fb552d616a94aea96727544ab860125ad486e90d8f7924dd52c64e7804d139e148409c81651fb550fe7c78fcf0dc250faa57c2eb258552b6a5688d5085e274aa56c8d113ad52ae0189292a953152c2a454459e8e5112a53c28502ba09c2a52ceb31f21528e1bf8f909e9b15cc4f252c78af215227aac09526cd50e604894389e973d2c7aa9244a8d7268ca355431a4ca50c49638f4d1f2552868598dd8a93f0224a394f479e9e3d1c92251a99b8e375a7e9c56325a93ffe7ff8fd32351527618c831328bd526e7e6803b1fe1526668c949799da340aa4ac14f291d524e9698e7f253552465fa81bd17ed523e7c8939900664f4aa46c9d5103e5052a45d129257a279aa1fcfd7287d43ce87989d8a91315fc2bc944aa90f12e451f84bca90b27544e7860113b223ac9e2948391061904933548181064512a3fd12328d951f6041824b242951ee8078ffca8f32fd43928bf6a893512488f547792da25a44995475805a4f4aa39c127040551c62ab8548a8d32414a34512d9ac2)))) (q (q (ReplayFast.packedGroup 6 0x399472f904aadeb024cb1b56f38df609fc13756f193a208c409895b6addf144c98656ed93aa49ac5018fbeadd7250c4a7893eadd31cbc3988f8ea283343c8a08d10adcf2754290804f24d15056a1a9414a837506ca0256e5a8ce135c49d56e38a422752836c52120d95b864ed96a324b95b7e3ce889325954cd6638829118dd4d5e9ab93352dba2faa99ad33518055b765fa8bf717c628ac5f056db8cce4f32b6cc39d28555b5e13f815d24815b564e9803f1e4e47e428384f712695b4e2b6898f25515b4635e86bf1f253d7e1018ebb04093d167a28f5f1f1d5b3e2b6852f24c15b360e884732aa95b2e044828d04065b265168200ad8f39ec73b8190ad8b471413c81cf13a14a8e4e582812b313b467668ed125453b7e76f8ed9254540964e590251f195b0e17392c2aa17260ca85506d8af241b2a69c16129a543b687689daad8319b43388f8ead7f06ec0db89e4ad7b23ec8538980ad7718ac92656b99152580420452eb9f2244c40439635ac5258acb1a92eaad6f16840b38278ad6b2f448098bff180252445f09328ad670a1487156b1939e4714150944725d1438e8718270ad5f4b04a9696ad884a274ab55c43f28ca3ef2b54c27f28be09bab53c9cf1f9e447a9e3c1cf278d42b644490aca22b2394865840aa3db47b488a89ccaaf355e44ec56979f6a4f34b4b56a58112080ab51c85113b15a863cf9422ad3f10844f2569d850209bab4dc209141e082ab4cc9d72546283c9535697807e274a99dd33b186230f2b4ac8b7108222bab49c2812d23076c13c568f8ada263caf4568d8cda19c47eb52ff823e4bfa802cb6116723ffaaafcd0f1a22483441989d2aa0b2384a824e81893e063c0c48e8122893eee7dd955ea6ab3eec9aa5015a02a40129abd3351809557eaaf9356ad17557c6df4ffba1a635946bd5003a006513c7fd8cf6ad13400c6795561a00633c2869d0d32ac13fbe6bf8feea7cb15fc4e854678a4627544ac9466aa23263ca8856619cc65982b0fcf132c3d50467889410abf7123424795fa9f673c54482914b1f664f9496c545d9cde5172aa7c65f2a9d5a1e2d0828102ce4f1aacec8370c5a5672a5ac31f073652d29cbc9d70ad24e5a852c9552149570e2b695c2aadb1694ab6559b8af2566aaa2c9d10afe5512a85d50b13b554d678c9534ad0b1184a5a54698f8251a2a0fc7c1283d4fbe37a93eea983197c3be86b7237d4f5e2ce93d6a70321349c054c38e5618b49c5505b9396107c82d501d9cb64072b37c3212cdd54fe3e3953eac7b0124b1e55e588ea57927bec84b2b39559e41191831056559aa96d52d13ad51ae474946a9ef33de44eb8f7d29865302b41cecf1dba12dab40c72b0c7e18949c553b5a76a274a809d33320254dd69ba89caacff27340499230aca359444e8567d8fae1f547c7567b91d62752b3cc99324b13bb677689e4acef11c42398f8caceb1cb492b5673a5863e32b38c98f13b542c6858844eacdf11c4a57566d9afa3fbab35d14b13a959a62bf925aaccf276c483906aaccb180488f56638a0a4b52b30d39f295d597e47d898f24b559769e194b51f19596e41d89daa50b1b74942553f8bf654faaa1c5fb2a855966a849276acaf53248df54bd939e2754a5e94b2a5fb18ac97e544ba896276ab2ac8c52579594e7ca9462a97b1e9ca5e5651854240cab27d1c5280959360f392c6ac9711ac2368f8cac9317947da5647887e104ab22c27f040d43c64e69231140243c2b21d16b22ed4c5e98b9354ac8344c4adb563f99ca33b2b1ec151299958eeb0e919313c958e68008ff921f652445f05625ac4a276490589d6a3db47b430189ceac6f27349188a0321b958d67498e97040d58ce4e58083239d58c66b4962faac235e4869562d81f21aec4e653dfa7be2742b15ce9f1d4a081ab14ce9b1d42081ab13ce6f1cce27441509132ac4b35841f28d62ac4739bc7368b7716ea510c07c89cb2a2a2732936c99b24d950de6ac94371fdd464e68791931a21588645c91d4ac3f45ac3cd92d8ac3b344468783830726586e4ea91fd13a558666878a471a21464e8c9838713a94dc69b894b8ac2f275447396158c024ac2b09c9cd11ce4922b08c8e72c1f22ec457560d8f76448c49e560b832227fc0c756098836275ab03c4c70262521ab02c15702b63e3294bd2971395580e7e78932a82340d4a085601864e0c6c4ea87bf13a557fea10810302124512afecedb1f2157ee8a295f984063a7410455f79872313aafac56901120832abac9cb169a55d2a14d1b32abe50a2af9ce79253146ae8d589ceabe3569c9cc55ef8372064aa62c993298942963c290a4a11b08fc7c85111a22242344f2545da0765172898c231226157b61ce855b0a913b4e25a8ed309794f064e5841f2782272aaf5c94f12aa4752af4c9db0af2075497655e7908e212c7c755e587460b4418594aeabc700bc94a4fc581e203cc7e2903aa18b43144e655e185a20d02aefd2931f1954ce6229533188d5776142818aabb7274c8fc8a3924e556e6adc907eabb307140e489e4ab87264cae155d7a40e48847c855d59ada37646be8dcb1fde574eaaf8dbca27f022489f55d1826e521aae7c6351f25573628a84b4ab97145425e55c98cf219dc7c752ab93ae0b6c95555c78112418c9bc55c58c561e6c7c752ab93ae4a9c50592aaab87275c21680892551) (q (ReplayFast.packedGroup 6 0xfc94a841b0842105c89b913b0f36243cc16898120a2219443685150a22508425489d1139e08bc0ea95b7214150be28989d4b063144c28a851113aa273c37a983103ba1ccc39a914b13a250bca5688cf1f624a5401f90452ad6274437a89af11f6263c49f925b1282268c4d094c92f3555ae88e8ed5093e3e4489884a709523e7cadb956b30662732a17c9d325a200fc94a841b0842105c4d7946703ba1ccc39a914b305e127ca1784a709520a2c8e48eb9032560ee4d784df09ae138c27284e1306252ec4e758398bd248bac1bc6f5128e26bc47d87bb21a1507ec088973128e507cc16583589be135c27184e509c253aac19c8eb29795e6ebcd89ccb06354bc4e696d713a160be47d898f127e243c89b582d935e1ccc39a914b1f7224fac0ed82b13a6607493b582b919617b496853f591964fd2bd4d277295a274c9f097a923f160263e69808b053049c2ab84a4a1eb43d49275827a0b240b2c12c9d511d6608e2fe92d6b04347b4816505f93b6137c26b81270aae12944ed84df09c2129c0ed92e4a317462c82f9096b03f0d3c86c581da95a5ea2c0dc43f080d606643696baacb35a7cb2c58179f1a41d60189074a4ab024c92a5815a95a4a52c09c11d255d5ca60189728b023049c2ab849ab01f0a7407b967eb01b23aca59580b82564abac04c8bb136e19aca835201936e19ac3b554bf939a197c47593fb297d3c9e7c7955d0bfe3c9c9ee542f893e50bc779c49b1de6127a9f0c9d308464f828d7d7c32faa2ce48d7936b2fb24802a4dd7d72662526ac03d3bd29754e46a319390b00b43e46175803939e17d43929732ab77251c4e991232b7560064c7808913ad5ffe4ed884127195ff63008f4927895fee4e7860112ae4ba2bfcc5ef28054c8e9919014afe700e4bf957f7a24624d2bfaca41251d5fce08e97f18a020622bf7c11f2e215fb69cf8548afd7251c47d8934afd3496454696e0afcf3a8c74395fcafcb406c9da57e39d62082abf0c9d30f8645dabefc9d30a024a3abeec9db108259e2bedc1272e215f6667c961919f55f5e70f93e51c415f5669297d51a4a276441f8d26afab275c1d08d26a3ff30fc8ff57d3939a4514ad3843908825082be8cfc327ca521abe7d3cb0f021daabe6d05714ba4112be5c24513a15f26129824f1f215f1e37d8155139d3c9e2f48f271e46274cb4b850123f14e8608e93a0af8b275c41b88bb25815f0e60581dd181954e64e88c31187a54e2be0c42308115efe78689d50bfe5e32bbdc9db2ef64b8abdec4a3143a127a804d13124294e269c489d2aaeb3a147c8500596724014bdd957516964022bddc4232f215ee601b83772bb544e601b9138af6f18044ea57b58b4a167492d54299ada50a2bd9d5d31b955ec63e487cf1f1d5ebe82790eeabc710b4af153c982c24f22bd3d1552f4d5eb698d91b8af5700acaed57a9807e4b42bd3d1311f22021c10557a585ba1262bd1c2a128095e862ab8208af3f272c042842d252d5e76150815d050a166c13c5799824e5e62bcdc5a12dad5e6614694fcaf2f20ec4ec579596ee2dd436186c113cd5e4e21f840aaf2310fc207578f967227345b194d72001579e7c795e725b15e36b35902cac135a8c424883b2c12103abc5cb39139a2d84a8a9000a2f344c48bc577da2464c54093827f029e5df2bc4cb39201255d2bc3cc2518725c22bc2c60111d6205abc1d5611a0d46264eb88cb0c724622a14d66d285151b6278946caf031f043e38f8eaeff049cb65577daa9644c2bbdca5122e95de6394872b1f1d5dde80d824b2a1140268048fff2a2a2d8abbac9d7116e43babb9d06301124b12bb8d04710ca21b4a65576f92762a0c49c55c593ae508cae2913aaedb1674b4e576b886e1064205576982c20564825576784fe076c7fb5765a6f60b74a62576385b2474450e84a2ad3f105cb4f557b805a55eabb0c5ff2eb95d7e7c882db1d5d5d7633493ccaeb7343c8c18d10aeb340546278c62aeaf343cab38d10aeab3ac47c8506584fe4192b9fd73f24b95d4e1509751839e09daba7c123098e1262ba6c41b27295d2e13f8127262a552c0c795f91d62560e8a295831f215316a6289d69d3f4b6c74f92a6ae93275c31c9740ae8f04dc98550d3a66a434ca12944f28aa4cac6bd5015a66a40528dcd3352371405e99a9016a67f4cd499f4fdda66a3f728d7d335235d480699a9200ae8b15a409397438932293c24d544d93965644a26574193ae264c89b573f94e6496ab9ec983299158463309610ae77198445f88aeae731fa496c57379f1a0474b9ad3c3228a423ab99c6f50f024ba2b98c9cd01ea48c2b97c9571f9e24fab96c8ad08115cae14f826cae530124949572793aa239c9e25725939600cc9bb560392ae580ab91c219042a4852b90c27f278d5c7e4ed89931076498a834c9db108241a2b8ec12704fe517c0408202ae37197cb8cc7710ed55c5e78a8f11139e1804b535715824a131c2505713a4163532b88c56904055c3e891890b277a126ab86c9cf0c021e047b1570b9a1e20ac6885709a1f2313ab83c55325a95c162fc882b25653ede6878d111f6e528ab81cf1b1e3e4ff2ae7d5cf13ad5c0604180c4a503274415092811d5246b2b7fc23104115bf63219248ab9f573c82456a193ae21fcb5056fb9d424a02b13c0932c4d573609c95ccadf308d411789e4adef) (ReplayFast.packedGroup 6 0x272c4e68b612a2a4c62c3ec0371dc961ee8d9949ab0f3276cb749068b0ef03fc4f2586fb0de274ac3ac56513c961ce0e7855f046a4c52c38c9d3061a5a7ca849274acb3274c1869658ae0f0a3cb835499a932601ac37d27713fe49d2c36c557024e1404b25849aa6434c848dc583d84fe076cc1e586b89a613547c85481a9fe272c0199481252d4f8675c89cb09c64f82c34c9b70cea239cc305867ad823e3c2fe8fb4b0cb1e844a39852a31707ac9d05185a30a462ac31c2812481618645b87c3115d617e7c794c38c86530ac2ed20d19c550964e689cf13aa509430088eb2df9616e53390dab0b3109c96a58578ae261562a792e4b0a71b7c488536b9fb24daac28c8832a59613e4e98423252961364d69068aceb276c4c99674af973114be58c46b097273c4ea89cd0c0229ac475984b0cb652f2c25c64124894cd699a93251a9a482c9b8584981263e42957c11f255d611e68793e91a2161169a593169e6f3cdc82b58438872105c205549999f627544e98ce5241a5262a09c9cf286a504ac20d4ad11761022c1fd14b26fd60f615391e8b067411c31a913aaf3717fc7da556ba95a22ec2055051852e09e29bfc79b11fa4dfaab9c79b26fd4fd631c93f49dc3153c770582d91961e849375425a84a2752a17d7cb1f2151ee873922528f53c9e4a387bb127d59ae5e897c29f9b33ec4ea8cef1a063f3292fc8ef24bd602641b9808b0631e8489b5717ad42573a7b2c71d0e4a3e4a7b4cf691ec93ce64e689d51e723d6cb8b56cd82365b328a7c79b27013bd62bf857924b552fe4e68781297d5f2662297c9188d3b768b195350bea492e534924aaf5359f479dc8e5115d59262f98fb92c923e3a79cc9cd13aa23ac4e7860124923d0ca12d14b28493cbe25892c2a2af3cc48ab8f2f1e724ba2798cf311e764ba29fbc9db073a4fda75cceb92f5148be098928ab05f24a449792569d73073c4e84f5f824e417a995c9ad2c231f34b0857a9af521394270827f04dd50964ea89cf0c0223ac7a494bcb02b5f34c0a9056a8ab1ddc4f3544f8e5e1cc4aa054b98ae252a2bb0c7c30df25d829e6c5fd2799434e4118f929dc3274cb4f89e524ee3b84209546184f65182b1cc9d300624a4c1a791f8a8f742ac866947a9ddb17fcb4b532fa65e4332772d29523f23b94776521793b6152c2b892e4b077152c2a889e4af535ea4270865f139a5b5c4e8505f8ada263c24d57a9af521dc482f872d30755ea682f97a910762762bebd7d72d16485abe1d7c3167258e2bead7d52f862ce48695335afaa2ce4be193352972513ca2a9425265635daa78d7d729e14daebea936aa36b5f0c59c933523694c7e59c97c3263d4d26bea9348a1ab5f5486a4fc996723f2298ccb392f864c6298ecb392f864c72992d7d52f862ce499a9324a64f2ce4993532196725f0c9904ff996725f0c7fc5001967240027ffcb391ffd43eebe190faa6735f0c99c5337af864cdc60c8c2ca1575f5c85550cdafae4332c03d7d51a5d507ebe18c16b0735f0c60a4ef3afaa34c2bd4c5092f523bccc1c905f024e135c2728291031217b43b7877509c6138439a8751283e601c7eb8f5f139d507e82f812709be135c39a87332f02507c24d85650ada127cc0881dd09ca063c4d79467127e496c4a189d913a215fc8498fa70a2212a4a108eb9239160e6c1c905f024e135c2728291031217b4aa589af09be138c270982f300e23ec49589cf3022126c28997450ada275492c922f1fae466c315952d10da2762779d7a905223bcc82f812709ae1394bd482910312274c01f818f135e138c27081dd0e661cd43a889d11dba15b42b285570abe3bd44e7914f12523f5c9ec85ff3061453e4ec905f13a2049c4d7829103ba1ccc39a87511dba155c2b6925b0afe138427284e309ae063c2b2855f1dea15a426f94671346144c28889d5229e452c90a893f2cd61dbc3ba8f271282243c9159422acd7127c74084a92cd53bcec1c905f024e135c272954b135e137c271982f11f6127c24d8ef30a22129c74084a90aca27448a7966b242960e60e789d0b05f60d425295f9228959ae74992829deb2744c03851b032e065492d914f0afe49ea76ec9d309be135c271946709361294104820325e63b7477a914f20c60f24a5685192cd660babd4d7a913b13d7e91798318a262752a0fc9af09be135c27184e509c2519c47d8947127e1bd4a5d89ceb06b15b42ab92569dbb49dc7d88edd2261453e11789d32d3e3ec48a754eb851606dc0c757a9a0be049c26f84d709c61394a33983b03ba2744bd490630c6a53acc1a89d5283e1454793849b306207cc1198e80a9d75ea431a906320be60ec4e881dd024e137c26b84e328ce53ac7af85151e4e127c7799831046608bcc1c583184fe082a793c9cf0dea1ccc39a89d5229626bc47d898f24b624fc4d189a1128a243c9c090a71e4e5efc2ff882327d21dec8c74f5f83ba155cc1482051ebe3bd4119983993a614448a2969f1f6153ae26f84d709c6139427094eaaf53417cc1d97a9306a2754465905f024e137c26b87330e6a14544e786f5306e5d1424d856d30725502bd4d05f135e049c26f84d709c61394270946713a64f84bd4983109c6135c9f089d320be049c26f84e509c26044c14942f305a52b494a803113a20754b669572b05b263c47d89d3135e135c271946725a2))) (q (ReplayFast.packedGroup 6 0x63e63dc98f89e4b3c94b6a56bd935e5af2b8fd71f13b5513e539944ea87f5ba4a1f58cd83a26332c18d83113ad630e3dd98c2a65721049955573907255cac2bd85713b55ee6bdc89d2abc7578c4e9579d83ce5e72c06d80d13a960aec1589caafd35fa44ed57bf9e165efab82d70513a95c0e7909702ae675ccc4e7572d8b4a5cb2b6bc5a12dad587e787961ea8233c2ca0856619cbe5982b58c29f2d613ece7898fb2a8bb39b4a2e59a588ba054c27894baad0f073cb4353afa77a4eba8dcd6010fb13d160ee8736a31711b48c5592d8b1664b2b83c5052e0d4fd69fa89d6af9b5f344e5575d8f8a5d72b72d1232dc952d623094b4a8d3210ca3454c1a98227327f3d1ed1fcd3fa6abc8fe89fd755e47f55983b3062742bc3d78713a13cb67968f44ac73056cb1c52e383b609fc97183a9074e647283ac15b20e94c6e98d91b8a8533564a1459a3ac5e4dbc6b459a1b04a617accfc1e73291667645b9506b3373ee4bc08936b3332734ac49230ab83273407795c0a8870a14ca454038be2500a984c07d2611647e5bb8b75323e510accbcd4b286d66561ce841f2831664e13f960524813f7e02280fb1fbd66466b68d4b1ab1663e17292c2ae530c64b94598d81024532b2ac8db2ca965f6cbe962ea4db233c936598b829e5c8292ac151029a3e32bddc30d08465eec5259792ae530544b94581db03a272ac35d86b1ba558b64e6962d24a966261bc986eb30f26dc3e689329d2f46b474b927ab03b60748fc5985989e4c8ac07d80f1399660e6189786b303243c4869422b16b62d4898597fa262629acbecd6932f7352c6aa5979939e27343c09424b2ef3e848234edd939a3c6c76e5015873a3f9298fd31f202949c60f382a123d156f6ade89caa5734ae453f9270b2eb155cb259250aea309fcba85973a2aa156c97559718cca19a47c7596f883e40a4a0c596d91ca6182cb5c9d3243e1404c6e59698ff61f9c85a59678c824b32cb2c1cf2f454bf632192fca49727348b1924b22c9616ec2d9702a8e7155ca39525f8f0a497acb1d0fb201965861869160b2bf056c82551c187520e9cb0291c0b2bb0a840f39404a6374c6487c931aae3f5ba4b8f510b935a1f0c472910ab2b71674cad547b9bae46cc7f6947aab7f05ccadf57a991761984bd4595b83ce5e8acacc6432189655e1328269235951be3f5946eb2ab063c4fc818ca017402cc1c56b5ad6a60e2c03cd1b300d63ee4a386fd0dfe5e04c7d5953939600e41429298b2a3276c7eb9926b29f4514a43594da77a117cc93594ba73243a2ca4d605247d5fce14281572fe5651e6769904b28b1dfc7b1594388460d02bb7d7c72edd650620d840eb27f3e34a319554aab726a44a487792ab564f6280842300720c3488e993ba0360d02c9cd51f295564de83e90c2b26b4514c975933a23a3e42c98c4752c0a470a866cb7701f62dd28ddc8fb237562ee5bb8b753176510a912d0e71fda42ac9129007219a4062c97c4a314361272c96c4ff0aa2109c14a92d4a74305349d0592b80721404211951f068164a65ba987781fa61dab5dd6bb1f1d649e4ed89af2ce964962d2859d24ae264c4ed59239f423edac90d4c92f996426c8491b8b23f3e8cb68591dac0a09baa17c241285d646e5a589cb17a227345b095152f85462e0a6918ab233065c8d659178556494a888d1b922224c6ab84d70913a1480e6228c472a6609141209202b16f24ecc5b98d6b22b26dcc89c7cd31ad6446b458dcab21f09ec13c590d9a1e209c688590b90460e3c8dc988b3213626498d52d199ca274c4ea8cfb241a4daa869cd0f1a225c2c8694f379e6e4b42c83c30d13a9569614297f0ac33601cb0c95a4b20b340cc60590396ee043c5ba590185424192c7fd123216963f64e890f9189d5b8e4d7946711f6489c8dd86f50f765b8ac7dd16b315563e647394d52d2963de38e93d2afe300e4bf856c780565b1c94958f583b609bac79d5d9030d63c608395feb1df0c94a7758eda2465ef2c75cfd729033f3c9134fc59396131c7e29480b1d359b4ae994f0b1cf1404abe58e593a20a6c8e457d79ada34fcb368d551f7658c4beb58df93a6272c01c842331be6372c71cc67202d63869de9834b1bf4e94a8f57078b161084b8357a1824e5e82c6ec9d30072613ab71d6e3139d636e7dc916b127557f674495fcb1b32ffcc1c58b9b1724a52c6bc937151624ca88cc1c3223163568b58fcf1275634e0ab9746b1a30dc4ac658cf854209dac66c11b2aa9632e280974ab19348145fb58c78a0260a2c62c1bf2a11630eb00984eb1833464c0358bf93b6264c3989256b17b00e4aee58bb9f425b42c5cc343251d62deb009123309d62d61c596f8b167077c0f08f8cac73274c1889638a4df00ec01c926eb163084410558af9a7e3552c56c42b30dd62ae49c8a71127962a6516927eb0d761ac6ea58a7840a286410358a58236582ac51d0fb18495df60e7977cae1f5c3c49b58a1ad3e61bac4fc90f121a44dac4ec7812cc9626e0e79314b13343ec808555f9a1e3444aaf883113cd625e7f69895a44a4332c49ccef1a05624668c98071a7d623e108820c9f9b3f34c035831931e60c2b05c27f029e582ac46c1212035622e5fa8bf72b2e3e7c7b2557f84fe55fac44cd552c61621e4c78980b10b318c80a58839f22406c9465881a1f6309461c587f9696) (q (ReplayFast.packedGroup 6 0x1bd44e799df131e3c2cb5e87351e2227442bc89d3084600e4146970703aa4dfccdf98ad139a5514b6088eb0c864714988924f253e4f4410358b9b2626764ceb89d90b3a62e44e881d513a65c1c2bc946700722754ce08f131f2e3c4421194ff30ae5f1c37a89cf0a1e147c510937f31ca61bcc568ee924f627940d199bb29564e7ac2bc9d103aa274cb83857913aa108c01c946731ae6454c5b960130ae4ef4ad0986f08162734cdd8ee91dfe5b044f29979144263929e8c54f27a160a67e891e8b173675c4e9842300721404c5c55338ab602241034f2f8a9e56228e0c9d308464702cb5d7ad236d64c6ceb859d03b664c447d996b2ed964c60ed99d933ae274c01c859d08465db49d2815702b664c4b02951f20963cbc97159d9b3b2675c4e9803913b21674a99982913aa108cc615533b3b2675c4ec859d2a66675ccec859d0a42273c37a89d30072108cc5c9123261a4ef4186986f069e0d24a7084131eea412aa99c9d513a600e4a33953333aa3fb2a99c9cd2a664ef4c5b983f0ec24bf2a99c1db27ee27442bc93d72d1e273cb509532b087274cc61c5013171615e4e9803928ce615c9de8475095611dcc5b93bf2b45615e4e881d513a65c1c211946720aa57a4c2b83a73186635cbe386f5319a273ca8f963d1f19630e4e88579051a274c01c96013186568420598431dfe27948ac98ad337e562414e80d5026e49f47c6817129556706c1f99c09eeb66bc4e859d9b3ae519c2ce81db33b2076c4e999d70b3a108cb4e830d30de055c0ad83491ee967664ea969d2f8e055c0ad98d720964672cb5d51d2f8e65ac4e751c1861a61bc1a4834f082653848e04f75a096104ac2ac56f30a9675e2ce89cb33ae3dd4a3381db04fe67640ed8eeb2f8e669a775c1db28ce489cc6b93bd11fe58049a497811f2e5814cd359d993aa1eecc6b97c704dd675e4e589d90b3a675ccec982933ae67644ea8521139e274c280850d0a3a27644e885790b3a5c1c0ed8eeb33ba12ac29884772b6e4a0c4e699ab2c7266d4b2259dd93aa67644e9850113b21674cee89d3061a4d244e8851d0a1a5c1c7758521139e076c2bc963904fe66bc8f98f8d3356153cb2c8297226a09e48198e8b012256faceec9d513a614040ed859d33ba27327bad6e328ce232c3d08f7531f618ac4e881d508be4fdcb479136b053677c4e8857913a65c1c0ea98290dfa1bfc37a8fb92aba429c4e7919b0a1e147c51098e526fe41f4c5093deb053263c47d89d103aa274cb8399df0af2519cc6b8501127658043e896bd3052677c4c796bd134626844a089452cae27440ea89d32e0e60242bc99930a7211d425584772b6e477c11a822f08823b940188f8d05424102cc9d80913a207544e997070af209fccd782a1247e056c82591f323be153c22099932d622742cc9d9932d864b0c25995b7239261f48985657939a197c3c088eb0c02595ac14c9cf0a1e147c51098e531420a7caa258a193a608d4c5a98a09dd708d41179658b3bb274c186934913a215e4b1c99af3326412c8f996b1812a4a840fb9650b3bf1f2c8a759d9b3ae23ec4c789d31396519c4ec859d03b609fccec89d513a25e8c4e6961133b6635c49d99df2c0225144a0853908ea63d40a79605280a40548ef9191139e4714b5890c30c0251ac7b1907d2252677495059df8b3a519c0ed89d113a6635c280960133be3bacc1459df9dc20a8ca0259dda0c65abacedc27f03b65f1c1374ee193a266bc2bc89d32e0e09fc0ed940521c60a5c0ad904b1dc247cacecc59d0a3a143422f89d113a609fc2bc99af21c6056c28089d32e0e076c8f994050a9e0a5cb2c59ab8f021bd44e9830d1396197c3b8863929865c6cc0e87292c720d24bd499aaab7f56fc1055533939a23aca3386f5214252fc83e970d034a06848d6570bb182601cb858fd92a665eb2cebc9d303b6631aceac4750956076c4e882a12082664a7f6c9d132bf09fc0ed927120aa055ccaf583d829e60f2bebcd03283e63046ac97d6b03f0d24c0f5895b12a3fb48598dd6b3a7338cce453e7a53a4a649bb906327cd63f660d8c23201a63f2ce8c7a728d1673e6ad8d6cb39b5724cce59cb97ea071c5fb59c9a36e6304c0391fd19f63f62912cdd72449671e22f85572bd167164e8857903aa57a40fd95b6b1b719dccce53bf93a25ca47c681ed277d603ec0794209eeb232c3d08947244e24dc9de8f750f8e636c31589d12bd25a3c2ad9136b387274437a937f139d6706c6b98b70fa245aacdfc9d103aa56dcc56c9d3316a62b4b7c59bd91064b22cddc56f0a9e4bb2c5ad6f9072262d2bbbd77704925422cdcce6f336f024c899583f8dfa60fc7dc53bf93a20aac820537fac020c64189937f1f723e5c9cf93beb36b3a2c9cf59b3ab6e4a0c83e90a0b3633c7478b95ceb18f117cc638557094e4bb2c64d8c917e966be0ab98ccb35b57948138f8cb0f72fd47b28bf6a6bf5a2c6e590b31bb24d7cc3d59aba096477acd4d1ed2491669e13f859d04dd4d261d394aeac93199c7859648a0073d6c7ae91990afe4972b8ece631cb65c729e6c7bd0cba4f32bb6c1db2ed95b7e4eb88c32dbd4bfe23181d725fd4cfe99f90029fbb3f748015341a67e4d02803cfdd268142ae8559006a01f42ac8074ef39de64d22b6acef31a89507e7798d42a6af4d5ca0f501798d2405ac1ccc013071) (ReplayFast.packedGroup 6 0x4372c55c9470f7662aaad0c7650ed224caadec9cb0cce56f2cddc0fb1f21639601c84232531615e4b8896f12654f4673493d0a3132a148c453d19cce39aca47529f9a3a3bca8ddc7bb23754c468fe8ce4ab5709fcad5570fae1e24cac56c9d519f247f49b559bf8f764b8aad5c127031d5bf67db8f9f228156e620c9420aa6313c40939530aedf4ca47ff97891e5f2d8cce6d53f16993f9e3d3980c9dc75e04987514da29a573aa3ecfb728fa58eabb4c9d519f64834c8259dba052676aa73d0470e4647529a4c31f269145363ce9422a61f24f485a86f91fad51eea50947aa9c70a34a71561384fe517c1375447a88e584a80cc4f1024e15a4252574991965d22c2cc56530b142ae8559018a7b71f0c4db8936a4cf499c53d90feadb31dc49005767936e19d4cb651c1a38211942789810a383470428a91c109be4704bb38eb913954dfe0ea95ecb25364a45bb53e189ee650abb3c59d23822744bb389d9139e4f843d0968f26fe220c90896d92d1e276444192110a2627542bc87a127b657b4196888333823d4ca9690632d9a412c9c3930f229a27343c0860133855b66b6c88832a5a508c831828d2d9a1024a73904aa6ff4704bb389d10b3a4dfcb6c857927b657b29bfd1c10a265d9c4e8968f0a2214242ce99c113b24f843d0851726fe5da42718ee320c60a340ea96cd209600b4a668fe7299a00b40ea828d2d1e15e428885090a26670428b93f520e24f9cce68419084e48444e696f91e5e5dbc0639589045a12a4adc4fe79fce47b483189d5139e1e04475908b2dfa03740689239253a43bc33f867b10d61ac2b7ec9d511d6422c3d389cf2dfa1eecad54fe7939a3f9c06780f31e5e102cc5384272df142c63008f489fcf418c75c929cadfb1e0437793cb2d825bf2ca1c039328567364ea87bb33993b8ebb4968f0f42487489b88cb051a5b34825802d299a102c94c80cf1dc639e47f390b126d167364ea89cf11d61804ad594c3339a422a9bfd1c10a2627442ce93e113aa67044e7983703ce4152ad5c9d5139e1e0447586012789444e2ff96dab0a318dcc2859c39eae3d1ca9659df9106189ca964edd9e323b7287bc67521ed3fbe6b48feeaecf470428a9766b16f0a7cba859c182ba5acabebd6891a0d59866b58feeb247648c8a059cd8f4e4f2abb3d3e12382167428989d52ece273c28b99ccaedf00b494980cd27cd503e441940ea5c7275482c942d0bf240b2a20d3cb28813cbe2a98f2eb39b1ee44a389b70dea24fc47e88ff339a2762c63cb77221e2dd2b66c1592d994f869f091c0af0f27542fc882b20593ff6ac88f90a01f403c7fe590b99ca274cc6098071a1e3444c858fd8ad7318ac89b59319e623e4a8e0d1c113a264c4b7199c6b0872ddcb688b74b2371c6438d89e6ab7b272c46585e92b7964c68e089473262519c2ce89d10af2079cc8d828527da610c85d87bb2d72275421384192426117ca54591b97a227442ce89d932624704cad8b611ffe404c6188c5b2416519cab19357266e272c5a5991b2f1660e461495392f0e4cecc719885267e5a24c638947135a15e413f92e321c64ef4bb758c7b18e4fd41ce855508be5932c63c8cb03ce316c4a394671bc2306c13f90f920225eb46778d092686631c3dd8cfb13aa580413f8d7503ce50148718d4b21765ae42039661024e0d24b028d0f2fae62c483183c93061631ec63826eb087438cc63c1e72f8e24e485a90bb277a4152c58d8b125415f5e70697d71a6a42f69fb8a532179657e5299250a383274c8e0995f06260c647e8595f93a6657c28098dc9dd33ba44f251c1b26247044d798c713a555ce47e9572a82b50544e759d79ffe4ca28e0c9d332be108c01c946713b216748e099d732b62742cebc1db13aa273447582852386501497a90bb2f8e47144e7919d28261804c068f63278a1e948238f471e923d2c320984b259a5b4494c51919a0e4f3e68e941eace7412cb3958f59a964db2861c39d33b7106c204595f83b6657a770d1c52145657e4e5995f1dc2274cc9889d90b3a676c4d798c6b3b727442bc89d5139a23aca3399db04fe543c4e78601218611d4c7a90bb2c0a50149e791c5214641f4320921925424f14b5090632322463cb57886b2565430e4e689d513a209fca8789cf0c02676c2bc88eb28ce5a3caf696a121764154b2689ad12d2430c18992c32af212cca419265256641f4ceb918ea18727344e8827f2a1e273c300940504de477c8e296052186447c83e8fc3250607dc95059d7a38a46b285dc3a707526472cecd04b20a9657e22f993113a2656c4d789d10b3a657ac38c095254142f61ce90bcb12b36ec6e38ddb2366439c80798951ff93b86c988ee1135e631c4e94ee18b3a117c4e89405052e15e44e9830d0a1a1474b83827f1dc266bc13789ff02b661c42a791f2aa1f053ca8757d79a0e3474779934b2fad64c6c98946733b242ec4ea87bb31ae1bd44e799d727ae274285dc5210b3a64c4cec9467139e1bd491393bd2dc642ec4e858b98072108c94d5931a8ce675ccec976d2f8e489cc6b93bd11fe58043dd978113aa3e5c9a49604b3b3675ca3389d90b3a274c01c99d93262108cc5c88fb308627544e899c1316e3e5cbe386f5139e143c28f8a2133be530c4e682ab2e52670c9cf98dd224662ac3e691910816413429e91132b5603240c29298b3bf))))) (q (q (q (ReplayFast.packedGroup 6 0x275c52797a4b58300ec94d54a5894252940c75abfa6f65d02d5ed1e524b13a9e18f832528c60c7ca3296052e8d39d647d9a649d973b2c73a8ea6b57749ac73e9268a3af049c8eb5ab993a600dcd5c59b7ade2683c4e899b723b9475e28091d6b3a7674c4e952f385064bcad5cc37727696ade7d0923cae7b2624b9e5ab59332266c4f35ab3a8ce24eacfed9fd13b55d568f39a7b2ea9437e44388dd21bd6ac64d7954eb55f1b8436d9440a29315a416a9148acbb3f5c7ca965ca31f27348518641231d6ab625f8a23097567062d099c0b5571e0ca355aa985aa4092d53c41d082a5afad52ce9d1d2649fa752cea51d3249fad51c2db325d6a8611892f0b53f049c2b496c92fb56a061199a80a03311747c8914505b640629bfc5990af24dfa7facd632c4a3fd2d4ec9d50f4a422c959882324ed6a6e4e691631f2619049235a9984fe5ee49755173939a17ec3389172b52f1684a1554a5aa965292ac6c9d705ae563476d9698b52b275c16e9396b52702148a297bcb523518c91f58f187820f0c25155ffabfe63c40809144a0b7272c4eb841f20b60a0404485692926545cb8a8ea32ebd6a3e4e6843f009e569ad46c17d02f64a6ad45c58d25a954a64eb841f00fe6a1494b92a91d4654a2d44c0ed26e9684622e85a106466842c13c9d512ae609ad43cedf1da212ead42c9d7083e01fc96d5a83810e0812d40c087040169fe3e38fb92db569f616a849caecf20dcbb3515b83aa5be41044ec585aa3b148ad5a7ba3ce39ec7ed5a79a07608fcac45a77851a049ca718a25030d4a1e5129286b4eb107cbc85a73928e00e44e95a719d3e57f49535179a2f22742d37cf8d2a9201340d9535f9c164d7a981c2eb260569b64d7952eb4d7406cbbb9a69810e629a9a8cd5b26a24c5c9ac936121564cbc8d98dd91b96574cb36997b1add699e0e7827f22a949e693c89d8a39314849e191c8b4cb251c8bb56a58502156c0ed96a4ab1f076c2ad958eaba315e4ae85a0bb4163e42d31cf9105b23abad30c9cb006a03bc94c5a5fb3066212ae5cf91228a572ad2ec8e12121696e6b5962ea52327441559544af570aacb7a504393a6410cbd58f8cb03b47d4c0e58b5846262d2754c9cf1f224e647549290b16b08ccc5a838d072a3e42d2cc9d52de25bb67c8901b05d25bb289cc9d309ee399c7349138b4af0decb7c5a55a0c6563ad29c9cf27323e440979290b49f272cac89a4eb4a347b496b5a4fa0764ddad26c9cb036a4e6481d9a4b810a4a5aa62c9d710825312d24c07f252d691e7db82392c755176a2e823b04862792d22c77b0f064752bd7d1d52f5d690e1458208a24b0a348989635024244928a4c127229169063dc9694a0f341e44ed5a3f88623f4ad1ec9cb085a5662d1dc0872c560f6acf8c9cf029e67c2d1cd6010f863ef2d1bc6391196218ad1ad0cb11ca1032b56c8cd2d5968ce8a2922f9f2244c49175867a296619a74dd8b91d366392d18d601061a68bebf589d2b3075e249998beb31b2660aa4dd1b3293568b6395924cb457273c8f38ed3273149464ed855708be4942d14d06300fe54b2d13c1b900664f4ac8bc9cd012a645ad12c07d2b65688e22084392d7d68864e68b6329ae4c9ad0fc45d228a51b2c56cce33159526e998949b265e45648075a1d870a4a22a79c42929e5686e83e86a324a5564e4e9841b2b2555d69e995912ae968660ee872d2385442e45f88492215539614694e4a20306e40239100b42f518cb954fd389fe3f4ad0ac58f0b2e2792c02c39d2dc14c7e1509463280941068f29040a63b20ec4ec58fd8502073ca86535f9b8a4d7a87dd78926662facc6c932921f663f460d931d263e60149915a1389ee53b2d08c4f129d9683e7338e691cd64772d06c57913a149e6865843f27f546f6a9e9862ac3f5e04b0f8f8ea35346a48de54a381da40eca5182e924f141e62bc9078b417451417484beb4130494263849ca707276c4c79382b33b1ee4cce5a07b34e58d28e4c2332262451417491c8b0b313b42c6829330b156ce09395b2a7074e0c92b54a38712528a79dc8371e7560a61539828a46710f42bb9232b40b43f47679268b40704e44e85a01a4ae496c0ee9544a5e7159c97959ffa06246b2cfed0a724ad67ee4e5828d317167e686a934aaeef0dc41bb9776b3ef0abc92159f585d20dc41b759f385d212dacf8d6bf23cd67be89883812df167b69cc81b2aeef664cbbb59eb96ee1b045ba59bb9326436a834c9db0e5a26cc8345635a26258d47c8562d939a58b4cdd59e9a48e29b492259e782ce168427459e19db2678281fc2ab207d679602390fcb3c7040c0848f90b3c33b3425b567993b61cb4b3c565facbe276ac3ec07d0415472609c84baa1e755e487956b1847254228d4cdc5216646a2820cfab13cd3b9624884beb0bf40d4c2f599384a209347c85657899e4a229efd49131b1628607992a4ab9704bcae558fb825e06ca8a1c1e12285509e1919426ab7f26dcb3e88aeac6b020cb1a4e8b8c864992b22ced7226166d64e885792c7304e48d655f7984657dcc4259abaaf24992b7ac9cd01da5bd2ceec12f098e521acd3c231024a4492775c83b13b145662cf89af13b54a164ce86dd250a18e43b88fc3207249ea97ec9cd01da59fa7f6cc4f202d67569788f909eeb4ef449958c3935e2414483999aa32355848c84effa3da) (q (ReplayFast.packedGroup 6 0x6d8e2b6980125b56b0e8df924720fa6b0ad93c76d364d6d8609681b52e6d6d5ed39912336ae274adafc047037206ca758d1ed21453ab67568eb1031d6d764e88139336a46b49f2925cb6b704e48f69b4b20de635a89cc9d322aa13dc89c98d11f21589eb1389d0adcf275417596e6b6b36d644e752b7935e276a79acf35256d6d662908fdab6af5fd4da85459a4165162745c84b1d1568beb008313065668badaac9af2fd56766cec89daa77704cc9dd582d8bd260b2bfbd3bd09b25fdacf2c9d520361484cf295029f7f406c1748fbeb6a739c473681212732582acb3c63532cd68ee0dc960ab05b60b44e94edb93ae274c20d969930de3b6c4eb9a3b34e23e448c08e7d233e1bd487452efa2464bba93ac37124e96d468919a7325296d3ebc08e74b69b275467d8fb7268d4ee63e693b8b69747b4a33870d1fb56d26a338fdaa6474c6487c9322a80350044e65b4785ae61bad82db0513b543eea4890fab68b121c2458202b687049caa556ff824a5bfab67d3e52d9d5fc609397f0b683261c4d0944aaccb59944e75b3db67a273ad9fd83504056cf60dc93d31cee43a2d9dd12309de24ead9cc6ff279947968f29260b66f213c9f95b35920e3f5c84e93f2b66743047eb5b318ada15549305b2f93a610b401c9394b02b275c2ae83e325594b3e93b94ad259d41168229814a59f274c8fc803f23ea4b3ad96d7db0ad2049c043954b36016cae0da93d2b65313bc75c84e8b31f0b3ccc759678d66220ccb3582bb0560622af7c0372bdd6c9e3be8fe2b64b274409c91eeb647599cc2f580b8232602ad90c7d71f69555608f9554b2635c34c985447939a1e0433a9446b63f3e3c7f89112af972fdc5fa8c45188e5f2c3a59204b63b3e449cc80332bb96c6e7a491bf1e7a3e4ad8cc7c32fd55c2e68198c12e16344293ac2d724e96b5e4e9803135ae575c0c55b17a2426c047379a4ab62b058418e94aab627273433a88e71e91472e4e686011ead573e78f8f171e3a15b42ab85692b9e472c4ed5393873a4e4ad88d0290836591a919c2a30a3248caacfc83b2b3e275ad84d6010f861eec8b089d4ae6f273c8f38a0521353a5674a8ea124fd6a5e3ea87d730f148a6acc922927696976d2e89d4a5ab0a2496a55e79f1e1e9caf359bf82b65acad7dc11d08c6127ad82c8fb36095e7e4e580ed2f3d499e93389d8b60f48f47ce8ff4b5fb239c3dc973ab02707bcc095b0d8b4248fc98381e5270e55bad87c9d1361e19d4b6b89ccb61f6c3c278845d361a272c20f828534222754d7e89db13b26c1cd7d89cf0ec61d943b499bf361a6bf44ed9a9711f60e6c1cf89cb083e6c1cd71973735fa5a344ed5737939a5cdcd849a92b52f6c344e582850b426bf44ed815d352e0cac1969463247e5a344e659bfa4c215b44c8911b360239bc7cf808512ae692cc5c89cd13a623acb8699beb61f6c344e5828501126a7ad86c65f2dae2732d7ec59b13a2079c2bc9afcb617518ca215b0985b60ec4d255737939653a494b80ed2e6d563e044958eb60f6c1c4e58033083e44ba9c1c9db10864e0ad83c9d10cbe5b5c4e65b0593224982d7ddafb13a16c0e20f9a4ab6034484d515aff9fae276ab1ec32d2c79679e18b99e69fa3276c7e8995eb5fb11bcaf65afb8b42662ad7cc1b50246064ab16cb772c5a2dd2a2dc9d5103e516a9dcc9b7277148de4e781510556012491b5af7a58a508c831929ab5eb1d9c3b09260a50741f49415af38af2117cb035503aa063e42868c7cd21a16bc6b0291c2b5df552484f5aed8be63ed2d75dacb2a495caeb9589d0b15362a48d6517583ba45d2b85d8c12e16208c68758f586c20d7c929562fac5e63d46b551758a764972ab9c7cb2ae5657e4ed995f22e9621e41d88fb310d6ba622f9aa39f224514d51569184fe5a42d73c9051fae17f4d3f5a4191ce6902d72c2ab009e06cad71c4f12241692e4e5903b34963e42a7cc9cf0a2a53e2ac9c9d3062e564a822d0452f9a6b8601f89d2b5bf08d4268907ea93f0a34a4f5add824606d4caa54bb82a652ead6dc1cf050253f2d41c56935056b66b57937b25296b5e0189590b5ab275c78b8f1d208e20ec9625ad38aae076c98a5ad1939a198447290c4a39b155c8e689daa7bb3e3c2fd93dcb533699cd4c5983a6ae2f44ab14ec58992246a942c72925095ebebd789d6aa5354a44e54ec99d923b12a51d4a313a962c60f298b0ac5b1aecb16514d93ae232c8a659c5b38a276ac6dc83d31b55ea641b97a8b02b60544e5557183aa55c29bfc46f26fd619e7dc9866ab1b56344e94ff99ff2660ad2fcff934bd65d6cba89daa177292c85d596d906e65b2c32c99d30c959267879648b5631cb4d585a7f9e1669fa880d101139d5eaebd589ccb4630c8cd18599d906e6672c72d8e51395444e3799112b17362e44e550bda17a276a9f0c31727c16156c2a89dab3bf677c4eb5851b0a2275aba4d74913ad66c678f99b0a4c3276c9308a8924ad435e86b89daa6070c2c9815a3f852a68fad0dd1c5343567a6cf489cca8670c94a19530983a64c22a69c32929a5556e4c6955ab38f671c4ed534988ea4d22a61c83d29853fd67fa8d60b59f274c20d93a2ac2b58544ea5acd9cd6399cacb5acb9ce239b4acb5ac99f86067c96f5ac799ca1fc46715ac5939e053ca7d5ac3a38a46b2bd2c855281147862b6899323c2) (ReplayFast.packedGroup 6 0x2f44ab182850072703c6728423294e073c83d82772a1a2f8437d815b02ae6ed42d28beb31b22fd4d65947928ae05b4b809597349e487c913900523b16f064ab9194b49f4ef447d91d0af774c1c62d8bd12ac64d5ce068fdd31c66c566149538a60f274439682850072703c6729307362a2754df990752f76693cde093453632057427b979d061e6f6491f959113ae518c80d842d2bc14d16bf99bf3381e33949a29075050a00e4211830d3622275cca688b720e26afcc9e5bc193aa6fccde05b198dea6c62de0c26b050a6f02d27c9d5050a6eec1359bc193aa0c3401c85012b22477480d953185b2650ad8adb15007254c2d8adc0f19ca1eec4d786f512ae6c5401c8423050a41c43dd89af0dea255c49b87f70fe66f0441d89d8b7836f04ba05b15b782275a983c72d050a6ac421198b931ca418c0699307050a639406880d33172418c2118039362a693c4ec860112ae1bd44d787bb244e65a4b468fb53669693e4ea98ef061a42041978371349e09ac0ab9b10a60f275c98386013482705437a89af12ae1eec913893732d25a349ec87f30fee2114ba05c15862e4572983dab113aa0c3414298e501a2034c211803921020cbc1b8944d04d66eecbb389d8b62b6c542d09307062e40a42095c0f97a2558c9ab89d1381e401c9a09c152a72316c5e8956326ae30a480596b51ffe5e245b18b61169a1e04d5899752a9e4564de25c159836309cdb75bc5b0c61bdc0ad81572e3626bc4db9bc513b5704e4e88c3121f24cf2b32d665139d70467ff9332a78f55249e35bc5a09a412cde257bba2b226ccddd5b6f93a230c487c9b6ea3eb0b648fa500580725e245a68fff16c24014bdd84232052276cb8095d713ae2764b5188cb3375703e61889d1266e43e499e5ad1a0fa1aecd685c0da66e30a499d5af98a026be2e05c9cd16c6535c7e45a9593ae0e74d4a5c0988ba6e5ae03d5f51f21435e2b6855721ad701641d89d8b8075a0ccf0928eb7fb0c64dfe5c01829a04cc84d509984fe4262985c13526156ffe14298b8b15b62b44e95bfd883e0c4c01c9024a713519c27190b4a17f42fc4ec598d873e66328e7c9cb239e4e249695917939a10fcc8b543183aa669a79acf352861645e4e6804f322d4ae695c89d2ab6b0224ada5bfb823a6552dfcd4a51db2126adfbc07b01220e7c0f292a0b1d335646b698e8a48715f49215bf59cde399c14091310106073c90a5bf3939a0a84b7a5bf1b6fa09da943c9cf0a4204e4df282ab009e4a1ad20c675136669027fec2d709ee3ff2df7c419314157d609291312be96926d2489caa58727342fd878128013cd679a92d69dcb3b94961584d93b63f5cc265619aed25864c605bed839e2742df5c0892e213f664ea837d24d539f673e8e8721b141e64ed855708be075483c4fe59cc2396c8148fe4b00f6304c0397d91fb1591e2119646acc710d414a9662b7d3111428e9242b52b275c2169a94b7cf0b4c24d5be5939e013c29095acb7c7275c41d9564a0db0bac836586d9cc60b4cc365975851a276c0ee92710b3a056c0ab904b261265d2df0d6e92ef2276ccad89d0a207275c0409102b7bf0e7c1d4967113ad6f761ef83dd2d7d6a2e2b3828f083a6a2adedc3170b3213a2decc9b32ffd6bb62f29aeca2a70a348a95959b2b22732debc131098e12e2ba3d4632e8e3e32deac5a12d396f4e11b89d0b7a3519c28a98d6b79f518cc385bcd93b620ecb3c5bcb8b3a662ade0d8d7378224cade4d2871fb56f1e67d89d526864d1cc2e9560b4cb58041869a6513a56f16984951ea383275cdde91c0b7870df4d2b587daeee61f2de0d3bd23ad3f9e8a58fe6b77f03bc01980c4a63f66fc98f5b958c026e52dded37b226d67fe9f299feb777108c1869792b773275c8c692c126f63d7a83dc14f20f56ede47d919eadcf275421f96e6b76b053c0b88be117ea6e1a9c5c73527155c060769700b767274c01c84f708460c5c9035bb182ba438add7d53931c56d864e7814f36c16136c2689dab75b3dac7b392deb7571ae446f9246b23b09fcc8e5ba9892a125cc27589db13a273add3d4f328316e96284851113c93ab60908ead04116e8e7338e6f25d559aeb359010b7436d844e75b9fa77a4f9429990d6b73b1dbc3ba89e6b7370efc1de8202b733580489184db22ed6aded5b8ff4b72f0ba42629aaca68b21244ec52e58aae117c9725343a6864d14bec8d06ab17562c4e65329af124ca2dcac8eb0d616d6609c9b58a123530c8a59090b72764a427c9b00b72327543dd92e2b71f27543dd942cb71b013c21f9252ab5b273c09c95acb71726dcdb55709ae126212dc4ce9f25b64e6405a818aac1f20dcb0755f1833257c2dc3cbeb31b15e5ebcb8ef4b55f3c347888f150e666abad7bc9d721de5ab4d7b5b8580fe4a82bf4d3e52d4614d4bf45b839cde39c4735855535d148a694c9207245144fe831913eb703117cb265b7fadae2742dbec29705462792adcc4272b716dee0e7828104e56de614e9998b6ef4a64acc9574a1232754475909130bd6dd6bb19130b6e7275c41b90eeb6e3255c3e68936b227255cc895b6f987a314a7e8c9db073a1554a5a8fd0b6db244c48a89e6b6d71f0cd325b57928e6d5ac82c9d519f247f4c825b6997ea2fdc390872713cd59964ab9664b6cf3ee4bc097eab6cb306c87c9320a1f72f8c4e78bd121f5))) (q (ReplayFast.packedGroup 6 0x70144c052f797c2273c5b089cb1696545499392f6b213274461890f9321153d69e794f5283d57de87c95f6abab3564aea949ab8c730e4e30d0f92eb1436e41b90daadf727344e880932df5717eabc90aeb8bb0b741a05c5bac32674ae04c513381171669058d4d1aa95d7eb8a975eaad30224ab4503fa07e2742cddd9bb13ad568e29095a312655ad667696b4b57f47b4d5f58b393b662cc85e56fbadf658da8e7d0630d1a473a9cbd39713ad541e45f9506b8af53cc20d9136ac3733bc8db4f3593aa3cd44ec581189e2604293ad27513a56ffedff89caaeb74044c4c96233191595e0e09656b3eb1484027843f33e95b0e7c690292d854e063cc9380b0932744c249178a1a3273430090d12b1545964e6865f22c9434e4659830a5ef628c5fb8bf5139a2d8497b9c38b7b713dcded5141a282434c4e9920d13a93ede7db975b2c35715694f9c451de5714e4e98f9120367092e27c4c7389d71465e89788b84b108ce125c4f826212daaf1c2dd0632578ae26c2e9310569a61199a68b8971fcc3fb9500b81b2f84e065c498afa43aae23d3cf283e7116bec8d02b887273421f95c0b68709fcda151f593a60dc48fa5c4182ba09fc13c56b993ae2114b5c5c3f93a60dc416c91f8b87b47143c0826cb87705aca6e5c3997a2404ae1bc59b08ca13a2e1ad46712ae273c155813900866f22b6ecfd72a31590617484af095a5902c1cc9cb083e44bab73c9d51cca398ca3296e6b6eb08cc8a29b74b0eb157cc3a5ae18bda6b82bc4d78931b260e4b6e9328b4c707f40ff929aa237446cd315bc9b792273ae19d899330950f628f943c9dbf3b7c76884b6b8636f749cc5c2f8b3a0c6482595709e6b238479a5c2d8dea70aea9389ceb85315c42bb9508b84f406ce12c0352769708e01a9a06b84352c47c65c1fb2c65d64c429c1da1f26c629cbc41f272d706e4e68b612a2a4c9ae0cd49131b16486c9089cab82f236445988aeb78b053cc5b59758ad25b2a9ecc513355966f64ec864133796afe027911eb6232204c8d94e6b0473c2c4ea97b13045695ed2b8385226167bec719bc6b4af695ccf755e1a64654e2deccfab111e222c7c9579da6526262d8ccc2f313143ae4f296f921d541fe11f907ea68b274461890f9362b30e47f64fff9ffe6364c1c96dd33ad7036e088beb30725c6e5e899d6b433275c3d0899d23124fd2dd7d339375d529e8069323267654e4a534fc9b8223f22a0fcd1f283d5b5668f96d49de7347c77953439a3a5b52b44d689268545b6b448d08aac355849a156b5aac2342280bcc51202d62166289884b307660c6135005b30630a299bd983266d4d5e9ab8c26a6474d5c614500da6ae4cdabe1d7c320194046be19010a0275f0c6125789af12404a999d78926653ffe7ff9012b6b76d6c4e75b1d829e6c727fccff92645540ea8189d4b2771a7c4ea89cf0c021a849e24ec99d8e3b22ba3d6052e8d6f3e72d9bceabe30674af855e7af62579a9eed6c127b9636e3dc98dab7576eac4e65a6586466992b23c30d2c8d6e36dc689ccb74739b4dd152e5a5ca276ada8c94736a16d8e4c79b62aaab0744aaa58d1b1a2274ad44da8913956b7e2af9adeb02711b4c095a9795066a5aacfc8492b3d4e0e7899382aae3117cab856499e1a5922985c14d26154e26b009388a1eb43d44e6573fae7e276ac36ce5f30d96abe4819aaea77707449dd4e8b93b223947455175a77a45d2d3fcf0f34fd444e3de9112a1a33d24c9853e18d760312a83c7b92a0d64f69bd9b28b81f40dc86d57bbaf76549c4e757bb93a25eec4e69c0f327a4f844d690d127c2703c672993d32764014bdd8285007264ec21696b527c226b44e6815d09ee45b4ac89bb134321e0437a971aa00b26b4db582dd0f8645dc2839744a1a3434437a9004b2774f84e078ce5327a108c4d689d7116e1f0c4208039050a64ec3f99a1122ed5ad69f09c0f19ca1f0c4d6993d2f7627342d09177358e1fcc01c82852d6a70344d687c322ee141c20294b5085a5fcc142803905ba650c1b889d922166ddc0ad9024b81b275c4c9884126f20fd483856b593aa255cb0b593b93ae3ff68389740a1a333943e189d521a218044738957358e4ac2dd7d33b375d5c6e18784f72e36654cacc8e851ffa64ea9f0d3e1327a5eec5b08fff26664d5cb5a9c0d362a273418684232fe64d14135815b283240a48269b18a68b1404142803927a656449a25b1598b63f74d8a98e2b6335a8cc9389d6a68b1cb401c830d084626bcaa798e52b323a1480d8f9105b2650a9f0d7bb139a703c67289d50c02401439689d90f76255c37a89af2a9e4f8481651d98f765462802d7bb16c23ffc99993572d6a703462d8fdd362a638add8c285376164f6c9e89d512ae703c67287bb2f7627343008a8f16c23ffc99993572d6a4014e06933f31c6316c39686f52a9e4f8481689d8a7c3108c280828500723394d638821126e05749f082d936ed64f647d8a8f277a5eec5b08fff26664d5c4e69c0f19ca108c01c82850a025ad4e069005267e638c62d872d2a9e6394c5c959920c664f49bd82dd05b20b4c4eb9575132609acb028eeb1d1a4de4a0c500596c23ffc99993572d6a6c52ddad8fd13a1529ec718fdcb75f6ebc7ee5307935a1f0c49a57bb93a25eece078ce5260e5ad4bc48b4d1ffe2d8c88589d8a60f0a84bdd96b5260e) (q (ReplayFast.packedGroup 6 0xb54d2694752e8d3abe4eb82dd3662140474f8eae9d33275ca5a8521083e276ca1992f136be4c2c7c6807f370a545c74c8f9105b66a1c82e93bd24c152ee9de93c336626a12cf3c45d0a2a679ac10c9d50f7635846b196251fea6adc1f081b5291a207cd2990e928ce6082bc2c9572f096fee20f94b537f5676e18c99dab3bb1484cee538789e24e1ca5d525183b64942e71c9cd13ae03b404290f11d32545ab40c9d511d61eeca2d9aa336023e84891960d371e5a04c615ce1aaf212e291bc123246e131cd3e8f8cb9bf4f5c4e858d985b6565aca3dc63328d6ef68389bbc9f933f24c6c5cdd85b644c2dfdda491f1971d61ae8355081d71762809c5c9d6341f47585c7393a6275c1ce9b2f0a0271cce3a83132a3e4954dfd5cdb93b2722c9eb89d0b9b372acc60519393a6338c8c9542da8b650b2836d43320d9735e4ea88eb2115735604a8e91206566ae9f299ab3559605680d9509010a6052836d39f20da3e32e69c043213547ae8a291eab9a32754d6290e928ce47b449992d70f4e3ee29d0c1e308c64e82e67c4612786518ccff5ccd9a9661127c5d097205962a683e8139291262a2a35c9af28d63e2c3ae9226a3cb1eec9ea91e4abe314840a789cd009e10fc4e89917250e04e47539ae52be267d4d0289d323b2732e9de9b96b2830c34ca04f2b8ee269fcca58f2aa823198ca085b4793a6106cda35cc9863e0c947475cc78a42053c8805cc589f26872aeac5a1334a0cb49c858459b6a4d04ab0978321aa61146da8fb730d65752cf3c4ef33cd4dd674a9374b8274cdce0956d58ee6279a8c8cce313a6275467c91fd232144465a69a20a32733b4c82506fa3da1804837561dac3a464c88856b1ad62406a893c8fd224d71169a19c452da96c0e7378e6d1cce6c0c4e55cc396ee1b245ba5cc18dea255cc6b5cbfa652718ae59dcb3263562ce024909aa16f1bd485b5cb9862672e2bcfc5012f3e6c02cedd9db316572f602190e8b97733e44ea97d7394172e601c850105a6613ab26c59d2c9972deb0087bb365d41863f69060b93730e48099c9b314558666778d032c316be6142803935f172d65b08ff8b96772a4e5698bab64f1cb4d935cb1a642674ae57d4672c1972b67388e6f1f6d72ae78b8f19228172a678f8f212281729e7338e691f6d72964eb90473929728e92c845d27ca3b4ae50d3cf262248eae45c9db0e5a722ae4fcce333a646dcb6a5bb7935e6edae4ec79f35ed64660ca9918b9376b2cc8f5c99a47650eae4bc9d3007210b416e9b2f14825f7adedc51508de6f6a794c5710a913cae7958f290ed57256316883d2a596f6e0a99bdab92764e49cf5c91a3da519c3869bc8b3db3a5ccf65c8fa09655c2b26c45f2c9972364c9883b10c5722604980eab00f601c69f5c1997d67062e45c9af36095f4e2ae8498b8c730c4e3189d0b697274c186837738496f2ee0895e12922531ec519344b2971d6cca54e8fb22e3e32ca5d94b0b421d74ca591591d1e531c4ed9bcb13b26c1438491c523da274409c9bc928ce489c84193bd04d609742c790e936966cf40db97d33916049c4c99c88b917652c8ac94c713b66f2c8e28e8f13a204e48f687093792519c913826b13b26c1412e9b3d3696163c87481b72fa64ef484189d7024e423ae44d7bd211e4622a63c59d329571d64eb841b38e946264eb88cb26f64624a63594bb3162742daac7bb36a96d2e7479bcb135e27648e290c113a26b9c09c9b4b244d59361ce85552c99676e7328e632a3e676a86ed8c12da9720e84e9258b6b319acdac59bb93ae20eccdd5b599366541a747c9d113aa1c248e291ed38f56f2e4ec870923da274cde589db135e3a3cdac89d7379a264c41d966727ca49844829c83238a14040939a4f13a204e40a790dd329547864e9850105ba276c9309b3123c269c40be97de9d473a8c85c581b873e5d1adacc9d3379627644ed89af360a140416e97449d1f47b438489d913a66f2c4e889d513b626bc8e28e8f0e1227548f689d1238a6d641359bcb13b2276c4d791ed0e12274c4e889d5296a4714dac830d2a923e5c7f299171092606cb3397a8b03747b438489d313a2275420d91c536b2058ca589029296a552416e91029d1f275cde689931076599c9f292610a4204e4dac994d2aae4bec175826b04ce55248d68f971d1e645cbd4981ab3bb6774d055c8786264eaa86ec9cd13a2024c74a90dcb3ef15d422099f6b8e7275c216807f38e57216beb94f4a47733b4e3c5bcbb7962742c0dc30d374e606cbe0923b0d3a2732e41c5fd30bd70c6e17904cb8eb275c16e855538ea3a7ce185c63b146718ae40d8a332c571fe1f09596b8fb46dcc035b1598466c52e3dc1390a426f22e3cd16d388d71de9069190abab4d649e795d4b8eb275c16e8555254d71ce4eb82dd0aaa4b6ae38c9cd012603b486e5c6f93a244c4aa259b993a2399ccdc53818f6e4e02a83c8492a0d71b61e5970eb8d74ef4be384e7126539ee9de84d92246467ae34c9cd38d239ec0c8818738d64e6c0dc850109e206444e9815522461eece1a8936b8d7273c27889572f8e420a73dce7b1d0a4362841c5012246420c4e95c699cee39fc86c54e59f1a4f24a725aeba0225eb467289d326d66bac8d755a3a8ce144cad15c67a24613c48bb5c658f02562ab1cc9d1055658e2e1cdc0d3871526ee0692f6a83f) (ReplayFast.packedGroup 6 0x15f42b99aa728324a9c1ee9a14b7f768f42909ce513a2737c4ed89af13b20a7cdfd9bcd107659d4ca694c327ca4bec7eb9b2505d6594adfdc9d1053e2764d1e85210272737c4ed89af0e5a275c20f94b52ff250cc9d097472722518cdfd902926ce6fdc03f85970b1e3a64a8b91451dee3af410b8ee72d7e685425b8edf33da13e41a39288aff35524135839f283168f6e729cdf13b62764d1e883b2986654414297f92b9a399c7348e6b29295fe64ea81273672053cad289d2ab9b2744e729a3d39be276c4ec883b135e599cb3a9cdb329a6f349f289052b9a3784a6189d530ce00ecb468fb9053e0a14ca8914b1862482ca488cf90272382c6ba8b4d26664034bfc89d939ca68f4a619cdf13b626bc41d966713aa59d448298670076274414f828522966f349f2994d0272108cd49959928ce4514e7099a0aff3274c67191fd2ff22f449019789267a4c8ca9c9341268e053c9e981b526ea34d486a94f126522f8c4ab930f0fde5efaa78cd35216636d4c51934523224d3498b94f12ba659b46b68d4b1ab14dd620f937535460f3494d55cd93aa2764a61914b12465734abc99a0b47b68f40a7828527a168f6e6d89d513ae72dc69b949113b273944758cf913a204e48599cdf13b626bc3968e0b1aea36d4d1e89d319c647f4e66829f35624304d9c814f17c66b9c2b495d51bc27344e098bd1201606d4ab18ff52bc2352c9a0934721aa4d2c98b94f12ba659b46b68d592322531cceb8b6126a273a40248fdb28ce536491386fd1f7242743d392d90fd252da9a8daa3012604e40e79aa122f239bcd515ccdb47a274ce6d89d513ae72dc69b89d939ca23ac4e89cdf13b626bc3968e0b2baa3784e66968d120e2f449a886f50c0254bcd5589570eda1dcc85a96150fde425c7da89a1130e720a9a8cb4d26664034bc49323267627544e991fd19c6524467c90b31b8a35d46da89d917c64ca4c5191ff26824d1c86a8c31298e46449a88d3f320a33b4e5a9aa11fea352cc225ccd969a4ccc80689db135e27544e98bd12f124c8c99d89d7029e0a7c8fe8ce3396e34dca488cf9216637147058d751b6a3784a8c8be32652628c8ff9341268e435461894c723224d4469f990519da72d4e669add395e46aaaead3a108ba5752e66cd371aea3fd4e665cb5969a588cd819cb4abab1684aea8e63270d68f6e6d89d513ae274409c9ce539be276c4ec8039347a0a7cd5890c1029e4e84aee93bd120e6b9c7eb85fd13aa452c4e9850111d6106c16e9121272a5f7ca8f9bf723065e34a339a7b23d557764ec89db13aa23ace6d813913ae72dc01c8501135e0a7c396814f2b4a57749d09add05ba107c9309b311d5e5d3c4c6898708ba52ec9ea946b1cb65ca418c9293299264ac8f699e9104269c4a5b887130095d3e4e9850105ba6cc4ba791e102fa0e7ca8f9394b47b737c4e89ce513ae0b742808039083e04e44ed89af0e5a27649d0814f050a5774dbb9a3d203e6b748139bfd098a64acafe8ecf23e24ef4b469b351f2a5b0a8f8c9db0e5a276493091f12b861184c0295df27ca066c25b5a93897a6c948a2825b2b313abe4eb82dd13b61cb4d988eaf23e214049f2914535263a9495659abb35612f28f8c9db0e5a498428091f09d5f5b847575ce593a22734155813939ca710cc8b97ab0a426e34a199145278612f4dcb821733a97396e728e6b1cd2399cb1ec285292960be4eb85012e520b74a5d97bcb9cb274409c89cd0556737c4ed89af0e5a2764e72845d0a2a60bc4e69ce52c7a054cd8689d0b05f275cde6883b13264f9497d9ca3305e47ecabc9c712b956c361429b0cb9cb27444e682ab39be276c4d7872d13b2739441d89932cea6a944e99c0b2aae3cacc54940932a1702e4ec9cdb13a22754e6f89db135e7394de6883b329a6a944e98d4b23fa338c9f2920b1bc233e4a4890b316c6704480689cd1c1635d46da8b4d38164f7cbc793232bc2531c99d93412f06558494f98e9050a04e4a0582ab083e6c0c7aa9a89228a51d428f94cf325d63a69a58d35262e4644c7454cf8ac61574ac494ceb54b737c4ed89af13b27394de693e5107659d44e88139139a0aac21180390a02049cd27814f050a6be47c8903b354a0312e72cde119f22754a4889d139b642cc5b19c11201a27341559cdf13b626bc3968e0b1aea36d44ec89d71a6e72dce72982113b2736ce6f89db0e5a26bc4e889d7083e273416e80390a025ca4a5d912135263d549d08285325640a406297e72a2d60864e98ce31e5647f40a78d4b30422f447ff93232bc24cec9a0934721aa4d2c98b94f12ba659b46b68d592322531cceb8be323b25b74aab884f28123e2c4c398a89f1727543dd955b135e1cb43b889d90dea6aac4ab876b32961dec7c554bb93ae4ef49e19b31073e6a12e72cd3713ae378467c9491027237145b19c11201a27346ba8b4d3606702c9ef93232bc24cecd7d8ce32f1e531c6a59aa139c95e3e5e8978eb5f7275cd81914505ba1404b949afb205252ecb9489d73606451428082dd35f640a420f979f2242158c2ae9a4b2d8601fcd249a8701e203cca1e5c71a5fa71c48659a50a0bb276c4ec883b20b93d561cf8f54ad87547cb615ce9a77a733c9e198051ea9739ea44927eb9cb3fd4c225a89897a6c948a2825b351141764ed89af13b26f34ca693e533b951d6142814f05b6)))) (q (q (ReplayFast.packedGroup 6 0x107ca198ea339be3e449cc94bb024611fccaa815538d66c9c7c193069fa32764af89a3d39c6117c4ed845d136e4ef4396846313ae275420f8fd12216053c97891e528ce5834d6e9b1d05b60224a7494baa3cb275cd1e95f139c611744ea841f08c6117c4ed87cd0cea27644db872d1fa2442c9de91e525e221244e8829f0efa0a140a793b902725cfc9f28a4f11ca12dcd628fdb2af206f49cc94b71f4a0b6c36094bb1ce64dda7c1cf8321253f464eb89d3365e0b7418c94baa3cb1f344ed88492e7e268ce0b91e4b9c7275ce719c972be268f44ec89b71fa21cb4885841f296a50cc4e8813939be462c0a7829f27425d1ca3192f1205201fc9508e99042e6772751c9d720523a8a8c5d433296a14841ce9af30af2462c9d39a0b287241b27e8c9d739c6276ca19859d1fa1738ee7195d513a1738ed1e89d913ae2754e71968136b227444e99b2f39720c642029390ad035a047338e691cd658f2b40c9d92be268f433a9ce3136621244e8813913aa1f3447289d7083e1cb4e6d814f050a0a7c9d092f1228a5a042b69b312b3612f488b94672af2603496b982323da6cd47eb90e920c6478cd468183211d5a064ea89d9360214044e9968112ae5eaa978c9d7010a3a8ca749028af572764bd592f09d473a8c4eb52f182726a8c8a292f12356084c25e57aba8ce5a02751c0851d464a5ae71c9d713b659344e855f1b47a27644e695f1277a117c527846308c2276c4d788492e7e27449f2813939c61484bd584b705d24e64d7281511d1d738ed1e95f108be276c9de845d135e274409c89cd13aa1f349dc9b8339c657c49de845d347a27549dc87cd13b2117c4ed89af13a204e44e682ab0e5a275cd8192b528ce147ca6c9c6b22466b747c889d705b6117c4ed8849275e52ec02493a9213610142009a3f25554ad64eb89cd2be2117c4ed845d135e68f44ec884913aa23843e69b03277a4ee420f89d102720aacb9f93e50e5a495c2308a4f096e6f24abc91ed00924ad49e1807f012a67fc74892972b2a3b4493f90b901e6274c7c88ef7103e3e847f4910705e63f2c1f35b83855606e40219c3538d6426a955dbdd255557c6af89a11370557c6dc195f139a16e0ee689cdb13ae2754dc19a5309e26b8cd258e671cd66c72d29da3d13b227544eb9cd1083e1cb44d989cd39b6694c735803323ee6d640a789d3365e0b74280938f305e10042499b88b4a768f44ec9cd1139a27544d989d7083e1cb4e6d9ce334a62884d7d89d939b668f44eb872d13aa107cd2994670ad2274ce6d89d7347a26ccd819145083e6c5cc9791232c1a630c7cb947513a1692ed1e89cd136627644249cdb13ae107c3969ce335c613c428a9b17349615b4d019ca2a3ef03bc1429724b9c768f44ec872d136627344eb9cdb36b2274cd9783fb080260bce719144b4a726cc4249b0334a621244d9814d02a26c0c8a291f736064514d8b992f02ee05e4d545a53a28a47dcd8b9aa3224639c4d2986f536e147de9d889d127ca47dadc1dcdb13ae6e0ccfb8e671cd258f2cfbda3d13b273444e689d539b6275cdc18555083e67dc28f9c73349a692c09184c7029e0a14d3e93d3005a60a2e39db59325a71cacfbc84913aa23844eb9b83083e67dc4ea87cd370615547d08e6d025e4bc409184c71d6a69f425e957927ca14dc9328f3520fa255c80e8ea8b3ef692cc9699f736b271ca754d2551d5163ee9cc98fb1f2173464e682a7050a053c4ed81db23d16af68499abc9d7b34fc9ac8d5526c23fbc75e5ccd9a964a2276fd34d339e4d5476f5653a6c2594aa78d34f26da4d54b3092faa6eb0bacd565bfba9226e1aa50cd55395662427e4d4911f915fe69ae97f8a70736e4b45938329424d84dfd535baf664d6acd0cd3f25117386a1d8edea85350a49975a93a65e403aae6d46336494c4667c89d5268e4c44ab05289a69e355498b933d1dbf4d64b3693611d7b5eccb29d0ab26b737649ad5ae99e9241ca795d34b28765cde98b966d25f74d64bd997f9a6c23764dfdd00f26b746cc99757d5a64a35acbea4ffb9ad23feab45d68b26b57396b458dccaba7574c9ad5383aba6373299dcd5b1add4d3e6ac934ea67b35646b75339a6724cf2806d00d26754cde99b933aa6c3382c9b053319c164cc2997ce0b265d4936831924ca1a343444e75cc7b98e273ab20d64113a157d673495f4b273396cc9c5b1190fa6c42d2bce612add6ff6dfe89caa8231caca085cd5b9aa2742d7cc14f35f17006e0089ceb92b72544eb59f78b2267dae32dc6513995e9633297a4a10713c48415569aad2275ae3ddc7b139d434e86989d6b7876f0cd2b5c25b84a274ac11cf0d304567d618699f4b90f0e6ce43549ba936273297bd2f7139970ee1949c3aacaf13e4b2b57c3a0265f0ad45c4f5351555562319554b027055cc094f0f9e1e4e0ab24c7d12c917216e429cbaa0275e24809545393ae3a7cdfb9452b47b2744d1e9ce50a4204e414f814f36bd737ea19803339be0a149e85cdf883e05341429024b9cb68f42909ce513a2737c4ed89af13b26fec14f90c12ff26f3441d994d32a24f9497d8f95364a0baca3157f9b9be276ce729bfb356226bc4e8829f347a04e43969cdb13b2275c20f94b529625fe4b9b9c9736c23cac8608fd7037606dc09c8521296a15a4ba3839f37ee6ba47c8914524c20ba416d84b71326) (q (ReplayFast.packedGroup 6 0x60dcb0086f5376e255cc8a89d311f627648d4890d24c16e5632f8781372946a62ce90c2aeb72d2c4e5975b31314bcee0a92f313aa273c8d489cd288e18043c09b1313b2190c4ea88e7139e1e043e694bca3535b5c4e852f38b424bcadcac6410d666e52998cdc526ba371c6ed9331215646a499759b393a243e46188c1b1696272cc8497ad2eb7515c808975b1e3e469a801cbd1202151ee6dd9ce53129421eb18991121665fe2979dc1520f2275c4ea89cf25e6421cc1b89d29d5b057413f856909e23ab4a3d52f3b82a276483c89d713aa273c4e589570dea26bcc1b89d320420c5c97996a3073e0e6c7e389d1039e400cb6b89d0a007273485086010cbe1e04b86989d22ca65e479c8fc31f463e6480197e9336644c415184f7316a410ae0adc1513ae276c0ed859d217946be8d7945735d5641667c8d0313aa6414c85547b82ba09fc0939b432bf24062e0adc1528f641e44e789cb13b22744b4089d513a263544da9cdcad035a044da89cd0cc227544e798230b42644ab40c9cd0cc2273c4ea89d1135a608cc89815d2d0173762d09cdcb1ab073cbd157aba19a730cd5b5c15a8f641e44ea89cf139609fce0a97ab0b4a23ecc6a9601293a487c37d86f104ee4714d4689d8b1ab27644ea97ab0b4241e42d289cf12ae46ec4e5947b382a27444eb81cf11f6167413f841b31aa4714ba8815b02ae1404814958d05ba584ac6ac9d5139a23ac4e789570c02428c3208643297a1f443e5914b31aa5a9c7ad890d24c16a36c259424aca77394b45d68b2ca55eae4ec89cf13aa272c83c947b382a27344ab860111d627440e797ab2c026034b0a87a5351a1becb27918eaf5751ec4e889d7039e58f2d46c9d104fe438ac11c9cf0df61bc4ba891c52849584e94a8fb12c2558f620d8fe508120e6cc8e57c3b5fa2f44be1568184fe438c4e85c1593ae705486385a513a273764ab91bb11f609fc4eb841b039e6634ba986fb02b6055cb02919f243e140481482d12b1a4a548c0961382e65e9a863d0c7293a0c4ca02991d24320e7c06c91dea18f106c2058fe508120e6cc8e945f2c0a075cc9c80db218d705620d83170b420574e0a9021218e0e6c06d94ab2c255ff64e789d52ffa2732c4acdc5312951ee4e9907913aa273ca3d8957128e1eec8dd90b504fe169437d90e313a151ee4e885a102ba09fc871515d887245727fbc27f1fed4dceb45937339ca51ead7edc6113a1421e18b9014a0f341e44eb856927595d861ce9570a0db275c1cf9102aa9b4d3c69b93a72e6e34fca1d98c1394e6ada83cc9d120f2275c22e84f1039e057413f9b2caa9715a40e7971d323957566ba9736a5f74d349aa8fef25f541e64eb89d120f2073c4ea89d30f76273c4ab8d3723fa33e46718b4b2666306c9ab900d38a254e49a0934721aa275c2b48c2317c2272c5e8812734ce09fcb8e989b265257e4aea86f5135e3dd4841970f05aa0b6caa555d598b6638c4ea89d304fe073c3dd895713ae57542d290e3323a1becaa382d52e8957568598dc518b627544e9827f024e1eec4ab8de119c6275c2b48db52baa58349de89072a9a6b34e0f906d1aea0ff4bb0908735fa71a2836d64d20d9552eb0294a4ac1b049c913960d2f8e5d14aa59cdcabab09fc09381cf0ad2438cc8e86fb05aa5c3a928c59d24a141b669b9954a74f352c9a78d5526765cda83cc9db073a41e2c5bd0052a7157c6af889d1029e62dad47c9cd054e6a3ae5ec1b9054e72f274cc5a13349462ebf9951e9ce7157cd0a4fa597a2402c7ff978916c62d34a5bd0c12a7e3f5a97dcdc51b6a42cc97d542d93aa23aca164ebda6aa526475e5243887a165c92150f1afae43c2af1d5e313a53f6e6f097f8a6b74d34c60931726b234fc9b099cf26b53e0e7c189daab9b04e414f8521296269ecae65b99b7324a3ad8edbf71f21738e9b093cf39c56b76332960ea3cb19a4b0750a593464292caaccf91a9665544ec52f1ac32464abeacffb2faa6b347fa4f83935a2124b9f5ce1a79e7382caacced3976340c9a7928929774c5c69f935931824d84e539cab21566adca145cdf85d612ea751d4d532d973869a59ce09fa341f49335ce3a8764d6e855966d26b5736e99790aaab63638cbeb4e8f93aa2734b738e8eb12b4d74c4a5225af6637648d9934d2c624c5c6dc968b1b8e4892b19d4ff2c6656c282ed5792c3d41a66f091b2a72308fcb584ee585d63b92c5dd76331756be64ec887f217d58fe9a1963f388943c694f9c552c7f47f4b1f54379fea50dad1ec3dd07be2792c0ac9d705ba10b4c0a5ce1a62e7382af8d5f1347a2764878976713a672e401c850113a2108ca6189b7106e0a149eb9af92cce6544bd48f95245210149c851e993b62684de650f1a1e227348f482a7351d43c64e69a3d13aa2764af8980923d203b44e8809321e20fac0419296a3d357c48f489d120d2710c82e5069abe227648f49a3d136e20dc4e6906913b62414b3395c913aa23843e69809333a22bc4e996ad39b60a14d305cdbb47a26dcaf889d923d241a44ed8905106e599cae489d5333a274c01c98090f9a238445796ad39b64ef4d31911aa3d32734153814f050a076c8f4511b8a02446aaf8c9d7347a2764af8867539c64ef422e845f149e118c23089db136e212439692572e7e27444c693e502723f442909c97096e1f0c8859c1705d2) (ReplayFast.packedGroup 6 0x2524d2d86f5135e09fc4ea89572106274c4e889cb024e232c3a7982b02b66254cc6974505aa5d1ac4ac9d9348a6ee2d2dc76b039e1dbc4ec9aab23aa6ee4ba283cb2fb54cd65f08b4b265230c44e786f512ae306cbad989916c66b34d65989d1f866122abbd86d1eb5738e4e881cf216636d48bd93e52c4e5bc47db929f13b2352c905883b269660d46e29317275a4d6469a9ce2b20b4f948e64f5b88be167413f99af391e396cccf5adda0f24a5460d8b4b38a2308c99993572a724d1467c8ce52f0635d4806933f262226bc8bd93e5216636d44e881cf2c4e2764b788fb7241620ec94f98351b8a4eb469a93cf269a4c5c9ac936121564cbc8d98dd92f6659b46a5943ab51b1ccc39a99d1363d657eb6b89d0a52b273c4e589d1252a1694cb2995f0df624b43789751238a6a344ec595fb2be34d44e78c1b17c22d2c4e59add3986274494a8f5b0b4a275483c996516c24c9c62d90f9186271446118c392eb251e4c848cef320a34fce55933326ae54e4c719cbb135a35d4abb88fb1bc26ebc98890d519f26f04672936b26de4cecb368bd1264a4cd44ec9a5b1b76482ce72934d1f766252d6ec9d1252a3d6c2d2957711f6273c4ea895704fe6b744e789cb13a24a542d2996520061bec49686f12ea24714d4689d8a007657c69a89cf18362f845a589cb13a24a547ad85a513aa41e4cb289cd2a2a2d849938c5b21f230c4e288c2318725d6480197ad19de641469f860126664d5ca9c98e33976073c4d68d75135226acabb88fb12ae37844c79baf2622435467c9bc119ca2f448d7936f267659b44ec920b10765a84475934d2c623eecb278fa128ae3d8c3bf9525266a51ead6ec9d3232a1bec871564f939a3e4c320964f214565f63159b369eb74a542d1815d13a209fc87159a38c563df294ad0792aee263ccaf89d5139e272c4e8929512ae23eccd191c50542273430089d910765a84ab988eb2146190c7e796a7231e476c9598f5b10e2621acd1d95f139e55dc94a89d512ae2f444e88c3123763784ba886fb02b6055cc898d7513b234d45a5933318364d5ce28953918b6638c87c8c2318725d64e5d89cf17c24ca46728ced320a34fc83c920b339e6ebc98890d5269a59b47dd99a30b3a65f49af59a396964ccc60d935738a254e462d98e321f2308c61c97593976273c5f0932919ca33b4c828d3f20f2482cce79baf262243549a6966d1f76272ccb29c8f139a2d849af9515235e668a94ac9d1039e16847fb557793aa55dc94a85a52166657c69a8b4b2666306c9ab9c512a72316cc718c23186230e44e890f92eb272ec83c89cb35ba4cac2ce8d751bc236d4dd7931121aa2764905934d262e37149ac936121564cbc8d98dd92f6659b46a5943ab5bb4a54d6e859d1aea2d8cabb85a5139e37845a5933318364d5ce288c5b375e54e4c71931132be34d486a8c2317c2274461890f918725d64e5d8bd11b8a4ca4cd98cef320a34fc8598db51a964a22d6ec9cb13aa41e494a95770b4a6b744e75847939e1694d6ec9cd0f9a255c4e899010df63f544ec88e135ba611ab29cdb92ca54a5662d8c1b1696272c94a95151f562744be1996516c13eaecaf8d352aee3eac94a99371bc22d845e88be11696272ca8a93272666306c9ab953918b6638ce5d90b3024e09fc6ba8db5375e4c4486a907919f2273c4e899b326e65864280957d1a7e4e0c796c45f335e723ac9bd96513a14a564e6996513a14dce6778cf91a06716c69f9cbb315a4dca863c125098e48ba9b9d0b326de4cecb3689d91a96482c9a7936d2c624dc46dc931726e53eae83c89cb13aa4cac4e6996513a1611e8f28fd6a3bf55f4a2f974aa5f736d497d54f19b8a36d49b7933b29e2353490592faaaef16844e881cf1fed4536823914cb2bf41e44ea89cf1396657cabb91df13b226b43e688e12ae6644cd6e8fceafdb156c2bc839d2fd954964c78d0f1a226434a9298471052424cdb68f6911023eaa8efd1df32be55dc4e789d512ae431c2d291bb04fe274c20d85970b1e169447d9bed13a26634ba986fb2c0a487c28082d124ee4a54c5a81732d35431e4e789d532be55dc47d895704fe431c4e991950df6438c4e851df93b22754caf9577139e255c8ef85a5237623ec4e990790b3a274420d85970b1e263cab99261326e3cb4c115937a43e64da8d7cce519f227545f091af139d64de4e9856905ba626cc5a986ea3bf55dccaf89d5139e272c13f91df04fe23ec4e78957232a1becdf6826ea3bf274c4e881cf21c658f4a02815b02ae4714814951f23be64dc90c5577aaee657c2d28569139e27544ab9079139664a4abb995f0b4a15a44e789d512ae41e49d689d30f7671b44e85929939a09fc9d6812713a627643dd953f33a22744c759a9f0cb60f2cc11970eb8db049c13f85692ea66a7c37d9c6cb83f316c60d9c1f13a25f0c5fa8bf730e60734c9453839b6a27646a5920b269650ec6aa93172cda58c49c1557793aa15a49d689d30f7609fc4e7895720f22744c4d90e3353e552c37d954707961184abb5a8384666a0acafc9d1039e3ab283cd07913aa273ccaf8957382a1bd4c8a89d725e64fe44ed859d13b6676c86153f993b627544e789570dea0e744e987bb08be635c8ac93f8b2bf275c97989db0b36076c2ad839d32bd4bce83c89cf25e670544eb89d5135e73043e587d1214e))) (q (ReplayFast.packedGroup 6 0x451416c95cf0931730e01b9c5caca74d34b1893172ca55a464e5969113a2730cab896f713b23cb44e9910b1eb62732796c9d1024e09fcc738f2cb9872764b4889d11396730ca2889d139865a444ec89cb388e442ccb289ccb88f730c4e88c5b21665a445f08b4b17a24ca460d9c5118464ccc9ab9539268a403499f96891bc2273c4e589d319ca4eb46768d3522da711c86a92fb26565264cb28d3f16c266cc96894f0a5f72744cb289cca8a3275c9d689d3221665944e65cc3ad2227444ec92951396730cb4889d113b24a544e594510ad24eb4b8e89d322162734a5a919aa8a309fc4e881cf13b2482c94a8c1b16967144611933326ae54e49a2900d267e5a245e896911a96272cc048cfb2fae514445d866b109226b40938de11a6a53d4a1d92fb1aaa34fca4c910b0f8661844e68b63087e727c98a96ff2bf23edcc608d0319da338c280830d2a0a45c4d2795a2b987275c9d689d322162734a5a998d2335727ea4c8fcd13a261cc67d9295139615b42b295cf393e30c44e8929517c2273c5a589cb061a683cca798c936ca2ddc5ba9cc301fe03f48a692131f42540ae4fcce319da340cc609ca73246653e4e882a1039e39b4737962714466122bf0c50122465f82b48cbe116962f449948c1b38a2308c99993572a724d14806933f2d1227444ec8de1252a273cb488c5b32ca2d84cd98cef22da5144e4c994f216635d44e89c9f1a96482c9a590b304fe049c4e88db5275a639c69a8f2d388e50ec6e29736b93f4434ce99c9f1a6a4e0aca7c9d7296a552ae4cc27f039e42ecab8510d84fe073ca0f56919aea306c5a59c5118464ccc9ab9539268a403499f968913a227646f08db5252a273c85981cf04fe352cb488d4b04fe42cc4d786f51aea049c6f08db513964eb428098e713ae34d4796920b107643549a58dc52e6e50ec91d9c8519ca33ec4658957355667443dd911332d23dd4c7590b5221a18ac4a189490ede4754ddc569199c633b46e2916d28a25a44e4c89d71a6e15a4b8e9a67296a48ec75396052e8e4d3ca6e97371fea50eae4ccd751b6a482ca0f934b1a6a7264b9b569184fe073c093855708be3cb4d6985792bf20c940ad969129ba083cca7541f824e6a7cdcd83c928314e0e69f9382b8372d2ce0d89cab7cf0764a2f93c337cd4eb62b493ac9e6f1bd44a1894f27b5514694f9c55241a51428abd0d5253e34d4e569ca72f4d70ce60d9cad394e72a4be4988b3865466e0e79948a0f357e488d537faa7e51a47c75833b0663e4abadcbd12eb5652613f9948a4975bc49255649b95a72a4c455017939a2d84a8a966aa52b4a54ce389d0b83b3fb4e0e9016a497589c7db595fa41658c49af5225b15e4892978d2f11a7d4a564e589d5252a657c78d8f19139e492c4e589d5252a657cb24937f120a429caab90791fae466c83e862b13a2273c2fc8f9d135e1bd44ab91571396275494a995f2c924dfc48290a72aae41e47eb919b20fa18ac47d93bd13a23e740e7874f2ca23cdc1199131119645144e985012ec5455e88f91571f86073c15088cb024e420c8bc9a4f13a5492ea5f89d8a6ff272c4ea929532be592483c937f2496429cab989d8a497657c78d8f19252a273c4ea89cb249641e49bf898f252a26bca0f89cf32be272c4e889d50bf23c6437a89571e6227544e7929526fe27444e5995f0ef61e0c83c898f135e507c37a89d913425b5cddb8941128a54dc8ea88c50d8e4af2798cf31286a4ba4391871f2dae6edc4ec89453556539cb2a9092a49752fc4ec52bd904a236c95e537f9396275494a995f139e3c6c78c937f1396275494a995f2c92273c2fc89af0dea255c83c89d91076492c39a8733214e6a348a5978d0f4e274ca0a97871e7a3ecc90f9b3b0e9a1d5c967524ba496273c4ea9079252a27644e589d11bc247644e998092aee6b729bfd4bf13b1492eb6b89d0ae6758148ef595fa52a273c4ea89571396657c4e6865f0f025ccc79c89d8ae67273cb9988fb1396275483c9295135e1bd44c789d132be27344ab970d0c021e0432f952f283e1dd49259bb7128227644e687810cbe1804d55940113425322925c98f135e23ec4e589cd0cbe276441d926124964dfcb5057339396657c4e689d5252a273c4ab87810cbe5ccc79c89d8ae6727544e689cf12ae1bd430097330cbe26bca978291210645f4483997913b145f609389d113aa45f42b6855724c227628bec1cf2bf25bfc8be815d3686687a8bed1d913a645f4ac1595f93a24a544d789cf0dea27544e5907932be23ecab687350e665b5c8ed556d939e60dc4e989af0dea23ec90f898f13a2255ca0f82a113b220ecab9980924c255b48d496d72d22635c0ad81570fa2412cc209717355e476caae98192b89657e4e89295135e273c37a89d512ae272c83c995f34b6657c6f09ce31b8a272c94a93bd216636d45a5933318364d5ce289539201a308c9a2933f262230c461c89d121f226bc4ea9079039e0a845e881270a02475cd278d3513b2435490598091aea352c9a5931726b24cd4cc29cbb287659b4bd98dd92366439c8559577265d738ecaf8de116964ccc60d935738a254e48068c23268a4cfc98889d1252a26bc4e789d520f233e49dc951923b235d43e587d119ca429cbc1957739c5696e4e9911323b2232c3dd8fd7277a555c49b8735108a18ac841827f1286) (q (ReplayFast.packedGroup 6 0x41b6886929513a6275c16e8569083641b4a5a9732b53363440e79a98a9e327644e594f12c8270cc88689d3275a275cc048d75241634d4b489159216637845b18ce516964ccc60d926926ae7144a9c9341184636d42ce8dc513a230c49a290f91872711cab0998521aa48ec9a6931726b24d84855932f23663764bd9966d1a9650eae19d64129e2378494a910d13a633945a59333183649a49ab9c512a724d049068cfb268e4eb469a90d513ae482c5b18be117a2675cb4891592166308c4e78db50b3a37144e88c31268a43e461c9c472f06352ce199985269650ec75e54f1a16659046f08b63139a4a5488689d3241a33945a59333183649a49ab9c512a724d04611969117c2273c6da89cb18b61694c7195610b2e163c2ce8dc529e22f449d699d713ae34d4e0f920b21aa33b491d99b3308e46dc6ba935aa9e359046e296910b3a27342c78597252a44344e98ce516964ccc60d926926ae7144a9c934118b6638cab085a5216637845b1920d18462f846da8cfb2f064a7c5e893ad33ae275c69a9c1f24164f3ca4c934d1a7e673c9aa935926c242ac99791b31bb25ecc7f78d4b1aa949a69ab900cac5358a47c856418b425a428b7c9cd087e118c9e19465009645bcb209268a2df273473e916eae976c449745cc386ee730a886c9d913964a54b48910d2e9653c44e889cf0b4a163c2cb9ba313ae232c13f953f1076691c30088eb12ae1eecce890a531d6196c315864327164ffcba986fb38d6551c85a9bb91292250c8ea9945208d5d4eba98ee12ea1691e4e5969113a24a542c785973746275c4658d3521f233ecdcf89cb2d224434ba594f10b4a37144e892950b1e165cdd18d3516964ccc60d935738a254e48068c230b3a275c9a2933f378e43548858d75241637848598db5269a4c5c9ac936121564cbc8d98dd92f6659b46a5943ab73f306c5a59c51184630c461c933326ae54e49a28be117a24ca44e79c33390a5e0ccc295cf19c5541625b8a4f09696e8e13f8127039e15a4a5a9c692e3a6e8cb4d8ea72e8e08bcde194dd2f4e451417482db09324a3427c9a3ca9e316744ed5c698ad252d4e345c33b90a70cc9e7574bad225d2c2ce89dab8d35c74b02574bae962762b29ce85030d62be676943b1a0659b4c6098af2ca55d2e88696910b4a09fc09389cd252a273c4e5843f13a2073c150974b12ae71a4a7881270ad24554b4d9ba32a0a5832a78c9d7119620eca7893bd329e45149c1908309425ef42b6937b1f825ae48048fd7372e0b3c7ca9b9f31e953c64ab91d929e2489aba5c9cd13a243e494a843f2d22165c2c7859d221a16945e88b631bc242cc6da8c1b16967144611933326ae54e480689cf139633ecbad89d71a6a232c905883b18624d1461c9c47267e6f1ccc290d5390a4d34ba593bd1b8a691ce4f8d3f339e4d549ac936121564cbc8d98dd92f663fbc6a58d54b48f37142c785972eb634d467d9873039e16742d2827f024e37848598db5313657e4d2397e10b1e165cde1843f0b4a101420187c3210201140259131228a6e5ccc7947f28ce5bfcba357e19aea3b7c69f98c11a0633b46719a0f0a026dd2ba5d295139a5a442c7859713a25d6c69a8b4b2666306c9ab9c512a7240346119345267e6f1c86a89d7241633ec87c8c3118722d8ce239985390a4d3441d89cb119610fc2ce910d0b4a2f845e893291bc242cc6da89cf1b8a5d2ce4f8d3f339e4d549ac936121564cbc8d98dd92f663fbc6a58d54ae97163c2cb975b1a6a33ec1509873039e167413f812717a237848598db5313657e4de19a472e9610fc09384050f865f8484080452262451417484a124d6519cad19c6b2ea15d2e6ba8edf1a7e3f34c6099b31a06316c676826b19c61404ba553838df61bd4c805505a77a6a8ab7fcf97261d53c637d9750b73f0254ba3575b839e10fc13f81270ad252d4b8e975b2d353ea67d49a32a483073c21f827f024e6634d4f9b9b1d4e0f24207516185d24a32a14d3612156352ca14575bae8e3a9cbad5967af5650eabaddbc300964202886c5a12d2143f64e680451cfa43f2a2cc41b20d93f7e21f8fbcacff59fc7ef8f90a74f71149a79737274e5164a1d567f939a03e4b3f5451b18e4c9ab48d69134224a527bcc7a51ef25e12a0fc83b13b15a464e89691219343244ed507988be076c2ab812704fe41e2b99c12704fe1404b9952fba79e53d4e569ca72f925d62b48cb4b183630c44e890f938a2308c61c9691330a405c0e7929525f6274460d8b4b38a2308c6188c3921f25a44cc289d91396507ca28910b16c6711aa0fc9d91076306c5a59c51184630c461c89d121f25a44cc2941f13a2073c618929518362f844e78b4b13962f44886932931325d6cd66947928ae2d8c5b0994f229a63242b69967046e4c52a0fc9d913a2306c5a59c51184630c461c90f92d225d6462d9985252a274c186883b13a2073c6188c1b17c2273c5a58bd1024e09fc2809329283e6264bad8bf5359a51e4a2b8b61208e458492094f302de70fcacb90092bf2589c831856d373e6ee297dc9d70ad25c74a5a9948a02f2d2c80b89cab88f2f844e78b4b17a24ca4bad5451939622ec60d8b4b38a2308c6188c3913a243e4b4889d9330a573c4e94f2d87e64a3aae7cc3118362f844e78b4b13962f44093850126526264bad9acd35962d84ca78f913192) (ReplayFast.packedGroup 6 0x4e4155915f012a3dd4dae9c9139b16dd6b488e93139a5df4dba8b4b2666306c9ab89cb2d2250a474989cd39925afcd40977d36de49a44e8813905564eb49dd8bd12f12308c9a2933f277e352cd508c31024e14048e89b591aea34d48598dc51bc252445b18db503ba6a34c248be3250e4334db28ff919f24c44e5d961921aa6682dbac9d135420aac09c81270a02474441d827f273a00dc1998f9136ea3d7c0499ce6a77f274409c986d277d5df69d689d6b5035a4474983171d315afe4d79cc9ad226f144e84e939d26671c4e84e9393b2338c5a59333183649a49ab9b6f268250a47499cc92d7e2f44bc48c23268a55844e889d33502448c13f977d1a6a4354b48814f36860a7c0e794a5186230e46f09179139626bc3dd9aa1027243e4d208d752a2a42cc6da920b1b8a352c9a5931726b24d84855932f23663764bd9966d287648ec8c899850a4240445b092873092732ca8c54a5ad2265544e85a81a8523a4ce6496bf13a645e44e589d9396326bcd9c865f33a265f4853919f35ce18acd9a59558b3a662ab5fd6912d7e2742b87c9a124b15df6ba283cb353d73264ec89d12d22275c2b49cc922465d1416d977cb99334dc6718b4b2666306c934935713965a44a1489d322f23a4ce648bd12f1254e49a08c2313a24d14ab090d5186230e4dac8d7521f237844d787bb292254548598db5216e37145f1932931326614676923b2e1e117ce6699551a7e4a1cce98b6136c95c3e5a58db52d22272c8bc951513ae34dca488e9313a650a44d79cc91bc22f444e89b591aea1eec85b8be318365e24611933326ae54e49a28ce3186230e487c93293132661491d8ced1b8a49a49a0956121aa42ccb269ccd2e1e34fc5b09cb0b9935a44b5f89d09d275a44de289d0a2f35a444e69179307a276a8bcd17913b139fe73f93d2a2f35a44a4891791d2626bca1489d30f7637844e690b323fa338c6da8b4b2666306c934935713966d646ba9cc9241627446189b6f21f24d046a59a81294a2f44bc48c23268a30e4ab0962d277a54645f19287265233e4c4c9783330a4a7cc57906d1a6958b66718b4b2666306c934935736de4d04a148e9322f273245e8978918464d14ab08c3118725294d409691139a352c4e882ab354243e44e9920b13966d646ba89af1bc22d8c8598db520da34d486a934b262e37149ac936121564cbc8d98dd92f6659b4a1d923b23226614027843f0a426e5cb169010a0db663483654a5ad22662c4e85a81ad2260f44e65cc99d26274ca149179139a5a444eb9cc913a26634836570f935e6634dac8d751bc242cc6da970f250e3714caa570f8ad2049c4d787bb0dea255c841970f04fe0b6c16a9a81294941b6155906d027215a44d787bb04fe053c134989b365a4ef49e195192c1a0124da45b2d8ad2049cafc9b2d224642dcd9e9aa32a9a04bc0da98b31f197326b48998b13a145e64e696d713a13a4eb4889cd029e64044e856bf8b42662acf2c4f90936128476c84cf1f21734e0dc9cd2a8535a44a1489d537da679421b843d029e049cc65960b0abe1594b5f59e593aa50a409385012d2209fc0a795ef37da0c344e8813935420a7ccf28e6f1d264022ca0d02932813a4e7499178a0db0534aaa5429ad222754a148521029e41b4e64826536be04e44e85cc9ad226f144e8506db3162742a14d429338e2742a14d691029e2764b4889d5285226bc67189d320da14848598cfb1b6a2d2c9998c1b24d24d5c4e5920b024e684413f8de139925454bb38d7517a25e24611953926822744618934521f204e4d5081cf053e490ccc58c39378e5e0c2ce858f22ae6e8c6e28d351a964d2c98b935926c242ac99791b31bb25eccb36943b29ea4f3ccc29cad202261245b05cc993aa4bfc29089cd351e013c21f82a731f66814e6489d0a8535a44de289d0a4a349444ed55cf864616847de5b9584fe053c0c855d58b4a26b4aea4fbf93aa3efc7c8506d93ae2754b48852113a20a7ccc592430b1e6e8ac57dc85315d553616a9146addb5bb44ea54ab829e0c3402694aab5df5bdc1d49aeeb48708bcd215cd9b4fe429acbec65f0dfe3ee4853997ca74f4e9ce6c954cb8b7306cc609c5b395a565cc8454a5a4aa5292a78cc1b29e141ee13f907aa9e3658ce0e510d887e6502b48d691221a16744ed510d93b244344e993ad1a6a33945a59333183649a49ab9c512a724d0461189cb2d2253c483689cf0b4a4d14ab090d5186230e44e890f917c22f4499489d7265635d42d08de10b3a42cc6da920b1b8a352c9a5931726b24d84855932f23663764bd9966d287648ecd7e998518b6405cc4c9b95359a653cc645ab9b8ae6ae2836d6910b4a44346728b4b2666306c934935738a254e49a0929513a6483467d934718462f846da85970b1e16742d08de120da573c8598bd1275a4ca469a90d513a230c49a290f918725e0ca1489d130e630c44e98501252a306c80b9899341e2fd45fb9acb3396653cdcf8f90a8536614a4c89d9241637149a1cd75241a4d0c9a6931726b250a2dcfc1cd05b25962ae7c9d9221a33945a59333183649a49ab9c512a724d0494a89d3241a33ec9a393ad1a6a4354b488dc5216641b44e588bb0b4237842ce85a5184636d490595cf13a230c487c8c39373e66149a694991a7e673c9aa935926c242ac99791b31bb25ecc7f78d4b1aa9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4e47e4827736be5784a53829104f6638cab090d534de04e4290953f13b64304aad86f10e0a1c0c380909d2f025cfc8bb93e513462684aa28943364a46b4a648a4f20fa491425b88dd05d2424ca1792e0b4df489c4ab870d0e1633ecbc19a6f0ae658ec9e79ccd17a234fcbc59946b4df14840a7829f02726d7ca5a98d30b2e163cd9291ad1d2e49ec527907d096e428c17490cb27323e44cf69a6f047e0d4c1a3839f081e595c83b534997c27144a4d98b7294e30e4c7197092ac233b491d90d528e6733498b8d3f26b267249b090ab265e46cc6ec97b32cda50ec6b08d632c4a2244c648bd1263570de1509751331a5812a5dcd3719da48ec681947329767332e46d53f13b6430431c88cb132620ec930973f20d65ba49bf879710d272328d2c9d9234a27544e987bb213e42644ed89cb13a25e8c4e693f1386d46964e99099213e27644e897a324c652d4a02827f234a64729d3d7831a6e33b491d93a6a4c727344e5953f13b643044eb86391196264c41d944f24c25504b8192632a5a26ac78a886510da50fccdd9163269217d4e1e9244b3a7674ce2397aca13f273cde289d09e9b42644e989d91e9a427c4ed89910b4a1684930873120f1427e4e589d31e9a276484c89db13a25e8c4e6909f13b2272c4e989d1343252d4c478a272c0a4694a02588f93a209fc871509f93aa4fc484f574ba47a5d2a8d2c1270ad24694040988ea0f3276c4c892610e5e6d3a7a6c9cf378a2742a58c9cf053e6d8409c94b5296253ecba381bb37ee3e448a282e905b66f7494684b706f63d32ba5d66d1f76421a912d4b52e8d4b6e4d69b6aa8371984a0d5aef91f64e04d77535ba79e4d6a795d23b1e55427e3dd9c36a74f340c9d354ebb78a2f8284cd09929d6167c4d7909ea1332744b2690991396274c96d94eb0b3e48944e897a3139a25bc4eb97490f2e6f144e7953f287e43044ec509993a64b6c91294eb12de27644e8859f2f46273484c8963135659349a4c14f139e5f1c4e5955b13ae4d2431c88cb0bd617d4a969095280a1ddc8e295eb2e954266a75859f21316bbe7e79bc0b81f275c22f857923a6703a7e9c41d050e3f4aa75d4eb25b66bbc4e5907913aa274ccad89d913a260dc2bc845f2b9a16649c989d711967014ab29810ab9b444c396877123b2556c3dd86f512ce3f5caab90b70ed65934e4a8943348a275acadc9cf32aa2742dc9d62337256bbe4e89aef29d6274c83c92db1396656c4e695cd13b24fc686089d50f7654fcc0687a7287d5736d77907913aa2744cad89d3139627643dd859d386d3c5e78b95ccb86f27344ea88eb0c02609ca4695cd9e3e593a9a4c9d7119666ead77c9d135de273aa75c59d213d64864e5865f3241427e22f89d10af24222e5ec14f397941e683c92db213e53ac4e889d31396276422f857911965934df193492b9a6ac47ad89ccab9b273c0a795cca13f671c4e8507993b253ac96d90791326701462d89d11396274c465863919c62d2c999859d32b627345b0951522162f44bc4978b20264c8c8ff900d2682638cab0909f09e211940ae8323386e4fc475c91c124660ee4794509f93a6427ce0288cb0c725934c18509f9b6a656c4e6859d1326701462d89d3119618e46e29af32c9a42cc69a97492e0666c486a87971a96427c6f089d3221635d48608ce32a7e61ecc75943f38c6255c676923b19f6340cd83509f939e053c84f5079b38e274275cc15d09e23ae4e1b5225a4a209fc85d56fd969671444e59c3931462ddc5ba96230d8a6322e5fcbd1397d471e61c9708a46705749198323073a16648e38409083a643edbe990f13c93ca62a68f28b60f6c1cb7e943b244953ae4eb964d13a14b6e2ce92daac171bfc3e38934ac5f4dbcb175a3bb2f64ceaa39cd4b269d4b6e4e8857913965a4496d92e513a67324831827f28e5716e02495aca5b75d844e85645b14e4aa4b2292dab993275ce0290d2abdf272c4e6951516c22d2c6118fc92935477e8a689d6ad235a44749942913b661b428081270aae09fc0a791deaefb2534a64542993965a44a148e932efa57bc8599515399233946da8b4b2666306c934935733ce37849958d7538b626bc4ec8d4b24162f440938501275a053cbc49a3b2c1634d4a758c232a7241e4df681bb2682632c6e2855f0aca2744618934521f2662c61c95610b2e4354b1d934b262e4d649b090ab265e46cc6ec97b32cda50ec9e7923b2f06661467c90112cb22d8424191d0b2d7274487c8c3118364004cb55c5bad226f144e8596ba02265ace2d5aef8aae1674d779b80abdf3a4c9d689d6aefb3a4ca149691139a5df409385012bde4ef49d6845f08ba293c23089d7135e5ca49e18f9713a20aac09c915f012a276481999ff107645ec86b87330932452c16c9519370644c2af7ce932d2227348e8c501024e474413f814f2bde2744ca79aa11f215df6b489bc513a16a06814841b08254896b3698c12449664ee5399932c755afea2c8f8cb9933a4ca14969113967324b5f81270a026a04465977d3672276441d99d1214e09fc9d6939d062e3a629cedcb1273a1fcc19997430ada60d4b5c9ae6aefb5a44de289d0b5034eb44eb5c21a96a7082a2cc9d705ba5162b5fd691135e6f144e85cc993b25a44a148e9339925afcd4089cd2efa1eecb9489cb10766744dba93bd08c24f0c7cb89d11f72) (ReplayFast.packedGroup 6 0x163c4e7814f13b65b8ca7d9101036e52c2cd2c9d913965c0ccd2909913b6274cdac9a1113a95c464e6910b13b566964e896d7334a272c4e697111d2642644ed9ab12e056696b81909913b626bc4e99a1113962734b888e932e064264cd2832d13a2276c39689cf053e054c4ec90c113aa145422e930b027246ac83794f934f669fc7eb91ef24c24f942be85732d9e264cb7089d7354e514cd5159a5939e1684cd24eadb56e50eab88c9d92e064264e4589d12dae5c42c16c9d313b6275c465883b241e1e844c796b930595c46b81909913b626bc4e590992e065c444e6865f13b21e0476e89db13a63ab44eb914d1196263c3d0883b355e5ae4907937f10d2597ab88c5a12e2160b64a3938d2cbe1ccc4349781305a587ab88d711139e0a9c13f96b6a74f352c9a789d91696272c9d3973732ce3fe2b88c9cb139a54545b0971119f2338c5a5933317a25e24991900d139e52445f19329314647fc9a089d313aa47f49a38d4b13b235d4b81909913a230c4a638ff92f06464c94f963f269e5fac4e889cf0272145484c89d902a65c0ce45829f024e6a84d419a7b20315fae4eb8d353432482c69f9b6528763554c56966d2c624db47dd93711b765face729330ae23273c19199a4a29b275c41d898f22995fae4d789daaa0f34dc8c98d3f347651ccb368fbb2ff16f965469258acdf0e6cb3757f9a1665fe2aa4d98d2a926f92907c9d7131e483ab81d70302ba09fc2d0826eae075c0c4e9909913b65a44a8387c3135a39d44e797eb2f8e09fc4e58277054e273488589d8b32772b4cc95507ae06541c94a9bc513a1541e7fb950713ae5c0c13f81272e2252d4e34969b1d3a020413b8eb713a25d1c10782131d4e0a8ca6e90e32f4e45142c782db05d212dcde1850d347a4a32a83c9d32e065a4484c89db11f637844ec8d7504fe316c6718b4b2666306c934900726ae482c4c781272a0e41ec4e79c512de654e46118cfb31c65e0cab089d1186243e4bd1924122ae30e4bac85a51a6a33b4bcb923b1a06492c9a698c1213d541eb8196912132276c47d812713b2482c4e58de11aea09fc62d8ce316964ccc60d9269200e4d5c4e68b612bde54548ff98e32ac2541c4e797c319da45b4e2a89d121f230c4ce99c45269a552c2d285970b1e699484f9155353e6a0cb4d94b538d20f141e5808137865d1ca6e8f91228a4582aa5c9d1241637846e28d751a9650ecb368fbb210e355469f8d35296a552aa83dbc513a15bce47d87bb378239d42d296f2ad1759b47dd97f9b2225fe42d2968aa13f482c69a8d3f339e352cb3697519aaa3eeccaf4ff78b423fdab81c9d92e065d444ea89d313a242644ed89cb213e541c4ea88e10f7219a4332941b0b4a16847eb960322ee3c543d398792bcd541e4d69506a13f273c4e8814f053e4192c3cc7e9215d5d46ba8987913a242644ed970313b221244e589d3117e634c4d687c3221622bc4e6843f2f46100c2029b21213e3e5c39897a520fa21bc9f597dd009648944eb509f93a642644ed9703139627644d689d122163f5c84f94c4b64322fc88589cd087e3e542f486f9364247b49f58095244a3e349e19be3295d5d464e597030cca19a484c89db13a219844d689d31fae531484fc9cd296a70dac3cc9d121325c0c4ec89cb13a6276c885928713995316a6289dab9534f3c91d9cad3952622ce3154c593ae53143cb9878ae0727444e9970313aa1eec8fe8cf92132276c84f90b31b8a23ec6da8a8f2ea235d462d8ce316964ccc4e589d9296e52344e68b632f4616846f08bd11f4a4c8c8069007268e5eacde289d0af572f8499496fd23fe638cbc1929f2f562734bd185a11bc2316c671920b186230e4b848ced232671149a6931726b24d84855932f23663764bd9966d1a9650eabd5cd3723227334a398d3f262e464c9ac936121564cbc8d98dd92f6659b46a5943b2f5648f4a2b9a5eae07427c9de909913b6272cba889d313b252dc4e89a8f139a5e8c2cb858f34222d8c6e288fb151e35d462d8bd11f4a5c0ca5a9c36ae07338c5a59333264640348038be126525bf48ff98e32ac237848598db513b6274c4e589d71a6a18e4465920b132620ec86a9be32e066144a968c3130f62214e318ced24763b7c69f99c926362ddc5ba9623219a469c8a28fa1325e3e442af82e9251a0df4c3b5a8f939a0a84290814f009e6a3c09c9b97234b6d7cc7d5751939e274414f814f2ea1427e84c89db13a6272c84f91a50b4a16847a689d512ae489c4ec89d12dd64e0c4e656eb93aa255c3dd90c1301a1e9ca40506b98622d2c5b09013238d4d268098c389e9b3d346da909f234a16942d089d913a24d244e682a118b642ccc69906b296a70da835cb632132276c4e989cb2ab637846ba8ce316964ccc4eb8d350c72232c905899310765e5c930973f317e41acb8198512e9230c4b7d944f13462684bc0987b0f2e648c7ca86f917a2580cb758d4b1d1e5e2467d98c717c25784a5393471ff2638c86a98aea693426484f91a50b4a27644e589d3391a275c4e894b5386e352c8598dc52132427c8d285a50b4227644e589d31862723469b95151e9a36d44e88de11aea316c6718b4b26662d849a48b612166371484c909f234a16942d089d91396274ce468d3713ae54547a68db513a237842cb858f1aea316c6718b4b2666053ca48829f0a42)) (q (ReplayFast.packedGroup 6 0x316c4ec8dc53842306cdd79539268e638c86a94ab2d7e35d46a589d12cc237845e89a672f165f0ce42947333663f3469f9a3b1aaa72c4b189cc31fe959869a989d0ad7f272c4ec9c2129565afc618909925c627549068d3719f6316c5a5933316c22734a8a9c512646306ca9c98e313b6442c6729783279e275c4e89bc517c2706cbe194991a7e68ec6f090f9375e4d1c86a94731b8a699c5e88d4b1aaa66cc968936d2cc23eecbea97f8ad7f4d4c4e8566f85a259baa55d2e3139e275484c94ab13ae52d497f96beb84342644eb93ad139627649719c21139a27444ed90c12132275418689d7083623ecd8281dd22064d4c4e85103a0f20b74a5a9acf31a65d1c8149102b8434b8c4ea89d138424262810d6a320414b8e4eb909925c62744de292950a025164abf9224a043212481052e393ae42649719163275966264ab930f2c061e9c42692d9301a5e143f99988a2c7276c4e689cb13b2430484c841b11f66c14397914b22c62764d8281dd1fed458e83c96030f4e21347d9980d2f0a66261869988a5c72744de289ceae57053c2d0972ab843273c4eb945925fe273c14f9c20a7e354fcc75587fa132272c3f99748ac932114c5f54eb98b653acb85cd032e166304b24987eb4270c3cd095203986230e44e89c632eb25f0cd66947924054d4e0e78ff6af87306c4e589cd2a2a2d845a597c2a1e3275467c90f0af3b273c5f1979cad1742ccb45506f8bfe50fa74cc9d50f76556c0ae89cd11d63a6483789cf12ae4d4c95893f1214a4b8c40c918522c618cc32092cd248a1dfc85654fb939e6f144e859a59aea59b2b9cc7a72e725e1273fce851cfd53b6278845d29d95c0e47d92daaf3b5244bce5b5993b66d6488589d113aa4a1c4e65099a132073c4e85be593b66f9492e509993a6272c84c9703334a53ecde593d513b16f2ede589d8a7ab1f0c33588bf13b6556c3968771135e2124dac910b115e27544e688e311ae4f5479b86f524021decd5e53d5a50e2742de5d09913b666944e989cb29f6556cb81872d0ee226bcde589d50f764f5437a9ab123b2444c4ab90b73556555c48389d11fae42744a1876b0c5250243bd97cd20fa443c4c3970ea21f275484b910f205a47b487053d5939e53ec84c97033916276c39689af13a66f2cade8d7513961dc44e893d5277a555c483930b3296273c4e590992e066694a7d9bcb13aa276c6ba93d52aae52444d789d10e5a0a7c4828907277a33e44e991fd19c62d2c9998be337f64c8c80698b726824d1c6189c8b21663714ade8db51bc21bfc7dc8bd1213a4304a049329139a2d8c83e94c72c7240ccbc18d4b27ca3bc42be929f379a4ec469b94bb23223fe49d39cbd0b1e6e4aca5c76b329669fc7eb909d1f2e4304a0489cd20fa72f4b1c93e5276248dcca79aa2a7ab33e44e989d523fa338c5a59333139e2f8cdfd9323201a62dc9a0934718622744a7d9099334a5c0ce4589db0e5a26bc8598dc50f7636d44e5955b0ee2378493093d51326261c5e88d3729224ca486a94c72322733469f919328d6631c7fc8b630e7a6482de5c9cb2e0653ec84c89db37966ac44e6843f13a656f44d794b50ee21cb437a89d1322e555c3b598d334363e54d3f8f8d23da02549f55a1b920e10fc7eb909d1f2e5024d0d9224b22f2744a7d9099334a5c0ce4589d313b626bcde590b313966ac45b1872d0dea3714ade8db51aea556c6f08ce3169649848ec92271326261c67d894f12aa34dcc63991717c27144e1c98b738264d149a0956121aa569c4ed89cb2ab6489c4aa9261130e253cc638b4b16c6519cd988c3113a227345e88ff9359a6b2cca7998d22de6a8aad3cd4b2975686e0259a1ab22f519c4e6843f009e0a9cc8b95a71d4e6812de5c9d1250e27444e794fb21325c0c4ed89d313962734860829f37963f5ce3d9a7eb797352c6718b4b2666273c5f19bfb26464034c5b934129f6706c5b089cb139a5454de595612132276cb8199a5135e1cb493089931a6e43544e8829f029e6e84a489c8b1b6a731c8598ff517a235d49a59317186227444ed89af1bc2338c7fc923b287659b4ae9936121564cbc8d98dd91b8a5ecaadec9db0e5a26bc4e589d7132618e4ade9bcd10764984a968fd72aae21b4a045c7ba3da71eaa7dd09913b65c0ccd289d313965a4447d94fb371627644ed9b59221627544e89287139953ee4ec96912132276cb8199a5135e23ec4e989472c1653ec73a87c1214e49844e598372c0254bc4ea982d13a23f7c2c785972eb568164ea814f009e0a9c09c9a05234954be4c188fb135e1bd49138955129e251cb058e750f82429c4e6865f0f0254bcb9e8edd373a500446e90df0e0e4feccac94411f261b6cda754fb93a653ec4ea91fd19f2338c5a59333183649a49ab89cf17c66feca9c9341268e308ccd2909913b65a4447d9703135e52445e8932929e25e0c94f9963128e6edcbe386fd3156519c6ba960b1396274461890f902726264cc293212b5a0aace1a804913b246acc24982d27024274737998d214e49749f293c334554c866718cf92f06669484c96912e062f4460d8b4b139627345b09515264262b4b1f89d8b96342ccb45563fa32635044ea963f13a637144a389db1bc272c469b962f2a0d53eea7d89d89d2772b4e3754fb939e2744b8196912132276ccd289af139660b44e9998b0b2e) (q (ReplayFast.packedGroup 6 0x3f5c7e7914b126e70fc6ba981b1a6a61fc6a58ce52ac243549a5931726b24d84855932f23663764bd9966d28765bf491d51c7917623843e69971115d5bf65e893292dfa471ae1fc8e123c94fc697189d913a26a5c943895713b65d5448293bd087e5cbcd088de121320c34280883b2cce42cc6da89931396482c62d8dc516964ccc86097a927e2465c7eb8fcf229635d4c0d8ce51dda2f4469a9c3f2f125784a5398e32ac24354daf8be12652352c9a5931726b24d84855932f23663764bd9966d287648ec7bc9c62b6bf274415081390a42053c0279b5f31f66774049948901d607747509650aeab4b8c4ec89d1352e4a1c84c82a12e5e68446f0830d241a276c41d9667216636d44c989cb2416316c6e28b4b26664984c5f8ef503ba5e8ce2898b7294e638cbaa89db13b24b8cd4b89d1107662fc9439a112cce4e0c8ed575599f65824de39a0f1a6a4354baa8d3513b620ecc5f966724167234bd48ce51aea7382baad6fb2eaa2744943909920ea6844186850113965d94b3e83f5080645dc981987f2e8e49dc04a928120355d566ba8d4b26964c5c9ac936121564cbc8d98dd92f6659b4a1d93cf2f065d5467294672e921e5ca405ce1af06352ce705a97ae5e68446f09099241a4b8c4ec89db1076599c8598db52416316c6e28b4b2666272c4e690c138a25ea4af094a731c66a5cac594b719ca558497b8c5b16964ccc97189d913962734a8a8b6138a2529caf098e313b66a5cac594b719ca558441d9667120a465c8608fcf1fae5ea46ba972f3422378484c830d241a140461889d1216636d44c9920b22963bb45e89c3f20d633b48b6929f2e9a6f144e8574d97c25d344e5951513b237145a58d3526b646dc7bc931aa5ef33ecbc1929f25ee6f144e852f797c24bdce0d920329324d0a7bccf793115562ed4b8c5b25c627645a5933313962734e2895e131c6276c41d966721825ea46ba94a72e5e68446f09099241a14044e890b31b6a264c9058dc52e7e498477a9c8d134626840ee8ce531a65584ac58d3521aa5e1467d9783279e4d3498b935926c242ac99791b31bb2665cbd957859396430484c830d132618e441d91db22963f3c8bb87a72f0a3ecc1bc8f87331247e4a5696af35c221f484a917f28a96a5e4e89bc5139d5cbe4ec89db25c620ec4e89667271a23ecb2f87312e5e276c4ec92e31076264c4e8909911f63bd49c6873103ba599cd4b8d75139618e49058c5b16964ccc906830d36c270f41509b7f2f4641d46f090790b1e165c672914f087e0c344e8841b221a65041dc813730de56dc74b837706e24234b58514f9a6a5a84cf68be138a262dca5398e32ac243546a5934b229e452c67d9783279e50ecb368fbb32be355469f949917a24ca4e31947928ae622cb8b82d906e252b4c37514fa41634d499994a719ca62dcc71956121aa4d2c6f089db11f645dc8a7890f19f62f44d6a9783265261ec9e79c6328765264b368d3f2ea170f684c89d913b64b8c41d8993271a23ecdb0920d2cbe26844d189d11dea1cc40ee9667352e35d44e5920b18b62d2c99989cd2a2a7234e288ce52bc2529cc719561387a33ecbc1929f31a668446f0958b1a6a4f3c9a68bd120d6526469f99cf2cda3eeccaf8d4b1aa95cbe4ea914b2e5e6dfc8a79bc5139d5cbe39889d52ae63e3c8a589a1134623ec4e589cd232e17f4b9789cd11d620ec4c989d111f63bd40ee89cb053e04e40a7972b29ee46b49f1829120fa491cdd586b7299254dc936572f939e5094b97980d0efe54dc4389baaaeab0774b1359ed93a20a840a799ecab17106c1869cc305ba6b3cc379029081e0d241a29c4eb2f765eccaf5c3d939a23ec4e588eb2ae6452c8a7972f232e16840ae8941128a5324e1e958ab6c30c344ed89d11dea07744e7829f027214840a79a0124866d8474b9ac529ee5d5475d901b037606040bf99e105d244f4b4f8340b52f4b8c4e588bb13b2276c41d89d10c724264b33938d11f6073cd4b9c890e622754bd4830d1d2a68444e69b6b22ee5e8cc4f84032d0a5182e44c8e113b620ecb339a972ae665c4b07514fa29e580ad4bc9db11f66a5a74ac9d913b64b8c41d89d11396599c9c687312f524a1c4e65627ac4e6962ceec139009e677474a9c88ac13275418689db087e5824a5a9a0f054241d49129463012a0e7cde79bf731e24ef4b9f93e5399e4a0425596ecb1e3451428089d505ba4484c789c4d22e15186150841b061a41d4e61981b2746518c09899ff1f05457684c850105ba106c2d083172ab245740ae8fd328c25084274992f0aba6e92c0dd4b520ea606c8865cc38a02106c18694b531a2730cd8e93a3a7465d1a971d2e321324eb44eb52e3a5c6274415094ab3842275c84c841b13b6699c8329c37378a5f1c0ad8157345e0b444e79295087e6504b81991330de683cca7901aa957276c4ec9c21360a2744397873111f64b8ca55966113a24b8c4eb9099087e41d473289db13b2708447d8991360a274497181dd21320c3421f96091dea1cc4a55907905421cbc4eb841b2cfa45dc89198d12d7e66da732d9411cca70dab30c9d52706476ab5fc9db11f62764d82873113a21cbc9c191dab3db274409c830d087e013ccfa85212c123bd4cf654ab93a26f144e75c21b6fe4b8e84c92e313aa0c349068cfb16964ccc5b089cb38a24c8c4eb841b1a6e) (ReplayFast.packedGroup 6 0x16946e28bd12f16404c9019689342248946f08d352d424354cd98c5b16964ccc5b089cb139a5454e2895e131c6529c809978b24065a2484c915d0b4a27449128d3521aa27649059a1919ca48ec9a69c7913b2482c62d8b4b26662d844e589cd2a2a7144af098e3294e404cbc592032d1242644ed915d0b4a27449128d3521aa6864672923b269a33b441d898f2d4230c4475860135366f144e85a9b97c26a6ce2a5c79a93234fce2a59b3983666cc87c9bc519de2f84e3c8d4b269a50ecb368fbb210e355469f9c7d318233948da88cb336261eae2ac9d922ba1694d088de1241635d46e299cf2cda3eec8438d4b1aa96a6e69f9c7d263651e4a2b9a9aacef59dcd0952e393a26f144e74e5da2ba276c4d689d10b4a42644eb9225861a3f9420d92251cba056c01899391f7a0d2ce2e568bac625a2a8aed15d25c64a54de289d0a5c7426418692e313b64574b48898f16964ccc60d926926ae276441d8c5b139623ecdf689d118626dbc77a98e3267e715421f96f1054266e480d96d71bc24a1c5e89bc532ca640483a93832f12055c6118c3935fa5a24e1b8d3521aa66dc62d8b4b2666306c9ab92e32d2227644ed883b36de638c934933f18625e246118c3917c24ca4d7e96891a6a43544e5898f2d423784b2f89a1134623ec4ab99133782467cc6b8ce512822514404880719da48ecc63997b32d671f45b18c1b18b66424cde987ab36f33ecd0799b72fae4beca819467244e5264cbd88bb08060fd4c3782cd1f826f3c7c6597ba4164d346ba8d351a7e673cb368fbb32f570dec80815720ea10fc186841b386e6504168970330dd715662d915d16964ccc60d935725c65a444ec89db10766dbcc719269267e274487c8c3116c2272c4e6951538a2308c61c97592d12263cdf69099241a482cde289cf17c2405cbd68cef22da71547fb8de117a24b6c8ae827f13a26fb484c85012fb652d4abf80812e8d4b6e69a96a138f24d3496d8ce538fa34fcce7935f11765844cd88cfb25a261ec992936f1ff54d7e62d915d13a243e46188c1b169671446118c392eb2405cbd68cef26664d5cdb798e338f22764971920b38fa34fcce7916d24d24cfcb449c55269a37146ba9cb12c62352c6aa4ffb9ff63fbc7dd935ea5b7276c84c8e7525b61eecbb452db9bc2276c47d92db1aea427ad6cdad9258945768ae89d913b64b8c41d89cb352e2754b949cbd120a599c69a972f2eaa61fcdbf8de119ca471c6ba8cf9216636d49058c5b1b8a2d2c9998bd12f125784a5398e326225e0c86a9be317c24ca4e54934d262e4d649b090ab265e46cc6ec97b32cda352ca1d5be3b78a27428aed72f275a4262d67c319359d61fed4b89d52e52255c4e589d925c6276c41d9667397a24148e389d12eaa5cbc84c87bb30fe272c46593bd2132168418b815d36524574df1587fa75a4e0cc3f8936ae532744de289ceb97b5d54d4b89d525c627644e889db1076599cb97899321325cfc93098bf1dea0774dbf9cbd2706476ae5ec9d1054214044e79cbd02725ca481f8e97399e5d1c8a282d3222e44741738f90aeab6a5c67c89d521325cbc28092e313b230c44e889db1076599c8598db52416316c6e28b4b2666272c4e6951521825ea44759c51229635d4af094a731c64c44baa89570c0252ccbc695790f4a1e9c8cb8fcf1f1e5e6c77693cd35da3e545e88ce5353641acbc18ced1e3a43c4a759c45327a4ef476f8993107642644e585a1062e0574ac99b2926f66f8ca11868310d6491a76fcde11dbe34fc69a841b05ba721c947974737ee559ac9ec9db1326272c31c89d910764264b9f91db243e21a42d0815d08ba564cc9e92c4aeab2744de289ceb52f4b8c4ec89d12e5e42cc6da89db1326272c31c883b2416316c6e2909916964ccc9069a111bc26a5c9439755277a4fc467d96091a6a67d45f09c51316e529cc71934721aa5144398944b1a964d2cdaf8d75262e4d649b090ab265e46cc6ec97b32cda50ec9e79c852f06339446598511ef661ecd479c62a8a342644ec9a972e5e4b8c4e893f12c1234d49068cfb18b62d2c99989db1076264cbaa93bd33ea7144a53934721aa2f84c5b98e3120a4a1cd088de12cce42cc6da89cb0c72482c6e28fcf28a227644e892873422378484c920d13b620ecb3390b31396482c6e297a9296e35d46729ce0a8a32d8ca28975513b63f5c84c89d9352e5cbc97189d127e2582448293bd250e41d418685011076599c4c989cb0c725d94b3e997123ca5f1488e88652fba0774c6997a307ea100c9819b212e8e49dc04a92a11d3a406aa28cd751a964d2c98b935926c242ac99791b31bb25eccb36943b279e7214bc18ce52ab6232cc3f978130a254b47bd893730f622044a7895528a2718ad47cbd126516d7e39897a510da5f1274ece9d2ca167d621f99f536bd4fc64ed9755120a4ef497189d913a26a5c943909920ea5cbcd088de1186220ecb3390b31b6a272c9058c5b1b8a2d2c99993f116c66a3c5f09c51316e529cc719c3f1f2e48946a58d35238e35d4b7e928712ae20ec3dd987f270624dab7ecce52ac243549a5931726b24d84855932f23663764bd9966d28765bf491d5c3f98b62d2c97189d913a25cbcbaa93bd27e26a3ce288be1316e638c99994a716c66a5c943895713b62414d088de1213230c441d9667216636d44e5920b1b8a)))) (q (q (ReplayFast.packedGroup 6 0x6fdc2b096772a1270eacf3d7b925c6679ca7d9a8b21322744289831708365a444ec89db04fe16840ae81cf34ce23ec8109c410ad249849c682a334d669a49759bdf22720ba416b9837327249aac0bd3c9302d70ee01895daaf73426427b83172f72272c4e896cd13b21684e1d97112055605ecc69816b3cf4264cf389ceb7bf15b4def808103a65912a7dc9d925c653ec9c792f513b616944eb9bcd27ca20ecb3a91e92b7a599c13482651dda272c3b89ab1277a27444eb89930c7220ecb0396fb2132406c18689cb2aae1404093981d349e4decd5c8f909ddb27544ab89cb0ee21cb4aab86f50ed61decd5889cd277a4f944e889d7132618e441d90990a02634c0938eed349e3e5ca04951f20fa21b4437887125026ee4a1196af118a233c9bd9277212542be4328869215d4bd684c89d925c6722c9d6538f939e426428089db29f6169497189d9271e4bd49d69098a71f275c41d9bcd024e649cd2789d1053e42640a7938f04d271ba97ad2e339162762a7dd4fb13964b8c3b889db0e5a276484c9c8b135e4bd4d5886f52026275cade883b0c72264cb339bcd23d26534c9389d12912268caab82a10ed61decbe28501024e693c7d882a12132272ccb0843f2c0e52b4b3f90569f6327544ab8eed281241f4436887110de6ee4a1196af118a233c9bd89e7223a49dcb0083171f0a42ba93bc9d524ee3ec482288291f224acc07c8efe9ddb27544ab89a313ae20ec84c89cb1fae452c2ff8eed2f7e6d7cddc9ad9119e0c5c7bf5b5f90ca21a496b57c593ae264c31c883b11765f14daf88652b7d404e4ec92e339164eb484c5b41b682276a97ac9cf33162742a7dc9cb25c627344ed9ab113a2662c4e7515d918a424a971d2e322ba1694cb289d0a5c74b8c8ae85a529f64a5413f9bed25e953ee4ec94fb2416316c5a5933316c2272c4e6951538a24c8c5e8901323fe638c971900d267e4c444ed915d20d643c4d4e8d3539764d349588de121663714aea89db22ba16944e589d925c627544e694fb13a2482c62d8b4b26662d84a8a9c5126462f4480991ff31c6403499f93112a1e41ac8789a9d1a6a72ec9a692b11bc230c44d68d7519f23714d0c8ce519da53ac69f99cf2cda3eec8438d4b1aa957566da95d51a9650ead4ed099275a276497189cd13b645742d294fb2a1e426428089cb13aa106c16e9a9d2c2a2f849588de118b62d2c9998b612a2a71449918bd1202647fcc718cf920d65f5c806933f262243c44ab8c3113a243044d68d75135626a49058dc52ae66bbc7e78ce519da7154b858d411a967114ce78d5526965a2ad4ec9d512ae180447587a5353a5804a595615b78a2742958d2e313aa27344ed915d0b4a2764a7d883b2a1e255c3008993139618e454789ab135223ac84c8931125e0c5c0ae99e708ba6034958961536521e943d3918f26f646243bf9c572846220443493e92e3e4ed432e8eecb8ab2f4467c89d513b6073c5f089cd0c0223ac4e5951516c2316c5a59c5526364dac6878d1139566434414918f2c9e1dfcdd68f6923ab47548499040aa1f2744de289cea9f74b8c8ae85a529f64a5413f89d1039e543aa7dc9d721324eb44e589cd25c6275c4ec89d529f627448ae89db21324304ad4909913ae0b745a5933316c2272c4e6951538a24c8c5e8901323fe403462d98e3267e4b8c9888d3721aa27644ea94fb20d672eca398c3113a218044ab915d13b626b46ba841b218223ac67c85a51b8a053ccf393a11bc26bbce3c8ce5359e61bc7f28d4b19da40a4d0b93c329d63e6c9d594d11a7e55e43e89a3b1aaa5c14a1f974aab535854d77945993ae6b3c16e8501083651642b49747278656a41cd9c871d3e3b22b0ad09905ba14044e589d513a227343008957135a106c47585a5126224bc18b845d301a58547f29a9d2af2463ce4391c51d324e8ae3cc3130632685a971d15d13a21694cb289d925c6482c4e881cf22ba276c84c9c79135a35d454790b3285236d42d28c5b1b8a2d2c99989cb16c27144af094a731c62f449d68ff7378a526cbc58d351bc2273c90192631a965a2467290d51e554b8e84c915d13b626b44e885a5244a275acd9ce67329d71e68ae85a538f265944e85c79b8f22764cd9920b18b62d2c99989cb139a7144af098e3294e4b8c32d909922ba276c4d68d75151e30c44e885a51b8a5cb469a95ef13b2276ccd9883b1396263cb9696a11a6a71e49058c5b16964ccc4e6951538a25784c71915d135a2744d0c9bc519ca2f445f0906b19da48ec8ae9a111bc2316c5a5933316c2272c4e6951538a2529caf098e32ac243549a68d75186227442d289d91b8a42640e78d4b287659b47dd90871aaa34fce3e9769263623ac3009c54abdf306c0e790f904fe3fdcaf7901704de378461c98852f5a5f1cb448e5d19de43549a68d4b287659b47dd90871aaa34fce3e9a9b2ed17156a2b8f1730f55cb6971909922ba276c4d6830d13a2169420d8fe52e5a0e6cb02827f21c56a6ed778ce4b2730c3427b9a132cee11cc018993906960d02e3cc9d1378a273acd9d15d13b626b44eb9099061a4b8c20d972d073616947f289d12c0a09fc87152e3a2ba1694971996513a13976e42923b19f66f0467252e3a5c6276c72e898f13b220ec9058c5b16964ccc5b089cb139a5454e2895e131c6529c8ae89ad1aea30c44e89099241a) (q (ReplayFast.packedGroup 6 0x26844c04ead9d5a59b2bbbd77734d604841045833b066275ac1ed2e30b3a2744971983d03ce5e8ac1ed83d13b1723e81a96bbaaba5aeac1ed2e3307a274497181e725c62744e47909930da3d6ae47dc8f13ae6b144ea9573252a26744e786f513961dc497189d10af26f8483a883b135e6edc47d9887398225144a082a10fa24a147c7955d28121dac436877b22ba571283adac5252a41d497189d1329211d4150919b012a0ea4de781f92065652683a92e313a241541d483a732916f86e479ac5252a275c4ea9573139e255c97189d10af21cb4394872b37c2452c7ca85ff39821d64b538fc32b6e671423b939f209607e4c385c8fadae274283ac59d25c56b16d6292e313a2426483a81e731a6723ad62c59d25c7276c97189af3589461e5fa8bf73396461ad62dac513b653ecb4891bf13ae263c4ec92e3107627444e596a11f724e34b2f89a313424d144c7883b11f63bd437a89cd297e255ccbe81392e194d164e589db13b253ecb4891bf1f7227344eb883b2cbe4b8c9c687330e6a4d144eb883b1196483c434937ea68b352cbd48d7513a230c460d8b4b38a2308c61c90f9241634d49a296311aaa34fca4c901733094d164e589d925c653ecb4891bf13b6275c41d8fb9271a1ccc39a8d4b241634d45a5933318364d5cdb789cd38a2308c9a29269267e6f1c86a934b213227549068cfb2f5235d46e28ce5396268444ea5cb1af0637849e7943b39613ee64ed89d9237e275c41d94fb2d224e3497189d111f61cd439986f51f725b5c8ed4fb993b6276497194fb2d2246fc4eb898f10761bd484c88fb243e4e340ee965f341e27547dc843f13a23bd4b7889a313961d6ccd9962733da406ca33930d210225144a091ed1ec64ba489499809f735b5c4e85ac5a5c653ecb4889d913b646fc4eb883b13a26b1494389d5139e0aac09c898f2132272c47d938d2cbe55cc77a81dd0e6a1ccc7dc90a72aba452cde89bc923da010cb6d96971f6a71bccf08ed32d0639ec7928a4338056b168df92e329f65a444ec89db13ae20ec4e789d1139604e44c7909911f64e34b2f8ef503ba268c4d0997d139e2754290830d13a204e4d62829f331606e40dd81b524f63a5c921858f2df210dca81597d8e661cd40ee88fb139a197c4c7957311d665f48a59867214e3c8ca609ac30d721a0434195371f5a5df449f51bfa37e4b8cb379c1b0dea42644ed94fb2d2223ec90f92ef13a2275421f9a0f329e699c80d8f912a065b8cda352efa37e4b8cb379c1b0dea42644ed94fb2d2223ec90f89d937827304ddb87cb0fa2140485392610ada263c4e8998d2132106cb48827f34ce073cd4c92950272053ccc592ef0b1e165c975958d368e5fa4c5a95b6a37f42644e589d925c653ecb48966f383646fc4ea952f13a2699ce61552f939a1bd44ed88fb224e54bca9f90a724c146fe4e687810cbe1bd44ed88fb39826aacddb860111d61f2c3e88941237e429cb9e9260b837273ce0d96e7213253ecb48966f3836276c97189cb139e6fec1539b55376e2744e00912311f6106c4ec814f33666d4ccc58f910b1e165c16b94591076263c9c6957334021d8c39a8733214e62d48a5928f36b65a5ab73c9d52dce55244e85c01b31a273c20d804303724bbce0092552a3e0b448c0558d88366d4c13f81cf33164bac2c7859705ae5634b4c951f37ba6292dfdcb4b266653ec60d9357139e2f8cdfd953918465a44971966f17a24ca4a4894f124d24cfc880931132c6706c4ec8dc52132274461890f92f3a66148789849383653ecb4889db25c659bc4e7815513b2274409c82ab39a642644e59b5930122744155815511f666ccda9827f039e662c7c88569080a100c16b8edb04ed61266ba89cf02aa1bf437f89d102720aace6989db213a33e447d8de1083666ccda981cf0ec2662c7fa8fb730926d7492e938d0b1e165c9488d37046a62d4e5d94731a7e63046818ced19ca5b8c8f395ad33e26f74d1180c72549734ee6989cea203706c94389d0b83753ec60d89cf16964ccc5f19bfb18464d5ca9c966f1bc249a4b4892e313b237144ed9099139627345b09c1b2a2a44044ea8cf917a243eca4894f1267e4c4487897d713a230c409c9b6519de586475890e936aa711414f89ceb88b71144ed9bb7128a25044e688eb11f62124cc387cd21ee254ce4888b52982542ae22cd7519ca71144e89b53039e3fd49b589d113b620eca2c536ba8e634fc6a08d3726d63a4cb2f5473a8e668ece5896311a963552874d2e32cde1bf44ec89db0dfe42744e794fb2d2244044ea81551d62272c4e889cd11d6197c47d909908360a7c0e7875d0ec243a4cc59b5d24ba15a49c681bb0b1e165c83e9c6f2a8a43d416b9bdd2df262d435d92a707ee4a92758d4fb2d22276c97189d5139e426475889cf0372272c4e694fb13b2275447592e313b65a4447d81550dfa1bfc84e90e89d636edc0a792eea1d327444e7829f039e1d743b090e91d626d72cbed57332f944064e78521029e274414f9ac53316440492181b70b1e52c2b37d4fb2cde5c8494a550b93ce424ca85572193a2054c2d09720acdf274484c966f2d9a5ee4cc69816af732744bdc99e703ba426418b841b29f627644e585a102ba7104151829735165c44ae78fe5081264e41db82d7076a65fad45da6704fe1684d4584f7062e106cc68913925d6) (ReplayFast.packedGroup 6 0x276c4ea8957050a180447596f71ec66e44af889cf27de27544ab86012dee447c7e189d113b60a1421191cb135e6ac4ca99b0f247e0a8406580d302ae056c8d693e5379a275cdfe9a80a3972754af889cf0c024fbc4e889db12ae6ec4cdf97a323961eec81687f12169472eaf8828513b6273c9f789d512ae1804b7b8f632396140401c84232ff623ac799951b139e27544ab860127de5bdc7b188eb365e4b34dfe9cb71e2e5c9a799c9d7132620ec838944b1e666b64d7b960126f640b4947911923456e464e99b910f76735c81687a728b61cb44d79b0f247e05748ec90b7120e5a343f790e5366e619aa2dd5f1139e27544ab860127de5bdc7b188eb372219047cf87bb28b646541429bb12d6666fcbd18f17216a554492290a90d7a66ecb92841f26ee69240b99734b61f275447589db2be2273c4ab9b0f13b626bc396899310764984b33968d28496c3e4eb9cb72ffa6c3cb4695a0a233048c88c4f33a08e21b479950b193aa273c30089570f9a42c4b934fe1b06e465437d96b2a32b23ec4ab983737624652d49d9f935254b364e796f713aa23ac3008957205255bc8ce9bfd1e2e4f128e5c9d511d6273c30089570e5e1cc479c914b2f1a612cc0693c531ca3ddc7a58f470c82472cb6892ccb2d320ec4c999690ff21fd47f095eb10c5485eb039c4f277a6acae07c1e7381d4bb62bc845f25da485c4e9830d08465424a9099d92ba2130424684912cb150764e7895706be0d74a0e989cac1f2394b07584db7762d82c7fd60713a60c34da5909938a6519cc7f91f4a0a309f4828559dab3a6132b07c6612c1d60564ed89ad10825cfabd9cdc51b6a42ccbd94fdb83ce4152bd9d7b31fb539b699790b3379d51164619b68a163273430090b111465112dd3d0db374e66eac03d49739672d844e68c3113a26244e599806b8ff5664aeb5c278af2117cb039c2721314cb6cfc923b1e3f4c5ca1d8f1eb4c76984d31911a9e3f59b4ae9cdc52166574ad1dd3cf3475437686e8f1f265a71fad60d0630d126b02e2ec039085a3acce2e8e6d010a605408080c49d670b74e2e901b0246064c0df8eb32fa65422cd6d37b1ea53cb601c850123ea0b64796544d86620b64a2655e5abca273401c8285085a055c0ad9605335a01fc80e9ad101896db6b0091f4b087448c8fa59ebb3d6610cdb6953730a544b6acc9ad6a1b7436c4eb5319939a2d8ca6b9318a943566c84c533d9a6a48eca4b8d3513ae50ec99e94a122596fe6278812737f251b2d1dcf1f312268ea84cd607341568eed1d9c7eb9b74cecb84534997a24d2299ddc9b28ae6202858c9cd11ce42c2e2cdbc113a9586e98d961aa1b722dc86d585ba8f2616cc3d59cfb39e716499d580b86964a32cc9c2493325726e5b08fff393627329e4d37b2f7948d691a93c930154e569f2973eac3b6244b0e92f0a66f660c99b5005a00a4cdac42dc1920096c66e409c6136326212be4dcad394e5f22996d43b3476482c99657f585ba1404bfa9394a12342444ea4ef3a0fa723a93dd43b38fd6a4e98b9a92a7234e4493d5c7fa62e59b4ae95109a212273ab12d0d533f248ec6b08d632c4a71fce315649ac92276ab89d61b300d4d369a697131de5574ebd995d339b54b8eb368fbb31224d646aa92e2a5e333e49785cdba6c26f3ce6d5a93a8764d64b3693612f666a4a971d63126c26444d49dbcf352540de22f9036a0d341a4971859b13a242642bc90eca1334b8c834859908de4264ded92951396426483492e337b6273c4e8964d139a6ac49a95295b4264a52b48c9572e1941a64ec89d1338e272c971964d139a2744834969135621674e4c56f7a38a1e04a0259b593a2079c14f99b49fcf1bc47f38fceaf976974b015001a66671449919539186240049a494c72f963fb2b48d2e30b3a274486492e30b3a59344e69069214a5a4447d89d125c642644e596f70f02197c37a89af243e5c5c30088eb12ae4ee4e329bb7202a530435c89413316275cd5a90d1380a5a82b8bd7171aea42644ea920d18622d2c4e5964d139a54545b09c511836505c99993232a72274487c8fed201a4cfcde38cfb2d2223ec83496f70dea26bc90f87810cbe3b749718dc5202a352c4eb8d35241670144c799f91e3a5a84a6d987b1f266abccc58be12cd6661472e943b2cda3eec9ac8bd136ca624cc488d552c6264449a7937126da4b44e64862b369d5c5e4ea969111f641a484c96f70dea26bc90f89cb2c9a27343c0865f1dba4b8c4e897032e2e09fc921970703aa0e7420d855b2eee104cd4c9b47086e13eccb996f922b6629c0ba808129ba5fb2b8bc84911ca26bc32f89d71176583c4c797170fae1f54d5790a733465ea27dfd1ed1f7d5bde4e892e303aa155cdc083a92dee6472996cd37312141a6971859d13a2662c4e7534fa69e41a4996900f312e42cc6eb4f1f9a963bca78ec9d71e3a3c7c93c956b3065490e28e82a32485695e72d9a56b8337034e089c18a0d3376c8345bcf9bb241a29a7cdbb1b8d45b6677916cb12f3784c4b53619bc24d82996cde126593bce779934ea1ab43549a7534d9de64d32d60dac11395724e23b9c92afdb0754bf65ad9aa5a6b6287ed0fd13a957d673895f49fa7163c7e958d383c6634a852c8ef214972e6e5c89d2af4b1cc4bd24e639cc66f3a988d8e3375e4c42b26d2e313a25934c1e5a6b9306))) (q (ReplayFast.packedGroup 6 0x72fc91d5c9babe2273c5f08f47389e275ce09902719c6316c8039bb121b635d44ed89933722567cc2891411862482c69a8fe127ea33ec5a68bd11b8a4d1ce28932921f262dcc718d4b2f0667e49e7943b2cda3eec859935926c2403c9979bcf322258c46aa9891292e5d64c7e9c9aa1b7276cdc8959f1e8e713c4eb89932be2273c4d690db2cce6dccb9895c90dea59e4c30940310ca7254ca8573193b63d1ce2789d71326436c7ce9b91135a567cb339b731d466fcc8a289cd054210fcd0888b7050a57c44e796b30df6543498f81dd05d61184da097dd2b36521cd5697d113460864a3393eb2e6242d48f69abf1286252496f8f6d1e7e414ca455b7393ae22dc4ed899328d224143cb8f8310d26dcae27c9db37220a14af889cf083e713c7e996ab13b66e444ec959f2be2273c4d69a11296a4d9c3968f3736826c9c4e698ef1eaa6c2ab55d41907360e7cb0290e30dea26bc92198d31d4e5d1cb55840b005a53344e6835b06966ac4a749299076e0eb41dd95ff251a64bcbfb9b76b64f1cb437a89ad214a1e04d9386751fc6705cb6a5367a96a634cd0892431fa6276420f82852d6666fc98f86fb2c0a40a4a3189cd37ee4d9c03f8273346a5cec10f8211252e524c10e929b2bfe05cc0b7948725163dd47c8946733e5713edc889d93916713cb5999bf02ae65ba813c9d913b63d1c81389d713266e441868eeb050a108c01c90712a5a57c44e790471f3a591c4ed902713ae264cdc88eeb050a108c01c90712a5a57c44e79c8b3062251c9d993f537625acc46487ed0ff26eecc7286fb139a1afc85a85f5257e1c7caf55647b2666eec20589cd2c8e26bcb3a96790f025a34bb8564793ae57c44ed899337223bac1428423007241c4a969047139e27342fa90cb1f3a2214b2396b3337e3b1c8e29b7a9d8f3b1c4e689db13ae264ca9688cb2a7e428ca27886d28953b1e28098b92b323a348a2960527860b4c763911d310564ce2808285084600e481389d720e2276c4c99b91061a3bacaf889cf135a4de4b33937b0fe61e5cd08994322ee3a8c1b893bd37e664cab23c285084600e44eb907113b6264cdc88eeb2c8e50644e689d9135a4de4cb696670f2e5352813db91061a00e4211828513b2409c1cd839f2c0a438ce458fd30a02684492192251d664f54acc502793b66e444ec959f061a00e421182852c8e506420989cd135a432c21e973b2b32409ce278fd30a0252d4b028eb2b89f276caf889cf39166ec4b814f4793a2274c01c842313b66e4414295f1139e3d1ce2786f5135e5b64b5197f513ae59d4b3c93bd2aae4f94d09959931fd713e7a39b9113a60c3401c842313b60a14af889cf2d6666fc0ab9c4f2d4640a44ec89d7132641c4bbd9bbb0816432ce5c85012c0a6374d6c8e8d2a695b664ed872d2be2273c37a9b9113a60c3401c8423050a506420989d92db2567cacc97f5276a6d2c8a289d7068a0d24ca69aacaa6b4dec8239bff226e19f4a9a523f92ae33ec6e29783247d5deeb598157337e713c81489d92ef672e498f577b93b626b44eb89d3050a2734b0798b939723a34ba35c4fb722274c18680390846276c14296472832104c4e689d9135a6a444eb89932c1e56649da850136964514914834506926ab4e2793bd2f2d6a46e4b9b909e8f6e444e9830d0072108c4ed82852be2273c7a386f5135e1e044e69bf329de591cb5197f53972275cd4896752cf205749de93e531fd3d1e8e299bf280a72e4a315b9193a26e447a383a7075258141ce89d713b257c44e7977b0dea27544ab828503ce667cc068279139a58043dd91690f9a1f2c3e891c50c02627447589d32ef242447e180391f32408c7ae8f5920e270c481b912d0fa21f2cbbc87bb13a62734b00892f09ee553cacc9ad6a25b44b43b48755249240e4941512d8dea467caa7912322593d1edc8957113a160364e786f513aa255c0f3927104f227348e28601313a23acc0694c3297a5ff47a387a71e961d8c3a996c10af23d6481b873eaef75dec4e8519d8a7a42eabbddb9103ce66fca8d977b13aa6e440f3951b337e412c8ce95f1139e65744e696f727de6ec44ab985728ee4f12bbdd04b0af25dea9e2c9d5139e273430089d911d64f143208f5724cd3c9e47d8f26a0df273c4ab906f1ec56c3eaf889cf0dea27343c09b0eb72327440e79b90a47f4f3cd495b9193b257c44e793ef382627444ed89d519f20a14dc889cd16c6535ca86923f381a722c4d7815d316e36d48f189d319c647f43dd91d926824d1c6e28bd1216647a4af89b9113a20a144e6950d13aa273c4ab89db135e4fbc8419c8b1eaa510c16a9744a3d3275c69a89931076482c8f498513556555c5a690012322609c2ff96dd1a96636c6ba9a92b04f27543dd89cf12ae3d8cc135aab93ae264c4d789d50f7642dc4a4894323b22414d5589570ef6691484b9c952f7e63aaaabc9af0e5a555cb8c51e3abe2273c9f789d512ae276c4e8828537222734a8689af210648fc0ab815d0072478c01c842302ba276c4ea95f1139e6aac4d789d10542255c1428f971eaa02544eb8993107641c48f49bcd32a24f94cff97bf0fa217fc817928135926d7c88f8f6d35ee4b047bf937b119e41828f1d4432a3e72e416987bb23b2650ce3590b7120e20843f987f72f7e5b7484e91e32e823f1ce2f9c86b72357c44e793ef13a2) (q (ReplayFast.packedGroup 6 0x48ecbc18ff919f62d34c7a91131de568e6dc88f471f426a444e89bf32fca273421f9a39389d5f964e9842300720c34bf25b2393a26a44c7e89ccb523276cdc889d92b3e352caf889cf1e8e515c1428be1214a2744e099a910dea1cb44d79c8b36461e04d589b411b6a2d34d0890b338a262dcb6c9c4f36e62f444eb8d351aea4ca490599272986599ca6389051fae5a349ee97cf267e41bc2fd876d0ee66f1c7b199692abe338c91f56d9b722274c18696d8b52357c44e78f4713b62764e0989d13722567c6a5828518b6438cdd899bf0df6055cd48933d0f761f0c3e087c719f635d4cb7943f13ae34d47fe93f50c5a482c6718b4d216637148039c51316e638cab09783241a276c3e087c72dd223ecc329b051ed63d9c4929108a41b36d4d4993cf1a221f7c3ee9740a67b6a44b0095f1139e3d1c4ed89d913a20a1487181570df666fcdd88c5b214a6e44acf8d4b1f42274c672933d084600e490697bb16c25fd4e068d7532de102cc5b89d71a6a432cc718993241641c4ab093b533f2406c1a6959919f64304bc193cf287659b47dd9cb90a02518cc6e9ad904e65bdcab2887d11021a1c33e88cf3236561ca00886d0bf6512c7eb872f2e7e249448f91091ece3d84a8897b2b52357c44e78f4713b627644e89bb13722567c6a594573522275c69a920b2c1e42ccdb98d7527ea2d3498f842319c672fcaf889cf1e8e276c4ec89d1352234d44eb920b1a96316cdc8959f2c1e4fd45a69c51316e638c99994a7263e108c671956133f253ccdb98d752166264c14290e30df66ec485294571f423c847f0894711f61e8473a921119f642d495d8dc524de26a443e888117a2519c9f399eb269210fc06894a2b97f36d46e28c5b397d4c7eaf889cf13b63d1c4ec9b912b3e2744d48960f27ea2d34db98d7513ae42cc9058d35050a438cdd88c5b1a96515c7d09419263e36d47468ce31b8a72fa9fac9d72e924304a9f8797287d4c7e62d95f1139e3d1c4ed89d937222744acf9a912c1e6dcc98f8b61381a62dcc719c11294e50646ba89d72166482c69a9bb1050a438c8528d4b28ae3e847f088fb27ea39d4c328cfb378e37145a68e8d1352245448999f919c65e545e89348a63f4c7c18f9792a6932f84e2898b731c630c45b093492e127214a1d966d1f764d649b0900f265e6f3cc889631300e3552746c157050a00e4c5c95991d1a406cb028ec332556dce4eb89db135a6dccb338ea2ac1f2764af889cf1e8e276c4e89a9113ae264ccdf9b912b3e3e8414289d3084600e41869071276a406cacc90c12c1e102c8659cb90a02518cc6e9ad904e64decab286870d1e19f4aa19587287e3f5c43592d8ac1f26b4b075a91b89e6a427a3cf4713b66e44af889cf13b2567cdda86f5135e6c8c4e6843f377a1f1cd849a3929e6275ccdd8993379a649cca699511f3a2744490862d392a6fcc4369145345a5f443af9448b77b5804dc8828513a6725c21180390a026eec4eb98dd1142264cdde5bb5b76a27444ec89db3722567c7a395350f821f1cb749b410f8635d43dd8cfb2be2273c8528c5b1a962f84dd896b3337e055ccb789d71a6a264c9059851382637148a090b3394a26a4a229c611b6a3ff46719007268e6a4c9e7978331c662dcdc38bd12ac572967a387c713b2275caf88d4b13b66e44acf90b30f825ba44c9944b27ca61448a08dc5241634d43e18d750f7633ec5f089cf2cce6c1492b97811b6a4ef4a5b9ca52c0e2d34a3c991f26667144c5b94a731c64d1cd499c85279e718cbc19327309a338addadbb513996c8ee4589db3722567c4d795f1139e1bd4b009ab113a25b643e087c7364629fc3e19b912486634cd089601050a107ca159a3934ae0e6cab78fd32c0a00b4a6e94cd29d24ddcacc835b06960edc1d683bb2bfe4a34c978f91277a4e5490b5b23b646275ab6cc9db2be2273cd588781050a274ce5c96d9084600e428098e5317256649038e8d2c0a55d299edcb9263e27427fec7e11ff971867a389d913ae57c46a589db3722567c859899330a245046e28c31241634d43e18d750f7633ec5f093f50f422d347fe933338a2338cc5b94a717a2638c9a3932933f26204e30933d292e4b8aa22c9d7288a616a7fec9d7050a108c01c87e51ff954d64e889d308463d1cb009b9113b200e4bfa840b21966eeca0c89db2b3e0a14af889cf2d6666fc0ab996f13ae264c8389cb90a025814a3198dd35b23a34b7b9534afeb274c4ed87d70faa5ba4bfa959d13ad3d1e7a389d0a04f1404e2e4f4793b2276c7a39c4f13ae264c69a902719c66e4414295f117c2273cacf920b30a230c4e0990db1aea726c37a89af391659d4b3c96671b6a37149de93e5342242ccb03973129ae352c96f8b6337e6710ce0691453192682cc5b9467268242d48918bd133ae531cab09a9324763fe45a691892f795cc648289d7132657c44e789cd0f02530cb46973127ba5dc4d5f5c9ba1b635d44ed8f47389e6e44acf95f1204e338cdd89c9b1b6a63f46a58be113ae316c4ed899330a2482c69a89cf139a2d84e069c13200e62dcc719561228237148599a93247e48ec9e7978317a233ecceb860111d64164e3188170f4a61ea96fc90513ae264caf889cf29865cc49ee9047357f66ec01d952d29e641c2b98c9050dea5a34a01985eb97f2f84e09900738a262dcc7195613526) (ReplayFast.packedGroup 6 0x165c2c795f1139e2214bda918b1f2e07947eb85fb2502566403c80910d0e19f4062945d28023a848e29032af6b0a144e98423007241c4e4b8f470b3a276c186850131ba4decba0899335b24ed44e885970b1e1694af889cf324a5ed4bcb81dd10ca21b481893912b321a1c33e90c4a503274c01c8423061a4ed428089d1050a165c2c797e52722048c2b998c5030d4e464e8901b026256441309390a063274c01c8423061a4ed41ba850123ea72e44e8828531de0a84ba3903120664a04d3c97e500f20312e45d64923b55eee4e895f1139e275414289d3084642e401c90711e8e16744ed89932f7633942d085a513b220ece458f470b3a276c85c89d9107627444ea85a52be2273cccf8fe71f2e462cc5f599fabe2273c7a385a50b3a27644ed90b9107627444ea8957333e316c1348265361e6274de69927205e462accfd5f1139e3d1c2d2859d0b422764ccf8db513b642944ea8601217220ecb338bd113a2255c14289d3084600e483889932f763394da089d12be2273c7a385a50b3a16844ec999f31a672e46da89d511d6276c8528601217220ecb33920b1a962f44ab1895713a600e4bdd842319ca2f8439893ad2f1a452c8ed8f95304a3e144b58f8d0f4a520ca42987b0efe6e1cc5b98e32ac24cac4e982dd37ee559cbef532b9a6a67e499599b332761a8c6ba8f3b2c42499ada0d261368249649de922331a6274c2809cb913aa00e421182dd2bc672dc81491212fbe518c7c6902d2872460a911d2230542462c7cb81e5205e5e348a59665216a6d7c3bf92c11f123dfa911cd3513b6273c4ec90a51076482c6a58cf917c22d84e0699d7316e638cab0978333f272a4995943b17ea2fdca2b947926aa488c39090492ba6413ccd25c8b939a2d8c1509c8b381a62dc2808e7d25fa34d46ba99b318b609ac0938188a317274c2809cb900720a142118f470b3a276c8c597472c0a481c7ca9b3336ed4cae67c9563370e62dcc71978313b2482c6a589d513b62d84ceb9c633952525ca1d93552ba659b47f78d751aaa4cac5a69cb2b367276c4ec883b2416352c6da89d119f22754c7195612f0667e498b95d32cda50ec9e79cad394e66cc0e791312eae492cb28888327ca3f4273edcb92bc654ea97ec9d512ae274c01c842307fa10143e692fd365e49cc9039ad91cfa5e1ccbb8f90a75b1cbc3988fd723b542e64eb9c9713b2274c85c89cd13ae0a144ea95f11e8e16742d085a5139e722c9d6553b9eaa5d1ae45c9db391623ecd8281dd0e5e1cc44e8953b319d68ee2b499b32ebd3c7ecfc93cf1e3d4356a4b90d534764c5ce538ead2ba542e64ec89d7392e275c4e98039050a108c7a385a10b3a1694af889cf13aa255cccf9b2f0a020b74bef9cb707fe462c7cb807f1fce42e40628f7522425f9accfc9d513b623ecd82872f0e623f9c8ed503b93ae411c7c9952d1f4640ec8e75a0ba24655ea7a3c9d1050a3d1cd0583a7075258140f382790546667c4e69051073a275c4ec92712be2273c8ce86f5372215e4d799767325a117c75397472ed600b4a66942123da521c7e1911f2a26519cd56835b24724bb4c7b9c0ea5db273c39293d2b5e70a147a39a0b074e0ea4b0281e704f20a8cccf89cd20a24674dc895f1139e64b4d7992ed35623a6aa5cd78127b9682e4e895711e8d3a6e4e98e9b2fc949c6af889cf1e8e6e448ce878113a247140f3992d139a63bc142927102ae412c21f9c4337e66bcc2bc924308be682c7c894b90a1a666404a999f1d4e663a8cecf4703b646747a38285217649428cec9d9233a438cc1d89d0a1c727647a39b912be2273c4eb90e313a146764e889d937223d1c142919d2be2273c0f3995d337e6ec413993ed139a0a8c87189d71326567cdd38f9d1dca52a4a0c559fabe2273cdc88f4721c6275c4c9828503ce09cc15193ed2b3e46744e9842300720c34838992d39726d2c9da85012a126bc41b89c2931ba6b642a594b928723e44442847b20fd60ee7d08f47050a4674dc895f1139e079ccae99bf3762438c13993ed139a0a8cc1d9b812be2273c7a381e727de264cdc88285135a22dc772996d006619cc337943f1fae117c78a9469244e5504abc946720e256e4d565b81b7025062c1ddcb92fca50e4d785b81883264b4a549b812b72152cc1d92132bb27312a54c419325a079c2bc845f2b7252a49099099097e50e417597469dcb079c9f7959f135a2394c3086730cde3f5c2bc9b8108be489ca33909928723a9c7729746a1c7567ccca89ad21c61f0c9b350e3b32a0a14871995d03ce57944e94f47abe2273c7a394571f423c644ed9b9117c227646a5959f35222d8ce06900536461cb44d79c8b13a236d46e29bf3388668448598fb7356e5f94d1c89d71a6a264cde699272cce62dc48297d11ffa1eec3e187c72f02338c67d8d75392a4d049a39a9310da4f3cb5d9783169a6884a6357d193b26c8ce458f471f426a44dc895f1139e2744df99c431f22276cacf872d3472275cca69b9728ce45144d79bcd2fa2649c48289a316c670345f098b71862599c69a97e51e326adc7db90b3342227341508dc51b6a6d0437a900529ae352ca2b90b517a2250c4a499d7298e4cfcc7a9b911e8e3e844ec9b2339166a444e89bf32fca710c4e69933377563d6671956131ea273cae4969511ae414cc8d877b25b963d66ba9a93279e))))) (q (q (q (ReplayFast.packedGroup 6 0x275ca5a937734922734016953b13a169269bb97bb13ae52d40169a4916c254ec4e85a49abe2273cd2489d91e8e1674e2e8d7526ee00e4671802d2f76275c2d285a121726c14a5a8db51a96273c37889db0df2427437a8c5b17a229bc4e890052e8e33ec7cb87bb1f9e3f5cb9c930eb4934ddc01697bb13ae52d4d24953b13a169265b09c5d26ee00e4671802d00660a1401d97bb13ae57c44e78f470b4a16742d090b9296a107c4ed858f13a2634cba3946320523e5c03f95173492316cd588905120e52e2d58cf470b3a276caf889cf0b4a16842c790b92f76275c20f937700760a14019803919c671744ec802d296a2744ba3946331a640a403f95173492316cd58872d366257d4a945a499aea276c4e789d9360a36d46a59a49296e489c4ab8cfb17a24012d24c9cf13b26c144e889d737ee3e5c6ba8db51a96276cd248ee736024ef448289072f024f74e3a8cfb17a24012d80c9cf13b26c146da8d4b244e255c67d8bd1200971d68a28957210671d4d80908f355a15740b9850d37e1717685c89d91e8e16744ed910b26ee100c0168033050a5eec4eb94b513a25d1ca3185692bea54a29bbd7bb13ae52d49bb8f470b1e165cbdd95f1139e16942ce85a121722764d829c5d0df60a148138ce30df2276c378909d0dea316c5e88a6f13ae52d46da8d4b200e35d4e5590c1296e5e04c75917713a25ce467d90052c4a2d82e55c9d7083e44ba9bbc9cd31de54ec4e85625b1de54ea802cbe1139e7034ceb9004a04f275c1869026a00f3d1c2ce89db13b2275c85c841f221644bae2ed7bb13ae52d4e2e89cd31de54ec4e85005a00a401c69b962513ad71767a3859d13b657c44e789d7083e717462d9ab1225d7176bdd89d7296a7174c77953b13a17176e2e8ce31a6e275caf889cf1e8e16942ce85a121722764d828db51a96276c5f08b61381a401480393771aea2f44ceb9cab296e489c4ab8cfb2c496cd6b469b34ac4b62dcc7195612f06589486a9ca9262e718cae99acd359650dae55c9d7083e44ba86ad78321663714a4b90d5395643729bbc2852f76275caf889cf1e8e16942ce85a1217252d420f89db08060ff4202910b26ee4a6cacc906300fe581473f93d31efa4c1c891818936ee564408e82db05d259747c1922713a24f94a338957213249ac2429a70a60f276c7be93072cba634c4e84f7d8e623df286ad7831a6e42cc6e29c8521a97176bdd89d72be2273c7a385a50b3a168485c89d9360a52d42cb858f05ba0c34142850138ba055c0ad9605205215a4d425b0593b639d4d8287c70f825ba2bddcf470b3a276cbdd96a30b4257c44e790b913aa16944ab91bb1b6a1eec8fe8cf913b2352c41d948d109221344278d371aea63ac7e7930f2c063c34bdf8f7521063e94d6387f10fde4014bcd98bf00666adcaae89db1f4a62daaaed341268e67e498b95d32cda50ec8c898e318b6557482d58bfabe23d1c2ce89db0b42273c85c89d513b25eec41d89d70b4a21343dd884f2c06255c7e79083317e27347aa94e2b17f107c7a3859d13b657c44e790b9296e44bae45dc63359a6b2c2b49aa2af773d1c2d2859d2f76599c4ed899313a257c44e790b913aa255c3dd89d91a966744e4586f91f9e5ba4c5f9259392a57c44e789d136be107c85c89d523fa33e47a3859d13b61684af889cf17a2558c37a8c5b1f4a529c9a38be1316e638c9de99d1186227442d28957237642cc1428db51b8a165c2c798f9296e35d45a69329253200e4671978321ba525cb84938326756d7e9c189ccb92b7254daf860127062732e45c9d521725eec7a3859d13b62764ce8920b1a961694b3389932be22f84e098c3113a216844e7828512ae46ec6da8bd10f7633e42cb858f391642d47d28943129262dc81689cd16c6535ca3795f11e8e16744ed85a1139e42e44ea97bb13b21eec4ab90b5205a27342d291bb21063dd4c5c8033347562e685c89d52be23d1c2ce89db0b42273c4ec85a52f761eec4ab90b5205a27348418f5529c551be69a985128de418c31c862d31722d34c758ce320025efc2ff93412ac2464440c87e9304e67e43f5943b30f643bcd22935526323fe462d95d3292e58747f75299a5364a641e683cb2bfe64bab0ed61d1aa951be4ea87bb13b6255c85a952d28de5efc9d690af24b13d5685c89d52be2273c7a385a50b4216744ed89d11eaa255c8dd90832c0a0b54ba2502d9292250c4c989d50f76273c4ab8601214a23ac81691852152206c3f4940f285a609cdd6877f23a95eeebdd95f1139e2744c1c89d52be2273c94089d713a2634c016902913b23f9c7cb8f8d05aa4e5ac1cd38313994a06af889cf13a24a044ea95f1139e27644eb8f470b3a276c7f390c130714a069c189ccaf7757c44e78f470b4a16842ce89db217227444eb89d512ae46ec3dd8f752106634c4ec97bb006600b4814928113aa276c4ab92272376420c3dd8f75296e416a940da3b13995eee4ea90b91e8e16744ed85a12be2273c2d28957237627444eb89d9244e420cbdd89cd1eaa4a0416a9744a5035814a7157bb9e8e16744ed95f1139e42e44eb94b7307142e67a3859d13b642e4bdd9c9790762762bddc9d12f763d1ce4b89cd37e663bce5c94632501725ebdd90b913b20a144e98423007241c4e4b8f470b3a276c186850131ba4decba093b506e60dd44c99ad913a2) (q (ReplayFast.packedGroup 6 0x109c96a4efd9dfa2742965c9d32f760a04bf997f1344a056ce5c8f8c9dfb3bf42ce9570b247275cc918fb711063d4c965856d34a93bf61d383a92c0a1674c3189d0a5731a2495c4eb79d6e3bc477e89e4b4170a04d055b1593a243e46188c1b38224d5cdb79b14afc71d8c78796c0a62354e49884eab9d565f8a736d7bb20d17076a489c1ca6c30a04b0297f0abe7399c4ea901b006a108caf99080b62b3ffcd8a535d9a6a3c7ac88d91126ba4d84736900eabe300cc0dc9b94ab6b5eec0eb95b4afdf075cbf7552baa564e329cdc28d224669cc9cd4f47935e4e3285cd789282e5eec60d5653851a00ccb2994feb0bb224c44a987ab3f7107c9695c4bb89667eaab4c9d7083e55a2b89c03303964f4a855c25f2de939ee1748fd8afb37214bec93ceb7d30ab4df4541d939e1bd4a0e834d1cf649ca93dd9f924f5403e80785a5215556be14c95aeb127624cb89985d31215eeebdd90b91e8e16744ed85a10b4a57c45f089cf13b2352cd828db526ee264c41d920b2cce27446189c13218227345b19bf3388670348a298b72c4a34d4c288bd131de6324ceb9881298e4cfca6b88cb0c72556c8c4974925821e5ca1d89cd087e16744e885a513b620ecb338403080a65c4c30886510ce6054bee97a5277a5ba47e794af2eba5d1c8f6920927d550ee6ba943b2e12316c37a9bcd329a649caab886d2f7a6914a089123129e3b8aa1dc2852d1267e498b95d32cda50ece42923b19f6338c01c830d0a021fccca1908520361becac854d793b23d1c2ce93772be22f848608b63381a62dce0997bb13a26fcc85c89db1076264cb129851139e63245e899d7298e4cfc1428d35139a535ce218c310b4a599c90585a1360a36d46a58b4d1ff25a24cfc93552636316c37a826b0e5a6f34ca6992729122414b0390991f22519ca2698ef0b3a276c41d85a508061014ae4998f30c25d1c4329a291cc551366ba93172ba659b4a1d9c85247633ec671908306b20d4401c944d32854d56b128d351a9627649bb920b1e8e1674af88be121822d8ce0698b738265eec4e89bf32172276c41d899330a2273cc648bd133ae531c99f968933f22734c778285324616942d09b051b6a45b49e7943b26aa574cb368fef1aea35543e1840307ea6244b89989319c633ec01c930312ae41c4ba393791f2e1fcc9875625a1825eec4e889cd296a5892860c9d91e8e16749bb89db1076264c85c85a52be22f844e7828521822d347ee9c5130a26dcc62d933339b62f449949c633596515ca3c903b30b5736edb98c5b266657c44e78f470b4a167485c89d926ee43045a69c5118622f845e8932939b56dce7a3859d13b657c44e78be10b4a168485c89d91a964ddc85290c1169a3f74e28883b36e635d4b248905277a264cc28828513a2599cbdd86f504d609a4132872d29866f343c0985f2d825224bc093dd0bf65f3cb0392df00761db43b98f211ec64f4caf59467129e3d94a969b9721264b9c81e88dd23324922999d5f1139e2f847a385a50b3a168485c89d91a964ddc4ed90a521822d347ee9c5110766dcc6ba9649277a62dc4c998511a6a4ccc142920b360a36d4bdd85970b1e529cc71968933f24c5cae9966d2876721491d8cfb19c672842118039061a1404c728bd122da56648389ad92bfe632443f98bb34c62d82c5dc501186227445f098bb26355926c5b89db1076264cc288d352666599c9059b051b6a5924c93973f2f02316c4d08bd122ee580ca5398e32652252467d9bc733f24c5cae9966d28767214e319457288943064ed883b2cce264c860953f296e4dfc7c7973f1ee221a4d1b4fddaf7657c44e78f470b4a16742d090b913b26c14a5a841f050a4ddc4e889db1076599c2cb858f17c22d34e288fdd277a241494c803b005a54ecba38b611f2e6fdcbc093dd18b6518ce458bd133ad518e7a3858f0b2e57c44e785a50b3a168485c89d9360a107c9bb82851fba4ef494c89d12f7652d4016974737ee00cca3193e52c0e15a4d51546393b23d1c2ce93772be22f845a69c51316e16944ed883b2cce42e44e785a1360a2744bdd94b50b1e165c20f82851fba4ef494c802d2e8e3e5cbc0890500764f7462d98e30072338cb5a9c1326825584c69902928c66e1483e8fcf37ee54ec5b08ea31aea00cc61890b31b6a352c6e2902519f65f644759af938ea43745e8948330f6640cb0d502593b23d1c2ce93772be22d34e2898b70b4a276c41d96672172273c2d09b0513a25eeca5a858f0b2e107c1428fdd277a4a6401697471f2e5e04482803b27ba316cc71803919c65ad4e0993412ac200ccdfb91451d4635d48598db51a963714a4b902521ba4c3cc919467110643ccd564fdd93b23d1c2ce93772be22f845a69c51316e5eec4e785a50b4242e4d8294b5382630c44e889db1076599c2cb858f2c92649cbc08c5b17a245dce3398e31fba4ca4b018cfb378e4cec4ec8f470b3a276c9bb883b0b4a5cfc85c992513b620ecb338993116e3a8ca34879710d21cec431533b9aea4cec20f8285064a00b40ad94e129d24a64a6f9b7707960f14527840f05d2602a99dd53b26765c24beb9024ac076744b015025af7657c44e78f470b4a16742d090b913b26c14a5a841f26ee2744c69828513b620ec4c990b31b6a352c6e29747204a6fdc01c8ce3292e437468899230fd61fa4a075377af76) (ReplayFast.packedGroup 6 0x3bbcb1a80830a9e3ba40625591ab22098c89a52c7a592276477e89cd0c8639842ce90693782274cbd08423258e076c9f7937732aa419cddb8f191e3617d48b292a329fe5b44a0087690ce245ac8cf921f384e2752ddbd06913a2167496381db27de65548339bb72b1e27648349bc113a6108c2ce98132192563ccaa8efd139a276496486412d223e4c3cf90471cc2274483482810b3a263cbb09af6a19327442ce90c8b76f2754ddb90c8ad234b2483e99b53782274c83481db0b3a4fbc8338efd139a5a444ea830d1f4241a4de081db0b3a4fbc4ec906705023bf44e6967d2c8619c42fd92c31f6a1a1474d5643acfa276477e89cd2592190ccaa9067258e590c4db97c0acfb4b244ec8efd139a190c4e8859d32aa419cbe0967d355e4322be0dbc113a641a473084230b3a102cbe083a72bbe0d2c9da55df9cb6581473089d13782274caef9c93335d52f6b00830d29794b26730859d1dfa273483489d93782274cbd0842320ce0a04964912322e60c64a91815b01066b5a8b9d95525922a2c4a289413782274c72d90671dfa16744e6906913b25e848b9903513a2108c9bb958f03b65fb49cf968f335e70bc7c6904d33b26d447cd8675136e42948539a6d34d64dec9278f6f2f5d4b26de089d31dfa16744e6906913b25e8473093772b1e4b24bdb958f13b24b2443f89d13782274c72d90671dfa16744e690692f4245cc730842303b64fbc9bb82811cbe0c64a9193c7010642844ea9c2729c15edebdb8e5b273e27442ce8efd139a41a4de089d320ce19d4cd79c30af6f4924bdb89d3061a2734bd084232996493c82393e11f42020c80d93b4b84f6f044e98efd20d2274421192c703b616749f7995520ce27343b4866d22d66acce1354e1a49247b4a7052c993a215e4de089d31cb6419c77e859d139a41a44ec97a122e640d47308423258e076c9f7937732aa563c14092c92ce6397c9e390bf27de274c18c99e9139a108ca91808920c644ec34394ff0d823e04041917305024a4c33a87690cda102cb21916b283a3dcc8dc893b0fb625544a79363356a72747f55293a49247b49498263226a406ca9050bf93aa42fc8505673b782274c72d90671dfa16744e6906913b25e848b99035259255e44e88e6132aa563c14097ed273e5a3cd7b937b335e59cacf4d9e923da5382a91c42305022734a9193e10cbe4312850c9cd12ae1804850924529fe1af4c985673b85e59ca730dbc120d200e44e94e5b93a2167477e89cd20d22764de089d32f42108c9bb90671cb6398403e83a9228670bc826907d0cea493c01c93e185024f8494d503593b2563c834859d075620dc81a97c11f32547ade0c9d11dfa27348339955378223f447f96c120d25eec0ed93bd0b3a23ecc2a9c052b1e2764bb3937705024f5cb4795e920aa66bca128553074e0ea4825946524865814a668f95005a5374bb59051321e47b48b592132802190ccca924d391e49248a9929d219623ac0828e7b1f216f062ce90692b1e419c96381db27de6554de089d5380a251c92891272c166accd3299c7131e5af409389d127ca53f2ce3d9c713a153f683497bb03b60a04a7e859d0aae117cab89099341a68941d396c7327d49462ce90692b1e276483392c71dfa2734bb381db27de6554de089d5135e49441d383a92c0a6334192802d2ed6167483497bb2d26076c9729ad3325a538c27c8eb6b19b419c4d7925107520e9cb02904b273e63344e85c05ab1e70141d59250a99b66bcb0299d928ca5332ccac9d92b1e20f42ce906920ce3bf44e69767332a190c7cb995526ee3d044e8921d1fb60e9ccd7960528ca3e34a6691153351604e1d5883728315e862119906b2ab65544ea90692f760a040ed8557024e57e4ac789d920ce3bf44e692cb2ece5e84c969a250b3a6834b4989d1054661cc107981328ca5dacc8784f9368655ecb2599e4b41b167483497bb03b6155cd12960502ae056c2359a0d23e5655683497bb03b6155cd128efd139a1674caa89cf26ee4fbcb328fc330265c4cb02815b08d647cc2bc89d0ae274b1c83497bb03b61674caa89cf27de3bf44e693772ff6255c4ec88eb0aae4b2c3dd82812f42419cb49971313a250c4b1a82131f464344ad093bd2d1a4222caad95513a1612e4e789d512ae2734475984b2ff9641e47599072229419e8339069074e16740ed83a935e1419e83497bb03b61674833845f28e26b4c10989d0aa675eecd129604a55300e49d29604aad3273c4ea89572ff9563e83497bb03b60a044eb839d0ab6107c044958f2ad24aa4b158ed71f2254ccb5289d8aa6700cc06256a5a0d25eec4eb839d2ad25a9424490692f760a044eb958f03b6156c1ce841f01124aa4b1595691dae3e4408381092a663bdc77e859d2bda3bec4eb90692f76076c2ce93f7073a3bf44e6841f0502563c2ad8089255258acab48ed71f22524c8859a9513a53beecca840d1df64da42258ff337a615e412a52c78b3a4b1c4ea832329d94b1e83492c7074e0ea4a9e976d1dfa27342329629139e1804b5b81db12ae1bd488f8fc3255e5392a06c9cd11d6670ca06908aa58f11942ab81db0b3a4b1c4e85629a0d25a1c4e856b7a0d2076c1408efd139a16748e293772d6e273aaedd7bb0112107c14095db018a3a1cb145377a38a1e048335b05846e274277ecefd20d1403e2ce855334ab))) (q (ReplayFast.packedGroup 6 0x477cdff50efa0d20a04bf851b1822246c412c4ecbb5b626b483389daad5b26b44ed5adba0d26b6c4ec53fdaf76545c92d856d2b656e6690a82010ada077492c5adba922273cd6d81272f766e6413f93fd2d5a3b2c9fe906713b66e6441d9491139e51e4a2b90472f7609fc53b90ef27fa6e6446596ad04fe424c0418ea125a5424e9fe9b9911922fdc5fa9491139e1c9c390906713b6230c849883b36c65f7ca4889cf28f2565c7d19b0531be3b645fb8bf5240a4ff4dcc88c90e4e1c8483389db1186424cb569b571076515c8239adb2f7609fcce581cd120a241c85289db14ee20ecbdd827f239e4ef446596ad024e15b44c284a1234227440c184ff1f5e48b4b7c51cfb7da54b4d7b9773239e05bcad980f31ce6618a852c9cd214a46844c29bd92a5a4964cef8ec535825e0448e93dd26ca3d12c6fd3fd373223245fb8bf52922273c393872120ce276c461909314ee232cb56883b28f2515c8239adb36c66b34c6f80832ee607dc4c291a112aa497c4e692c1244e4ef4c9a58df93b620ec09397bb04fe4b4c94d8ea1030605bcc6f856d20be45d4ad958dfa4b64ef474057dfa4b626148d0895524be489c96089cca1df43bcbb9856d31362742765c9d300725fc476590ef2fbe3a8406257df93a61404d658bf52b2e575c16c96012fbe290476a89d538d7255ce354ecb93a6140401c812735962fd4041807d2b2e575c16c8ecb1daa5f7a877dbed24294b069c189d0a7fb6d5c83389db373220eca4889cf28f2515c8239adb024e6d8cbdd827f27fa6fb496090ef20c64decad992150abe1594c6f91df0f3a1e5c7c9988b0c4e3f3c98784c536c652444e7827f244e27444ab89d505d2490c8c39bc308324a3477392d2b1bf419c4ed9b9910764ff4df697bb2922273c13f947928ae411cdab92c120c64854877937b13a600e428097f30846637c06286351d426322987c4c5277a241c24f978122464c3c842946713aa6e5c4e853fd8ada4b2c2b69adb024e5eec13f93fd31ce1404df395852bf2565a9fec56d35b6049c9fe95552922273c83389db373215b4dab947928ae411cbdd937b231a418ca8b95b2aaab126c5278498a597049c13f89d331ce4b2ce5c945ea7fb15b4dab9491139e51e4dcc9457208e419c4ed97bb27fa4dec8c690632a2e56ca9fed491139e419c4ed9b990ada6d5c41d9adb36c65eec13f93fd0f762754a4889cf35b613fc5fa817120ce276cdcc898b130a15b409397bb04fe6b34a8b9a25262a57e44e88235228e55549218f8d230e63bc7d389cd214a6da29fed12317ea060c093945728f26b348bb93bd325e45142628f9f01065604c4593fd253a1a2490d5b57af76545ca4f5adbb5b66d5c83389db373252444e78bf717ea1c84393965f27ae2324461909313b14f5edcc9b572d5a4f5cb009acb17ea274c01c916913a2545cbdd9798a2d31404aeb5b57b6c6419c4ed9491139e6d5c4ea89572376274c280906736c66d5c4e89491139e276c4ea89572376274c01c93d722d25804a8b97bb35962fd4bcc95d6b5b7419c4ed9b9910762762dabd06713b66e6477590673732276ca8b898f2f7652444e78bf717ea2744dab87a1024e6b6c902949f1ea56d5edcc906713a24f5cb0089db11f6545c4c797bb2922273c4e9803908466d5c4e98bf717ea39bc1b89275240a66b4c375b57af32565a9ebd06737326d8c4ed88fb2a2e263cbdd9491139e09fcd668e7522ee274c2839a7308464f5cdab9a65392e481c83389db2922273cdb18e7513a6108c47d9177128a69cc2839b9904fe2fdc5fa87210e4e6b2cd329c9738fe597c462909313b1481e9bd92072a0240244e853d793b639d44e989d512ae635c37d97f09e1f3dd4a3f5b63a0ce16844ed9b6334222754a4889cf02ba515ca3c8f0f30c627349eb860137aa1d8c399873537663fc44ec89cd13aa23acd745bb3a922273cd0889d536c62734300815d27ae274cdd980390846565c04193e128022762c31d86313a13c3e0ae827f1e1e6f94bf79b6302ba09fc13c91c52922273cd0889d512ae45240ae97bb28ae51e4d6689d913a2618cdfa89cd0c02687ca064f0fafe2274ad0fc56d343d6f96bf789db36c668444ea9491139e0574dcc8bf717ea1c84393945728f26f94787898f24ae27444819863139a4f5cc7c860137aa5f8c7a489d9139a1e844c797bb04fe411c4d089a328024c4cbb991a127c2483c0be9b9a9e9327540ae89d130c6273430089d9208e23ac9898f490812580483957ef93b66e6441d89d8b6c7073c4e856d3ada63b5cdb1514981125eec13f91490ad25fbcb8e94e4b733275c83480892f7609fcd4f89d0a4eb274c93a82d706e26e62a8bc1cf13a15a8e41d96a32a2d4e5e2909b96aa2f275c04485692a2e4e5cb1598d89dfb21244ed53d7a38a1e041365067a0d2419c4e793d713a1707660d9c1ca0cf2764833906903b60a0477e89cd0b3a4ddcde089d308465e844e88e61259241f432086430af266d496391232b2252f4903900f0ab6576a807d0692f760a040ed90671cc227442bc92c7224656448079bc113a6108c2ce9273240e5a4cde092c72246398483489d30846481c9399955259241f4cda89d10af2396c2ce8efd139a2764bd081db27de4ddc833958f04c6055c0ad9133273e70c41bb91d32d1e42c2b49d69320a262f415192212bae) (q (ReplayFast.packedGroup 6 0x274c1b88f2c9e0b3c147818f069d833b048345b6d8a266db2b19d633139562c6c3498b0b123624483452a9a552272ab29d653139552561409494a91315e4a4489dab3f767ec4e557978af25e5c4ed56698af259a27ebc281018969562c79a54ab5f0a04ad75be98afa6fa2c4dd869313555ee140957aafff5ab4bff5b3f83b24a82bddd7bb20d1624ec4992f0b7eb61a4dfa5873b0d261ca9e8d7bb20d14476c348c1b330564ae8348501325600e488e9701203567bea9c9baf33dd6246b0b9aac9ebf14047af55f39cd257cac34d7bb20d17076bdd9068a923276c4e88b61382239b460d935717c67064a9c900d17a2675ca489c81383a4cfc4e697c71cda0a348fe81272fe265d467189d71a6a5584c348d75312239b4093997513ae61a46ba8d352f8e0a34bf88ce327a226bc8fe9067039e5a1c3b09b3f1cda5f1c14697f119c64f4487c86ff135e524460d807d1fae30c4c4c9985292e33e4a1995170ec260d48e49314b67f4e34d9f9153201236d48535b3faa2e1d84d9f5891b12239b409399751a6a275c87c89af2f8e52441468c1b2d0e1d8491d998518626262a3ed47d13b53d1e7a389daaa5754ac4ed5b35b66a276a793cf2713b55c0eb8189daa83f507c4ed5b55b6aa276a869d0d313b55ae6b5c89daa3b347644ed5389a712276addcdbb913b544fe89f89dab6cf6d9c4ed5b4fb69e276ad36da6d13b539d673a89daa63b4c744ed5a31b462276a8ddd1bb13b56746ce889da9ebf3d7c4ed5831b062276ac75d8eb13b55b8eb7189da9fab3f544ed5837b06e276ab4ad69513b55a36b4689daaa3354644ed5551aaa2276aaa0d54113b551a6a3489daa20b44144ed59cf920a276a9a6c96513b544ae39a89dab5f321044ed53dd91f6276ac01c90713b55c3639989dab8976244c4451d78f76255c4e584230dea489c8428f752a4e448c3fd87f30fee0a3401c91d7024e061c4eb906713b6241c48289d91076712c4ec89d712ae1bd4b86980327ba23ac3219af92255712e4e6970134c2712c2b6911ab11362244ec56b5a0d25eec0ec9a24a28f0b3c8a3523ba0ce4e346da97f119c648ecb5a934d339e4c5cb3695d2a14f4ef47fad39719f227646a597831fea3c7a7ebd063120a5a347eb90a727e62762760d117325e3b047669255291d575eaeb8186a7334e64dca58899a96482cc445a77806669dadb6d06928ce568cb72922736d958ce2119632addb5bb47338e6b22e14ede9db97b1a0d21becbf85bf9a0d20a34dfc53cbadf248527b1d7bb20d1585ebdd9bf5228943be85389daa88f1314aff9632b193632483499c113a16ea6bdd9ba9340d6326d0898c9139a511c877864313b143bece689cf319227343c0867513aa43bcb0b90ef31922734ce689cf13aa18043c08f630dde4f2cbd89a5d13b1585e3e689cd13aa1804473961725ae3ddcd8d50efb39a273c4ab89d4b77f049c1469bbf22626e62dbcc23301066e62783cf091e0e6de2c07d80f2289511ec6499cd139e511cd0889d4ade30774b7858c9adae2742805c12732e967364e8968720d14d7603e90089d073a0c74380c4a8fb20ec4ec5bebb7d651f49ae50b997a2505c85c99cd20155dbe5f0976f139d6b6e83389db20d26b6c2d289af319243bc1cd839f2c0a5acc4e850efb5b6169483490ef13a652444e794572a3656d4c6489d9083e51e4a039419219627544ab9b8eb19343bc83497bb20ce276cd6d89ab135252444e795b53192020cc3d89d305022fd44eb879d238605bc0b69af713a6275c3ce89ab13522fdc5fa87210e4e15b44b089852b026da48d0929d105a4ae4b6f5af7b5ee61747655af7b5ee20ec4ec51c3a0d2419c4ed9adb135e1694b5989d0ab6b56d44ec8bf52922273c83389db35b626bc83485a5238605bc140827317ee1c844d498010ad2275c39389ab245615942af856d1f3e672c0e6945728f243bc4e997bb35966b34b5191df2a5a418c7a78f51242a4a6c94e841936fa279412a82a9236156d60e789d0b0036b347cf9801024e419c4ed9adb135e56d483389db35b626bc7cf959720d2169416796a9337e2742adad5b520ce276cd6d89af20d21694cdf89d0ab6b451cb54d06935b61694b54945f2a65600683389db2922273c5fb8bf50e421c9cd6d98012b6a275c4d489ab2456275c4e8906713b643bc4e987a1024e41a414097bb039e080c7759772ab6b41a4ada96d335b641a483389db0b4a26bcdd889d0ada7546c83389db20d252444e790ef13a66b6c2d28a8f2da6056c37d996f38b15b4e83389db35b626bc83485a52d662742c00cf9f2b2e419c4ed906935b616944c7980113ae56d420f96d32052056c4d796b313a13b2e44b9b68aa37546c83389daaa3726b4d6d50ef93b241a4d6d85a520ce276c4d790ef03ae546a877dadb20ce276c4d7906908460a042d290ef1d96073c4e84ecbb5b63b2c83389db135e41a421182810b4a5a74a8e8273139e47149f780392c7a44bc0ad96012a3e0c34814921930960364a0350efa1de5804a4e951f061a547413989cf238a4fbc01c93a5309665944e850ef93ae43bc765906713b620ecd6d89af135626a4834842305025eec2d28bf717ea102cdf6951d04e6273c780947928ae1c84d88803902da05c4d6c8bf717ea07342d2856d130a598c1049b691f4e5be44e85ad9b5ee6b649bd906331ba) (ReplayFast.packedGroup 6 0x434e83390d2ad73419cb5c5389a0ce4e22ddcd06737716d9e8339b66b69f419cda75a6da0ce69b2cfed06733f9498683392609ceb419c73a531da0ce4c72d18d067346160c68339830b1d7419cc7556e3a0ce5b8a7ead0671fa95a568339694ad1b419cb465551a0ce5542a34d06728d14e36833938ca2f7419c8bd5105a0ce4412877d06721dd6bfe8339afea69b419c9a64efda0ce3bf2895d0672255596e833965ab5f3419cd7c53dda0ce4f72b38d0672ce1496e833925aae1b419cb865a73a24669cc9395c4bb896275a9dccc1b13a230c487c95b0a22344444e55c7793aa33ec4e98ce538ed664ecc98fb6ab370e04022843b21015706ae09130a737251c9cd5991b322276273bc6f51ced5726a939068afff5ffc83395c92b364ee473c89ceab37626483395c92b3626dcd7c89d10cea41a44e687632cea01f492e93e5115656cc4ea9c432b464264c7793c2a4f762644ec8d4b241649eabffd0672ffd4e6e834803922464e6cc469272afff6264acd87632ffd59d695b98992b926be4b3a92b7313241a4ae49af9306a5b244e855b3a0d26fd44e85991a4166642b64c127051a5b24ad94f2fb13243bc7a35893b1266222c91cd110fbe34443ee99229fff3ffc79797889cef39e44e75c4b9a6a712a73cce791cee39b4c4c90692a4e274c146812720ce51f4af899cd2b361f0cae487630eca24d4a8b983534165ad4afc9a76abe339b4c4c812720ce51f473c8e7720d257c4a9389d3051a35d4cc5826904ca1684a4f8d3513b24bfc7cb96b500fa15b44e89bf502726a84b0b90091f6e495c8348e6d2a4e338c60d8bd12ac64d5c8069b6f2682274487c8c3113a636d49de9aff272e33e49a38ff5362a3fb485c8b62a4af495c86b966935ea1d8c3ad99ff32ae489c4e6907d28ce724425b924905d259ea97fc9d91b8a39b4c4c920b1a9641a473c998b04d2527c69a85970b1e16841328d75024e419ca3e8e772be2053ca938ce313a60a348598db518362f44ab19357201a4bfc7ca9433005a55ecd0589d519f24f4c27c95fb23fa67440db90ef2a724d049a3927b232271bc73790b7277a6cac8e6987527ca551420c9b15364a07dc7eb8b6316c2032cc8c5b2b9cda41a41468127041256cc8318f9520ce6264834952713a650cc4ea99d121de049cabd84f9029e0a3401693d336564ef4d9a8ec1139a3bc4ac480493446433a85bd43313aa1eec85b893529b2716c4e85c6f9cda049c83495f1051a71bc9cc91cd2bf14bfe73c998b04ca09a47369899024e419ca3e8e7720d257c497f828d1f1a4f0cc049067292a600c7cd998b0b426264093947d1cf239dc83495f1029e549c4e9828d1cde13148a382cf05ce15b4740911722464f944e89259355a44aca33999aa92b62640938e791cee41a4af889d137ea6a84b0b9495228e0b9c2b69797222d6026e37980936f22742c04d069292a6a844e85a77a78669dacc5d98b13a139de83392b69cf36f144e850858dea4212d3bd069224651fcd3b9144abef274461895f6ab63505ccc25491a92254e4ad88f1e9d070a0474190811cf239dc7eb58eda1962394ae05491b75e67bc8fe9346ab93673cc0195c8b8b7716ca4855c9ab92566ad95c1513655626683489d730d2527c0e789d0af9727543e6895713b21804be55985b30a6b6cc4c5843b08624dabfbd7f705d26ab2c6bc93731ae3dd4c764f0f9e1e24daacdd0690502566cc0489d120d24b2c0939b8b13a241a4bbf89d5136e710cbdd997513ae65b44ec5b8ba2626e2c7b181dd27a25c3489589d72f3208248049af9116e3e442b690631f426a84aa089cf0dfe500c82489d8b7175dfc4ea906931922744dc592cb30123d8c4eb989b383a519c29089cf0dea4f6c891959b136e568c9de8a3f13b25d9c8558f912e2a6414deb4f63824e15a47b196cab13760244e891312efe27544db9af9383a073cc4d98e1294142ae8559798a94341a4d0390090ada020ca5052cba0d24b2cbbf89d513a60c34834842300724ed41b98375024e14040c3984f385a6d2ce0e959b30122744c648565090663fc0e789d0b1ff5e647c898ff037e7122acdd59b0f867074bbf89d520d22744c049b4b0502073cd03559ba0d21f0c3eb87d521de26dc453960130122744bbf89d50ada60d4acd93bd2c0e6fd4e295b8baefe63244e89809371627548348f2d13a600e41869b4b365e6ea44eb81dd2ffd6e2e9ee906913aa6e2c1468e6d250e273489f9a9f13b25d9c4eb4f2d850241a2c04d06905025dfc4ea82e913a241a44db89d930121bd44e78e6d0a424e5c7969be92016275ac04dc1d136e5dfc4ea9809277a6db44ec82e913a241a476a812737d2667276ac9d513a60c3428091f4b0135dfc4ea8e6f1ce241a4bf289d913a25dfc4ea9c1d136e6e5cdb699cf30064f74286851d28ce3bf426298c920d21f0c9ed912328fe049cbde98090ada159476a937b1dae275cbba95c72d2a3a8c43290cb139a6e64df796f8b7d31f0c4ea969532da432c4e69be9064a459adf4c46113aa4f0c8af807d2612689490a840308021594df49bc324d56676cba89d6b0130a140449869353d5dfe4ec977f0f9a26dc834828111c23bf4457937d301266744e99cb92fe200e494d9604aeff275c83485691cda5dfc4e8529b80fa4a6a781c15d2fe163fe83498ff13b557ceaf989ca9e5b)))) (q (q (ReplayFast.packedGroup 6 0x41a44e890d924a602c4b91500ba0d2402c4e853cba7962742b4acd752d5b5ab483489d12d2a63240e78281385609cc1fa8403080a3bf498089d89dfb41a44e898c9039e0a04e158273080a100c2cb83f51dfa5a54bed906913a2275490490cb13ae6be4c3481cf024e634c0ad9605278661f4a57998f26f63a0cae3856d224a63b44ec4e83a0d227440e7828130d23a0c8045209a0d227440e7807d24124a82e15c9d12d2a0a844e688e513b13bf683489d12d2a6324aa989cd11ca2762b4ad6951dfa41a44e9842327ba70acaeb9527243e273a77ec9d131923bf4b819bc5139d5a564e898c92d2a6f144e7569593a241a4b4a98c9039e0a049178401080a54349f789cd0cc219bc3399aff1cd6487c4e9522f93a241a4b4a98c91dfa48bc0e78281334e0ff41fc950d139a1984337867335fe45dcbe591231cd647d4e2959a7a0d2274477e969531926fd4bed89d735f248bcc3481cf0502669c1f884032a1a4fbcb4e9b7b139a0a8c330866f0ce66954d7f91771faa719cbe58127337e519cb29948908c24f0ca99807d0ada48548049669041e51facd3d06913a23bf4b4a98c9245e073c14099a72e76682c83489d131925a54cd3973b1dfa6fd4bed89d735f248bc0e7828128ce255c4ea924321fa19bc3399aff22ee61cc0939c672af663cca449503278639a413b50fda0d227444ab94673192273487e9552b417049cd0589d120d26324c34922f1dfa049cc3997db13ae6be40e78281277a600cce794d5139a63f4aa993092706517c1fa858f2aa25814c798fc52f7a4dd47875a0ba2ee3f54d0586f10df64e0c13b89cd29aa3e6c73497469cd72744834922f1dfa63240e793ef35fe3f54a33917722460a04a8689cd2f966dec151969d2fb6275cd7c9873024e66fcc7995029cd301f4c5858f3a0d20a04b2980330832109cc795503a0d22744dfa9869039e0a04a448461278654cc03e92a10ada4024b91966928ff0ba4a82548993a2451484c948928fd5cee83489d11dfa5f6c4eb9af9245e6324b9d86650cd22734d7f95530df63f54a33895721f9669e83489d30846575ad2ad0691dfa274ce159a550846228cbed89d735f248bccd3856d2a0641a44e982811cd239ace128e872c65540ea23906913a23bf44e99c2b37ea48bc8a298d728ce255c4ea95031ce2714aa23d06913a261a40e7828126f60b64a809008b34f274483489d337ea61a40e78281334e511caf989d120d261a40e799a713a60a0451d82d9384648a2af9d8d728ce255caf99502abaf274483489d337ea0a04c7381270a0200e4aeb53758ada4dec16795c7201143f683489d113aa056cdfa89cd21fa4c248a293c326ea5812b4ad06913a25f6c4eb9af9245e22bc45d98c92d2a4df4bd891c525f241a44e99cb925515ec683489d131923bf491797db13ae5a544e99c2b35f222bc45d937d05025ec44e99c2b20d227444e9830d36966fd477e922f228a714c8fa984328ce5fdabd8d7b12aa66984a93906913a26fd44ea914530d2073c14089cf276e255c9de94132aa2635cbb1937b1f22681c8048fa10ada5dcc82389d8af6341a4bed89d7245e5a544e9952720d20a044e797b12ad170ae83482812f6270aae29c9d120d2274c1869bf531ce714a77ed8c920d267044e857db93a241a414098690112073cbed522fa45e3bf44ec522f8f861f344ea922f0a3a274483489d3039e0a04bf897f3024e056cc3e525b824e61f2917c7cd245e1f0c4e9522fa0d227443eb922f35fe1f0c4ea960130d2073c140925b1e86108c8344f439e864ed403e91f5372e11f42408202a76b41a44e89869039e0a049da8f43006a4d72917d069084648bc4ea99ab24b741a44e8837306e20dd41bb9869039e0a04dfa9a07203615b42b2855f24b66df49f29134b35748bc3e196011f2e3d0c4ea5a73b4e641a27a1d06913a2073c140986937ea54849da93c3006a6e5cd039099291315b4b34522fa0d227549de922f084641a44e89bf513aa6e5c3e19601039e0a04c3493b5006a681cb0b90990ada288ca448f43114a66aa917c9d120d26fd4dcb9869039e0a041bb837506e6406cd039617312242640928565245e55e41a2834727ca15f48758ebf1d164362be4d3472ac25f247f657b39b6a5ecc2d295d29d575e0c78f587da0d261a414089d33972108c01c9a55061a3e34c3e93b4a8bf0aa42cb9404b1cf41a4c3481210502274ce5c97f331ce00e42808f8d28be061c03e8eaaa6c341a49b082d31ebd3c4e02593c2b4ab41a42b284fd34a93c5678a8f13339e476a788cf0d1e2263aa781d06905023c0ac91c7bb13aa352c4ec8d3532463c7adfcc15d37f13c9e4ab8f26aceb4ca4ad85cdf97c23fb4a0b9adb370e2f44ab151bda0d216848de52358a26117491a8131098e737ad6fc57335bd5ffea5a998d1f194b562b292d4b1936324bff5235a0d2457c8a9807d246a3e3293dd06724f53cbe8338f2eaa33419ca8c5491a0ce52427afd0671ebd46ee83391baa56f419c95b56ada0ce5ab2c01d0673005673e83399cea3b3419c8ec5837a0ce60da9fed06727f96fae8339beab733419cdcc5bbfa0ce6efac88d06732213d1e8338f46aa57419ca954f1fa0ce3c7a996d067265948fe833923eb66b419cd9a5a93a0ce6a4aae9d0672ba55ece83397b29e4f419c7935703a0ce5c0aa0fd067283d) (q (ReplayFast.packedGroup 6 0x276403e93c31f1a0bac99f9abb13a241a40778033270a418c2c785a530d2402cc3998992cb6255c8418187377263cc74495d9110a02dcc505abbb576566c28695d9342a5be4ad7533fa0d22744c6998ef1f1a0bac9e1924324b668449cd89cf27061694c348c1b266e402cdfa81cf051a585cc489467244e4f74db68db531c64cfcbc883ef1d8664acc6b8ce30f766f1abc8d6ad20d22744c6998ef1f1a0bac9e198910a1a6fd4c3981272f22663c20c8f91346606fcd0a5bc7ad2a2764c4c920b2cb633ecde397833245710e4e8969520d20a349cd8be1139e27345b19c43283e554c21f98fd3832621462d938302b609840ab85a50b1e61a4c39924324b65ffc60d8d35367e666403e93c31f1a0bacc4894670a1a489cac493dd21b2607c6da83611a1e33ecafb9490b33341a44e89c432c2e490cc3981cf30d2056c4e6843f242a4024174999913a20ba49cd89cf0a1a3f64dcb87bb38d56666ccc9723042e02549e184b8b67f41a44e88ea707fe01f404a9b3eb94f2744e5390c71f6d4e6e4ec939b1cda39e29cdc9d12d0e41a2736d0692b6639b44a389d308460c349cd4e6d93a24f74de292b71cda582caac4e6d93a241a4de293dd256e39b44eb967124c25c34895965b2f2e148409c95b33542541482e97e4aab3274483495b335425f92736ce6d20156166c4c89d1256e2764b2d98592ab24f749c6912b2e1a59a4c1f91db250d556673c9558acd3274483492b72cb64e349ee96712cd25bc4b86912b2b6610fc94386f5369e69944e984232dda406cd3996eeaab341a4aac89d3061a108caeb525b93a2073c92d5559a0d255644ec985930d2306c5f09337139e39dc6da920b256e352c7ff983523b25a34d369b6d22f64cfc6188bd12016702469a96752a7e1a2cd9a567593a242cc87c89d9169a59d4ae45b6db3066dba8bdc9d121f2306c6189cdea3b32744b4a8c1b266e660c4e790f92b6647648bd9b6d19f630c4db793e52c0e3edc8ee8ce326826d348058d351e3e737cbc1583593b23ffcb2d92b7277a60d44e8906930d2118cb64807d28ca53bc9e14fff93a241a4aac89d930b261a460d8be1266e660c4e790b31b6a43e46e2920b2cb64adc6a581dd18626dbc7ff91d9293e5e0467d8bd11a6a7024a0b97d713a241a461881dd17c243e460d965b256e56c4994976f31de2d3487793c328d21e5c03e9a2527fa15b44349422afaf3fb4beb933f378e5f62bc0c9d120d25a54b86912b2f02306c5f0998336de30c40ee9337139e39dc6da90f92b664adc8ec91772b46527cdb68cfb17a2522469a95972ac6729cd079b8719c6505c9a08fed2f923aaae04d56335b66e1a7ffc9d113b261a460d998336de30c48959337139e42cc87c9aff2a7e2f44805976f1ffe34d49dc94171fda4cfcae45859adae2742aacd41f08ba41a4b5689d1283e0c8c4e6843f38865564c2c9c092b82509c2d0941ea84f5daca13980f27b20bac1509cd52379507e83489d12b66710cc4c941f228a273473b92b72dea0a04e288d35296a15a404499fb01e203cccc6975f224669d4b00832527125fdc8af9c06b4eb41a4b5689d138865d7c4e6843f34ea3ef41d783b91df268247c89b9735be484acc6c9d11a6a5bd44e6998d27824f0ae28d5b33132507ce288e7917c1714683489d113b25bd45a69c5116c670449919869183654e4d6d90f92b66710cc4c941f30d640348889c811fda4cfc9dc95c9ad2a352cc4c920b1b6a371495b968924f64cb4e428ce519c633ec8eb95c9139d5f66b4a97d924f55bd64e889cd05425bd2a0fc9d1139a507cb3892b7271a4f74bcb81dd22565c34b78968334ca4a1ab41d06913a2710c7c882e9139a10fcb4189d120d24f7495b9c43139a1bd4da791db13a6108c80d9a5934e66acab41c9cf009e148409c968306dd485683489d10502073c90a526b93a249ac7ec837b378661d41025b6d93a26db4dcb56f5a0d22744b4a90f9139a5bd45b19c11383a626495b941f250e1bd4c348c1b20164d5c69a900d13b2482cc018c3136de6e3483489d130062764c4c89cd283e4a1cc3486f5256e0a34b7a843f38860254869856d306a5e5cb788f9105d26db4a8290991e26494a869c9d120d2273404a941f250e61a480586f53886451495b8127087e5b2483180b121b2012c9e190d309fe5b94d5650d3894259c47a390d32f2e5bc4bf25b8db71a58dc5f09c0d0162505cb648fed0ada15942af9835267e5e5c782912b2e1a5bc424391db1f6e36d467d9bc71a963c7c5e897d733ae4ee2c01c9d120d262644e6941f30d2402cb7a9c43228a10fc9de9803339e4f7488d89d12d2a41a4e0e93dd1b6a4ef4c4c89d924162d8ce0889cd283e61a460d9357201a402c69a96f53886371495b90f930d610fc2b685650abe30c4db78d4b1e0a6ab428e85210a1a7034ac4941721b2607c7f6836106ae343c99f8cfb378e3c7c93d978338ee338c4658501288e650a88dd6c9223664bc83180b113a64dec86c9231119647b483e913734fe4d34b5d5aad93a241a483e9c43228a2734a0f8127051a10fc84c9aad372e4f942be8217043655e47c89a33373243fc0e081bf016202dc44290eb21b20d1cc504f05a0d227444e696f5087e710c7829637016602c4079921321326e5c9f29bbeb83b70744e89069139a534cb7a9c4313a2702491a8f90a4a7) (ReplayFast.packedGroup 6 0x6844b2d89cf139a1e047a3957312ae5c34b608f38a1df482cde29869256e43bca95568793a25a1c8345671b0d259c4de2586993b261a4c4c920b378a402c95b96d71cf2273c73b8f1512ae634c6728ce30f76421478891d71eea1fcc3fb9b1f2d723e5c9b058d3b1a64e6c73c8c3133066dbc85990f931a6737a859d0b3313227448349bf523fa639c7db50b3a1665e0cc3496952736634c87c920b18624ce4b6b998336de4d049a3900b1a6a4f3c95b8dc51b6a49eab6bdbc530d241a44e8920b3132402cdfa82812cb65a1c2d084f12dae05744e789cd2d8a1bd447586012ff6117478195ab37f2274c902856d33856f16c34900b13ad57de95b920bb1a6482c62d95f7378a2f84d6d9b8717a2558ade2dbc513a1482e4e8986920d2482c0448281353d482e8349a1131322744c69939b2d2a37144eb89d92416352c69a81cf223a6b6c62d8bd1378a67044e78be112ae4c44a9c99f931c67214cc8966d1f765eccc88967127ba622497898fd0b4a46ecbcb8ce53212525cceb9c4b24962d82c7ed06931a627445f09adb18b663f45b099d7321143e687c89d0b1a761a460d539bb42233e2c4cc9d5342341a44e896951a9668444ec98992416049c14690f927362f844e79adb30d2073cdfa98d32486306c8059983266e34d4b569601064a0c34753925b19c601f4d1292150aca664c8a985a5367e39d45b08db5383254e46189341282e3fb4ab0932d2eb2316c1359104a2a7274483498692d5a3a9c03e9215045e073cd12856522a6049c146913120d22744b4a81cf34224e6c4e793ef24866fd4c3496ad1d4e68942b2807d242a664c8a9830d19c6634c192925b201634d45f08c1b266e660cd6d89d93132482c87c8d4b216637149c48359128e33ec5e88db52ac66e1ca9c9341369a6a4c9e797831fda30c4a0b5131a26241a44e8969505d2073cd08939b139e4fbc9219bf530d25ab47539a250aca01f490a9993061a338cb00900b1a6a306c99b9983051a2764c4c920b1a9642ccdcb93bd368a36d4a82940530b24adca8c8b611eea2f44db78cfb362a4d049a3923ea26344c401998b120d22744b4a81cf34224e6c4e793ef30d25ab41868ce3201634d45f08c1b266e660c4ec9899241643e46a59859256e2d84d188c3136de70646da941726823fb4ab0932d2e366612c58d40531620fb40628e8533c65082a82c9d1041e084ca8256adad5a2744834969530d2402c69a939b17c2306ccc19bf530e6073cd6d8d4b34222764c4c920b388642cc6e289cf31265bdc9f7976b25aa5f94b5996ad13a241a4d08985931264b54bb581cf2736273c6a589d93132482ce2196f724866fd4c348127051a72b467184230a0200e4c8395a50816056cba3906913a2140423082eb05a6650c1bb834931215d1eba392a900fa197c8a993cb27c2061ce3294010a1a07247df5cada0d25ab44e8985916c2684495b98932ed6073c9cd89cf27de352c4ec98992416710cb7b9869201634d492198d337ea61ccd6d8127051a596c87c9cad220a056c131927d13a241a4b4a815b27362f84c348c1b266e660ce0c95392682490cdfa9873039e6b6ce218127051a43e40b781712bb22f44ceb9c811fda558490989d120d261ccaec961730d2402c0e78127051a3c2475f9a4327964e142b6906300fa5404c1893c32791484e90990eb038207347c897fb372e33ec23097832a666fac2438db4a4fb5084784822f34864f2c93e856d20c601f405795ff020e54b47c693c3081668cc44282eb059e6e5c1a4928cad67316cb5997a3280a4fb45b09b7d24265084e0c81c103920734a9c8f912ff62f44c719b9719f667bcceb8461363254cce4284871b6a6a4a96ad069084e13fc96a5421a0d227449219bf530e6073cc348127051a484c875942109f268747d45893a0d22744c34900b1a6a490cdfa987335b66844093828d21f24e6c2d2858f2fca624c62d985904d656946719cad2209624ec348c1b27362f84cc1989313a25a54834858f0b4a61a48058d351836490cc699bf5039e6b6c6a59a1113b26264905828d27362f844e798ef2706496cd5d921522a66f0c8408f2712ae420c5e88db52ac66db4dc398e3294e57dcb44932d19c6108ca989150a10341a44e892430b1e61a4d5d9215378608bcc6998ef24b668449cd89cf270610fc2d281cf1a962764c4c920b3886049c146908101a2011406b933f20124c147cb82e924d60fbca339297244e54fcd7f589396c27064a9c98e30b4a402c69a9adb34223714c49986918362f84cc18b61383254e4c719baf201634d4d6d90b31b8a273c4ab91bb17a236d4ceb9b192d125f64c84916cb12733eccf7989317a2675ac49d6951a962764c4c920b33f26c64e4299912cda3eecc849893322172b6e568fb7394e06fcb1d51059836660ca9c89cf0dea4414834969517c2306c99b998316c27064a9c934113b262649058d4b2b762f446da99d739023fb4ab093b926594416882969518364cdc9a089d93132482c6a589cf210a33ec9a38f2f1e1a3c2cdb3917b1b6a3aaa797d69518364cdc9a0934713b26264905965b1a963cbc6da8f1f2f0630c4e6f55a5a0d2049cad257e593a241a492198d337ea61cc0e7812713a65f94c3e84230462131c098928b318a5482d5dc9d120d2634c92198ef24b64e6c4e79383087e163cc398127051a))) (q (ReplayFast.packedGroup 3 0x6d52ad9d5b3228967f69ee92b733f95b8eb43920b2dc661a2a34d46937894c763e89898af2f1bfc90555f78dea482ab38d671096d5c3609c89d0b06f1bf49055671a7ba59c495bd2b724155a1eb4389cf306e5c34b4389cf2bee5e5c98e89d920163ce4b60970109ee0c5c93993dd1e8e55cca9596712de267f48c19a112f7d3d1ede2920b1e8e61a2bcbc9d32d0e60dc4e75701ae0241a2c1bd899241660dcc34567193a26f14b389796b3fb59c4cfe920aa63b4c74de25573b0d26f14ab99898a01700e4834565bacb66f129eed3dd30d154ae4ab98989e730a3483456c1884641a2b86d68713b26f14c3498992416) (q (ReplayFast.packedGroup 2 0x549a877d0ef2f2e61a2877d0ef306e61a2b86d70d2b664f7479c97c730d13ce679c9a2720d15c36b8696e32a4d5c36b869670b0d361a4a93d3dd2a4e274ab86d70d27bb273c9ee95f7256e4c74cfe965b13b14ade95b96871e2a62629eed68727ba482ca8c9898aa4f549c8345869ad0e61a4905989920ce) (ReplayFast.packedGroup 0 0x5c34abc90ef28d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x840000000000040100000000000000000a0084000000820200004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x840000000000040100000000000000000a0084000000820200004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x840000000000040100000000000000000a0084000000820200004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 45, 53, 59, 86, 91, 101, 103, 172, 182, 230, 235] 0x840000000000040100000000000000000a0084000000820200004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
