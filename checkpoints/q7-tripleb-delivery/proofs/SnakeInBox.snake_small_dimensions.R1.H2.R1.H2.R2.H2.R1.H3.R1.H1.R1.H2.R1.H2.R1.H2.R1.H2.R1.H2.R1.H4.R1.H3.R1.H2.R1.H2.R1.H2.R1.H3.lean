import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1c23746689d)) (.fork (leaf 0xfa1d439865) (leaf 0x10de14266))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1be33c4f88f)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b62744d88b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xdcdb2362)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1d239c728c9)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xae15429813) (leaf 0xc05792f0)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x5a034)) (.fork (leaf 0x15629451883) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x12d82a)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1d639c718a3)) (.fork (leaf 0x1021f43d83d) (leaf 0x11862926c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1da3ac728e3)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1ee39c5b877)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xe75c738c)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1aa2744c895) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xcf597242)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x102dfe260)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 12 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 4 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 15 6 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 8 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 23 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x116a2b)) (.fork (leaf 0x106a0b) (leaf 0x1358ba))) (.fork (.fork (leaf 0x109147) (leaf 0x17e2ec5b8b3)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ba2844e81d) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xe2dbe24e)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1a224447889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xc758730c)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x12222408809)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0xfcdf23e2)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x18624c41803) (leaf 0x139842))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x11b806)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1822844f89d) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xee5d53a8)) (leaf 0x1be33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1de39c6786f)) (.fork (leaf 0x13225c4a889) (leaf 0x13be70280))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xd65a5348)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x2b5))) (.fork (.fork (leaf 0xf61d439833) (leaf 0x1328b4)) (leaf 0x3e86f0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(conC h 10 (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 14 4 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(prev h 6 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(prev h 21 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 17 6 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 10 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x2e83d03e0780ea1c832034) (leaf 0x110619430))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x17e2ec4f89b)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x146685508))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xdfdb836e)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1f23a473869)) (.fork (leaf 0x10d18f) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xc3d802fe)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2402803004003004)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x12e8ac)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ea39471865)) (.fork (leaf 0x1021fc3785f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0xb355f2bc)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x149862))) (.fork (.fork (leaf 0xea19431825) (leaf 0xeadce252)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x140850))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xd2d9e33a)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622b4558a5) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1021c437869) (leaf 0x105603262)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 26, 122] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 13 5 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 16 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 9 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 24 3 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ce394718a3)) (.fork (leaf 0xfe1ec3986b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ba36c668cb)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1f23dc738b7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14d693524))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x128820)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xcb58f240)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0xde13c1780f)) (.fork (leaf 0x1622a452889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xffdf825e)) (leaf 0x3a43c86b0d41a630849052))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x13623445883) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xbc5712e0)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x2023c470881)) (.fork (leaf 0x1822844e891) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf25dd256)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1b22e44c889) (leaf 0x142854))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x12581a)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xf61cc35863)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10ae0e41a)) (leaf 0x1c23746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 7 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 22 6 (by decide))⟩,(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 18 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 25 7 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ea1d439855) (leaf 0x134838))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x17e2dc4f897)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x17627c4d893) (leaf 0x145683504))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xdedb624c)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e23a4738a9)) (.fork (leaf 0x19e27c4888f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xb615429813) (leaf 0x11e88c)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x72064)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0xf85e925a)) (leaf 0x1e234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ce38c51863)) (.fork (leaf 0x1021f42e83d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xb155b2b4)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x112a23)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1298a2)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1e23b4668ad)) (.fork (leaf 0x16e2644b893) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xd159b244)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xda19416825)) (.fork (leaf 0x1d62b45588b) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x10616f) (leaf 0x103e00260)) (leaf 0x1ee35c69857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 13 3 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 20 5 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(conC h 8 (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 9 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(bitC h 54 0 2 (by decide)),(inc h 23 7 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021e434859) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ea3946a8c5)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14c691520))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xe3dc024e)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1a228448889) (leaf 0x13e84c))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x120890)) (leaf 0x1141bf))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15229c52889) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xfedf625e)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15226444809) (leaf 0x12263d272))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xb956b236)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023fc7e881)) (.fork (leaf 0x1c22844f891) (leaf 0x14b866))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf05d9256)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023c4768d1)) (.fork (leaf 0x1422644a889) (leaf 0x13de74282))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xd85a9248)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xf61cc2d853)) (.fork (leaf 0x1e22c456891) (leaf 0x2bd))) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x109e0c264)) (leaf 0x3786e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 14 6 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 7 1 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 18 3 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 11 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfe1dc39857) (leaf 0x11161b434))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ee39c5b8a7)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f23d4728b5)) (.fork (leaf 0x13a26c4681d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xe0dba372)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1de3b47586b)) (.fork (leaf 0x11518f) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x11f88e)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x11620c05803)) (.fork (leaf 0x10e1a5) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xfbdf025c)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1da3a4728c5)) (.fork (leaf 0x12622c41803) (leaf 0x11e635270))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xb5563234)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x10ea1b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xea1b432845) (leaf 0xecdd2254)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x10d197) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xd4da2246)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x20230440841)) (.fork (leaf 0x1da2b45288d) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xf61dc3a873) (leaf 0x106e06262)) (leaf 0x1ba36c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 13 7 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 17 3 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 61] (by decide)),(inc h 24 6 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e6394718c3)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ba36c6a8d3)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1be2844f897) (leaf 0x15069928c))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xe65c5388)) (leaf 0x1ba3346284d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x16a2744a893) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xcd593242)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xbe15c0f817)) (.fork (leaf 0x1d22c454889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x1308b0)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x15a2744688b) (leaf 0x125e44274))) (.fork (.fork (leaf 0x109151) (leaf 0x11d80a)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x87)) (.fork (leaf 0x1c22844e821) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xf45e1258)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1b627c4e89b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xdbdb035e)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xa612c21803) (leaf 0x2023fc4087f)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10ce12266)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 15 4 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 8 3 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(pinD h 4 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 19 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 12 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 26 4 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fa3746a89d)) (.fork (leaf 0xea1cc32855) (leaf 0x10e615266))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ba3544e895)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1762744d81b) (leaf 0x144e82286))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xdd5b3364)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1d239c72869)) (.fork (leaf 0x19a2744680d) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xb615429843) (leaf 0xc157b2f4)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x5d03a)) (.fork (leaf 0x16a2a4528a3) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xde1b435863) (leaf 0xf75e725a)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021f43a83d) (leaf 0x13783e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee3cc738e3)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x10d1f7)) (.fork (leaf 0x1be2fc4f897) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xd619431823) (leaf 0xe7dc838e)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13766727e))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x122894)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1422741081d)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1558fa))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x1035ff260)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(prev h 12 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 4 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 15 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 23 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2023846f8a1)) (.fork (leaf 0x1021e43a869) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ba354668c5)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3945a875)) (.fork (leaf 0x13a2544681d) (leaf 0x14585a))) (.fork (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0xe35bf24e)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d638c5586b)) (.fork (leaf 0x1a224446889) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xb215422815) (leaf 0xc8589310)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x15222414809)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0x12f8ae)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x15224444809) (leaf 0x12163b272))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xb8569236)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x14227c4e821) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12b826)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x2023c4778b1)) (.fork (leaf 0x1722644b889) (leaf 0x141852))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x124898)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xea1cc2a853)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x2b9))) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x10960b264)) (leaf 0x3e86f0dc1b63284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(inc h 14 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 6 7 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(inc h 25 4 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xf21dc39857) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xae12423843) (leaf 0x17a2d4568a5)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1448d8))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xe05b9370)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1d239c54869)) (.fork (leaf 0x11218f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xc4d82302)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ca2d452825) (leaf 0x14f86e))) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0xfb5ef25c)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1ca38c52865)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1388c0))) (.fork (.fork (leaf 0xda13425845) (leaf 0xb4561234)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x2023e4748b9)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x12a824)) (leaf 0x1be344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1e23bc758cf)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x123896)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xee1cc1b833)) (.fork (leaf 0x15a2ac4682d) (leaf 0x15787e))) (.fork (.fork (leaf 0x1021c434851) (leaf 0x105e04406)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 13 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(inc h 21 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(prev h 24 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d6394718c3)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13683c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1be36c678cb)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x14227c4d897) (leaf 0x1468dc))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe5dc4250)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x16a2644a893) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x121812)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x13a2540e815)) (.fork (leaf 0x1d22a452889) (leaf 0x1538f6))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x1005f93f0)) (leaf 0x1ea354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x15623c45883) (leaf 0x125643274))) (.fork (.fork (leaf 0x2a0340380600a213826048) (leaf 0xbd5732e4)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x85)) (.fork (leaf 0x14227448821) (leaf 0x14c868))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x12c8a8)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ea3cc71873)) (.fork (leaf 0x13e2744d88b) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xdb5af24a)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0x2023e440879)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1338b6)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 15 3 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 22 7 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 56, 104] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 12 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfa1d432855) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xca15424845) (leaf 0x17a2ec4e89b)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x17627c4d88b) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xdf5b736c)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1f23a4738c9)) (.fork (leaf 0x19e27c4780f) (leaf 0x13c848))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc357f23c)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2102202402803004)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14e86c))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0xf95eb25a)) (leaf 0x1a233464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1021fc3d86f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xb255d2b8)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xe9dcc252)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x16e27c4b893) (leaf 0x13866927e))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xd1d9c336)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d62ec5588b) (leaf 0x15687c))) (.fork (.fork (leaf 0x10c16f) (leaf 0x131832)) (leaf 0x1ae31c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 13 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 5 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 20 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 16 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(prev h 9 5 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(bitC h 54 0 5 (by decide)),(pinD h 24 0 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1e639c728e3)) (.fork (leaf 0xfa1ec3986b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ee39c6b8c7)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x10f1f5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xe45c124e)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1a625c49883) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xca58d240)) (leaf 0x2023045f8bd))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xda1341680d)) (.fork (leaf 0x1722a453889) (leaf 0x1528f4))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xff5f725e)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1922a444809) (leaf 0x12363f272))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xba56d236)) (leaf 0x10e1b9))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023fc70881)) (.fork (leaf 0x1c22844e899) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf15db256)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x2023c4748b1)) (.fork (leaf 0x1722844c889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xd95ab248)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0x20238440861)) (.fork (leaf 0x10e1b1) (leaf 0x63e))) (.fork (.fork (leaf 0xe618c29833) (leaf 0x10a60d264)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 14 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 7 4 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 2 7 (by decide))⟩,(bitC h 27 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 18 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(finish h)⟩⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(inc h 25 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fe37c6789f)) (.fork (leaf 0xfe1dc2b837) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x105147) (leaf 0x1722dc5a8b3)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1422744a88d) (leaf 0x14968b288))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x12789e)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1da3ac7186b)) (.fork (leaf 0x14224447889) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xc6d8623e)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x150870))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0xfc5f13e0)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ea3a472865)) (.fork (leaf 0x18622c41803) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb6565234)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14227c4e899) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xeddd4254)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1de3ac7386f)) (.fork (leaf 0x114197) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xd5da4246)) (leaf 0x10f1c5))) (.fork (.fork (.fork (leaf 0x10b13d) (leaf 0xea1942a845)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xee1d439833) (leaf 0x10760740c)) (leaf 0x1be36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 6 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(prev h 21 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 17 5 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 10 6 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 5 (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 25] (by decide)),(prev h 24 7 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1e63ac738e3)) (.fork (leaf 0x10817b) (leaf 0x11762744c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1be36c6b8d3)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14785e))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xe6dc638a)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xce595242)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xee15c1b817)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1548f8))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x1025fd260)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19a2b44688b) (leaf 0x126e46274))) (.fork (.fork (leaf 0xae15429843) (leaf 0xbf57723a)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x5602c)) (.fork (leaf 0x10e1a1) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xf55e3258)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e634c59873)) (.fork (leaf 0x1b62744d893) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xdc5b1360)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ba3344e88d)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x10d613266)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(prev h 15 5 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 8 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 23 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 4 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(filled h 21 (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 19 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 12 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 26 5 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ba3546689d)) (.fork (leaf 0xfa1d439855) (leaf 0x10de14426))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x17a2d44e895)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xdd5b324a)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1d239c728a9)) (.fork (leaf 0x15a2744680d) (leaf 0x128649276))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xc0d7a2f2)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x5b036)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14d86a))) (.fork (.fork (leaf 0x107169) (leaf 0x12d8aa)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1d639c71863)) (.fork (leaf 0x1021f43a85d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1de3ac738e3)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x3ec3f87c0f71e43585b076)) (.fork (leaf 0x17e27c4b88f) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xd619431843) (leaf 0xe7dc8250)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x122814)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762b45588b) (leaf 0x15587a))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x102dfe3fa)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 12 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 4 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(bitC h 51 0 3 (by decide)),(pinD h 20 1 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(low h 123 [124, 121, 127, 107, 91, 59] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 15 7 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 23 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x2023846f8d1)) (.fork (leaf 0x1021e43b869) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x10c147) (leaf 0x1ee3cc5b8b3)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ba2744a88d) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe2dbe37a)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d638c658ab)) (.fork (leaf 0x14224446889) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xc7d8830e)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1322240c809)) (.fork (leaf 0x1ce2dc53827) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x12f82e)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x18628c41803) (leaf 0x1398c2))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xb7d68236)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1c22844f89d) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xeedd63aa)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x114a27)) (.fork (leaf 0x1422644b889) (leaf 0x13be704de))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x124818)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xb215c2a853)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2b7))) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x108e0a264)) (leaf 0x3e86e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 14 4 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 6 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 17 7 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(inc h 25 3 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1be36c6b89f)) (.fork (leaf 0x10c175) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1be36c4f89b)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x144858))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xe05b924c)) (leaf 0x1d636c678cb)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1d239c64869)) (.fork (leaf 0x11018f) (leaf 0x12c651278))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xc4581300)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x640a813024043084)) (.fork (leaf 0x16a2b452825) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xfadee25c)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1021fc3783f) (leaf 0x138840))) (.fork (.fork (leaf 0x10614b) (leaf 0x11a804)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2023e47a8b9)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1498e2))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xeb5cf252)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1e23bc758e7)) (.fork (leaf 0x16e27c4b817) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x123816)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1622b41882d)) (.fork (leaf 0x15a2ac5282d) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1021c437851) (leaf 0x105e04262)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 13 6 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 21 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 16 7 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 24 4 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfe1ec3985b) (leaf 0x115623444))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1da3ac668cb)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14685c))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1288a0)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x13a2644a893) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xcbd9031e)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xba1540e815)) (.fork (leaf 0x1722a452889) (leaf 0x153876))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xffdf83ee)) (leaf 0x1111d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x15623445883) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe214426811) (leaf 0xbcd722e2)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x5)) (.fork (leaf 0x1c22844e891) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xe21a432829) (leaf 0x12c828)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ee3d479873)) (.fork (leaf 0x13e2744d893) (leaf 0x1428d4))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x12589a)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023c440871)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x133836)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 7 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 22 6 (by decide))⟩,(bitC h 40 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf21d432855) (leaf 0x1348b8))) (.fork (.fork (leaf 0xca13424845) (leaf 0x14227c4e89b)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1b627c4d893) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xdf5b724c)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e23a473869)) (.fork (leaf 0x19e27c4788b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe615429843) (leaf 0xc2d7e23c)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x79072)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xf8dea25a)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb1d5c2b6)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2023e47b8f5)) (.fork (leaf 0x17e27c4781f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xe95cb252)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16e27c4c897) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xd1d9c244)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x15a29416825)) (.fork (leaf 0x1d62ec558a3) (leaf 0x185703604))) (.fork (.fork (leaf 0x108a0f) (leaf 0x103e003fe)) (leaf 0x1ee35c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 13 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 5 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 20 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 16 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 9 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(prev h 23 7 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1d639c728e3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x114621440))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1de39c678c7)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x10e1f5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xe3dc037e)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x340580a012223846010) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xc9d8c240)) (leaf 0x1161bf))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x13a2340e80d)) (.fork (leaf 0x1622a453889) (leaf 0x152874))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xfedf63ea)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x19226444809) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xb9d6c236)) (leaf 0x3703e0600b916c2a04c038))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023fc78881)) (.fork (leaf 0x1822844e899) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xf0dda256)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x2023c4768b1)) (.fork (leaf 0x1722644a889) (leaf 0x13e675282))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xd8daa248)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x1b23542c855)) (.fork (leaf 0x3603c0600b115c2b048030) (leaf 0x2bf))) (.fork (.fork (leaf 0xf61cc31833) (leaf 0x109e0c416)) (leaf 0x3e86f0dc1b63486505a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 14 6 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 7 3 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 2 6 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 18 4 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 11 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(low h 88 [87, 86, 96, 72, 120, 24] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 25] (by decide)),(prev h 25 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1be36c4f85f)) (.fork (leaf 0xee1cc2b837) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1da3ac568ab)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ba2744d81d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x12781e)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1da3ac718ab)) (.fork (leaf 0x12223c46889) (leaf 0x13d84a))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xc658523e)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x12620c09803)) (.fork (leaf 0x10f1a5) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xfbdf03de)) (leaf 0x1b635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1da3a4728a5)) (.fork (leaf 0x14622c41803) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xb5d64234)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x110a1f)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14a864))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xed5d3254)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x111197) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xd55a3246)) (leaf 0x3883906a0c818a30842044))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0e81a01c) (leaf 0xba15426845)) (.fork (leaf 0x15a2944682d) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xee1d439863) (leaf 0x107607262)) (leaf 0x1be36c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 6 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 17 4 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 10 5 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(low h 30 [29, 32, 26, 14, 62, 94] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(inc h 24 7 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e6394718a3)) (.fork (leaf 0x104a07) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17e2844f88f) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xe6dc6250)) (leaf 0x1da3346288d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1aa2744a893) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xcdd94242)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d22e454889) (leaf 0x154878))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x101dfc260)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19a2744688b) (leaf 0x126645274))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x11d88a)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x4f01e)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xf4de2258)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e638c69873)) (.fork (leaf 0x1762744d893) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xdc5b124a)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x17a2b44e88d)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10ce12422)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 15 5 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 8 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 23 3 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 19 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 12 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 26 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ea1d439865) (leaf 0x10e615428))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ea3545a895)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b62744d81b) (leaf 0x145683286))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x12681c)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e23a4738c9)) (.fork (leaf 0x19a2b44680d) (leaf 0x12964b276))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x11e80c)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x6a054)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x168eca592))) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0xf7de825a)) (leaf 0x1c234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021f43685d) (leaf 0x1378be))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xb0d5a2b2)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1111f7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x148860))) (.fork (.fork (leaf 0xe619431843) (leaf 0x129822)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1e23b4728ad)) (.fork (leaf 0x16a2744a815) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xd0d9a244)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x14227c1081f)) (.fork (leaf 0x1762b45582b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x1035ff3fc)) (leaf 0x1b235c69857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(inc h 20 4 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 0 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 9 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(prev h 23 6 (by decide))⟩,(up h 107 [108, 105, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x202384688a1)) (.fork (leaf 0x1021e43a839) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1da394668c5)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ea3545a875)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x10615d) (leaf 0xe35bf37c)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d632c5586b)) (.fork (leaf 0x16228448889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x120810)) (leaf 0x1121bf))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x19222424809)) (.fork (leaf 0x1131a7) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xfe5f525e)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19224444809) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xb8d6a236)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1822844f891) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12b8a6)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x2023c4768e9)) (.fork (leaf 0x1b22644b889) (leaf 0x1418d2))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xd7da8248)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xee1cc2b853)) (.fork (leaf 0x1622b454831) (leaf 0x2bb))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x10960b414)) (leaf 0x3e86f0dc1b63484d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(prev h 14 5 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 7 0 (by decide))⟩,(bitC h 30 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 11 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(prev h 25 4 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1be36c6789f)) (.fork (leaf 0xf21dc2b837) (leaf 0x11161b268))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ea3945a8a5)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1422744d895) (leaf 0x148689288))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xe0dba24c)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1de3b4758ab)) (.fork (leaf 0x11318f) (leaf 0x12d653278))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x11f80e)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xfb5ef3dc)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x2022043f871) (leaf 0x11de34270))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xb4d62234)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xd219422825) (leaf 0x12a8a4)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd45a1246)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1da2b45582d) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x106605262)) (leaf 0x1be3746d8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(prev h 21 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 24 5 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d6394718a3)) (.fork (leaf 0xf61cc3585b) (leaf 0x1368bc))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1de3ac678cb)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17e2844f897) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xe65c5250)) (leaf 0x1da374668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1aa2644a893) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x121892)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1722c454889) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x130830)) (leaf 0x1ea3746a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x125643484))) (.fork (.fork (leaf 0x107151) (leaf 0xbdd742e6)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x7)) (.fork (leaf 0x1822844e821) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xf3de0258)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ea3cc69873)) (.fork (leaf 0x17627c4e89b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xdbdb024a)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0x2023f44087d)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10c611266)) (leaf 0x1ba36c6a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 15 4 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(prev h 3 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 19 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 12 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 26 3 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1c237c6789f)) (.fork (leaf 0x1ea1d432855) (leaf 0x110619268))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ba36c4e89b)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x146685286))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xdfdb824c)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f23a4738a9)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xc357f2fc)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x610a212422843084)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x12e82c)) (leaf 0x1a233448851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ea394718c5)) (.fork (leaf 0x1021fc3b86f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xb2d5e2ba)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xda19431845) (leaf 0xea5cd252)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1da394668ad)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xd259d338)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x620bc1682b)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x1318b2)) (leaf 0x1ee35c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 13 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 16 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(prev h 9 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 107 [123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ce394718c3)) (.fork (leaf 0xfa1ec3985b) (leaf 0x114e22442))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1a233c668cb)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xe45c1380)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1a626c49883) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xea15422815) (leaf 0xcad8e240)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1d22a453889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xff5f73ec)) (leaf 0x1e636c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x11e23445883) (leaf 0x13a844))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xbbd702de)) (leaf 0x17e2f45d8ab))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x2023fc60881)) (.fork (leaf 0x1422744c821) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf1ddc256)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1b22844c889) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xd9dac248)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x1021041e821) (leaf 0xea1cc32863)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10a60d418)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 14 7 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 7 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 22 5 (by decide))⟩,(up h 105 [109, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 18 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 25 6 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13583a))) (.fork (.fork (leaf 0x107147) (leaf 0x17a2ec5a8b3)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ba2844e895) (leaf 0x14968b514))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xe25bd24e)) (leaf 0x1d636c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1da3ac5586b)) (.fork (leaf 0x16224447889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xc758723e)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1508f0))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0xfcdf225c)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x14624c41803) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xb6d66234)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x14227c4e891) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xea19422825) (leaf 0xee5d5254)) (leaf 0x1be33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x115197) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xd5da4346)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xbe15c27847)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x2b3))) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x132834)) (leaf 0x1b634c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 6 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 17 6 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 10 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1d639c718c3)) (.fork (leaf 0x1021f43d85d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1d239c728e3)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17e2844f81f) (leaf 0x1478de))) (.fork (.fork (leaf 0x10aa13) (leaf 0xe75c7250)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16a2744c895) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xced96242)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762b4558a3) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x1025fd3f8)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1f23a4738e5)) (.fork (leaf 0x19a2744888d) (leaf 0x13b846))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xbfd782ee)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x5702e)) (.fork (leaf 0x1141a1) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xf5de4258)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1762744d88b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xdcdb224a)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x1da3345688d)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x10d613424)) (leaf 0x1fa3746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 15 6 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 8 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(prev h 23 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 4 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(filled h 22 (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 19 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 12 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(prev h 26 5 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ab27b3cf7315553df654e8f7d1ece2a3a7d9cf7d15153ec64ba86da9f5f25d42cb4fad92f2123a7d5c97704353ea64b981309f4f25cc03e4fa592ee01527d1c7e3146a1f9a7d0c97b012a3e7e19c80f09f3b20443f04f9b85263ce27ccc5670ad2265a7cbcf43097a1e642584f9581ea25ea7c9cc7f0dde32027c8cc611e8e318a7c7cb550b262d5a7c6c18b12fd3e2e4bb8f6902813e264bd80f11c1203da7c3cf430f2e1ebc4c3807900e53e16425884d1e753aa65618ac51ec7131c4c04f5d89a602644c14f5f968e3d145a44f6d96ca2d9c7b4c97f027e168c4c14f6596aa272c5ab4f6196e63d345ba4f6f8a0a26127c0cb33166227145834f7b963603b458e4f839f062cb458d8b1d1eea3e0c7bc8f6b165a3dec56e8aed15fe3e0c7b58f77165a3dec5978b13162a2c1c57d8aeb1f022b6a7bacaf113862bca7bdcb1d16362b4c4dd8ad49f073e0c7bd8f6b15de3de45708f7515a23dc45608f6f1ec23d947b48f6d1ebe3d746f58de914a13d767ae8a5e9ebf3d7c5364f6d9eda29da7b4cf6915093d967b28a949ec33d845524f6f9ede2aca7bdcf6b1ef23ddc7b88f7316062c145788af315da2b7456f8ad315aa2b3455d8aad1ef63d9c7b18a8d151e2a2453e8ea914f53dee54e8a97153203bc7bd4f839ed63de47bb8b1716322c1c7bf8aff15da2b7c7c0cacb158626d45624f7f960e2bc44e08af29efb3df453c8f4114f53df67b18a7c9ef715044bd4f6b95c63d2c5724f799eee3dd45674f779eee3de47b58f671ec62a7c5508a99151a2a3c5448a7d1d4e29ea7bccf73155d3dde7b88abc9eeb3dd47b98f6f15613dd67b88abe9ee72a9c7a48aa89ee32ad47a18ab69edf3d847b58aa29ec33d947b08a929ecb3da47b28a829ed33db47b48a749edb3db47b78de91bce293a7b7cf5d14b93db67af8a6a9ed73d847b38a909ec33d947b08a809ecb3da47b28a729ed33da47b58de71bca29327b5cf5d14b53da67af8a689ecf3d847b18a7e9ec33d947b08a709ecb3d947b38de51bc6292a7b3cf5d14b13d967af8a669ec73d845378f631eca37846ef8a469ecb3d7452a4f639ebe298a7b0cf611ec6378c6f08a489ec73d7452b4f6194ca3d7e4bb8a609ebb25cc5294f5b801227e40054f59801227dc0054f57801227d40054f55801227cc0054f53801227b40054f51801227640054f4f800a269c0034f4d800a26940034f4b800a268c0034f49800a26840034f478002267c0014f45800226740014f438002266c0014f41800226640014f3f92f225d44c94f3d92ee25cc4c84f3b92ea25e44c74f3992e625dc4c64f37801625c40044f35801625bc0044f33801625b40044f31801625ac0044f2f801625a40044f2d92ca002a795c96300153ca64b0800a9e4f257c0054f2592aa002a791c95300153c864a8800a9e3f253c0054f1d929a002a78dc94b00153c66476800a9e2f23ac0054f1591d2002a789c8e700153c46472800a9e1f209c0054f0d904a002a785c82300153c2637d80069e0f1be40034f058dee001a781c6f5000d3c0637980069dff1bc40034efd8d7e000a77dc6bd00053be635d80029def1ae40014ef58d6e000a779c6b500153bc6359800a9ddf1ac40054eed8d5e002a775c6ad00153ba62dd80069dcf16e40034ee58b6e001a771c5b5000d3b862d980069dbf16c40034edd8b5e001a76dc5ad000d3b662d580069daf16a40034ed58b02000a769c4f1000d3b4627780069d9f13b40034ecd89d6001a765c4e9000d3b2627380069d8f13940034ec589c6001a761c4e1000d3b0625780029d7f12b40014ebd8952001a75dc4a7000d3ae625280069d6f128c0034eb58942001a759c49f000d3ac624e80069d5f126c0034ead88ea000a755c47300053aa623880029d4f11bc0014ea5800e11b40024ea3800e11ac0024ea1800e11a40024e9f800e119c0024e9d800e11940024e9b8006118c0004e99800611840004e978006117c0004e95800611740004e938006116c0004e91800611640004e8f8012115c0054e8d88a60022745c45100113a2622780089d0f11340044e8588920022741c44700113a0622280089cff110c0044e7d8882002273dc43f001139e621480089cef109c0044e75884a0022739c423001139c61ea80089cdf0f4c0044e6d87a20022735c3cf001139a611680049ccf08ac0024e6584520012731c2270009398611280049cbf07ec0004e5d83f2000272dc1f7000139660fa80009caf07cc0004e5583de0022729c1ed001139460ae80049c9f056c0024e4d82b20012725c157000939260aa80049c8f054c0024e4582a20012721c14f000939060a680049c7f052c0024e3d8246000271dc121000138e608f80009c6f04740004e3582360002719c119000138c608b80009c5f02b40024e2d81560012715c0a9000938a605380049c4f02940024e2581460012711c0a10009388604f80049c3f02740024e1d8136001270dc0710001386603780009c2f01b40004e1580d60002709c0690001384603280049c1f018c0024e0d80c20012705c05f0009382602e80049c0f016c0024e0580460002701c02100013806002801f000d37fe002801d000d37f6002801b000d37ee0028019000d37e60028017000d37de0008015000537d60008013000537ce0008011000537c6000800f000537be000800d0005) (ReplayFast.packedGroup 6 0x2d0c5988b4515e23dfc7bd8af31666145c5624f7b95962b7c7bd8af315e22ccc5988ad315aa03ac29a897a9ef72bb456d8aeb16022c4c7bd8b289f7b3ef457d8fc11f022c3a7dfcfc11f023efc5898b2b1f062d127b2d1351719450e5d08b9f22862e3c7b28b90a2873f245af8fd11fb23dce89a8b8a9f933f247b98f711656450c7df8b149ee72d047b88b2516362c7459f8b33138e2cc27b8d14316222c3c7bf91459f762bda8a1cfbb1f7a2bf27ddcfbb228645147b88f7322823df28a2cea91591450e8968ad8a28345044bd8a97091a2a628a0ca9721c22a6289fcc531ea2315289ecc8d1e9e323a89dcc9b0e3e327289cd13912f634fc19e8d3ca27334f440f8d3ea1e736344618d8ea09b41346d690e71b5541364c4904d1b5a43cc6d5504da09a262a7dbcdcd1eb2373a89bcdd51eb6375a7dfcfbd16023efc8968f7915b93ef67de91371d523eda89bd12d15b544d65c089850b9e2e0a899c1c1130544c64c089110b221862897c97f033a011c804512d95a63d7456a512b96622ccc2ba856f1e7d44a66658cdd19be33446698cc513c232f2893c48512e600fa892c4790a51448e38587fb08f61d1a890c97f031639040c7511f9e963cf288ec219048a07f288dc6cf0e9d446687988f307f1445e326864b1ff144564578a371155444e25f8622a223187c4c0510f8b22187a886c89310f5442e6ba83751aed44263cf84bb0961441e29b852ca20b26244328a2910cd440e87e865d205944063dc8986a1ff185c4c050fd8cc219947fc50fb811a3cf287ccc09181619a44c050f7931623fc51d89069f370a3c7cd50f58396260a879c40721ce2622878c3f5131543be4c58935107a23fa876c2d11cc60b5a875c835106e3cea874c5c71309439e4928980a1cb157c79f50e38e221c5c79d50e180a625fa86fc98907620d0c1b350dd869a0d2c79c50db87560ecc4ca50d98f1a1e3c79f50d7930e1efc51487c0a1ab25ec2a98ec50a9d434e3dd8986a1a310141a083faa19f21844c450cd8ae215cc4cb50cb910621fc43e88811e7e15ac2b68996a19335d44428d76a18f210c454505784fe415a862c80b102a265a80fc7ad203d430e3828f3aa17f1eac85f50c19b66107c6da50bf8e0a1f8a85ec4fd0f5a1f8a826cdab1b5a413448a8986a1773fe479f86c30e9942e64c2869d0c0a19f285bc68f0cf142d64e68190a16719644cb50b18dca416c857c887111a265a856c841107e3cea855c7070e8d42a67fc8748a14f2ef45e950a58ac2158c83750a3902e1fb2850ca010ab1427e07c897aa13b1f0c4c34efb9dea3bec3a3509b8966408284ccecf1d9a149a84bc37b1329425649b8ffb212721d451588789d873b0c7658554a12336747aa8d9ea0ef1fec83b508f86820fe2846c6ff0fd1422e68982e51a2942266ba8d771126225479f508784fe0fd2842c97b136e03d27aec0971eba25ea841ccef19fd41966a38f531a9141ce6db9072a073009c0158029005a3d2481c898512fa23043fd87010e921dec34790651e7e3b2c281852aa10327941fb507f8c8e260a83ec34107e141ee3748ef710ed40e681c897ca0f30f2c10f50778dfe40ca83ac9850a0619f2824d0491b8141ce8248dbea0a7414c4c3507190fe21f44cb506f926624bc4cb506d8e121d1a835c40507f141a634784f70a5541964be868f20c941861089060a0cf24dc2cf8870a0cb171482f506392661a844b350618db2262282fc97d0bc23b7c2ef4ee79dce25f282ec6e51e0e416e4398a4510ed3b6676c897ca0b313cc2585057880a0fca773cee71dc6177282ac3cb028d414e15c89dd0575414679f8ff90dfa1b0c3a5504f92fe0f0c804504d9b56103c6d6504b8e8e28bc3a250499b763d5c6de4ed99dae3b642ee50478ff613e440d903ea08b1fec81950438c16182479d50419ff623fa81fc7090fc940de3d49036a07b1dfc4648748a07720f44388937012a260a81cc9850d1e405a81bc7a71e7540d60ca897ea06713e4818c8170fc940be7678ee11e7d40b63be877f132d40ae3748870a05314a45058526a04f0dac4ee836ca04b1dbc517876ca0471a3c80b4ee592fa17743a48ee51ff140863d6860709fa12c280fc7ab1e75407638088aca0373d5c215501592fa1a3c2e29014a0330fcc4c550178ff6140c294501592fa120446085dea02708dc1188f389fe709047f9501192262402807c12d201b0b8c16f8f3ca0172384804c18f12fd401e7ad88df1266259a802c98b121624bc7fe50038cb63fe2800c77114561dd27ffc913122e0ad27fec90713153fee42288471e753fe63c0877b1e7d3fde38c88db0ed93fd677e8f3b1092211c418898b131210141f84ff384763ce27f8c0ff02023cf27f7c41b07dd3fb614b82951e713c164c387bb1e0a1efa7f5c4090c313fa614482851e713f9e146828b1e713e763c88f9c9fcb09ac1368f3c9fc737746f64f919f2231b27f0cf9118d53f7e7c88c689fbb3e446334fdb9f2231927b0cf6116fd3f667b08b7c9faf3d845bd4fd59ec22de27e9cf6116ed3db67b68b709fa33db45b74fcf9eda2db27e6cf6d16d53f2e7b68b689ebf3d7c5a94fc99ebe2d427e3cf5f169d3f167af8b4c9f873d7c5a54fc19f062d0a7dfcf6b15d93ef67b58aea9f773dac5744fb99ed62b9a7dbcf7715953dc67b88aba9f6b3dc455c4f739ee6)) (q (ReplayFast.packedGroup 6 0x49a69348bb29ee749a45d85143a4d2450c5da4fd59faa2e62934d2691ee63f647e88fc71f922d82934cfd51739499e7ea8b9a9fc7371c7f150499b724122826cda9209945ce6d39172a123362c84852659b1242427b3cd871ecd44e66c28f669f6b34ec7da4ea99a723aa2832cd3720ca44e46a05065a0ca352a8aeccbf1f2744ec6554fc598fa3f127e6cc7b1f993f3e63c8fcea27b31d47eb513b9fb644ec89e8c731f26320a89ed13d192144ee89d8c9e9f23310c7c84fe198823f827efcc3f1fbd44fe61d8fdc9fb7498c7ed913f18724574624513fa27e315a931cc2324c3303492fcbf724bb2f8c8a0cbd11f672eec7e1cba71f9744d45c94fd3966e44b289ad0f3226a3f4c7e58b59166a3f0a89ad135170943ce58f8fb795ea2c227dcca891f7144de5438fb89fc73f8c89b8fb71ba544de89b8dda9fc73f8c8798fb71ba143ce89b8dd8a12342446cd90f31b2542468488da29ecf3d9c6cc90f31b213d9e8488da09f6b3ed489c8d449f6b41946a74ea99d5244e46a14ea9a0ca35327e2cfc51d523e4c6454ea9a27a32627e2d13b194d3f367e68fc51f2632227e2d13d192d3f3689d8ca49f9f3f3c7e68f93190d3f3689e8c949f9f44ec6514fd79fae3f3c7c98c849f9f44f46494fd7a27632827c8cf911fae45746284fd7a27e317a7f0cfe11fae45746274fd7a27e31727efcfdf1fae45746264fd7a27e316a7eecfdd1fae45746254fd7a27e31627eacfd51fae3f1c5ae8fce9fab44d45c4512da25a3f547e68fc516b544b689a8b869f733ee48968ea91f6a3d9c7d99140a4b716544c052599076162c2ff91cca01f207c19e897a9dff3fe479f874d1dfe1dca72ece5d1312261c72c8e5f057a403c1b352579e8a05ac09e8124a21b1b9488652559e8e1c3c37486c0a4a73d0c25b84b0a4a318a43128870a49f3d644ae511d9e8e4472926cf430162023c03951099e864422847c98b080a423a82bd0571315432e7a1809300e5433643e887f219a432a925cf4300f20a0403950599e864162810cf432041418e7ad9062a4933df4352524793160a647f752458a2617e47cb524385b626e416a52418a562814298523f8fc6284c3f5523d93021884503861ea477262c1fb89e907e54216842909e9d873b0c4bd5027a04e262291ccf4b015d48de1fb898aa46b0fbc4c5523387f2262a918c645130548be3208982a45b18744c0522b8c362602914c6211301489e3218982a44b18fc4c152238bca25f2910c2b5130d487e7a386c0a43b3d54477521b90c6262290ccf5712ad485e7ac844aa42b19f44c252138cf22612908c7c1130d483e3de8986a00f2054803520d9ed225e42d2520b9e8e07f2904cf5d12f21352903cf5d12f2135a902c7bf130d480e7a484aaa4033d4c41451ff86ce26228fecf45024947ee1598986a3f30adc4c351f78572261a8fac2bd130d47ce15d8986a3e33d342de51ef9e8601ca8f6cf41004947ae0c8897ea3d33d3c11751e786de26228f2c3651311478e1b58988a3c30da44c451df9e9a057a8eecf5507ad476e0c6897ea3b305f44be51d782ee25f28eacf4900cd474e0b9897ca3a305e44be51cf82f625f28e6cf450b05472e0e28982a393071c4c151c78386260a8e2cf5103e1470e0e48982a38321944c451bf90ce26228dec5dd12f946ee2f1897ca373177c4be51b790d226228dacf5912b946ce481898aa363241c4c551af9eb6259a8d6c8ff131546ae33f8984a35318644c051a790be26228d2c9051315468e480898aa34303cc4bd519f81e225ea8cec3f11315466e2aa897aa3333d0c25851978a9e25ea8cac55712f5464e2a8897aa323154c4bd518f8cf626127bac67713093dc67ad8454a28b262446790e7219d45c601d848712f93f1e7e3917116763e045988b33167a159458e8b21161645145788f6f15e545c68b88f71163a2c6c7ba8f71163645c48c79145161a2bd47dc912d1d523ed47b391411f662a1c4d58a889eeb2c1c5858f752289463e57880b715e546360ba897ca3171fdc2818fa2a31309141258f38a30f02fc05e8f38a30b1a24262852ca30725fc0b5813d1f1941a62409068a3031f8451887e6a2ff25fc09d8199206945f64bd81e3009603c28bdc27b201a0afa8bcc3451e7145de07b897aa2eb22bc51988a8a283450454d4f719ee22c92826d04d1b6145ce8268daea2e33dc45934ea99d522b1a896d12d15ad45be4c1809503c644ca8b6c8a9115a42b43988476a2d72604326861c9e2b23544588f150ee545a66ca88dd1b2d459e6048651181545964c0864b0b1a18828b1cd130fa234528b0cf7d067a1534079515f9f123cf28aecc471efa31128adcc17183230246058bfd13ae2fd28acccd10f06334a8abc5110ced45563438678a1c34384246897aa2a722f488a5151930e40348a7c98704f60c4c15e511b9ff2446c79f514d832625fa8a5c90d1216265a8a4c989041e10141b35147878605941d34f7d930a3df40f4897e9efb1a8c4bd4fc18b96173479d4f7b93120d041d783669eff3d0423b4f6b8e0222ec3a74f799302188450b861c9eef2604488858b0c313e0e71e8e5f1e713ef64c1859f0c9619027dfc7990f2a3cea7afc97b1f2a26e407d4f6d85c20b744ca4f6199a209c46694f658fca28e43f05143a2863d947b08f6d1f922d8c7af8fbf1f7a3e0c7bb8f791ed6) (ReplayFast.packedGroup 6 0x205c4bd53df862e0c329eec50b0a1e3cea9edc04d27ad4f664198908a7af00bc8f653d59ec613148f9536f8abe11fc9b793d3940614aa9e8c4cd26e14f3e2b08563132d4f36502909ca7973d8c2629052a63b3c24781920ea78b4f14501931ca79340e402291eca64326244c08e9d1d42163c9908ee922214f1e3a6874f090a230c8c65059899a416298ec9810c964c729e2c9810c96163c88853c3914a46b2927c8bf249d4f063a48f030e8d3b868d48ee124594efe01991eca77b1ba479d4f019e0221c29ddcff91e7e1b443a753b9a772260a8d9c82d23654ee649b934aa7134e243a753b784de3cf29bfc08726fd4ed61d48994a76735f46b48d6aa7632e94930512d99ee341c68c4f81930248ac50a922c9f933f247c0912ca75f01ec97253ad9e9240329d5c8a523454ea64c3807b05c6414a9d3cbb703422ee29d2cd1305de34529d1c97d1e7a4b9401a9342a74325ec04a919ea73f2f845f4539d8dde0b6a9cdc8c111554e66363921ea72f09241218f38a72b214c8d4539389121dc29c8cedb1dd2416a9c7cc6f20c231c29c6cc6f0dae31c29c5cf5d05a14e063249380a71327fc3a6534b9306192c9a553878dd221da9c2cff101f94e0e7719110a3bb06a48ee53818c9e265a9bfc07523dd4df602792f6a6f739b44ca53798dc61dda7e3cd6d1af53f669329139209245cc7ec90731f8d4dde3268f3ea6eb1d24512874aa6e711fc3a48eb91d7a280c2975371897246629b7c47f0abe14ba9b6c989117620ac9af536b8762451a9b4c9870daa248c86953678902233c3a35365899e46629b1c55f205d4d8626286930a51439e49390e7130d3ae675e8eb90a553b368d48ecd22214d7e4c4930b26414c4e9898982a6bb4cf4168535ba46a106c4c153598e5a1c948db5357817202ec79c53558fe21ffc838535391c20f0c3b6535191aa22d4458534f8d9a49528e5d1cb139a47229a6c1ad03564b5a97dd2fb22994d2e2cf9230a69323549a3c8b711614d1678e8996a6071014981534392fa475c4e491d8a683261c10682df23e94b4e7fc865725a5441e25d910720b14cfe23d8f7ea67b3d7404a9196a67726244cb9071118e470299cc333016a0c3299bc69b0d4241c299ad0d523223af498553338b8616fc79d533188fa3dfa997cf4d20194cb64c384bd12464b32995c5110d12157425f87fb0a594b8e8c392e2a6533b1c767919aa64f262449186d524354b364c386d525994c96260855d0a594c8e79f8ff90dca1dda990c989236e46fc368858f1e7d3c1e8df8f07219d4c7e3f787f920e14c762c7922aa63720bc4188f3aa6331b2490f53178d0e17143405315930e130c9168ed324094c4e265864d20ff41fc50c9226a6231b1c92a52ff905e4bfa987c41b083e46b2986c1a3034e4032985c88111063cfa984c16512fa43a485b53079222468a982cf7d242945464c38989041e47fc8f38e4b22a143d64c191c3137a43d285ac97f216a4022981d0e723454c062e288bd11654bfe3659254a2f30d0c8bc52fd883624dc4c152fb83be07944ca52f9930e4bac972807b20a54bde01780bb02c647b297ac12d239d38d671a8e3324694bce4c5841b246a4bc60d681ab1e714bbe103920aa5db1a6c3419214a5d706640ce900ca5d3059c7ba52e783b248528fec13d23f9474e8e989cf23194b960cc819d1e794b8e199830ca22b17144609114a5c30d2420283faa1cf439c2078988a5bf25f401b819d23a1454e2e29152a5bb262c487883323454b6e018816d23d94b662849198a5af09341278f38a5ab20e441d8f3aa5a740b43298ff8a5a320e4373921e9df33bf477c8870a59f347468f908b1a0e33c467b52cd930e1fcc86952cb99ea3422964ccf51a094b1e66a8ce8a58b44ec66052c3995a330289eccad198d44fe89f913ca583303c6125141981e30aa931cfb317f13f765f28bf89fb72f945ff4fcb9f962f4a7ebcb95175d44d689a8ba8a4c32e545d4515d9f26457466b4f93a2763e4c661513ba27649847eb8fdb18ed44ee89d8caea4c349847ee92631879498692f9261184d497e92e925f182149767d9925d17f53ece7d9914117cd3ece7e58fb317a93f0e7a386e90eee1c9c3604fcb9f963f0c5df4fcba26a3f2c5d551359fa644d45cb5155930a05940b7915512f937be6f88def1e8201348098024a1373d0c264909aa57f208426f52bd9042126295dc8e30b4d4ae64718496a56f25244a352b592921eca959c94909b54ac64ad8492a55f256449552ad92b219b2955c9590bd94aa64ac8598a54f25642be52a583d60772951c1eb026d4a860f58058a53f0cfc13c529d867e088294dc33f01054a661e58382a52f0f2c13b529588420872826c42102893ede210807ea1e710ec0a14fbb8876015a7e4cfc91f7544b67e48b21225a43cc59c4fd39f923f4c7db8b22a12342448265265a4ca4132949cd731b014a466b98d7ea51f35c46bf528d9ab2359a945cd591ac94a266978fb4a50f344469152859a1e348a941cd111a414a066878d20a4ff33bc680527d999a338293dcccf19c149e66678ce2a4ef3f1465c4f9198623e4293acc331f2149ce6038c1aa4e3301460d526f980e3072936cbdd17e1450e8a18bcaa4d7450c5e44fbb96423f4a7e4cfc91f762be27e4caf516193f8e6e28fe29f8f370c7f14fd19b8a37227eccdc31b91))) (q (q (ReplayFast.packedGroup 6 0x4662781cf03130e3c249e6931caa4b17dc2c485bf23994bfe3ca92fe9f6341847d84fa79ec63e9a7ebd2671fad548e83890cd0d2214b2a90c71d0e363ceaa8fc913234954762fd91a2aa331314a8c551b88fe1d32a8cc6d512461f12a8bcd2b1d515456421883d2339543ea878988aa27013c8f65511a5de3ce2a87d30b0b1e486aa19c97d08f250caa86c58b2399542e49091b4aa1316143259228aa0f0d1c1a48f38a1ff260487f91a8aa0b0cd4186550392f645dc4d7909ea7e34fc494555018166058c9eb54ff9056236c98054fda852349c83254fb8d1e53b2a7cc10b0aca25ea8e5d1cb130553de29689fb0a5d53d65998b310216500c4bd54f38e26205c3f054dba9ca3e8c3f994daa9e31a744bd54ef923a46d2a76d18f1442484aa75c6cb243d53a666889e119a5539e4bd833900a2427aa72c79b04fe261aa71c9850e361c74a6f8f3b0c06484aa70c995077e067c80454df8e363f02a6ec985231e484c7be8a212391536e13f8986a9b351a4861c70b218548de4c5919d13ce48daa6bc5150a2642b29bcc81126f153564c286990d0a4852a69c97b102e465aa68c5cb108222a2a67c8170fee1fb2a66c701118622c2a65c97d23b226b48e754c9930a3dd450691aaa1cf439c4c054bd89fa12e42f994bca1ff287487f54c784fe261c3cd918aa98b260c5f9916729872ff460953ff92fa12049ff54678a0e519aa60c7eb141e1f82a5fc7a10f4a3ceaa5ec7a509a246629dac3ad2769456e60c915b17e62ff2868c27f08364342a5dd30b10f152e610c827d25dd4fee3cb93faa96f080c12e54b588f23dfaa59d00f102e3e22a58c7fb090214aaa57c797295b1fdc3f150979aea35dc8859096a9573024a0b8c0aa8b73feca2d525ba4b6164c4be54a9812247baa53c0b101663ce2a38c37d1e7a224ca3854a59a3a35ec6958d6d1d52528ea138d60a9430254a46549f87863e32a4ec68b119646d2a4dc9db23ed526634f9354a92f14542898f3aa92b261c106948aa927467c4df91a0a8fb261428a947ca923181449c8908a91f1bbc921548d85ae277c16a548b930e47d44d991f8a913083479e539d8dd64e72a3ece951d2251f44c2548792f6521604a82d6a90702544bd54818d121314294547592fa0ed4a3a547fa01e0b42a3ec6872666484aa3dc5fb12262422a3cc605126e2422a3bc7d526163d241768f3ca8eb00e48c65473922646a2a38cf491e7d51be375921ea6b34c7c9ac546d92222422a35c83928c547ae4bf91eb135e4532a34c50328cf1fec3f15465a8a63b32a31c7052631518646088b2a8bf14444bd50238902408aa2ec82d28b724d448454599c1e38348e85457a42a3df481a545592fa496c8e854538d0e1a348eb5451812a4682a27d0751efa40227cacf951c3e467a92dc12f24b62622a26d4451f1243b479e544b926a40dc4845449a2b233629b2c50b26c9511e49b91aca88b25ec07f808b22ed510e19c809505a143962ae90e4a88324447ff943f841e2622a1ed18d1c8e475aa1dc97b232228248ca54398dfe50de3fd87e4a86b040c08289949cd339a479e543392fa164445e91b8a8631c4ca16524b8126492a83ec98b080a41f2820c98b126e4102a17c50d0b86122c998514593121b248a251fb930e47ec4f19220a85b205c28887e0a2771ff480782f10fd54a267a68f3e9fb3200440389969fab418478c921ea26f44dc5d2897f12fa2e449d38fd5175a2f028b4d1691fb14fc69f89288a0cb4fc48325267a26e499a89fd38d227d3ee689b938d1f7244ec6634fcfa71a3f3a92fd1371f72497c6154fcda71a3f3293bd38d24ed3dce89b8f72a85744dc7ea5269a26e49a27c9d137271a3ee47c952c59f7244dc9c692c4a4c744dc7dc9262a4bb44dc7dc925ca2bb3ee489b938d22ba33a289acfb9226e44d2946cfb9226e497c6124fcba26e3ee47e54fd3a26e3ee47e94fc9a26e3ee47e44fb3a26e3ee47d98bfea4db49ac9365265a2d24992848d16921213d9e8b48f66a27345a489c538fa71e4a32945d38f25153aa69f88ea89f6b4fc46988fb4a8534e3c6aa5427a71e355aa12c4fb09fe3ceaa11c8072369418636b9061130d508628587ad0fc1507e4c3820f062609ec910541d930e3ceca0886c721a5506e8ad8bdf17d1506645a88b9132d505e33386631e7d50564c085ef0c9a3de2a09cf3f26161b9443b52058dd24e62907d20f144a4812a08c79d0f3e3cea8d9c937121e46caa07c97b016a45daa06d1db13a240d2a05c98704f640348295409914a484aa03c239047e3ce2a02c987062e414aa01cb330aca2cc2896c98719e6422c8965401905a4c2c8df53ff8d2646e29fec8110fd94fee3f987e2a76745a46b793b32526424489c93efa09245cc83993eea7f3236c43886e927ef3c649facfc111513c6637e87031e753c467888f1910f1450e197827b05a14fb645d88b0a7e71a1c4c0526ba26e49ac9f98ba31f1e4fb48a153f39ee6450a7c7d3a7171d4e3e6a888431aa544de5aa913716aa2d5c9c78f8f13014e3e097897ca26f262492d8b569f733ee42429136a71b4e349c78986a7e334d44048d32a7df372c7f153ed9faa49a275fc8fb11f221c2760cec11d7e465a97ac19925e94fae194830ca7d31ff418b923ea7cf4ea49a08f3ca7cb24dc41e8908a7c71b0c370921e9e033c0443c53e18096) (ReplayFast.packedGroup 6 0x25fc0cc817eac3f1c4cb0f5103a206400c8165633808647b28cec98b246627548ce563189ee4394299562f9e0a57da9bbc64b26ed58b63fb85030fc558ae04491a0ac5320fc90256279ede4852abdd22d247a439cabd562580665652b11d1ff2c43496c8d4561f8fee140c9fe53ef8a061a028aec6890fee140cafd4e759db63ba443b537ba3c64dec8ff8e7523c539ce4c4898b07fa48cc73991e69f2757d4ab595d31f264b1cb04915ca123430484893eeac3b30545f08fdcac37230c8eb5619902e1c4c3f256179f7e261ab0ad1411fbd584e4c589112a3958464be812b07764632b07ce1b0f2e47ca98bc69d0bde4c5ab06c3371ee1582e1ad835d2441547e4c587972a3d5826a748cbca18343046d989411b6943068608982a4db57d45ec926ca2b7300c8ad560793021dec3c08ff9097e5816afb95feac073df490a5537931620f48d8530da61a54dc7b65601880a262c8739303148a4692affc52d13fa14c28dac98b236246d483753839dd24e0aafec65103a6260aafdc613230a14a475b902eabf3059c4bf55f7a35240bc91651fd825647f2afacbcd2aaa2f3aa0dc98317ea3004a0d55f393160a4420d95bf931656fc91a55f1821e4682af7c41d1ee157b638787151e7557ae4c583412bd3262c20d9056abcf262444091b69ef726241078f7aabcb4b0489f55e19312083caf055e3890600f44be55e1880a479aaefc03d0a51577616c89bd05b5576e2fd8984abb304b48e855cd8e265732aebcf3b297e487aaeac41b22dd3f4e7e995d395e23dbc579557d97d62ff4abe5555aaaa2612843c41b210d57463f995cf9f7e48faae6c8170ef1572ea148cc8ab93230c8f355c7880a0d0483e89d524655716383870d1e75570e79c809305a157064c488bb236d56fe4f790f0ab7b0a8416d55bb8bee17e479d4fd39fa63f24a018b1ca13b261c3f9909ca6031c6c98055b9a08626128e6c5cb239956de43b8a2d10f14a2617687d3251156d67ae80952042260aad9c6ef0ee556c692d9228ab5f3f7c6098c289c9b393479e55ad85a2278c1695541a2d65502ad5c12b23fd56a69108e2923e93f7eab68fdea27f55b489f4fe1aada3f8293ad56d24e93e46ab68f909f2755b47c952c5aada4b128aed56d22b9533e27c94ceab4f261c79e900d041247caad2c4f90ff61fb2ad1c58f21c94a269448f3cab435684a0b864b21e9568679f94170c9a43d2acfc2152415567641e959b91b622c2accc2d705aa403c3778776ab2f390471f91ceab2b02fc02591eca75f47d48fb8209275d564e1ff84032aa1564620192169c370a0c3cd89869e0f555c7838ee91e7d386670c8e1b2265563e189827b061956362c49454ab1709ec1418fa2a023262c3cb9010ab13262c3d191acab0f13dc3448680a73f305c8ad9167273d56164bd80511ebd560e878839d20315606a0b8980aaff33443c58cd2aafb30545ef8fdca37721c451f8872a76f1fcc37f87eaaad335d46bb88952ad13d866688cd31ec24eda911d22313fe46eaabdd1ff24b7496c4c04e43a392390c899557993123dec1d78e4b9c96479aabbd52f23514236408908caaeb37dc6f98feca1b3334486c8cd2a7f71c249fd53e58bea4f927cec7131f3955ce8738405236155c604a833305a155be4c189310c9e48baab6cc372a5e30d2934d269174a2eb2ab5cce719ca0a0c3cd8986aad335d4a388d76aacf260448891a8aacb13fc99f556389fa3e5aab0c9890b221b54aafd1a7147e433aaaed0e707be46c2aadc30d06360c444ca4e639cc2398c8f9555982d24f6aaabc9892436289c8df55558bfa2602aa9c5090a1a3ceaaa8c19f03362652aa7c4bb233155364cb864f123648b2aa5c8b1143622a2aa4c97b06663e22aa3cb911fae25f45e08bc3274e2e8c93054ad9f7e52b2aa2c27f29ca52b44c351af927a46baaa1c9370bea24449ec55419dc23cfaa9fc6c71f7e487aa9ec69d09ee466a8b1cd191a36458c68192c8aa770a0c3cb8986aa7335e47b35537834a06a480655358d3a3dd2937c919243149ce939926f1812302c6008bf513ae2fcaa99c9891222433a8c0c28304f646027e2c7f30f2e1fb29c7c98112223b32765c52b1d9614a27e7c6ff0c9e445c8628770a68b3ca49a254279be637dc7cd8219065e0b4299acf6f24254cde4bd933726694bee4bf82e105ba4bac97d515f92f63e6c19990ed22bd4d7620d935c9f6b3ed4a13528b9f6a4a2a7efcfdf1f9d3dce7b98bc4a4d349a45e35427a84e4e3a9c6d4271ac541968328d171a513f367e6938d1f8a32eaa98cfcd196d50a67e68cb4a0cb4194a144ea99a5a3aa2a97c697130154b62fe85c50d0e484aa87ce9d2a1d41ee74d884b1fa952e68c48f3922f252e28d9c34d068a46cc4c45401a802262298ad31513013bde77b86e920f6286443d547b8f2e51eaa8cc8032a315426a848980a98f0a44a6352f5a5ea25f29edc0b327b5481637e9204a78b4f144c0552b89ee1a6c2b09190a69f20bc9a7535b8bf6262c2fe85ef26b54bb69768984a5a31e9c96852d98bf212f496c55299316243c4168900a6231e5498855278bf6260296dc24125b541ae41e898b1056210c8358988a63b439c49453cda1ce1042a80c04b2a014d963d29364a8d71eaca35547186fe51c288ec34304fa081c88e520fa41e261aa06d40d12fd3c262f984b50992)) (q (ReplayFast.packedGroup 6 0x540ca2680db01ae50f2b38c511102e5982b37c1d523ad59b62d0950cacd7022ca8152db809602cc96d5669aaa63cec2458f7ea8c320f4a305667907e48129e0d22d245654bc9e054618b8a5182746ce8d131159962c2859d2399440e0d591fca1fb43f48814e8d92464db2a3fc6ef28fd42164bd8095210a3d7c7459434a7cb244c9f24def806237ba842c97b210a3a34a495663812a524a746ce8d286959863f987090fd9597e490965d9236265ab2dd2c32ad55966363946eaab70a441998e732ab5595ea49897aaa3b262c489951ca49f493c2818984acab262c14395c6aca73024afe8c0aa62b4c5479f5651930a17142fd9212ac9f04241749238a7a33c1479f524fa49e20f49e8897d11b626142e29460a2bb0a4418c93389ceb1ba473a54618e025182b10d1e723c6439cb104fef85223fba96ec65f132d577e36a9100a60326142e29212a49f4f444be924f0d262602927d24f130955161489544a49f4f444be924f0b8a26042f79212a86750d47af524f930a260c9e8897d07260e5c2e2868f2406491c92793d112fa1a3c2e288db130213144918591286646a4add88352601493e4c487132be658b2901d55524254f469e8850313094f464c293d10f2a1e643cd9202a7a34f448c58984ac8f2864b23520393020e4c1cb8fc126b61a249094eb79d6e14b29e8d3d1130959360c3919ea7a3140c9e883930716260426286892af62604b269203131220cc46d924f2c914f46b2685fb13015936b26850313095936b268984a1a71fdc294564d93160a44b2690d313021314901898912461a248b5882b07160e4cabd88db0fee1c4c97f93d12ba622ec36a91172bbd434e4c0964d07260e5c4c190d32339577e23f8750a7a31a24314862f0d02558c7e050d38d12480c4c490d307320e5c9e895df055a4da2aefc30d0e26403c3fb87ecac7f4a3ca51963e9ecf3d9c848564d93160a444c08393072e4d6c4c25369898a4da2869d2031312434cb2695df2a760a4496e55dfac9a0a444c5564da1a63dbc901898907260e2c4c084c51246593441995df12f602d44c286892ace55ec909889f246e457287fd5fd1e79577e4c090d31ede26143449213114e260426290d32406262449186892352496c770882b1ede227c91b90e52bfe033caef564da40626244c0892321a620acb268981098a3dbc1c9838b11b6261487f86890dca4854928957aac9b480c4c490d32c9a0e2c1c98399073620ac4c58981124613147b788db130627540d589850d124854abd8ee12352496c2c896452bfe593c4bd918724161bbcb28887b11024572b28c58b1dda1a247958f1f24921aa435392bb256e48344a195b71102433440295faac9f26042af855d26d959160679644ac9b0e4c1cb882b1316260449188db246a106c4c189412c8e43fe4c084c51ede0e4c1c589850d1243fc90a957b0d3a25ec05a915cac974e9479e8d1305da3452b24c8bb0e0222cab23ce9f1d46574ab22c0cb2319590e86287ecac833d2c972563f9ada3ee66af95399af635aca9c9090aadb3a7475095d2a0b312ec82c540193123a74750858f280148de4c486d32bcd434e4c290d30bf62602869d55507260e5c86990e7246d415682a8080a1a726141cb839321a61e6c9ad8980a1a7434c2628980aba74c2c43d90930dca167c79f50d39316480c4c48393072e261440186d521a60a1c9ad8980a58f4dd423f911aac671c4ca6754f7a9ee14bc242918cac4f589c79f541d8bfe1804a0e5039a07258ca901d20313094b16962956aa767222c4488996a783496c8e74ec78a0211ec2944f298ee628043bb52fd890a515299fc48b267d51ee8458cf0a89745cc83953ab87fa10044ca52038a06480c4c08689098a17ec1c9838b2af6484c927c79710061c243f6900f12261a2492793fb098a17ec46d88a50b9a4eaca25947b12fe3c7c97e8f2907860a44a3c94cf240a440c4c1897b1f824c14ab8809522121bbc76392090ee6137487092b9292646847d685752bfd577e401838b0736227c2e2918d2bbe12149e093750a661e04afb544b914a17342e5944aabbf4634a3a95dea18343049d95169a18245a2ab5d56b258d57d6afa95d32ada3ee292fd5d32bea497a93fd56b24fd420eab59082a58b574cafa92c4a4c7574cafa9262a4bb574cafa925ca26b574c89a528daba657d49464fcbaba657d47e54fc9aba63f22853d5f5214d3eceafa95d31f6549aeafa926b17b62fc2824d0c1209141ce8609072ac7b55ac675563babea2f62b1cd5f517ad58deab58cecac6b3f04459562990061214294536990064da2901c981240658a2b13c6e52c4e4c8a901c79b07260e5c9ad868927a1589e5008772a7a31e64281879523373f0490950a192f61a7487290a123353c462d08870ac3f122c3b6562987260e2cb14961f1306260434484c50bde55ec2818f110bde1a249e8869d1f821a02788d18b12f60ccc2f786892426200c38087ed222e193c324864d0c9617bc34488db114a227c7e0950b12fe553c8628f5d0c5a189c3178f112c4e3c0443895031e7e1d842ba847f240555ee7bc957aa007262c1fe84152465587e4c5839307160e641cd83970836260434484c52c3e462c14895c726b646748738ee12352496c401920f262a3c1479f8f4908fe58c44bd8333012a43b416b901705de4ce479e80e701ca) (ReplayFast.packedGroup 6 0x22dc45f87f3257e19d433786990d3e1fb4b33880b1f8212f4aa652bfadf23a3495f897b016a0ccc4c089852a3a236c4c1870912fe10bc7439667130245d47e084bd12f622c445b88bf1186172c4be95f90fe6525c92287ed242a3d7440588150d06540cb7a8997020a3d5c48d955127814a96080819d23a93e4e28196c8a57f236c4c2898122ea260cb1492051f8158a626692d89d1b5be44c0897d11b6200c26289850d123a34421883d105620fc420898b13123574a128291230a14a423f847b215a56ec8cc92152cba3d747628f7d1de214dc4bd83332c52106c31c90ed24264824afc88a309b24afc4bf92a70d5649247998f2d0af6043ca7c8f3d1e9a45fc4d89322ac53260440191850d12485429b8b1d12f61314294847f1d8a42247be8f5d2c52262c1488da5172250ac934926d2c762f7c5f69273160e3f4caa3963917d2456c93a8c1f185a3f847e68d691a0625f46c1898317e653148b38627185255ec4bf8ba52d7a3f7c1dd8e6b07724e9c7ee953119524b04658913f2252332c89e963724f249fcb84963d19fa342c94392cf25164a3c7c9897b066625f474392132bf20c2c4bd88db233e45dc0c289b102224d0c1e381db254a0f327c9d003246645a47448d7b1ada528c754947b2e163e4a746c9850a0626044c28689098a200cb7c91850a5211fc746970d1302261440191850d121314294847b2df225f4b82969f240a56eab4fc9812a3a106c4bf88db22ea200c8c28689098a14a423f8e8d08f60a4490a93052d3e441c4bd8333012a0b5c87692890522106c4bd95710dde25fc8ba95f9060a02fc05e95072206461c7a396831f8246643808ec5241222c426e873125725b92944d5031f12467ca7c818725123cf48b79519025a0fac1f094cd23fd5c1646d89810d1213144c185ef2d92535434f89810bde1c24b3088b11e1a5c12b86d70d2aaa17bc2fd95f313055c364c08803230a1a2426285292a3a0a4446d970d08364aecb4f96c8a577485495d910722e94aee4bd95710dde1c24458873b243e3bc48ba94d11f824664762920909ba4afc95d86ab24923cac906887aae1b260434484c513065b24778869f0e1222c445f88b72a9a3c34b30570b96625a1e0889686ae13456466c53998b963f04ae29398acbb439c202962ea41b21c476e920c9e034ddc31486251e01441e4c08803230a3bc42e58689098a14a423f8563220e1a847e095c527c622c4b0288bf116e5972b4fc69d0c7618d4b4f897aae0f42b48ba5705917e5c0e45b954cae034c4c9a58f3eadff250449b95beaa9b55344c055bf93160a44adf56fd91123cfa7b0cf4d1ec15bee9e795feadf3236c384898529a25b44a4b94d724093e867d0897aadef459c5fa4e8d93123a347689518a3cb479489f511f9aea35dc844837f06fa447ab7ac8b1269222fc9c056ebadd625eab31d66312f543fe6048c0b03a243fab79c161220538d645495f9220625fa71dd3571c7638d4b2256f183c6467ab77c98b052257ccb76d2f3035a3e0ab75c09503c6524a74fcea51d3e3a8ca094ef786fa479ab44cd6d21824a4c6af8d5d21925a22815c7132b855ba64c085ef242a1a641dd897f2dd23f0481592552af648b477b891b12421edcb2156e9930217bc7a192452a0e189cabd561192f625f41dd952f28a658440c181852cfa501a8abc69d22ad59be0cd966e9e2735d46bb88911e26265a815d213242a17347e086290c4a42b481556e783c23e5277bc7132bf2210cb3c88b11e863c4c7e08ef724a95b963b98fada1c23eb2b71ccd10f0e334a8f2d69b258159b62f8966ca3c7478c4f791e4adc335b475494a29d573aac2944eb79d6e14a2b6fc6ef2b595b76096937aadb72254a3856d992fe2e949d3925cad7b2e444be897f174a4e9cb5e5449a89258f2b6bccc52d8550cea19897aadab4b949a156d3a1d622c2b68c7f30e121f8ab59c3332d655b3e13d8f6d05b55b367a68f3cad9730b47f056c98bde1a2490a56c785de4a22b62cbc12c71570e4568a4111513e6e7cd95c2ad873364b1e4fa183c63e829fdcf6f27f55b062649252ad7f1fcca4b8fa29f333e6498556bda4c2429a82ccfc920b22c72b5dce211c5e5232b5cd2f72a0225ec38487f3247d5ade8b880390e8d5ad627e94ac9f2f17cc7cb51e984d647a2b59c09105a14b1e40192c6ad631c04aad56af827a45bab56d6771aed5aae2cf88830b1e192c8f854a9a30e52a2b54d3f12a2e59eab53d0a717d55a967b19028ad4743b41688fab8dde3eaab50d2e520695a7eab886ef10e15a764bd8b1b28063ecab4dd0a71fb95a6613d9697a01a43ea9d2cd191a2634549d29288ad2b167c44a9092a5131f549445693a0de2422ae0c6d52b815a469858876ac3b2fac5f994c517fa587287dc2db05ae085c87d568f98523f7ab46c21905a15a2e583897b1636500c93156899af644e4848568782262652b42c09522f95a0e10c920aad0320ac9f6567f9056286449e88b9283241c44988878acfb02f4048919eacf74a3ca518fc79f8e45a2b3cc3492a0e501cb12567786fa0dfc79e52c79ff24b1ab3ac47f0e91556e41588db27d93e76a4b8f9ca8f733e4683916328f63462739c989052225ec99c831b06220ccc05a897d2a0239ccaad9551286a07840ea91cf2a06511497a93a302560244acf8f38ace725ec04a81e30836)))) (q (q (q (ReplayFast.packedGroup 6 0x3ea692d8fa8a8f751ec8964e139c3a384c7d3513f8202067402391d4a283450489f51e3a3c626227aac7f327f9511605a94f124294ece9d98d76ad83200ca40847b2b75524e866930b098257faab5d52f2425589611f9624ac9b260c4bd8333012a59348be92f0ac9b25ec199898312f6078c04a964d2ba94b060b181611e714a36946913eac4b058cb124e8986f20ddc79e54c99efa5322b56d6ad1ae958ae4bd94f92c5539ce38988a89fbf307cb4751c3a26638848e1557d9826585298ad3152af9497e92f8fde9fcf10147f3919ca5bb1d345198744a1f3302460590f925b959ee6b489891ab64324b3d4fc7a51e3f1aa85c803117e542a853d0a71fb545065ef928caa171a54a854fdd9056262271acfc12b0d5716ae295c2ada7473c4d491d0a26f44dcb1c5547aa8e58e2b1eccdb2c79571645d85cb0b9a5714b69562989ee1a74b6456738dde3e6a8bacff12a054c56b7b8c12a83b0c6412e4f0593023c14a0e8ee126294afe45f8695284554669b489eb2a313a36599810f166149b6384883327d95bd61948994adf35be44c456b59d2e5ad2b7cd1e713924782801c981130a400cb7c82912dea106c936897b1d1a02d419992bf11b62614384898122ea0a4420d897b2ae202d41318fa112fd45d6b339175108620f4835919d21ce59cc4bd809505ae236c3ea962903c625fab39d20f098658a40f1897ea2eb0a4438494d1083625ecab88095016a0cccb40898912fa45d4a6693f72bf225fc7a1967322fa4ce4a838e5b1c6a3ce2801c98b107a5472b14c97b012a598c8709176a4db59c44c256f593022614b7a926d130617bca6b8689242549b65c8942b24d249b4b1d8bdf17da49cc5f98c011302260c8b38c1724ea58a458e8fc92a8e58e45f494c5185e3f847e692bf2df20a4446d89851d1a1c24b40898927ca5bd4421900312f602d4199883f12fe25f490b95f911363f04b5e8fdd22823f7ca988e73197a4564664927b19ba58dc93f8e89052225f446d87092d02262490b898327ca210c801883f1f8239cc8ac8cbd113657e44bd80b5066636942f791671aba35a46818d83077632a46588cc519b258f467e8d0b250e4b3c9458c1f258244fc961956b28f63aa4a518d6d2526535ca4991692d8206246bd94452ad13a264c084bd108625ec4c185ef11b6535ca4992452d8243840c481851eba540c8bb8e89286a3d54736962123ce1a0c34590e71f9e4f028bbc2d1289a1bbc7a68ff90ee539ce4bd80b5078a0efca1a94e71eba491290bc3b90802485ab7acb91285649a4936963b17be2fb49398bf3180226044c19167182e49d4b148b1d1f92551cb1c8be9298a30bc7f08fcd1d1a25ecb7c833312fa25fc9f28da511b6261495f87092d0235744c48d8322ea57e4b5e8fdd22823f7ca9896f511b64afc74696f90e12261445888c322ea25f4afc898127ca5a044c483c5077e26c4739897b016a0ccc14889ef22ee3d0c04893992a061bbcb598415242e50d2739c2611ce55bd665e91592cce332493d8fc119ba12f4b1b927f2dea3d0c4bd80b5066617bc8b38d691a0659e46548cb1198a3364b1e8cfd1a164a1c967928b183e4b0489f92c32ad651ec75494a31ada4a4c289924522d25b047ae8d7b2112540c6ba8d771d3a51c2b7acc1f258244fc6598cc519b258f4b7a956b258632a401c915d2c22140c11f96e8adeb33f46818d0b250e5a046ae92cf251626048ba96671f8212f445888bf11864f946d285ef1ad2360ca3d8ea9294635b494987f30a261fb4405881522d25bd46bd957b0d063c4aa38c0ff28e1485e18d81d7242d45de1a49176ac53260c4c0870911b62614a6885ef0d3a58a4b6e883f2aa63f047ba56dd9302260c4c2962911b645d49028fc0a2ef541c9cb92f6a57f3a34b7c897d1d0e4afc421883d1056262c4c48291085e45dc20d897f2dba59c44c256dd92f60ccc05a809503c6540c16b90ed289a040c08296dd025a39aaa9ac5ef2a6947f60b091fca80f00e41dd8319280e0972b6ec98902060414b6e8ff09cd739aca1a93ab1cf247828bbd2bf108220fc4c28981130617bc8bb915912fa26045ef8e8d130a5be495f883d131625fc5c8942b24d249b4b1d8bed24e6307c7c88bf31802260c8b38c17185a3f847e685ef085e20ac6ae89891b4a20fc7438d691a06360cafc889b1f8244dcb1490592c7225ecb5e8333016a3f74b0e92c1185244fc7ef8cb32a6244a493d963724fe5c24b7c92bf107a262c4c08983130a20fc7e08e8d2c5225f44bf882b10863a1c1df89b12d715c2665e8cc52e1258f467e8d0b250e4b3c945924529263d740c295030206041484b928f24ca41247e88fe320e645cc89c8d7b1ada528c754947b2ad64b0c654803901ba4d0aa49c9832c5225ec38085ef105626244be87f329ae49143f68f091eba2054a498f7d0306485497393430d061a2c01c917126ea3fe48168931269545de3449425242554d6aa99534ad7325ec05a8f43065e10bc1488989060e4914b5c96831eba3ce4a81812b02060414a1a93ab082a478473c948ca57f26144c088db22ea173495f92052b754afeb7c8981130a54744bf842f0522236c8ba8e871d1a25f495f930f2ce225ec19980b5012a55c40f1917722fa1bbca268103020a4e647a196b1299a2624096950726f54afe46d8985130245d44c187091162) (ReplayFast.packedGroup 6 0x4c5e2f7931725d225f2bb3cf5d0a8e467aaedce511c8a471aa1ec983027645baa23c98b0c0a511abb1ce3f1c8e47aaa57c689130141de49b96b31306383e04a90ecac8b0d044c583a3071e591406f80dd01aa383c384907712f604044c2850328d252bca9d90532ec650f48065077a0ee383e1a08e0f131651844c24e0fac8a035406e80df07460e3c9a1918d287a383c1a9835122f559161d0834107460d141a1839d071e5d8cb22897b2bb64fec4c297670682262c4c0950f0e121fec85e87ab130a3f04b8e57678e1251a2877d0ef1315576e4c0897d10860c5c0739343231a1c241a983511316543c80895db2916386ca348984a1df1e8c87755dba5d625fab22c38f07465d8c1a0898b068a0d0cb2295db2ece0d141d08343073a4fec4c0834113165d9427c87fb0e1242f485f903f0a9a38d44c255dbaece41dc1ce83a12ec613e41a0898b0e120e8c4c0897d0726210c13d830d2e52403cad28fc50f56576c870848b27ae25fcadc917900f2501407492eb2a5e513aaedc98b0e1256943d587ad11b61dc4aed9005130a236c7e0952b20c622cc45f902ca7f709ec9715645a6ae031cb2293fb01a20d4c1a891faaecf0c5c83b57658bf62612bb1c341131651844c25589931624d4ac457618ee61c9c92a575fa01a522abaec2d7201e1db2badc35325d64742bacc19d009242d2aecc97d201a4bacaec57418e02230c1d8959ca47f2604488922aa9df1fd4a77574f8f2e5d12babd757131626043cb9744a087410c98753618dfe3d52ae8d0c32b495d5ebab95d1130217dc9b09757130217bc4c185fb2aaa5d3c21b95f2a6c31fdc281936108f256ec38d94acaba35d5cae889810bde5cbc4c155d1aeae57443cd8291130217dc2fc87f3218648faae8d7572e9e0d044c086870bee17e49ad8437218657442e183410a22463c4c085f70bf25d0421b935aaeaf1a3c28185c524255d567228e3f23c5392e72591feaea7222c90e57518a064c22b9dcf7d2e755d3ea7f89889eaf0a3c7ab574d81164682ba5c13b1e795566aac8f38ae930794b065747931617ec80855619312233cab05745931617ec4899722ae87464486a8f98ae2b25ecb159714a32746545089192ae83430c7b295d10a924cc2b9fc8172bda3d92b9ec4c520455cae0b6972a9c9f391472791eaae773da47c653b1a7623e3e7c796c4ae5f25ec02881e32e5d5ce63b387632e314896912922f1442260ab9bd5210fd94d9e8619366a9ff1c4ca7f5735883226527ccc87d10fe3e62b06c4192c195cce34395bb24255cc65f494c32d1d451e1da9146a7633f5c9d89638ae5f25ec19c9662ae5b25ec028841b1f420254a139186ae5705ac79c5729865e0c32b93c5fb0d0e46aab1ac8bb105658d2b84cbdf17d25c244c057258a225862902c84524095c8e8d28a4523455c864bd80b512f6078c04a8333289946ae9098a1123555c7e4bd91872c995c76344850324255c6e6098fe09d133f04b835263a4c62ccc598810f1d113f7646183bb1fba22c2b85cfc92c522c72744d4f51d125c2ab8cc87b143221dab8bc82b2c8d39e627f8e78ae2b043c79e571389ee4f02b88c7950f325c3e7e0902aa86b50d44ca81e101f941fe83f8982a4631a64918520da616486aabdd57b13014dee401937aa57711fc29556e59316181449b9536a20737ec6fc8dfd27454a2666e9636a20f57948b38980ad3f260493191672bc95c163a188b0aaef4d0ca2a95769d5728e47558fbeae1b216c43b4f5784865a0a9bdcec71f7d596e65e91592cb5457611e915c9fc750949e054c597d2531276fc701258d3b8e7718edf243941268248fe2a7df1a249f7509f8116427a92fcffb28f15bde75d921caaf71314344957aa2e70a448b95197899a465ab85d70b16655856b0a96f724bd507601c941ca6971a247bc53758dde1bb4ab851719ff2589a8b9c333290952a612694a925ad428e28890a2a9233fe4991848920014e969d28ea8aa0b02d4a8250d9aa6233227b0cf6121b149360d6924cab23075cac851af903246ba968c90f0dfe1b54968949110765ba2b3dd28b2cf541ce985931b10f1521620d9484a12f162c86756b993065abe20d81ab2d5d5c267ed9314a2530a7415182d6ac3b51548d45647ac8e3a7ab3dcea92cf54166a62968e9cf3200c23d9480a7573f2493052c399ba58eab70d6e11af558f6b61963d2afe4b0ca5595e49cd732a493f56dd905a51e2789c93f0dda46eab74d4971ea9584604a9502a4ff44f48ac96c29f9b43f4794509d8fe642745039210a75f261c19093aeaa7f1c1474d953ead6b3a44b5a5665908217dcb32533f8e0613d499f5275a4ea3f327c8cf911f9949de93a92769fa33e4493b5049a0923f42b1bd63724fd51c6b1b8cfcac7758dc67d4f739ee658ea934d2692c753f866178fe0ac732f0cb1c56b39282107c4c155fb8c2257ea7f3cfe7131554d6a9a89849f273e4c4c25599a91a5662b64d6c9130959f6b3e897aa2af455c4c253c1ad9226127e7c7972c65543e2fd8984a8c3236ca3055d5abaa260aae3d5c71315421e843898aaa7b54f44bd4ea19d42543a83dce9920f53f5674c8e9b1fa9588638f8250ac5358a44c256f386925bca90bc42f242d59b6418966c9bdf02cc6f75369a6d2261ab01cf6f2c0550be381942eaa5754ac4bd4fa5a1c23e927d7d25b1f5d)) (q (ReplayFast.packedGroup 6 0x52443ed901f200e3b34350848b0d364004bf987810d165df2766c97b2fde0254806948505ae5acc8d8549192fe20b48fe891124ae496caab88830bf651b4a48891112fe04f4b0994792ba95246499886b12f6205ca4890a3200e3b34775931ea00f24447a296f1292e496c093812b105a555c4409007105a24442fd86ef10de5774a368ffd201a407c9ae848b2fdd401e46d925b122217ec3bb87810d125df2994c97f2b0e25f44c089110bf63d14b7894971efa078c982897b0d16205c1d0925723fa496c994897b102e20b48038f992aad4ca69948ec3247d39262e697eca087407c82151b38f2e1fcc851897b012a078ca8197ef13021e5c09e85fb300207348998e2b0ca246cc92b925b1c9248f479e868721da25f496891fd13115bc6374946aab0f093c126824712fe0bec17a830106121c7c96b8f43012647bc7b1958712f6540cb7881e31c4a4384782924b1f0e261c4c085fb1226483cc008f550a2a1f74a2d8f9b22be0b5c3778f4d0faa600a7aac97f12f6078c7e28f552f421f5446d91769e0b024c8f78f632b0e1fec2818f0512fe024c8f78f632046140c3fd95032de23824870897b1e86549c4c086891d8e405c24297f9102220543ed97fb300a25f40b28f7713120ec4aec97a1108e4c3ac02cf3b0dd2236c3b957f9abfe15e43fd8eb71d8e25f40b287ed0f46407c7bb89890762576416c86ef0eea40943bd877f11be5fe2782c9870f2e3c144c058039ff21dd2c00d6b30836547abffc41d082e5542782c9871ec61a244898e791d6e3c12ac3cf43102e14447e289872496549c4c087fb2b4a5eac34487ab2bfe3b1c79d85630ac2561c350853b20021dec3bf914b2bed561e4c085cb2b0d5ff680695dcaff71e043bf877b0efa02544c085fb2ff23d8c25f84c51ff2261c7a6900d05ae52148fb96b321ce4692bfcc9812bfe58142bb914aa13b42744c357f7a6324bfc3d0898705520b5ab49d14b2d255fd6374904326e95fce81690c520015fc680f95a4afdf25ec04a9548acf7342cb61967aafdb262cbd8883325d15fae4199612ac5f3adcb1751d3a3a625f2bf4c5872aad4d7e4c4882d12224d7a88cd6b322314846b639210abdf57bc7b657d5afaa261ab3dcd5b2cf55f9e4c095bb2f6246a2b99c9850b8a5ccab3dcd03259e44b4b3d4e4da29a382c72657e5ae46262abf1c98526665ccabf0d78b26d70d049b555399312356ca9c57df8c1e1834aff57dd862a0c3caa857db9c4e38748e34e239c5e388c8e357d98e623fe43968ecaaa73357ca9c57d78bf624448d855399ad24324a9c57d5840648828b5d16b13015f4e0249008afa325ec19a80511f295f3e4c3831700f24882be6c9fd0e9545ae25f916aaacb1c347e09564af97081c8f05713ae262612ba5d0b5229a0124ba557b3907a5eca705d14d1c163e32be4c511102e3d92a6bc8db29ae39ca7bad18f143e3dd2bbcd77911595f1eb9d91db939e476abe2c6890a5614b423f84bf26155f0e17191f6af8326142fd947d2e654e3e4c085fb13021644343938ea49b01e492657bf8d3a237c8d757bd944618c488857bb93064e042f7907ea73717149cd57b99af635b4a5195172f6f422c68e57b5930e09f410191f2af67236c389954a9be737dc6f98fed08360b42bd8d0e712224672bd7d2410a6214ac7b1880924415eb680783330fc95eae3fd936eaf531bbc37682d4af4f262c2fa89371ff95e964c3831f081a083c8fa57a3a62a5a3abd0d00f10220b5a9f9cf6327e646a2a36c5fb28d9381e7b192209c1b383470391a09c8f38fc723940ca8e751cc4c0579fa12621c479088d7132d5e764bd94a71e72012c7af578baf162602bcdd0e10ed95e6628a85132f295e5e3509006a86350c42e585cd203d565eacb900caf2b3fec79d901f24a954ce3cb918aaedf389cbb75559930e0b8c71491f6a3134624aac52f582ca4bd2bc7c1992f1d448e89195330b16407abc9d01f2a855e4607280e723ad5e3e09d914caf1b3f04b8e52fb92fe4bec806562393120ec4ad5d5ab1311427e4bd80ff213d44c6a2985fb2262588abc5c9850bf65c74bc587ab0f5a3f02bc5c437130a140c3fd8fa2af13496c2c891cea26317eca2991a922625152bc3c91128b94bee09d92faa8bb1e8ca2e5785930a1a0c34c9214af071a7c803578192fe05941e19758aeff1bfc7e2577d9d9a4e0c79f577b8836510a836c8bb20d95de652188aa9c5338a470e82d69c5b38b470f82d6ab9f5484ae7549b930e526c8fc576f930e38bca4d976ea763499c4bf8ba5175a4ec2bbbcbe92836300c9cf54378e1250dabbacdff1bf2022c80682d6aee713143fb852caee3204438986ed0ed95dbe7178e2723f156f614d95bca66354bcaaa9212a7bb3cec9ee9330aedb0b8c04580ff24714bd61d892f4acd3438cb3455c1ab82262298acfd324ce2eb4b628beb1f664c544c0566facde25f2bb5cd7b212344e484857699f8253b2a82c3172a09483e7b18079241d3e664bd930b1f3212248c8544f8e6214aaadcc97b06664b5c17980912a05546e3c0951aac2b4974b0a566b92f603fcb35528d97ea4a329d9d3b31ae95bc64bd808f2de15b4eb69897ca7af036406e918c9c6b3ce496b9594aecb195496952539d8a494ab2dcca92cb54cb64c387992659543e16a86ef11b621da98cc6e926314ba64c5901f2345) (ReplayFast.packedGroup 6 0x5d1c4c38fff234646c43d1841f2ae1561e4bd8511102e5dfc4c392211ffe0f9c41e9586ac2358444bd5587a3461eb47e088db11515bb6979897f05f60bd4183830106121c7cb7695872f0e0c0418396ed25e626144c0955505f61c7c28892ed2fda385c79c91df035638cc7a28e171f063d8c28895550e3e1734724901f131259c44c3883d235a4c0c79391ff20c20a94a3087cb26ca575aa30d0611e8a173480f9555261e0b5ca30974f1f81477e41e91deafdb55544c089850e3e0c0417a82fb060e5bb4bf68df51e8606b471c8e5125e61c7c18083072dda5fb47a189811c723e1446d88a8af0f25ec04a81e32a065e1c4bf81e3012a5bb44c289812aaa1c7c70b8e251e723e0c7a28e3303565bbc2e68e49107a473ab77c9852aaa5c72bc3d787130a2604aaa85cd2dde17342e595551c7a38cc0d58e49131220f4ba391cf1bfe502ab77cf391e8606b47285787907a236c45451cf9312407cba392e9235a4c3c4c390e726823cf446d88b11186409c49b95daa3bf236c4544f27a5d2243480f91ad0a22230c4588f2711a65a4c40691de9ca33e14ba389870b963f0480f92e9235a4c3c7ff9061243e1bbc3e58f9aa3bf407c97487ed0fde452a71cc9852aaa1734b8e57ed930a561c18083072dda2604aaa8f391f065fb42e6971cafdb2614aaa971d0a2220f497985c5060e0c040d595551e8a5fb44c4901f1c6638dc71c897f05ea1c7cba392e9261e261ca058fff20c251847e0974f23be394481388db118622c28efc97d0332477c1aa9447239e576ca979304ae9f55547ae9370a8c33d1474c9794ab0f0c0418396ed12fe0c24bf789852aaa14444c08689242617342e5901f130a1c7c3fd90a2addb5bb44c552f3930a091c127824d12fe0bec183830106121c7c979897f05f60bd418095872aaa4d344c09461036e06d409e813b25ae385cba7958728c225fc09e92d71e8606d44e689812aaa0c2438f97ef2966144434492132b4a1eac7e0574fae9e261ca05900d13125e1c16b52f393164bccb77841b269a210c1cf838d072243744c490f1012647bc87397f71ec645546fc8dfb2fde260497e924b130e4b343f995610daa1e444be910105ae067401a9477224d45564c5841b21e2260404991ef1ec63d0c4c4841b22aa3d8c873898912fe1fccab086d5056225f488092cd0f8e38a487696a31e7a4b94111813b23d642d49508fa4a2ab261c92587fb0d123b1c79d95bb22a9449ea2a9556a5fb3d244c4902326561fec344897d261640a40ce92fd2aad45562c58feaa8c3561c4c0955512fe0c24a3097ef0a2245543449304a2ab561c4bf946106125fbc2889555130245541cc8e0aafdf25ec0f197eea8c3561c4c0934d2aaa25fc17d82f506020c24a3091272b0e518438f8511102e3f144c0955525da4d349a996b32f2e5fc4a9b53538e3e0c0417a9587130251842889353102e3f1497a940b2e46439c9a08f3d2c525f6ab91d5870e3e144412388171f8a0bd4a058e1725ae3d144c3900d2aaa4d3417d83012e461e8c80f95dd09161bbc7fb52f58e3e144440b8fc52b0e0c0417d934d13025184aaa8987201a262448892f5037606c41279587130226241808307269a55549a991c701264b5c7c18f4510663924b24512792f60254a8191270f2e5d12893c987224e4034873891123ee47d44c48e252911449e4c3900d2e4625ec04a87a305ae5acca9b57f1930e4034123881705ea0c0438f90e7121624348fb902d1c2e400496b848b1e8a5fc297ac2d70f4624d48d2564991b659229a9c5112aaa1a249825461848e08f4127958712fe51844be816513024d34aaa82fb06020c2438f8f4d03324d4c4bf897d03323d340b283b1025a4bd4b6991d12a5e449ca2f87fb0a061214020917f0a563b2c7dd88db21c23bfc7d297ab0aea58429a9c98912224d4c40b851125da46cc7be81e3285e43841cc90b4a85f43547fc9000a367205c488897f02ca45fc46d90e10ee25e5c4169723200a1f64a4e902ca6a725fc4bd809503c647ac8cf90e1105a5c8c8d887db083e4dd49a9558792fe0bec17a830106121c7cac38f45236650bc99489810bf65e1aa17c989068a495c8fe898124b604a44be85fb0d0e517ca1797ef28164fcc7b19022a85f205ca1797f0a8bf078ca2f53f3a8164f9c87393f2a8bf517c9825329ab0e3d144bf8247047a1c7c184830105f646cc4c38307130217ec4889329271e1a1c2c888cf22225ef44bf95871e8a091cb789497130217ec9948687260a24442c8871f06120c0417d824f2366261c9f988cf02d604f46fa82f5105a52441c8834d22f2382cbc79613219e4034b0757bdaf7a1f6480f847d1dc95ef641686870bf624442c8911112fe233c9c7813d0e3e51b4b0997bd21a257549908f0712f63fe424488172001583e830960ea653260448885fb0e3e0c2418082fb12fe091cac391b3130e05ac09e82f512fa4ca4416949107220d34705978f2306584c8d8900d21c21f6c499841f125e24dc16d9001200e0b5c87a916f0ef61dfc3c0808d1c9a25ecad08e630d363d8cbf9868b1ef1401e994897d130224442fd95871e8a25fc12396f1292e1c7c184830105f646cc4c3816b027a401c92b884307220d34705978f230646c480690e1083e4cf416b549192fe20b448885fb1e8a495c8fe925b024e555c43e888110fe))) (q (q (ReplayFast.packedGroup 6 0x522c3fe831706424e8c83087472d6e474c92d8fe913025db4afe86890a4a48a27f4d72512f55cd620a9734a973439c20292e8ac8b59ac79e57f58b8a25f41d88987114a57e44bf85cd0b96067488196d303ae07544c0812b2fea17ec80f93032c8a011402394b91fd225ec18b94050a2258a48ee92e713063a3c21a83c106623df4af75645ac8a22944c385c512fe2604bfa85fb0b9a172c80f930312fa57e4881819d1c12140c06d8e6f25ce09ec8ee8f7d07824022737c1010a0653cc4bd56458b8a25fc4c097f50bf625f4afc83b1033a5b4c0958987006a591488188a5114e17342e58e6f04fa09ec13f8281292e17342e5901f114a17ec4bf952f28be511c4c15497a8625e72737c03512fe06748ea8987203e4c0c0ea81d71cde3df49738511292e25ec0f39799130e4184a458f6d1ce21b24b7c4e6fa03e261c4bf90091cde0f047b6948b280a4184103942d2f2a3d0cbce57f58b8a25fc4c0898712fa00d4b2295f9220606744c597f504fe10148988e0902023f344bd5131930e262c202827f0b8a25f401a964512fe2604bfa95f907620674b69812b220654bc898911d0092413c7e6960329ce25ea898c9871316101413f85c512fa00d4b22897f13025fd4afc83b1033a5b4c09591031142229c89890e1008a011c4bd8511102e4b9c3b6869d0dde260caf5919d035a0e94a8851318b8a25f44bf95f92206039c2e2897d130e00d4b2289812fea261c4c5840504fe17144be95f9076225fc0ce96d3025600d4b2291031f9a25ec8988f5f1efa140c97354e7a9ce02448c457f5aaaa5fd4af489829f9b17144be95f90a224b9c7be869d2012260c1cb919ca263261c06294a7040e47eaa5cc97f008e50c44bd51dd8b8a25f4afc83b112fe47f49f3819d2da604ac4c0803528aa261cb22910303aa075ca97889f1142229ca028f6d077a47747b18079054a031406992d7074e4f2417e84371e7252e44c592ef0bf644c437782c524522434a818e031f9947f64be812d03325b4aa02c317280a47d403c80c5040e4b5c9e48f38a3bb0c5ca0f91fb20c20d5c8ee87830e9e27f43a5551d93165044a8e50e9a42648544bf8f7d00a23e34874816712f93b267688ec923255bfe3448984ab1f0cccac74f739ee62edc934942b17222e3c4e98bb8addb1e0c13a5761ad66250a98ac98705061ec29e3c8090649448e8918988a9d7537ca75574bae9625fa98bc69d262d4f7686193dcac2b58544c057158aca5c529c4d389278d59a67e096689f973f2c98a4e35ae5638d2bd1cfcb2f455da6bb489849fc73f8c4c254459ede5112ab2ce912ac941de49a9076aecb3cd4bb25759aeb225fabc7d78f12fd4c664179318afeb17bc4c25727ae4e26129b0c79126c15c76b8e8984a28f08d48a34fdd876a3f72ac8c3232b2146be35091aeacb31e4cb2c504391b60f1a840c98b210248d27bacf7513094936146924c9c2b38540628fa6aedb01ecbb657679efa5d9a8c9d19312f553b6a768984a6fb09249be51aba3562612902c79d24094afe48692beaa7f3a54a9f56f5adea5b3aaadc5cd13023f04add84b91fd555de4c285fb0d1246aaa75c5cd1f82172c7df94ea9f071eb49b852f3a5e625fc17d830106121c7c7c1897b012a078c8cf90e100a255dc4c2955b12f6236c41e959d29a222a42e6901f20865fd4bb0555baab61c7c4bf92f32dda3e0c18482fb2aee0c1c4c283012dfe47f472f92f32aee3e0c4bd897f06120bec0f18095233e0144870968506021c7c46d93752b3a5dc43b9873305a243b494a9620a3fb25ecb0881e3012a467c02897b312fa47f487096851c56236c9ba883d2b3a5344bb8876d0ee622a4393915f0fb61f743bd87810b9a49547a6943d1e7e3cec7848980aab7556c4c452959f564a5412956ff92f6078c04a91cb039a3da446d9375107a5bfc4385577adda4bcc183871f2be6556c4c44f83adda4bcc183871f1f06261438f92f3107a205c46d88a929a2173480f95a49f0757ccaad89889c93144499597ab26d9477eb7989889c07206446c9062a68f234c9a34e0581c64632a7bc52d2a5e53dab76d2f312fe0bec17a830706020c2438f96ed1e82381470182492d0a25fc4c288db102e5554b5894d10a222624b74898723be210c9a488b12a96533445f897d130239247c1945528a647441a992ed242a48848fa86a11ec60b94abb92291e4643f4bf989970a763c9a8efc9812d62262446d94d1102e477c4c5901f2b495bb6979897f05f60c1c18083090e3e5bb47a38df70486396c72f88db2f0e25fc97996ed1cb6090c46d8e592aaa0bec17a830106121c7c9368fe7107a552ca66897d2ae226147a395552b0e172c2e68fc10a223d8c80f904323324d949c5557192f65fbc04a81e3233e4384bb895711be65acc87b955d1cb93f9e97988db0e3e20f445457879316106c4c29787102e1444b5894d113123f9c4c396710f323efc7e0848b22d93c9e3f792009c93210caaa90e707c64ba27c1c98725d64d04972808d2b4a52fc80f82d70836262ab42d68512f5477e46d94d12dd2261c28888172aaa106c976840520d646749a488b1203e418c45f90a32fdb1fbcb4956e99f7e59c28b6d16d20015e1e46d897b012a078cab8919f21c25dc2ac3c9811e8e5554ac38f472aaa025441e978707ce236c6f9922111521e8c2e596e8af0f) (ReplayFast.packedGroup 6 0x5af4b845809b01226044c2869d1f255cc68308209041a41b44c4568d9e723fb4b465809b012260489b97312ca6260c60f968f17be25f489b96bd17d2530c969955513aa26044bf8fd3160e601c0f189850d124e5c8a693db25ca53141098f472e3a3f04aba936528854b4e4c0898509ee1a249695809a26e5c226f9c339012a08646f952d391b64b4c4c0580782ce5c72930cfd324c14b4eaaa92150e0215342a5913727261dc4b98877b29554e5e7e48b1d130a13dc0d581ad2aaa4e5c90a854d286d42ce06f8f5eaecb1dfc3be976521664b4ab3ac64b222e59d2c02c051066a595ab64c5032d915fee7fc9675acea4eeabc8d48b130e25f470092eb2f224e12700ce011bfa5d7c4c357f993121b444408ff6ae632fd45ef8c1f2e614646a8d878108fe46429c2c97d2b52488497280e323ad3f7e86697c4a32f1ba48cb54c5a98a3f7a72fc97f0096397c0f180952709549e7308e6705b5531697894c4a987260c5fa81af2985465e4bd9553232e3cea8bbc4b9202d4ede7df93b6b007307cb6554c39812530a7fbcff713115c26b848c1f2d1d516e4c38f6d29153fbe21b8feeab1320b4ac44f55a5e64ce2907c69f27013e1e488882d292147a67008dfd23d13c161489374ae9310ccba4555faabe2622968c6ff214548fe4c5843725e23fba761c875148621ca7ccc9850d3a4852aebc6df0d8a575a717cc01182d5b5e65e91592dad4a8e95184129c43388471782d6a6bb3a444c086892b7612e42c791a89ffb0cac16e95dc9dd7163ca094ecda1ba451abfec27b2ff9539e7e094e69c9b04e481a50f58fee401e2628532a69726042fd934aacf733cc6818ca922b232c466e8cc52c7659ea8c1d0e5224d4c867b287f70e3a3efc3f3553d9eba0234a9e8982abab4c2cb8c563391b65c44b194ee591b61c4c458560f8e125a02ba1d74312f544ce89992e4ac6b1c24b1a4e29930e403479e8e29293547a6806820923d15246b59841b23615bc609d8199229944ce4c1808d22662604b59841b2fad48d692d91d2a103420491a89870f364edabdecfef13154a562449294a71f00dc0ce91d6a24f1a24893508d8ff642328dcd1b912f94fce3f88996a6533ad43bb542f9ec648a28d9c97d090246f277fc9810bf644427ddc1a10bce25f2a33c70928cd52267e08e729fef46dc50b91c0ae471f9451e87e2a1871fec86151058e1222ecbbc55a390865622b0acbdf2c2959b62e5966ca46f262449192372b46441297ac9890aba157c9e7891926d9539e87194e69ce7236c7395699865e5a62aaed6b32ab95fc638994e6af2f26044c38797122658ba7e2c7131f894d4e4c3900d2935382e4bf900d1c16011c1e0930d28193f16a1894e69f4b3fec79d86e9243e1c9c79452a1908a1ba47ea5127897e57fa9ffc4bf1e7d4cce4be9333119e16449ff55f192f6011caf850f7918243daa33c7fb1ede519c51e87e4a8ef407ca3454678e12519a99fc5cd267d4406986974aa36b452c8da5561880a09fc20d83faa59b578c2ec918cafa725fc0ce97d2a29f083c8a74f57840e3d5a9b2c4b926c940c637f9030a5fb0ebc92783a6a37312048dc51558402567abfbc7132f9138f62029149041e22141b84edb92fe451c2e2897c9daf3b5c76d5751aea226128e7c989080a59dc77b9027025a3cf277bc989041a3bda85bc9850b8a42dab77c9871d7b10149f357c3930e01ecbe15191944e1d2276dcedb2221435686a91911d7a3cfabe0c7ab0f5a261499997c0a87f261c8738911287e47ea728d061041e2624985882d243558f666296c32c7a334a7edcbdf13022ff47ed8bf51c735c2cb5e576b9ada4a44bb555399ada54e2a94c7972a51430e86187e4ae9f25fc975914cad07541c79c8fed040a5a0aa30c9850d1256ec90956bf9f7e5afa72ec16904824efab09c98b105a584a87bc70921ed45364bf914d136240d287bc5c52ef138ae41f871b1161387e70f8e2b238d53164c08bdf29894e2e79d86e72bad561e4c089131cef13149164e539ca639dc7408994aae3205c37f95a49fcf261c18b940aa72b213c9ca51a384fe468a936c9811ef243f448f88cb284547be03b808523dd39660238f5eaf0f3d8c7bc4f278e923c8e513874cac430ef41e08994a82b260425f9414a52b1e0480050df9312081c86f5771a4963ce29c9c7812725397e4bf816303c6012c8bf5511850e10dcbd85169a2d63cfabdcccf71a1a4a1c9f8928f2f7245a2a73c83d11b622a29face951d2220f446d93f4ac7b5b0cb1e878519a1580e8458d189f9b3df47ba513181a22c1a738c97d2bf24d0c975897ea92f030c06492209cdf121412c874c9c1325ec20d809503c643b48d08e2d1e7957bea7c92389d1f5acc8dd51dd8a062054a1c53058bf61a24982562f930e140c3fb8689098a58bc8c2506391be418abbfc8172efd50160f18051032d3fa687093e10ed95916bc7900ca27712e4aff5063903a418abe6d7cd0e9d4fa637786ed2bb94c0e20d930f203e262ab5bc3311ee15fd64c397f52aaa26042f785fb2bd6260abfac8a7130e5fd4141827b28d15fd62e2897f12fa57e41d891fd130e5fd480688a5113e229c2e685cb2d6e17144bf897d2bf20ec48fe89872fea229445385cd0b964c0c80f898b080a039c9f35303930e403498193e7292a4fa4066913b2c895adea5c93e7292a)) (q (ReplayFast.packedGroup 6 0x5872a97d52f24695a260de81bf206943c6873891121e14406880897ea71b4e34b444dfd865e37f410b97fca2030b8c16f9100ae6720343f787ec9e6b452c83791b0a8a325ec0f194509e5f06740cc96989e63261c13d93e6a9e34b9417382eb2aa1587e74895ed2c3d4496a12868f224943a687494f1242944e6b0a941a9f3f01447cf544b8daa1fcc3a7504989021fec3a45265930e09eca0593411c4a3cf2734d5e11c9639a2948d6ad25224994824944b227235ec6b48d6c9e673ccc7988f2f1e6a41bca364fc99f9258e45d293aab04f3f5cb0a9273303e609a7c8cfd72c2a49cca0d9826ade35bc44bf4ed38cba3b3c7698665132e431490056758c9a59d2b1dccdf2c7551c666f9470ac6f337cb1b527999ba51c2a98d53124f15a0ea988ccaa85350a493c4fe1982a3f82b47cc152d1d3dce7b98beea4d73dcc9355269a4d22fb2b0ad26917dd3f5e934926a9fa73f4c7eb52679fa6499a7e4cfc91fad4b5e13d92d6abaf575c79d4e5f8166397a7e5cfcb2c2939c62e28e709e0b106c782562fac5e26027f4c04f1fd14e2eaf6938aa027404cb415537883654da7b8c33b1ee1577eaef8986a32b46544bd57e990625fa29d8c79727c9527ea4f897eaa3f547c4bf4e1b8f46386a868d0d12bd54d7674c935c9fdf3fbc4c556c9ad922612ac4d58913155d261e297489eab09ec7aa553d811654f2966d25b25995f5ebeb898aa87f244ca1f581d8a0650daa4ec91f293959264159648aa5354a44c557ebafd6262ac0dd81b13155946b288984ae4f5c9c4c250199316106c0d6829720315e6e46d979ab05340644c551e9842e47a2ab2ce952ac93a9674e8ea4ae17204ca5f87eca1471bfc3f98fbf21454ff637f93fcb043140c60f982113165c2cc148b1d1f92499c934981d0bde42dcc125829983e58a4c0e8ba51ee56076c0e9828ae175c2c89b868927623f2458d8f912e6642dc9cf85f70ce2152c2a690c30fbe4f7477e915d27354e7e2e2918e9f234ec47e48b1b216e17e43448f910bee1534ae84f918b8a463ab85cb1d1f924ec28aec43722b95cce7488e992e654ed660f8ba51ee6260c5f993b52e163e449d8939eb04320f4c1298210b9217042e2957130316086c1288c10e12236c459503f8fde40fa71cd7cf1e7160965d28f73226e607460f8f912d96609471c9820a8ef1c24a3b5571a03e55c2c0ccc21174a3dcc58e98191f923e449d896cb17de2f7cbbb58299f226094b655827ad963e429cfd39f2d9560965f7941ab0473f24933582197de2fac8ad581f93062fcc8b38e2eb03b49ac5f79272b03720f4a23539f97de30049cf5819a4d6606493957138d3a5c4ac0ccbdf17d94ed65f9898324d649c4939916717c22fb2c0ad0ad1151390e4169490aa6f5acca9b534d92f602d41998983083602549a68e43289938b64bd808b1c5a4682883d52f235551ce4c084c528e5497692e9106acb31fec2819722aca31a1cb28580592f6078cc025223a44625f2b50c97f12f60dd41be837b132a079c7ca96a0a51b40b44cb88d70eed5f1e4bf8f7d1ed25f1aad8cf632b61441e883928ca06f3d0c7fd86ed1e7640dcb2c8fd52f9d3dc60f3841908663dc2ab9c83d0c0a439cab994790f3a261aa4ad495130d5fee8fe8ff09def26242028ef72e31516e139945a9e473fe479197fab02f236c4384e4f9312236c1c4962110f6479c0869676a3d73da48f58e4f03ce4c32727cf691c9e382aa4ac2df2929516e0f081e728b538064bf8989130e09fc700948b05c20b74c0b83fb1c6638dc8ff91e1075a605470581e103ce4ed2c0ac6e93029605e4c482c108320b1ca8181031fe24ed4725581586fe236cb8c581387820cec7b8581187823dc28b1d2cb22c53d5618b8f54af975f2c4c44fa192f601447d0580f85225c82c06d02d218a1ddac05d25b2da548fe4c1809503c650f4b298ff129863cf2bdec843107a5ef2b93c5c52e4d577e49195deaebf261c13f975ea023340c896560399e6261c9659602a8cb2604a2a9464a6bf2624488882d26be3cfc5138ea0a6534ca43b64f8593163e148084df589023b2a989c9830bde1a7498950d1af164342a9dc98b052210dc91953198dfe1eac98c54e5a9ca54ec4c54df79bee37c46fa898b21ba48faabbd5771301510ead48fa724414d964c285c529f54b5e12692d726ae01e4865521d90fa4872918c6c91e755d964c19765246240b2bf4c8832fd155d611e8437074d5d8e390872f0ee1547e028904ea9f7261428194faa903140ca40574793165d1c522951e9c9f393cbb191e0a7a74f4c29753279312162c9934f8da49a4372ac0c8d3116e22ca752cea52b01443e4c08693221d526e1f683e32935476e8ed8f8ca98b082c79e576ba9465daaa9ccd69251e54e2acdc7132b35530e02380fc9c37386c3cb94c32bb94f6e28190d2a15722ec36490aaa72f40b4be651958ac6203c8ca5019a1e227c480c549f82ca527aa44ce951d225222bcdd0e104d24092c02c97b300a5e6cb2b50bd8ff642f2c03d00f102e595a737d0611cdd5bc6b789708a5a712e47e054c385be261ab84c41b2e1158361e2960caca7260c0468e2123915c2613f9696ad7b5bc44bf538fa71e25f2aa3c75f2b3951b6416946ca4f70eec2e2897ca4f349e493d960919916026c048b1b1f92551cb5e9708b013602458e8fc92a8e) (ReplayFast.packedGroup 6 0x3bfe488868926963bfc25f858f1e45409e4c386891312083ca2090bb24b60b8c16f92eb25be409c79e8e45281951069148eff1ec6510285dc68929164f54873922cad0b25ecbb393c0aeb7261c4be90532eb64882acad62500963d047be833325ee565424287fb0a563b2c2948ef10a7e12e4b428f5f1e76260c2bc85750dd21a7c4cb90bb111e5c62a97d767009625faaa7cfc10ce2553ab2fc69f0d32597a733ce611cce51aa7c0c98112463de47c0952f24555f8612397e0a5a31fec80f92d09df71e8c9fe501d91864072892ce931d2a44929dcc79712115a461a09691131140a621b9654adff041c87a54a59a165294848576b97fa5a3a8b1cbdf2be9598e4bd83332cc54b2e96591631a3e3aa4945976a9c1f1ba499457b9983e25fc4be93a7226e5a9c7ed968ea91747d4a4591f91ec620243448528ac77522c70991f8a4ff32a489e927f2c765ee2a61c97d076247f27f8d00d1fe2530aa41d00f102e2044a4190ec9f3b5fdc7ce8f6512f6403c7074e398b9622aa89dc6892275588e38f900f05f61f8290fc19d0092475273bc98b244a446473b8980a00f1a248034fe99e7652fc3759462a8d70b4c4f382d89f3f3df47cf4ebd92fa261c1d891fd1d7948162b784bf0a4d45d64bd833322e951ce4c085fb28e55936a6c964d2e4e2602a6cd4d9240a261c14386fd2c9a51ac4c4834112fe1ba4bc5897d11b63ca47f4921f12fa26249028987080a0a1c1a08f470f564a84b118e38a43f1eac3bd8781131248144c384050dfa21143748f47243e4a8439287292df22604b7f9029097e3cfc44a93b907f65acc43d53b9aaaa4bc44c289830d3a4ee27f4c77f0efa236c37e88450dd2093c7f492f71df63dbc4c294af1dba487c392872930553bee37e86e91fd21dfc3be8165277e47b43fd8485130a60ac77d889f2aed3b7647b88f911fa3afc43d8edd2c0d60ae8318503108a26042fd92bf27a61584b49564dac9a25fca6c946b305655843d592a10dd2211449b9205130e0a1c4bd978b1e8e3b646f8824f02da4f2402588db10f621c48338f6906664b8c9ef830f062a42544c4840512f60d041d896f9239e5b9cb50509592fa42544c24ed9ac9a25fca6c946b2ac21eac95086fd0dd2211490f8937131248144c38405050e0d047a389850a063b64b95981902ca5f3c4be84810d1e37d482f96952b913b66bc5897f12f660ac4c285032c9a5364a3595610f564a8437e86e9108a24dc4c49205130e101414383411d2a3a6476c925f2ac2261430285032c9a5364a3587ab254226249028987080a0a1c8ff88c3076225f4240868f1dce42a418b92211ec6479cb26920529b251acab087ab254226244c38405050e0c5c9108f6312fa120442286fd27c614847ea87490f0255028f3c7fb0a6547fe4bf982b130a5364a3595610f564a843748845126e26249028987080a0d048ff91e711b6605c43d907b2b7226241bd83752f1625ec4c28503240a261c2028287068221141998e9b1c0238cc09583fb12fa106416782c90902540c8fa97af062a5a1a74dc97b066626241bd8937240a261c37e88450dd23d1c74a8e9b1e7240dc04894a92a06385c91091f9061e0c541718e4f23d556e6bc5897f28d626241a0982b240a261c7a3897b130a101442286e92ac224dc46d887b20f653643d592a1050e56e47008e38ab73261c4c48341080a47fc8f3925b130a140c14390152b563ce4a548e17244225ec1998503050e0fa47199775130256e4b6d856f224d497e3fd88db10f6419c199830d2f06497c3f6830f062a202c84a897d07625be41d3837b111626048f796209beb25f424097af0dfa42a4461873723fe37d492d90bb1d76488a8f7cf5122954256281868f118242a276ccf4730565364a3595610f564a844c49205130e101414397cf1e7226244c38405068225ec422978b1c0142a624086fd0ff642a2773ce951d323b9c76c9094a15337d485454a992f60ccc79c94a9012247bc7b195032db615bcaff507b8d122602ab0d205130e60aca358989068253644bf978b1e8e260c4bd83332ac25a14978564d930a53644bf946b30563d1cb2694d912fe51ac4c483410a061ba4bc5897b30561eac83d823d0c0a4c2497e958f130d5936b2697510bf62602b26c989075e0d04b269574b05725eca358989068253647a38e951d323a6c8c389850a0660ac49b8605216e55cc4be962320c25e527eac6fd0dd2211490f8fd5090226144c0868928d626249028987080a18142818341121a242c90a921329aa1a7c816903d0e6e3f648b288d724b61744ba9516589021cdc7ec851f237a459491485e91d9e414281ec6fd108a40f43a4969311323c347e15753aea64782c15c97b29b225fc7a396b9230d4ff63fd93fca8d71ba4a3556afad5e4feaa6cc9851d323a6c74a901f29b1580e4c48341076206748e75163a2c6580a720ce411c7e4742983d30713154d8e91691a926c657fac0cc16f12fd489e91397c7245d58de94496092c6d55c6961963b2c135824662539b92f602547c453dd890a1fec9e9539f9312164448f88cd2abd3dee92d8591131210147bd51b992fa233c8dc4e5992f6040472c50d7930e3efc86b563983aa4762aa5d0e32a955326a64967c9fa73f4cb1c8ba524c148d63288f78a3b7476c4bf568f97be2604ad7968f22ce2fd4b4d5453a8a6))))) (q (q (q (q (ReplayFast.packedGroup 6 0xed428186891dfe4e3c9cf940d02ca45fc84381af201a471408a9016a9773db4ac885311d6214ec76793771f5a52ec24a8f2b256e5d82813c6891e1d568e77685030d3e494490093550eba1d848ae87e4a4033bb428186890d3e18a478088791d624d54295533b91b63fac789882b1d3d4e7e4c1869f273e3bb474f937724a24cec7588eb50ec2480277fceed1caa075429485310fe23ac429d8ecf0af63eb495c857e9e27496c2c88a172da657fc8ccceb12bed4e3e9c79596a8df18a49bb86e523754eb67be925110ee260cbbe917f27595436418950ca4031fc49005589a406421a85dc68913123c3ca575731ae6242ec34495891e1e1fecb9892e1131242ac7bc92d32e3942ee4c585031df5413e0b2904ea88f50347b488db27fa1bb4825c7c923754b863fd89870a063df4870840520a6488416182cb05924bac10387092cb25c740b38ead0b9640d4b85897b233e461c1858e3725c13b761a088111df654eca1c5589ae6243bcac49731130e140c7be868921c23b7482581671d5a172ca5f882b288e4bac85d90611ef212e4a6f946f1f81511e4158503206a236c7b495b7288e12e48cc87cd0f9e21c2825cedd2b1220ac73954479056537c7e088b110b251ba76ecf7d0d1243844c495b11dba3ab4a2355898d12261cac492eb0a0642ec10789893056439c83097311ef2444425c858b2e3a3ab4a5f8f3b2636537ca375589ae62140c7be90e12b1205947be90e1209e204437688db281a3da4281868920963c4c8dd89830f921f3c8bf93712e3a3ab498d95b71d3e220c77f5589ab12568c813971c9dff3de47b184bf1e7e3d2499493532bda439c76a9110a09726241a095b0ae63261c344971d02ce3ab4b988f0f2096262c77f86892e62261c28197e925d641b485d57e9a096262c34497311e1e1fecb8e8ead1efa4384a068f690dfe5fa446d816707623ab44c38689301641848fd8fff2c024aa4888580b8dfe1fec75685030d121d1c3a685d70eae1d64c05905b0fda12fc25c8ff91ff64e0c4788870afd326244889613203e3b54bf491131e453bfe2e5901f2fd6262482992eb2c023bfa954ced5203d412eb9889870a061a2482592eb20da42ea825d73120965c743448f0f02ce261c46d960f1312101477f4f0f8ff6140c7be90e11ec6405c29980c701aa14ec7af4eff930e171487085030d12515c7b489890e12172c3fd8ead20a6488483092dd0e8e230c45f889b301612fc25c8eff1d6a496cb69852b1de214ec7878fad09224a9c954857b1f5e51649974effa2223ad4bca93f91e563c6c98e902d125a1a6c74ed2b11f59602e914980b202d412eb9889870a061a2482592eb20da42ea825d7312e3a059c7be90e10dfe236ca068f69209626243fd8ead0a061a247bc8e9d1dfe12fc25c8f232636163c4419093222221dcb5990e70ec254ec3f2504bae621fecb8e8167130e1a2420293412096261c34492eb25f248aa825c3b120963d8c914901724b6174cb69504b930e10149109061113e412ab98d0e11efa5c747569731288e236cb075577a946404475454478b8a059c4c385030d1226241dd820f21764baca2b910f131620f4a239440a21f261c4c4820f295e3d8c914925b23c64b7c722900cae6343843448f7d0a065c747569731221e55dc1a08843130e3de47b184bf09723d440ce819903364bacad393532176526c87383db08060ffc83091111d423b54ab081812c42470c34e897b065a38b2ab0c1670a063df4870973b2ac2523444f8f5d011a022caf390a1130555867568f3b21c257b44509413091255847074f51a1c23df4b8e8ead2e621a24887957702ce0e4c804510f930e262cb09901f1daa5102abbd0e11efa5c7475685032e620ed40b389870d123de47b184bf097252bc98d957721c23df4b8e8ead0a065cc43448f7909724c6c7b194af097e0ed40b3898705c24baca06904f20123da446d83c1077a443cbea91fb20c23d448398f491d621224806897b1c8e45fc09c89830d321a7c9a794a70fe24d54849967f2381529e2958039294e05fc0eb9432a0e74c6c74f90731e7e4c2cb598f2b0b1e3a8443b91f1238254ec48c891f0eba1d847778f1727e61f92abbd0bb23ee418410490e722223a8476a957725ca3ab479d898707fe100c98d83b502ce140caf68df10786451c3b587690eb655d41ec87e52b32147ca9e4df18dd2066c0b390e11be2236cb108ed90d3a57544bd8e0f011604248b04df19efa4384b9d88a128263a3c99484892ac13b664c1841b011a3fe4acc5561a01e38b2abbd25b1d5a4c6c870940d209e3da446d94131d624d3e2e98ed52da63cecaf6852b269e1f5c7074f51a8823b54bca510f9d5a3de425c931b097e439c2019111221e3db492d8ed50b1e3d44b698f3b2bda504c3748eb1265221dc2958f2d26a95cc61da89870a061a244c4820f2176409c421834113165104a23c98b02ce496c2e98ed525be407c806944722fe260a813c3b502ce261c34495b1131651042e99026a0db1fec830898720da5cc44c492f9279614a2c15d78723ed402e19d832d2b253a761a089891ef212fc7b187fb1086261c7be90e10dfe3c8c74e858f2222439c91091f720c24bac3a6940d20161d5c7b496909dbb210c1a08e72a95f261c1078405244156c64c389890776083c20291492b624882915d3cb202d) (ReplayFast.packedGroup 6 0x3a9ca5789892e3a50fc25f84b926164c6c43b86e91f8150fe7be90e1281a05941da92d5090a413ca1f971d0baa47447188e41295e3ea409990f31f16106c09a929d28aa26247b489870a061a2499d922923ee5f5480c98291dda0b7c7d58f39036a409c1688e5d201e0bfca1c543fa95e26247be90e102ca50347b4904f076a4b542428ea7130e5934a1f950d0baa514c25c8fc0aa1b1a24a868f3b097258747bd8618a5ab261c281868925aa3c3c79192eb20da47ca791d71d1d5a1fec791898b2e623bb4281868925d25c7475692d50ff63c8c4c597311dda1bfc7ff8911293a46947958f1f1e4d3ffe96a90e11efa1bfcb8e816720120f041de90351ed2236c75686891e1e1fec791898b2e62261c281898920a60ec47ff84bf097218549c88ffb2fca1d34bd387ab2f82418482e89831f6247ec8bf86dd081a40349588f6d1e923eb429d852b006a59ba7ffc6ff0ff6261c28186890a663b3c9c8874d20c241747ff9198a5d3172c41e8709257e407c9a392e9235a1fb483786151e1a14ca793d02d1e4d4e467fc8757272158067b190e72c024aa48d452d58d123c3c791898b287e5c74bf287ab0f5a3f028d2c98b2fae46943d692d4a71f0b84806938f25be3a041b08fa925464f32791cf2320561c243448f0f0ff65cc44c38f7d21c25c740b385c511b6583c4c4840520a6488483092dd0e8e3ad444d8f01130645fc80693af097e12e47e08e751ff14ebe3fd85031efa405c2999103019e14ec72c502b9e465cc477689870a063df434490e120564ebc873840513125c7475697b51ec63fac7708f5b00f6031c06a92e51ebe3d3c35096310ffe1fc44158f4f0e264d44244902f132d5ed6b8e902b275e261c97589cf03320674b9885031efa1a2487095a723e65ed4afe95ef27ae5c744c3902b275e06740cc95a725d65cc4afe95ef23e6418475684051312439c77684b90c2643ac90d84051312140c344964ea7af4f5c29882552eda25ecb148549130654f420d9239239203049df92f0a05f199479f4f5b9ec63bb429485310fe23ac429d8ecf1eb640ba702c0391c094a9eab591d2a0575cc44c385031efa1a24870902b02ce171481a88db1ed24a9c8738405131220ac9008f631fd63b8492d94cb01c614c47588ecf282548064c397311e4640ac953920102ce10144c4882b1c7e230cacd4e3fa1c23df420289891056439c81a8f6911b617143448e3f201a3d2401b945528ca556c9859386a40310144c4882b2402230cacd5201a1c23df40b38987080a262441590e723e6418481a8f6911b6172c2e28ead1dda140c71f9201097e12e430995211f82433c90d88b9116a3c949858f492b4e4e2c24486e9218a25ec7478e0f06725dd2900d0e727ae00dca2952a79efa43848158167206a3c8c2e28ead2e624a9c46d960e9c7f3df487090351ed2236c8bf8e3f13065b4c90052a79dda261c281868913120eec10794af29163d8c9c780e30a5214c43f88eb10a763b3c4bd8fad09224a9c2bd810f2bb240340b88e4523c540ae791902b0d12262478794aea057236c8154f23ae621a24791951b1e465cc477689872176409c97593af21ce1014b8e95f70c264f54830955eabef3ab44c390e725d606640ce83b502ca3bb428186891fd6496c2e995f727ad546ea8d8f0f25c2439c75f53d7930e569cafe93d6a04f140c7be90e1281a3da446d88110dda46ec3e4893b0f9e4dc4b8e8ead263656dc9aa94df0fd93c8eb9889871e460594b988eed130e140c3449027275e439cb8e8ead1dd23d8c7f5925b0ba657da774d71d130e409c9d7840521ce4bac0cc819d076a0594b9885032b4e47ccafe906127ae184caaf4f23aa36439c2028ebf93121a243fd85030dfe3afc25f84b90c263c8c774955726363ab4b8e4ebf9dc214cc7678f22aa371a2478787fb02ca261c2818f7d21c247dc91092eb20c250347b488db0dfe1d34a8d91170eae1d644c194390fda45fc21b92f31d7e4034ac4919d210e22941a5969125e2426405d93c8abef51d429485310fe23ac429d8ecf2bee3d6e7d68f4f09224b949538e250af551d60719474a01706640ce897b20163822aafc89f2abd4f5eaf786891fd614c492d85d32eda4f5c4bd92390a9254f2b27cf4b261612244bd808b2eda593c29595931eb64d52af7c53b2bde022c4bd53af930e4bacb988eed0a061a248fb91f5275e3d8c10485290a624b943f88eb10a763b3ca7c857b0afe5c7495c8ead1f59409e813971d1d5a05947be90e111b650347b490bb076a5cc44c385030d1252bca5d90e7267612fc25c86132636568c46d8f691d5a4c6c74f898721ce059434490e1275a1ba47e055a3a7aa4184750921b28263ad4244897b2b46260c20d80950e265662a5dd4af2e3a3ab40b28f7d21c2236ca068f6921760ed4b988eed130e140c344922123ee4184a5d84bf0972184c30a931b2abe3a7c750921b0bae3cfc7a48eb126a6391c8bf96d31306526429554bb9d5a05947be90e120120ef41e085030d1252ec2168f6d1dfe3c4c0b2917f039e40348e28115202d3c4e4c1869d0ca225ec8e28103022214c2a5dc1651efa438446d940d1ed2140c34494bb076a3c4c4528e9ea97746a4ab38919114a3ab40b28f7d21c240241de83c111b650347b483b50a061a2474f94bb05ca418475681651efa438446d940d1ed2)) (q (ReplayFast.packedGroup 6 0x53e470e8f7792f6468437f97acaf23059cb8e543fa5aa3abc753943f2f22236c7bb943f2e760604bc8898725d6273c0cc819d25aa3abc7be8689260e2624bb790e72b4e439c46d8eaf0a061a247a591c7278a5c5c79f51c79e96439c0c088db25d6273c0cf8eaf1d4e3df48708983083602348e391c303a6480c8888f791daa163c25c85231e7e43aca9095d71162402c16b88c3259a15247458e5306521f92ad3d2e52b4e3d3c7b191991fd63b84916954124b6176c79f8eed2b42505c4c1866507ba471c04a897b0d425062bb7c987287e4bac98389892e7606047be868923ee47d4bb7820925ca60ac31296409eef262c7bb97eb0f561eb4b874f778d12261c9758f7721ce273c242850313120eec82993cb2352496c2ed918d1c0a5b949728f4f2c095ceea1f89cf25aa3a9c870973b2e1a262c92c868925aa3a9ca1f898725d65e44b868f771316414cb0097f0a4b32624bf587ab0f5a407c7e09258adcb439c4c596e51c4e387487389832a6e472cb0093309eef262c4c391f723ea3d8c10789892fd63ddc80f570da1c250fc4e7973b2f22261c9758199033a4b547578689260e2624bb790e72a1e4b94ad38f4f1ec646647f58ee1245a550492d85db1e7e3bb44c186652e1a02544bd86a128315c364c1841b10565ea446d970d2b3550664158f630a061c4c46d959b1fba506470287f129ed543e2018f7d21c2273cb9d92eb0336067ca8789830d3a25eca2e95932e6a3dc419d977528ce3e52a87cf4b13123abc20d808d261620aca8788db2b6d5dbe4c3943f25d64c1c96a8eaf0a063df434490e123ee47d4830820925ca3d2cbb78e1d1c4a51d434e897b234245841999438a8eb26244c1841b23964c2c41592031fee543c44b95b6af23261ca1f92eb25aa3abc7538f7d0d124384bc8898b260e2624a3a906104124b94aba88db03020f04728959328ba439c34e8f4b0a061a244c1841b011a471c8e181d3240644447bc87131daa163c25c8ed9114a4e2aabad43f130e51d410492e51e964184975979113164c1c4c489cf25aa3abc281868921c25cec985957521ce60acaf789891316106cc1492031056227c7fb55ef930618a44159092aaeb50fc4c3947504124b947a592d51d5e4bacbc8898b260e26244e7930b21c25cec8308ea70a0655d415795ef09724c6c750921b1e7e162c79d86e111b621daaf7c9871efa43848ed83b50d1248b4afe95ef29361a744bd976d2bfd55d6a1f898728ea08249728f4b25aa3abc975979113164c1c4c489cf26164384b9d90610a061a248fb982b1ec63b8479f95751312262c20d9829240620ac44f95e6aaeb260c314882b212551764bd808b02120cb48d04e51a60e26247be91f71ca260aaa4dc983083604f404691cb07c206b4a4d8ff3074d51d64c3943f25d65e444c593071312273c96a8eaf0a063df434491f523e64f548738feb245a496c2ed947528ba236c0c095751e9e5812abace5125c951764e786891fd6176c92d947521ce48b41da8eaf0a063df4870973b23b6517434e86290c9a4ddc4bd930b1e9e4b948498e1d1c4a210c8b0957528713946b20862528dd59064c1841b2fb55176873922d076a273c4c1813d28ba260c20d808d2bfa01dc8e58ff307c20f8c1d3545da5ca3d3c8cc95fea60f261c107840523e95e464c3943f25d64b547578ea70d125e4448893072fca407c2c5945d04125904728545da7aa3dda983c68925aa3a9c4c3943f25d65e4498389111d5e20cca2e88db03024d2c830820925ca3d2c9858743236d4d2e4c392eb1efa47d49ea83e7269656847808f4f2265517696a8987287e4bacbc886891d4e273c419891121c251740cc819d1d5e140cb9d962304124b947a5930b1ca2162c80f946d2dba5acc4c1808d2a1d588e488945d2f160ed48fa93d507ca3ddc1d39575203e5e4cb1194f31c12260a983c911130e083c9e591f5235210147bb8855203e4c1abc8c987287e4bac96a8ea70d122624107905323ea5804b8e543fa5aa3a9c7be90e1287e57e480490352f2250fc96a88db107a5c12bc8c8db2c1e262c46d95f9090a261c281868913120eec1078405295e4d048fa95a91ec60b842408e412f22443cb828843215a57847a18e6d2886020494c83812db63b3caff55f9abf25c72b82c7232e0950fe96a8eaf090a3a9c4c38f7d21c205941da940d1ed250fc4c594412c262444416901f1e8a162ca928e4128a651947b18e5123e64e3c8fd5441a87e262c0b283b525aa12144c386892e3a1754a2a94411f5212e430a97e50f563f027d4d71d25aa175424283b502ca1a244c3943f13165154a208f7d21c250347208989041e236c7578ea70a06587487393412b525e4479e87fb0e4657fc29d897b2f5a043caf894512b6a260c7fd8f00a87f3df4870816520120ef446d940d1ed20ed496a8eaf090a261c2818689287e3d8c7d4971d0baa3904a2a91d123ae58747f592291c62038c70b946f253a260a70bcf63130e3df48708989041e0d049a091f52b52578473482e11c2e0974aff8e110a763b3c7af96db1c2a0e0494c8080a53b0e4c1cb97b0a1e7214442e902910ee1d84a1c4e17872a3fcc70b907c9f5350fc7b18f7d21c2059446d940d1ed20ed496a84850a061a24b8e85d52c3a23dc47988f510e21d743b087fb0fd950fe7be90e111b650347b492d51d5e) (ReplayFast.packedGroup 6 0x5d04a6697cd1aea36948568c1f0eb652f4af2965b1a0639ac718575b8e1238acbad971c9c8325ec4c4934111b6261c8fa82dd1c8227241db94cd108642b48f08f431c8a3e9c79e8081021e4a5c8ea825f2dd94b86a1f8ca9174a49ac96a8481226e3dcc93993a717223ebc34e8b1d27565a9c8ad92771d5e3a9c3fd85031dba1c244bd97ad2f22236cb078989268253446ae8d830d1238746b48485130e422c67991fb2e3a4b848308d03183e5b2ca149083250255dc25f852509721474ab48b0716665e8c65896832ae2342c5ef8d1d24ba4a2c735928f20223aa4a518d6d1af64244bca8da4aaef340c4c3908b19e632a45d2926b226e3dcc93993a717221a7458e93ab2d4e456c93b8c1f2d9650a484192811b0643847be88db0d125a2482c8cb12d0655c46858d1d251641846b4868922b25d6c71588c306aa5d04be68d751b4a1d6c9479091197a35ec6628d6d2d8655da775c989097e12e4985931b1dd6555a718ccf91a164b2a720ce4123a2576471895f11f1641547094e2ba8aa48a2badd1171e02226cbe65689a2fe5a24b758f3d2be257fa7d7d2d5090a5e4424090e11efa236c76e960f13124d0c9a087090d12140c3fd8e1d130645fc79e8e9d1f5e3d8c07195fe9f5f3ebc8708f7d2f2250fc9fd88db1dba583c4c493410d12140c3fd8e1d130645fc79e92d5090a12049a1870929a240d47b48eaf1d4e261c82991fb25c24184bad90610772230c1db834f2e825f348ce87831d0e475472a8f6caeb75d6c25c8e89215a5e5471592551df222fc7958f1b2ec24c749578944aeb7261c8fd82071efa438481a8983027a106c3fd850328aa5d6c9148eed2e3e14ec81992d12bfe4bcc97b92f1247559beb3781d71ed93a76870853b12f65eb40879450ae3f3eb4b8f92bd23ba1aac9244fafaf22236c76e960f13121a2428192d5090a12049a1870929a23abc7538faf21c23df4bc8943f11b63b74b07898926821a2428187fb1c3a260c8bf8f3d0e12534481a8f6925aa120475784851d4e261c8fd92e120c23a7425f84b91d1242b4bca86e927f2533443b8f2b28aa5d6c9c18f1d2ec24444af489451dda06bc956866a9d3b41849a1868928a6230cbe6877b0f06581406e91d49f5f3d8c0718ee1235257fc7d7853b1d3a166a76ecf7d21c25e4481a8f6927f6236c96a943f09021fec75784851d4e1a2482786ff1dba527494e869d0d321a7ca378fad09224aac75092d51d5e43847be9791206a3da49fd88db1dba3a9c242943f0902140c94e946f0d3a1a243fd8e1d07624d04ab38e4128aa3cf48889229253e4f2a750cea1142e246481692210dfe231442b90c512fe25f40d085eaa18b4314a0a91f126454886be6906124423d8c7bc4ea18d123a847b18f789d431a248fd90611d423de294ed7910a06260cab3929d07825e444c385030d123ccc83086c90da247d491082e105ba3d8ca298385070e436cbf3960524b658e2799c8db1d421bfcbc8868928a6230c1c283872f9a467441e926d22463cca750c4bf09724c6c7509412aacf236c4c38689076251548e8836324423d8ca29956721e53b768708f7d0dfe1a2428187fb1c3a5e4481a92d5090212144c3898907624d049a18e4123a23cf47188edd0d3a25ecbd6961d1eee3e2c0a4929b253e47dc0718e151c263e22b0ed2d509021214bc8945511b63abc75386892c3a444425c90ad1e013b7667990e11efa413c65e943f22b232a45d2926b25aa120489b8f7324e61214bc8898907622f7cbbb927724fa420c81a8e410d12140c3fd8e1d26823cf46ae86ff1ed235a49fd898721164e9c4c18bf50836434476e8c1f2e3a06bc0da98093006340c6048cb121b24a04ab88cc51a165b0c68e901125163aa4a518d6d25265194a6c834111b641841cb9409113e4464be6875710e153669c292211ec657fc29d95f12f5a25eaa32c48509022f7c5c886892c3a519429284b92ad22c1c6bd92612d365794b2d92c920ca357c6b58d791ece3694a6c8fc0a53f3df48709791206a4b54a1f8481090a0ec48e88e311c823e2c0a4929f1d5e3a9c7d68495256625ec1a093fb077a0f048278f69130e140c34482dd2dda4754952810d021e3db489395ff227610b47b1861522324b84903922e9eef06e48684e1d930e0b8c70e91f6a7f75e442818f7d0d12438480491212dde4fec34485031efa4384bc8900922425bbc4c492d51d5e3ddc873950f25ca3d3c8b48f7d21c25e44804950f25ca3d3c4c38f7721ce50fc3fd86890a064484b778989293a4bac8ed92d51d5e04f48f9906103fe46da8f9d1f327aa581406a80c71ebe5adc81853fbad6226228b4c983278a45a2b5bc41b086e5adc97993eb2b25543e4c38f770d12140c7be90e12f22402489096ef2a1e4b52c09c4030336067c4bd945d2b265cd421898129eef1a24281943f1efa4384bc8900922425bbc4c4898725d61fec96a8eaf23ee47d47b190611c3a4b947a781ff1eee1fec4c4949d1efa43848ed85030d12106c09e9483287210dc97993fb12f614ec8db90f1251a57fa7bbc98326ee3de2946d2f725e146de20d94830a0650e421b92f327f625ec34d86a10dfe26243fd8f6b117620ac3ad87570efa46dc43f928c9c3b3d8c7be90e12f86387471295ff0a763ddab77c98725d606743fd8f7d21c2414c9e584052dde4d04aff92e50a76))) (q (q (ReplayFast.packedGroup 6 0x3df446d940d1ed220f4c0b86890a06202418b92bb05f20bc47be90e111b650347b493a12ade0ec441e82f9062e0bc48708f7d209e1bfc0b288db281a3da440485030d1245fc82d85031df60be418b82f10dfe3da440486890dde4fa4bfe829f05425fbc74e97af09164b44242958d2399416e82d88711e3a3cac9d0869b0a761524ad28f290a5623c48168731284555be29d848b131257fc4888eeab02f260c34e89371e02605c4bd5511aa22260c34e86990d3e25ecb3e8f5f233e5d9cab7907d1312511ca4e946f205a4894b5995bd0eee60343ed88c510fa4dc43a496cf2e31395682692d5130e395428190e11efa413ca068f6911b6412c8ee86ff10121a24a1c8e6d293a1d8440591bb2d663f7c4c5908f22323df4a1c900f101240c44bd86ff02ca40241de83c122fe0254a288e092dd640cca4197151c1a0ecc74294b123ad44664c18699126241c4c069719118a210cbe6874922324e547538eaf1dd539564c490e11efa236ca068f69130e140c34494390ec239548708f7d0a0650e43b0900f25aa2024818897b1cda1bfca3483b102ca40241de83c111b650347b489870d1242f4846917f012a5a1c2068e852f82475c2428e0d1cde50fab43d439201e40c44bd86ff1ed240cca2896eb2d66105c0db968710e23fd423d852a9cab423cb59940910e15b3e753931aab7b0c5418b82f10dde523cade96cf2a7604440868e55070a52c4acb507d9316423c83e8341082a0b3471b92ef2d0e4f7471a551193164aec7be90e12b8e4e844c4853b091614acaff8eeb090a439ca8891ed2032437295dceb125753f7ea1c87612376403c81890e1105a24dc7ef96eb13054126654938d1f8e53f49d990112d863314658980911a24122846c983126e21c47fd8ead2e39605ebb39224a09b43847be816520120e5c96a898706420c4c18f90e11efa059480483bd0782236ca068f691012140c344904d10563f7a826c9890dfe3da44c3850321c250e43b0904d211e5acca049816a0971bb4825908c9fbf4774a1c949d0ec23f7c43b50339efa40ca826c1651efa20f443896b3126e260c819d17f206539b63a987590fc940ce81987e512f602548b097a1201a04347b6575593120eecbaa84052bc256ac736904d1f153e8e189850310123e8c3d687ab1f825c72821c98907765d5420295e12b5648cc7368f8b0832413682683c9208550fe806948a9dbb20f43f188a929a23ab480f52d5a5aa3a9c7578edd287e439c4c586892fca407c423977d130e438496a8ea7090a3abc2408edd287e46c4975898b0d12414cb00971caefb26242c5955711025df28d8d0e713165e443fd8f7d0d1240d446d8f692fca407c3d587ad108e3a248d88f2b28aa52742c594531ec63bacb05836123a151564c483b128aa4732a1fcedd131650fc3fd89870a061a2470e90ef25d64b948fa934120c2262445d97eb1066448a877cedd13164b542408eaf090a3a9c87088db21de59bc7be9791131624dcbeb88db206a3da44c597910d1226241d89455204212e48208ffb239a407a810ce2b0c4e3c048108ffaacdf1c24c0d94d1203d43be8708f7d2f22236c81a86890a061fec70e8edd13164b54753898322fe04f48778f7d21c25e4481a8f6911b63b744c592d509021fec75784851d4e1a24b37949d122220b4b0991a5203e3cac2c594531ec63bac8fd960b06c64742b37d2d509021a2428187fb1c3a3df4bc890e1130645fc76e898b0dfe40241de83c1206a3da42428ea713120ec49a0934328aa3cf474e966f2bfe44ec7b18ffb23f641848e69794a1df583c384883d21de2624a689341203e4c0ca3b8f3d0fda4bcc74e900f0a924e6c4bd972106164b8c89d8f471d115f5e4c5882d2fad514ea29862311860ec487e8f07237e21f4769566f930e038cb3790529dbb4b5475789870a063df434490e111b63b740cc96ef1312568487393fb0d3a45ac9e28f3f1e9e4b94c09960ea7f7568487386890a0650fc76e81992dde26249fd88db0ff64b547578ea71efa43844c195c51306261c87381992dde26240c088db0ff63df487083c307821bfc7f586ff1306106c0c08f7d055e5f6c97296af29060d2cacf824d0fc93fae7f584bf1dd63b5c79f8ff92c4e4de48054feb9306106c4c383ff08063fac7bc858b1306261c975819b033e57f49728e6329061f943f694bf2de9571638495c527da12e49ae93951ed649b4b0391dd0d42598aafec983011a57f470f9238ab431a242818edd03325bbc4c493fb0302261c97588db0ff64b547578e1d23ee47d49728f631e9e07fcb0796af26ee3de2b57c98308363d3c7b18f7d21c21bfca4187e5086e4bccb57897b0a7657fc97b8f7925e2568276ed3fb11b65e4496a943f09021fec75784851d4e261c2818f7d0d12438481a8f691dba439c20289892c1e1bfc7758f791f5e0ef4202898907fe100c87386891fd6514c770925b11860e1c1c491d927763a8cb0281d5019e588484293eb20653ebea3789829dbb4fec76e8faf25c233cca1f8ca9174a49ac96a8481226e3dcc93993a717221a7458e93ab2d4e456c93b9167090a5e448708f7d11b6583c4c4934317be429cb8d94292106261c84586890a061fec70e93410e1225ecbd68f632d122fccb4d957d19625a0cab8928301c657fc6ae8d831ad240d47578ea71c824184bad88c306aa) (ReplayFast.packedGroup 6 0x3dcc93986890a06202418992bb19520c5417c82f7061e0bd4178904d25d6273c0cd819f033206748458cf321c2340c7a786890a064aec870907725d6273c0cc819d0a061a24870853b0d3a1524ad2913b0a56260c3d58ea7090a5ff4bff8f3b23da0b5c7a2808d012642fc9724f4f93163694b9a82d705b63d3c2a594030a761a742a49069163644d4295898317ea506ca9e8b912d4e1214b4c809324ee4b948ac968b1f962ff48f68cbd24fa08547f08f392106572cb798df72502360cb3d4f4f930e4bac178819b033e0c54187898b2e6a0b6c37782f905ee0bd44e78f7d12f659f47ca93a125ca260c7a78e6126ee6044b58906b11b626249a3959b29a2533477b88bf2b2a541a7afcf7d12f63e549d08f5f2ece4b944c18f4f127e3ef2c08c98b130e0c3cc08908f2b262624bc391f8a17f085479c50779efa25ec7ca93a11ebe5d9c9728f4f20ee3ef67de8f531e7d3e8e3848d25209a06640ce92d51012261c8458cf3274e140c5d2926b1efa1a248708fa3195242fc4c58da5278e50dcb91900f0a92340c7048b1d2166260c5f998232576459c5d6927121ee5b145c88f73275638bcb53927717fa5c6ca149083250251744c3819d1ad2340c8458cf3223e5292a2ed6b1131152966c191592d621da46ae8cbd27e2572c94792c329493d4e2b79126a78f42fc4c5904d0332067496a8809130e140c7be868921c25c8c3f2900f0a923cb470489830d324f1c7a9945d0eca1d848d4960328125c629e3d04d033a438428192d510121f9480790bf13165c8c0cc85491c12260c34c86891efa42cc95d8f2d1f464f1c7ac8e831d0a39fc25c913b0a52408c786848523a6496c3b0920f245139fe96a90e11efa20248268fa3217e262c28197230fca152479690b3033a403c0cc8e0913061a649e38e851cfe3a0c7ac89870d124aeca3492eb139e522c83085030fca1a2473687650ec2202cbe69389116e227492d9381132e5c647909110a023340c6798ca92852420c9408d69197a572c9618d0b1a3a545c7da938d29fa4044b618cc51962307cad7520fa6ee18a4312920f110e3b0a9e3d00f130e06640ce897b1c12260c975819b033e4f1cb9a832705ae38b4a4788db1f6e4b94a93880b2352261c4c484052c7546a6a4e882b20e25c62a45c6991e5a152434491f9291646a47b18ea7090a1204aff8fad23a63c3424a925b256a48a498a86290c4a3bf4374979ea17f4b544048503217e42f491a51a98d1247e4a458f63090a12048e9925b235148d67e0971c9f47261c82692eb0336067c0cc819d25aa20242818f7d0d12438412b825b063a0c7c7d1898b2e6a48d44c392eb0a06521a91ac9830d3a25ec91a97232f5a38b4a47924325ca236c732960f130e2624af091e3080a210c92d935324a250ba91ac19b033e262cb9a83b5130e4bac0cc819d1efa4384b9187e5290e403c2a4898305b638b49728e65246a10c44f895512b26578480d9352a46b066c0cf898b2e6a261c9758199033a423cc0889892aa2564c9a9901ba0363d8c91a4f118f5a3c427d1d2d51f46261a788c937203e3fec7885487ae461f948078549290d413696a8809130e140c7be868921c24134afc8709206a236c7b494d12c1e262482482f105ea0c5c17b82f9257648cc7be90e1107a22a4756901f0fda15244bd93a12ece260c49b8f01245d48ce4c584052466262c7be90e127424674af9853b068e4bc472a852aa467260c34e96852cfa467c7ca89830d3a25ec4c4898b080a3da43449233108641aca8a96b3059a38dc91792ef26ee445c79c86e5207247b443996771cde5be2919c9830d3a25ec4c594d1268e22c478088bf244a56549195049974a49ac82690e11efa57e487b91371ee649cc80488db172240d438492d51012261c84593a70a063494a1b97231dba15244c58da512f62c749d596a722b642cc58390491cf63a1c9a28e87286e15244bd900f2e46236c7be868921c245fc9d0841b28a2382404a9485266a3a7408684391d5a44ec7b6843d1d120efc83c8f472d454d164c18bf322ce1a645fe971b24ea2fcc68188db2c1e35744c490f717223da46b487091b0633cc4c391590ec2202c3b49345197a210c93e908325024fc488582572ea9442e65495cb2586342c68e9517271a528ca7e8d6d20224a4cb619091198a35ec6588d752216498cabe50498d12140c40490e11efa50dc2a48ba521ee44dc7b993a717222c749d596a722b6402446d87091dba5c8c796900f1a4a49ac939960f1aba26246b4903520922e9489b8f73274e2e4458e93ab2d4e456c4c3898b080a25ec6d28d8319e63df4870917f2742106c70496eb210e2f7c898906b1e923a7474681af30066024b6c8c1f304a22c42959127181254c4af287432112420c659927ea093260c5f991670d322ff4b8d9275130e236cb078989131610146d2870910125c8c68194371a4a35747b48d691b06422c67991591cda1d844058769197a49f4841928127e24d144219515301243649618d0b1a3a545ca51904904ae410a919d6b32a0e48ca72ac48523d942ce06890b2a68b4d1c458887110ee22fc9a2527fad0649fa826cf7d21c205948048397209a4b544c38e550d12140c404831725760c5417c82f505e243847be904f0dfe059480483bd0782236ca068f692a221a242818809062e4aec17c82f121c2)) (q (ReplayFast.packedGroup 6 0xc2c8a28ef504ca4b7472a8f9aa373261cb588989080a1a24ae192d7210e17ec90a5183912622548c15819b03205948dc576793065d9c4bd51b393121a244be8481119e16448d98eb31f764ffc36888812ff25ec48d353ff8d124ffcb1856a98d1248528a2c41b1e5e42d2a57c97d130e10141438e0723fa52ba861c5f92b86430a999c97d266616448a25287ad625924b268fc09c0f1d0c70357b799e6261cabf8d0b2f6e4a1cb5453ef82ce3dd2861c50321864fbc75694bea31349348c453a192f6078c9d0576783c65d9abb5cbf52ed54b5eaaa9214ae7b5cf4af257df97be2fa2af9c503218652b2b8dd73f22ce5c6aaf4c71311b65fc486395e8ae7f5a9c7f050c38bee172c9f755c3ab864b542f785fb1316260c33986710bf217dcaaa90c32e7e10dcaf996491311430eae192d50bf6262c2f789830ce619c4aaa8f7d0d1243844c3827f218610dc81489892372106c7f78df721e2210c1a597670a76122424595bb0d925f7c96b92f726ae483692590dcafbf262489397df2419430e96a85fb131609fc2fc85f71e32570c2f789830ce655547be868921c2430c82287fb201e1d944bd841b21a25144b75916f287a60a4a41971525764f4c7b490e72bfe3a9c775536b848e10dc9b5573fa1c2462cb9f87f72bda3efc4bd87e51d4e0254b7f9160ab874b5433885f90bee570c8718e70ab874b542f789830bf6262cae1841b0ce619c42fc85f72aaa3df434490e11312548414890e311b6598c454552193124b542f789830bf6262c20d86730ce217e42fb95550d124384a90954511b643d47395663908642b4af48ea70916261c4bd9663012a50f4199978d248143d6863883f215a57a4753848b130e43d44bd93210fee3e74a1e900f2cae3a7479e55c3a5aa17bc4c186730ce217e42fb85fb2aaa3df487090e311b622a4ae190ad107e122cb2c8f8d2cc65b027c6c989108657a44c34e07930e1cfc189820f1c0e14a2a57c987041e0c4ca5795a904665c1439f8f631fca50742944e4b9312261c20283bb041e0c4c98395a90466392c7f28e69006e0972994c8430d1208f446d93290eee1dec39987350e563fdc441930b097e3b2cb1892f71f1a25eab83c8db2e0d48c691897c49d5f236c85688b2a4633bc48fb5665905622ecbfc8689257614ac893913b2f8a3a9c79f8ff72cca48c2b2cc7092cb13f865fa8bfd2e7a3f82ad4c20f080a56a27c3d19d1f0e0feaaa0c987064201e4a57557f996255c2aa5c8db2a955b8e6688cd32dc655fc3c287892cbe5502bb5d6a72ed53ace7598eaf2379502e0b391aaa3ef21f443f90cd1fb25272738c8db2b8542ce4c390b301ba036406a8e7123ed468633a96672a9d38964bd83331bfe022c71291a0a4cb261c13d934112f60ccc897912124ca3cf2712cdf91c4a502a80ac97d0b2240528bfc97b012a45fcbc6d5f11c11509690994d1284948a69148f859d6e3c027abc3471ead3c1631a8f0510e15d9e4bd833313065ae48c393a0a09b545ca7e974da94654e29f2c79727c953e64bd808b29f24682ab8d6832ae15d164c594112e8939360cc8e4ca4cb4994ba6573d97be5a6a96ad2d512fa140c3449300a37346e44be57b190865ec29fec63b0c6a46eab10c63b0c6a3c148dd530da8a210c4216897b04fe521417082dd261a402481a96210276043470454bfa97e4ff28dcc59123714b5638492d50fee140c870973d209a539480395450fc6403c2a4830312f65d9cab18f84a09b4b5482685490a86558cbc6504da5aa5d1c826950921c21a2428192d50fee25ecbd68eb1098a5cf47d692bd0d563df482696b521d63cb492486992cae1f6ca8593610eca1d84405960f29a2599c79d8f971e123b0c1a38349230e0ccc7a195072a5e3a6474b8fe29d873d7431b863322c2601cbb9965d021e3b0cb6d90af2df23cfc73396ccaa135ac44c450eb8fee140c3f68fbf11b65342b81c8db29a15ad696a904d2a16140c3fb8eb1098a5cf47d692bd0d5625ecbd6868921c25b44b5a87e50f2a3f0479692490d323cb43b2880b2e0622b2826d2d50a065cf482690eb209a542421b92d50fee140c4bd97ad21c23df4a858eb12e7a3eb495e86ab2f221a241a083b1212e3cb492486990eca1d643b0880b249e0e6497983092f8e5d9c8cf903b241e39da927c4c5074e493c83097032f99425e3fb85030fda1e543cc8fc12e3943ae4c486d511765f3487587592cc143ae4c489230f323efc8759096aa134b54a8585030fee3ac4262973d1f5a4af4355897b2f5a1a2487096d10fca52b479692490d325424736880b2a9a22dc88d97cd0f6a45aab9ecead2e3949264c192492dd63bc4bb9504da5aa1fdc281897b2f5a5e4475884c51efa1a2487095e3076a542c82696252cfa457421b823d21ba39e4bb9973d074e3eb4927849526c24accb8e94090b964c447df8fc12cc2553c92996571e1a1d847ae92091cce483c7d1504d8a065b44b5a87951f825c727d1d2e51c55401ea7287ecaf1b1fdc28187ed0f2a5e32b7fc7f70a061a24b7f94809d633ac47579006acaf25ec7be808b2cae4584a7c9772abc700e4af193daa5ab261c96a94e504f61c24a3452d58e121a2428192d51012261c7d1831725760be4178904d21c249ac7af853b0a563a9cb8585cb2e3949ae5d2926b274e261c96a8fa3062e2c1c9338bad2d8a) (ReplayFast.packedGroup 6 0x557475695dd27324c3aaeed6bd1f8a09ec197969900925d6401a9143078a0efc12f82651eba025490f95dd0aca04547b6919303ae586caa3555d862e09ec797819d03325574be18dfcaa673f3c41e975d1c9617ec4bd972f1f4254cc028833903c602547b786892ca2484c4be85cb02ce5af480491432922105c20e955d1222262493282652e825ff2804ce4b2eba3e847b786890bf6484c2e685cb28ed450e8a18f2f04ca40227e7d75d1c96261c7e79532a84f5d747258fcf2a6717ec41e891329224f944bd8fa100a202547b786892a66484ca1385cb0b9a5d9cba2575daf6617ec4be97912eb954ae40b952aaebb5d74b588988aebb1c4cbae868911b620f475685fb2b3a5344a8e93f520c613dc9a488bf1e6a44eca7386e90ee61cb4a2753f59c9617ec41e88db29a24fd475686892eba4ee4ace897b012a51dc199827b03c65d04981897b2dbe5dd4876872d0e623cf47a697d91ff23dbc9029502ae8325ec4be9741033a3834aa495f123a23dbc05e80bf025644ec79c8f4729cd54769fa88db29a25674bae8689107a140ca8e9063214a242c47b941109723e92852d51d20c6140c9fa88db29a2567441e975d0d123ab42fd9349117e429447c93cf0dca1ba49fb84b926c54f3e3b9872d0e625f6429593cf111e21ea852c5fb12123e94852913aaa3b392c28193052772106c9fa88db29a25674bae86891d5a25ec04a96df12f6025428194770e5a1cc4bec833322e614ac7a695f120194ee6389883d0bf6261c48993b9125e24cc262975d0d125674281951d28234d2445f96faaa3b392c4c3951d0a06531c9fa88db29a250442fd883d122652449dc95332eba1a24756897b26ea485478a876d0ee63c2c781958728e657ec776880520dd5d76389975d2d622622baed59d11864fd446d94d12eba20f47258ead0bf647f484397f1062e4d2445f948921ce242c7989103019e5fbc83184f725da452c8169818a91317ec41e827b118647f4a4892d12e415d7638989872b3a421c45d8988a10f54ccace88c323fa421abd4d7a92eb95fc64c388db107a5fc4389948927323b942e59431260625ec04a96df0e4e1cb4bcc87e2adbf40043b9900f2dbd421e41e85fb12264ee449789331c965244756959d2a3a140cc0792ed269222fc81689973033203c80057edade63fb2932c98724ca4022725c9830bf620f4281971d2f0a172c2e6901f0e124d1ca3c5265afba4992b3cc9892cf2392aa3cd479121624342fd97832fda590a8d1d1551e715396a7291a29bdf37bc80951b989723ada9ccc83d2fe252242e5901ea21332cc6629448a5a71b249694dfd9bfa3cf2a4bcf5d2d195aee4c1808d2d765a340d691caa07f203481f51dba3b606dca464ea598163a9460451fba3f6525c0629342a3bf45649615519931624dcbeb4f8f9f1e3f4ab6ad2c525914ef6b2d92c8a3b706cc0da91daabab1fe4a4e4f998a223e6283fd0652a714c4e13f900d291937be0b18deea9df1a2c45c94eea6ef591c9bb869d0bde4c4c83f95d5099a4ef290ec8d3116a4872bb8cb1b22815d36832974ca6af4d5cbb8537fa5b63b32865c5ef288958d646d9634a63f4c7ca4e9070af274a1cb368e912f2554161239504a5ef093c97b4ead8a064e82993c98910624c9a9d0d3a12b861a248c792151d5a17e4add90ad262154764c5883d2e064fd4a8e4f9b88360cbc4be937d2de64d5c7cd8f39042e432c9bf80e301c25b529cec41b1e8e3efca9f86ef273a3e6ca8c91deaf7b3efcb3055f39cf257cc262868908364b5cadf97bd0bf6244c88487970d024e647e086e126c557ce38495f2a743140c9d0898b0bf6570c34492149e6b262c2b185611e69460e6ba8d77230642229d0c503274147969d591e4ad1f0c5c9ab82472e514e869d089832b864f029d0d3a108365a3c2fd89872372606421b827f0bf2421c4c4848b26365554c1493332b761b24374935b069617dc78c90f114023b7487087fb25e64ca49b38e49071e4bdc71d920cad1f570c3449214a74346e4c0c84370d12261c13f95c321c225ec9d080bd017e43749ad9214b0331fecb0c9818a14f429cb4758198d1246e484389893032261c13f897b03c602543fd898921c24054b2c981d201e601c8bf96649dbb3b7420d898704fe46e421b90870d12570c4c4981927fe1fec1e190e1216a46cc797848b1056430cb5485f71fd14ffe21b897b1f4202f405f90dd26b6485276ec7693039421e8dc89872b861a2496b90d0a373106c4c395c30d124384b5888db0e024b5c4c491b9210e5c0c76e918f242a4f0475685c50bf617e4add897d20ae42b47a386e927de22c4bb38f2909121dec398872d27fe3d344c38405083609fca5f92f305ee0c2c17e955926823cf49e4950724965a948654edda3725ac44c486892b864b5c38088db1b06106c8ac898704fe422c8708d252cb250dc8ee90450ff643dc76e900f101625ec58e96eb12fa2e4489b8ba51b4a415c0f1982327562c1c9d393ef2c2a210c8bf96a711624d249e09825166614ac8ad88bf21f23f847d997052021421e4c396b11312101434495c325ae421c2fd9214a74325ec19993a0a3735ac44c486892b861c0446d898721c21d6c3b491b92e0650e48c78f57242a4f0475685c50bf25d9cadd90ad12fa533445893ef2de652bca1c832f08361feca5f95d125e6)))) (q (q (q (ReplayFast.packedGroup 6 0x50f4aed812d035a541c1b8523f8e2648fcb0f8986a47f5c0c4c38f052f66262cb4e829111b6553420d897b26ea3ab43b9923f130e1314344873527b53c16b4e954d2f66262cb89897b22e625f478292eb06261a2414885ef11b65bccb64971d2f22558c31d86350c565bacb1095b09e0b5a744c39563ae2625ecaa685ef2f66262c46d96c92e3a18ec31c85cd2ac642b4782561f902e1444389961f0b9a122c8ba8f7eac3f1c4cb8190a2a2eb1cd4800523f8e2625f401c829111b60eec20d809526ea02d419990ed247e55548ba88170a22587cbde517592fa45d4c0291fd025a1f740b392a6ad3b25f45c8942b274e307cbd9898b2a9a106c65e8da51b06340c69287132e061a24a6385032ca6261c679908b080a57a40b38ba5270a2c1c89b982524c25854b53969d17225ecc4c5954d0d12140c20d87132e06531cb2989872bd22e94202897d02ce4e145839261304a44dc8458cf31a4a236ca1593a7183e32f46d28d831a064e84aa6809503c65ecc4c5841b0e265c0ca639653130e083c20285030d12236c4be83bb2de617bcb6494ed2f2218ec31a862b25aa5ea417192eb2dd6415c0dc9035008e4034734812d105638f484953a1a74244e4b9f976b2a6243648418d0b25023474a8b8fb521fe411458e50ff97223f244be93a7174a4eacbb58bf51a0635a49c694fd225a44248a08e8d21fd5a76b4e915b12f62c6cb8d97b92e26500ca9890d917ea45048418d0b22124a0468e912d2a2e53f47da8d6927194e8604a841b05be4e84bd450ffa1fe5cf29c2c987041e25f41dd8039292a4e12af4d2032bd15bae34488db12fa0eec421834710e21ba47e08f4309723ce40198e2aa70b0c849c256538a061a2438997f70fee58b47b2897b2f5a55542f7948303c60254b29943d1e7a011caf896eb2ee54f46b8e85cb2c59553687b954ca50b1714a6b9300aa9b55344be97b31b4a2e449d392852116260cb898b1d27a22f7c6819159197a307c5f9898322ce50ac7eb927119523f4493e8fc92c2a607cb6595cb25124a04b588d5d19e64b0c6858d1d2516360c5f4905919623314b61912d1d52528c8608d5f20ca4b24b2d8ba523c94f46aa689832343542c26286890e02236c2f785032e3a3e4cb8197850b9a1a7cbde8fbf1016599c8d08f3b0c4e132491e554daa9a5ac44c4554daa9a33cc60f8b912856260cb898b1d1f925854c0f96cb304e4f444be897b250a0c4c84593a72f66262c148916717e632f46d28d831a06101410795a92d623574aa08b07174a5f7c82c953121b2420c68592811a3a4a2c5ef93ab1aba33cc681969b2bca44248968ea9294643049488d5f22b23a34b6a9064aa9b260caa68989098a1a242f78f792e23236c2f785032e3a3e4c97f97110c4e553aaa6d285041e25f41dd89830e025c0ca8584c50d1217bc281971d1f265e142e6869f2f7a3efc40591a12a9a189c9a388432af555061489541242e25ec8a896252a0d45464bd80b507764544ad58e5928b6501a942d2851306261ca858701098a1a2446d85ef0a065c747c997032f0a173434f8fbf2f7a599c8d0880b1f82189c784923d8e0248f4aa688b70efe3b8c96352858e26236c4be8fdd183e2e44a1589832e262c747e49615303e5b2cc1393d112f6261c262868919e24e9cbd985ef22ce2fcc65e8da51b06340c28197910fee5c747c99703174a5e142e68f7d0d3e4eac7df96a70fda4164405953121b2420c68592852d623574a228b071d6e597c1858d6917be58bcb71969b124257949d9910919ee4b3c68392cb25164b147e38e8d2749597e2818689130e13143fb8d832f66262c6d28cbd1306459c2f793d1183e5c4c46d897d1fba5e447c98f7d17222c745d293ab2e065c742e68fbf274e3f24b5390591a0650acb0a981f2d9633c486c8d0b304e54c484192852d62511475b93db0fda202c96a897b066658bcb2f877f23421cf43b98f5d213a1bbca5993b4a74b4e94a5153b5ad8e51aaa22cd5d131225ec1998cf112fa4e9c5f989831a065114b358e5923fa2f7cb25969b1a3a5794945910919ee341c68c8ea929464a429e8d0f7183e2e44a158983226e5854c0f96cb27a2422c9da8ba512fa4e9c38997031a4a17bc8b38bf3197a5ecc6d28d831a065ac46ae97132c5a2c7467993ab2d4e4164a9890d92106342c9408d1d27e2545ca5190c11abe53f489691092bca2f7cb4d53d193061c4cb8185ef130e58b6b8e962d0b9a3efa86bc9871246131434485032e3a1fdcbb985cb0b9a3adc86b8ed11d564f4286cccbd21b2477ab5fc8bb0b9a172c3898fbf2d7e4edca2588350eaa518aa60c08d05c6523293dc233006e09b4189820f24f60972989c5cb0b9a407cb5e85030bf65bc4989900f1eba53047c194de9eaf4df47ab96f325e24d5abd9d7b31c961c4cb814e4b907a392c2fd9143222a244ca485115a22a54cc7e2975d0d1217eca058fcf1c9613dc982827b20c620f48a196b32922105c20d841d1222243448589890e024d2479a96fb22763d8c9fc8f69229a5d3cbee9052af675ecc4be5143a22a54cc7e2975d0d1217eca058fcf1c9613dc98296bd1d5a3cbcb4c914d00923da48a18f5d012a4654a9592bf0e0220f49a484f720c6236c858899720de21e49fc888f21ca44ea88ac83d222a392ca9984f7260a5d7434485fb281620f47e78fc5284e) (ReplayFast.packedGroup 6 0x44ec73952cfa59e342c93c960928e159e6b3c971313053a4e7498e950b9a54d2ab4cd032ad23d849475679acf21c0446d96811aba2e44a158b1d1f925854c0f8c1f2d96609c4be93a7130617bc5d293ab2d4e4164a98909f19e6420c681898721164a04654957f1a163474945977523425ecc4c58989080a25ec02883390d12532465894c71b4a360cb8e85032d921fec7be8d69219642444c1897d163a2e445d293ab183e459c5f993a72bca2f7cb4d50919cd644b475494a31ada4a4c8488d7b1c4a1a24b5695692fa63d4c765825f090a487a712ce2505f25f42865c68912f6014486590b32b0959e68d0897d1306427cbd9898b298e1a24bba897b0672014428193c129da3df40b3967d2d6259e28d0cb9128562c747e49615303e307cb65982712fa4e9c4c185ef174a4eacb5390592a62427c67990831a06261c84592810d12236cbba916717e65ecc6d2898b1b063494389969d2f225b247be8d692342509438988db0a0634944c394c712f60ce40288d83080a4e14583968128d235749f894e91bf237fca7c93530ff63d8caff853300f611ecb0b54e99aba261c6b4908b19e62c745c893ab29d225ec4be93a71a064e3474692912946545c68e8d0b2ae232ccaf28bdf2d354e364c3908b19e625f49d38b911a065a7c65995711a163474a8b938d29fa44b48b196c2a84b32a4b408cb12afe357468593f11a3a545c9c694fd225a39acaf28bdf2d354686b588988a13f260c84f91a0a993059ca6494251e8e4b0284fc9830bde4f44bba97b31316427c7558983098a1a2446d85ef12fa1c4caf197111fba3e02755c97d13120eec4bd9625098a17bc344833900a25a74b8e85032f225b243fb97731d563df475b965d29f259f4a839013025656ac72692df2989427e2f7909f2d62262284fc97b00a20ce405a909f12fa08cc01c83bb29ae059c8fe8fe5227e5314a0e54d792fa0eec01c897b06720144a6b956b1f9a474cb3e812b1bdd39ce3648fc0a7a31c4c9e8554d852209fcbfb8986aeeb5dd42e2954d1ce6261c46d915309fe13ec3899814a2a7454c4c485c50d0e57a28a9c82b22a539cebba8e73250a13dc9095285aa9a25ec04a81e32f66262ca6397750b8a1a1c20d8713250a140cb4e87f729f65554a6e96532f5a5ae4a1e8e21061645f48af52138b8a1a1c8c792132b8617dc2fc90e32a9652d48564e73aeea39cca7f89889ce75dd434397b31316553420d8e7312f65fdcadf9555250939ce46d85c50d0e1c4c9428e73218e17e42f7935b215a5ae47a08fecadc34ff49e0563d97ea32f4681976b2d3632c4b1e8cc528e2342c967528fa51e5b0c848912d2dc15dd6bba96b113115dd6bd9898b2eea09fc8458f0522b232a45c8942b12fa4e9c60f954d083632f46d28d831a065c0c46d96b11aba503cb89940317ea2e9489b98252c2a506c93e96cb2b964a249409141195232f45c8942b226e5854a0d96cb2b962e945fa96b11aba236c845870112fa4e9cbd98da51b06340c90b8bdf16364eacbb5969b196258f466294711a1634749458e9119e644b475494a32182357c83292c9102e596c9c98ea52bc9450658392612ed632c466296c328e2342c68e928b1d2233cc8968ea9294643046af90652592205cb2d914116364dd47569024a81f32f47829159183e32a45c8942b1fae2c747e4961524e63f4493e954d12fa5c0c46d87011d5a5ecc4c5841b2eea09fc4bd93750ee61e0404a8333204a35a4a0781e32d623574344840521164e9c6d28d831a061fec28187db2bd2059c5d297b9275632c4b538cc522b65b0cb6595cb251251c49408d0b1a3a4a2c8b697b3131625ec8b98333012a078c4be841b2252461415582a72be245ec801978ea2db44b475494a31ada4a4c8488d7b2112447caf89126ae071a24bd9898b2eea09fc8458f050e0245646548b9128563f5c4be93a7183e553420d8cbd1b4a360c6818d25208a6074281897b163a403c0f180951f9258549398fd124fa35a475688db2d625c0cb6f8d5d2ca61e0c3c08cf3174a420c9d592812d4e4fc48ad96cb2b964b0c6858d1d2a2e528c6b69293212235ec844911f097e3834af8913f2bfd3a4640b85110e025c0c46d96e91d223d042e6848b22d9485ebd9898b242e1c04b8196b1080a09fcaa696f30836078c04a924d26ea0ccc8b98f55016a43b472f82dd05c210cc7f895071e7237ec0968f472f96554caed8373262e205ca1a979b25f54ede7b28515276d5dd64c387012e065dd499f90a2aeeb1c0446d89871006131434497b313165dd4148954d083625ec0f1809526ea0ccc8b98ead204a1dcc3c0940f0fb61f74bb994812be21ca49084ea59812302c752866722e1503e4bd8333012a078c4be841b301e503c06e80d9025a06649a191d302ce4072bdccb91174a4eacbdc5775930e5ecc4c5954d0836531c91fd6532d3b17dc2e5971c9e0b1c04782954d12fa236cb4e923f2eea3ca4bd9898b080a1a24756940b2a9a5c0c27b8689098a533c75595e8a817507c7b1881720021cd480b4f29aa9a25f446d969d1e0a48fcbba820f2f66262c202868905220eec9798713283a4cfc3c18f290dd256eca05961f27095dd610797b31316101414883bb2de6106c4bd81e3012a0ccc8b996252eea3ab428193db2e42457c80691872be23d1cab2913b1d114f6e04a81e30836)) (q (ReplayFast.packedGroup 6 0x4032a49c9891246524cae055d391b617bc37f87fb12fa140c34496b32ba612fc76591271da215b4a91848524de38acbf9902d03424872844c4850e915d5e83292c92eae596a88fc97d223e42240ce84bf1d9612147155757a4c257945ef969aa46f43dc91b9757130e140c85b965126ca55544c195eb29fe262291bd0f707861a244be8165246e262c2fd90751efa5f4c4c585fb2e8e261c34490751efa5c74b4e883d0b9a407cc0d91ad13065accb5e969928ed4da64c4898726d21314993937aa46f43dc4be816507861a24b4e9237240617ec83a971d1efa173444f97d3203e550cbf09476aa872624488954327b250044c196b321ae5af4b4c9312a40725f46d292032d3a2c1c9338ba5175a3e3cb0a897d274e2e4493096a722b63f5c9398c1f2d9649d487b81650786140c3448d0322ce17bc7cc94ed27825e14a0490e912f62c7445085cd113e229c7be8f6900a20ce4a8f912f2a8a44840d0964b1c122fcc82c95311f2a2c1c9338ba5175a3e3cb0a897d274e2e4493096a722b65b2c7eb927324ea25ec19c850321ee229caa281651efa0f0c89780512242382482c953117e6592ca8f819b033e1a7c44f85cd11422c74681936b1a4a52b44c38cf3080a40348418d6925024d04a7a969f196655c46858d1d2a2e3ee428194372e72202c98f4fb9a1ee0f0c0b29121130e4034202936b1a4a0d041d885032a8a35749f894a31ada4a4c7dc8edb2f4a4c1c18e95e108625384b9a83771c513ee66818e6b0ff644b49b994fd223e3ee27cac9891ab64324b5590d7201a3e54a7a969f19665a0cb1b92811e9651244bd833900a210dcb12967d1d99512669294ad27e233ccab88d0b1a3a545ca51953929fa44b4a248bdf2be93d2e0d089892d5617bc87b83c30a061fecbfc93731e023cfc7a591271d8a4b9491382172d660b6a7cac97b0672014434f8f7d0a063e54b4292e5042e0b6cb59922510f23c04442935523d24dca901d2031306140c87b96f31f423fb4aa28f410e3656ea7d0d0f726d6260cbc081650786140c3448fa12642261caf5911d2b8e55549788431085a517c027910123b6527a901d0f713065e0420d85030d1255147d092030a0655144c4882b12fa43dc344889f264a261cb78832f208d5bc687b89832f02106c0b285030d125bc47be92d72b06439c7245203a406560c8738e48a46f1c6c38e95baa64b26243fb9773264a157c9859236a4af3ce486e812724ad56ee45395bb2e393e864c1841b12f63e84028833903c637cc7168e18a9eb0ce459894f501d64b9410b946aa683261c4bd833900a23df428186891f2a5a149728217041a4d0416d91f90ffa5acc7b18f85244943de87b97752d622622bbac97d2eea5ecc4c5972d2c56261cb3c8f570e124114b975725901a1fbc3f2572dae5a1fecb9297b3131658ac4c3972d26de25f4b3c97752656422c6818cf3183e2e44a158b071fa65c4c89c96cb1f224e9c5d292612ed654c4841928117ea500c27b86891b4a3cbc0b395e89e5f261c20d897d1e5e101413f8b071722360cab48709130e25f4703941f229e0eecbbc8f6324f6405c24295d8aad332a4b5893a71aba35a45d2898704fe106ca60908b19e6340cabf8cb11a16347494595692ef65dc489e536fa65626249b79104ae5b5cb438487fb2c563ab4ab28d25163a2e44a158b071fa6585460f8cf312fa4e9c5d298252f724eacb53915b2d9654c4841945102ce5e442fc9706a8a359e4bba97b3131658ac4c3827f12f63ab4ab2833900a251447d08f6f1ea625f4a4292eb05ba0b846b4841b012a43b40f194c11b4a360c68196f122fe5d2c7a48e0d021a4f4c89d88db078a4224a7090ad2d025c144c48d5d19524d0c73e97b6ae5b58ac4c3897d2f66262c13f96792eea25ec19c948525d6078c028972d027a058481a577b80a25dec13290b4a59f340c96754f1883606b40d9968ca29b5af48a6819d29e158aeb1597b313165534b1597f721a658ac9608f4329de248c41585110e12583c45d95c1220a4d1c71c88d910da21fc2e694eb1f7e17e4b9992ed132d3d0e4be977526fa0cbcbd9898b2cf2106cb798f431e8e4412960d2c113113d0e7a1949724893d1e2e68fc1215a3d1cb39953ea5835a74bd9898b2cf2106cbba832f2582434c4be937d2de65aec979962b0a224554aaa85f91f36059c9f795c32aca4e74a305155ad3a1a24869897d2eea4df4197962b0a2259e4bd9898b2e3a48542e68fbf2f7a1514922939d2a9d3e6e4c5841b12fa3e6c10c834722aa482c91d92e506b20d7cb69539da15a4e72869d62b264258acb4e90d32c662622990c5110d125dcc3fb969d264214f429c8f75248a1734ae74e21811a38848e550d3898a58ac28886892ee61fdc4be90d32f224fbc2fc853d26f65cda869d67925e65dd419784c52c56144434490d3090a5dcc4be97b3131639e4bde937b0a7a14e496c95f3215a3cec1859513273953c6a7890faa5835c4cb15d7752cf25cbc3448fa11ede5ecc4c5897b1be602540f1833900a225f4bb9962b2be24b04bba96792e5e1a247d08f6f2ee625ec0f1833900a225f4bd9898b0bde4f04bc8863922fe4914a719544a583531c70cc97b012a078c20d90ed1c124b9409d943d1c3255549609456a6df13dc4c4882b1c921c2445d96810ff64dbcaea8a17268e236498592f52382) (ReplayFast.packedGroup 6 0x48dc3fd86ff1d8e405caff8eb72b165eb424288db1e0238ac4de86392be23e0caec93e9208138ae28190f7131617ecba8868920ea570c34f897d2a3226241d887fb11b642e44bd86ff2f5a5d1c4c3958b126e3df47158f832b6a1eb431995f12fca5764486890b05b25d94ad94e2b931617ec820969d203d3c064be898b1e023e0cada86271c565ea29f4d3e91e213c064be898b20823fec7888f01291e38ae9758e2aaee75dcca6394ff1311531ea6397730a064494bb985030d1243dc8c593652ee5462e4c190d12aaa4c02892c9870fee1314892918b21ee0d0421b935b216d462e8c587990f2a5f8a710ce211e795dce28186890ff65dcc91b90f724ce57ac2fd964d2e3a4db475685fb2e3a1a2483a92372d3a55949689025130624dc87b88db0bf61fec281868927625e4c45295e0a6db1fec281868926da46e47e055eba4ce48dc37f85032bd62624bd590f72bd6499c91b86ff0ff6140cbd695ad0ff6140c87b95eb1312499c34494ed2d921a7c9189176ab5b260c20d80952b5a3ab437789892baa1bfc3fd850311b659248bb876d219a5f12bd5c97b2f564cac40b930b1d5a4112bb9c9872ee6131475b93692cba17ecbcb565da1ee0d04b2e87fb130e520439e8735246e531c3448503098a3adc73c97730dfe43dcb4e88db2dd25ef4a56937b201e10dcb33909d1d5a4d6c79d8773242a49143778f7d1eba0b64af896c6acbb43dc4c3965d21ee140c73c86ff086e5a74a56565d8d12140cbb98341298e4d6c90a8ef12e3a236c3fd84c51d6e39e4b4e889f114a542cbde937b2622202c40a954f2cba3b148ce8edf1306192c91e5369930e13143fd898926d2577c768930aa14f2f7c853504590564004399872b1fed433640a90cca2ef262444f88a51fee1a24364873d22ee3f02af5c6ff21ee57acb1490452052260aaf5d0f712fa25ec3fd92370dfe140cbd695eb2d9217bcbc2868929da499c1078341076a09fc0b288db113e2294b4a90f70d12140ca7688a5246e236cb4e897d0ff61bfcb648f7d2b861a7c2f7978524ce0ed413f8165086e0e5c3f2962d225e202cabc95d5263e5c643748fc10972405c75b84851e025764ae9948ead2b423cb59969527a208f497e5695abc25754b4a847f1d723adc9698750ad2b236cae1869f1e02574aaf0c34112fa0ed40b295e12af25a548868f49033a00dc79f8f01097e38aaabcc20f080a0d041da827f2af245249a9925b1ec648a2933d08b246e32f45839267174a2eb47c7961512fa4e9c5c892612d4e456c7eb9273183e5b2c93a915924fa1bfc87b8d031952572c94492812c7a58a440b976b19623ab466290012d861df43bf92cf2caa59348319692acab140cbd592370dfe205c87b9045086e3ab4800877b295658a44c18bf52116307c68196551ab62f7c945969b2bca596ca3d8ea92946369428197ab23065a74ab296e919e64b2483f563dac7a416487b8ead246e593446d97830bf6140cbc289372e3a1a2483a86ff0ff65a7495f9565113e2294bb4901f26e651e47c1909b1e6e18cc85896fd10f141668128982ac7b1fec91b86ff0a0625ecbd6908b1a06456465e8b0724ce2e945d68f8f2c2a25f49d38b9124c25a9c8ad8fd724e6307cb65927524fa32a4ae5928925021a2487b8da52c7a1fec91b86ff0a0625ecbd6827f12fa1a2487b85ef2f0a5b247be95c30d3e416420d8635290a0254315863b05ca56b43778e0b131257548c893fd282a235c98591baa0b343dc4be87fb246e1bfc28196c90d3e36948458d0322b232f45839267174a2eb47c79615274e2e4493096a722b63f5c9398c1f2d9649d493e8ca92b964a24940827f17e641646588cc52d864b3cb2390f712fa0ec420283412d921a7cae18f7d0bde140cbc2868929da25ec13f92370dfe1fec0b2940911b6227c9b992932baa59d4ae9908f2a760e5c897553ba1ee25f41d887fb0dfe140c0b2953b0fca202c98f9719291e1d5484495d8a5271fec91b86ff0a0643dc34494ed113e4dcc46d85ef281225f41d88ca9274e2c1c9338ba5175a3e3c5c892612d4e307c82c8cb12c2a456cb658cbd2b96456466296c3259e2fccb6491671b4a422c6818fd724e649d493e9289250205946ae928b1ad23c0494988db0d1217bc28194092d3a5b2434f978529da5dcc262937b2a165984988954f1e1a3f04264923ca52733cc8968ea9294635b4949911f1af63d9c6bc8d6b2eae357ab23c9891ab657548c8928b131243246ad85ef2f0a2c744bd908b0d122c1c60f8d032812236cb23949319e644b475494a32a724194964965b2d3e2ccc89591f71e9a55b4b8c96b31d1a523ab1ec98317ea5dac20d809519622f7cad68cc51d5a58f4b4d86ef2d8657ac4c48d5b2baa4a2c37f87fb131246448648d5b11b6592444f88a50eda5fe440a94ab29265794679912d2cb63aa4964974ca6db262448885fb0a063f049b68f831d8a44ea812c41b0ff648dc37f850312f65eb404a95ad0dde43dc756964d11b64094b6f880b102a1dfcb49c5fb2e3a1a2483a85032d3a4afcab288a51f82407c89d8ef12d2557ae4c1841b12f60254ad6827f290a078c0b28405076257acae3930d008e012c80692f11cae4f6a8ddd26f2fe5382e20d897b012a56b4377827f290a059420295eb2b8e06e4216930d1c16012c46d812d25e246ec86f4e8d9d1a))) (q (q (ReplayFast.packedGroup 6 0x445c5fa8bfd2b5e32c4b6b912d1d522e94b1f93ab2d355efeb92898326221a742f797f713123ab440b86ff2f7e40043c0877d0efe1decb8089312baa265c3418f98a22f144437f881720021df4aea93370ef61dfc34e97bf222e50ec99e90d529a65aac31e8ef32fe649bc46d82e52f515c964be92ff130e50e498897251bee205cc0e4df7aee643dc4c5841b04fe0594197937d1bee5af4b4794f12a0956461d99590a943106c13f94a11be64baca02550586963fbab92c983262250e44c592ff130e43dc28897f713123ab4aea86ff2e4a09fcbb990f72f7e205c34e85111d5a5414ba1882b11b659b474991972e315c968189725130617bc288978513125efc98f881722ae575434e882b11b659b474988bb235e4ddc36487251f821334bdd96f70ab550e6988943921ed50161e18165280a4622a1cc98b086e144440b9438a80b04f4a0251af931220ac4508ff7235e4c7a97fd3112fee262497f87f3102e144437f87ed0f3258d2b46c1ad0356106ca78968d2c1a06cc0da914cafef5fdc87b97732622571c4c597f7130e09fcbb98405292a43dc4be816529864c4421b851120621ff49d493a31eca260c86897f52661571e4c5898704fe571c4c1834126b65fd48ab4f658bde1a7497357f7a6225fdc87b898b26223d941a0829126b643dc28896710f321a24a04569bad364194af293bc9ecb10dc37f97c8a62343dc4be898b2ee625ec98889832d725cbc20d80951eca261c92697fb25b600e41da83211fe63ce4a5b86ff0f06236c75696deaff743dcbb9898b12f64c44b5c898303c63d944c3924d2ff62e4458e972f183e5844692897d274e456abfdc98704fe25ec4be81650762530c20294952ff65e74103975f2206067472c80cd23f53d967b289892ee64c444c1897b1316106cb5c961121ee5afc96d8fed247d3d96b0890f712fa0594bb994c30762262c1a0931112f63d94bb99311130625f44c5841b2c2225ec87b83a52a025fb491f4f658a061fcc3898983012a078c4c5841b1eca5b44a6d97ad300e520cbd0924705a2012c0238f3d25e2388c72d8187074d5afeb5f9648a6234c449e896111a4a2e4458e977312f625f49d38c1f3042584498893d12e7234945c8942b163a3f24b0a897b21ee25f49d3898b2ee6307c681972f17e6609cc0f96cb22ce4dfc05880911f3e3e4a8b3c9892192356c4c3908b19e6459c58e8fc91b4a307c6549429174a420c9d592812d4e429c9f88cb12afe342c68e9517294654e4a7e912d1cd657945ef969ab043456cc108c1f172250ac7e4961517be5ddcb658be911b632f44c490c91ab6262c4c3827f211633cc8b38d251b4a340c8ac8ba51fb649f49d595af210643649408d0b27e23474a8b94a32a7253f489691092bca5a6c5f985032dc250e420d809528fd456e65e89892192356c4c3908b19e650ac7eb8fc92c2a49cc6d28d03195245647e88ba524fa4eac84196a7214e4a048ad8cb127e25b2cb4153118bde43dcbb993d12fea5c72847c98b04fe423a9e8c5ef2c224f42b9cc50313165ce44c3827f211633cc98889892192356c8b396111a4a2e44a158fd7163a3f24b0a927312f643dc4be8165274e369460f8d032336456cb6592751f7e54c4841928127e22f7c8979611262217bcbc2898910565754c0e91dd101641c2897ccbd21b2342c68e839711b6545c5d294a3275654e4a7e912d22125794b4d8bf32dc2106c0f1912f291d5a0eb6b9683225a4b3c82657398bde58449e85071a0e25ce2988d0f72ee64c442f797f52e393efe5c88b1d1f922f7c5f48c1f1fb656ba8cdcfc92d4e2e949d553118bde58449e85409a8124c448cd5611a1ee25ec4c5977322ba0ccc05a843705223ab4ab2961121ee25ec4c597731d5a55943448333016a10dc148897d02ca0d04a61935b2d3a5c74bfa8fbf0a06485445293112a9e4c0c87b897b13165dcc8ae8291086e0d049ad971d2fea0ec434480b50e120cccb359409242a3df472c8f3d2a1649147ae86271cce55eaa85d50b0d3e1a6446d898b06823f0444f86e924a248b2981cf7d1eba260c981944cac2358444c4966d27822624b3685ef11761a2438486990d3e3cec46d88bb10561ba436497192f9a21f443f8fd89e773cec25c87fb2ce94f069e08fe30a3614648555611930658440f180df269a4ce2b3ad6751ef13f667ec949d20595af613d832f2f025af4b4b4eaf8b8a2304757522d898a1a24abd922d20c2246c9cb57738a065dcc4c596512ee6262c2fd971d2a325dcc4c585fb0d1241d4ae1956525a154664c496130f5a1eac7e052d1aee6262c968951913060254bb9898b0bf65d1c4c392372a323b1c25c8ffb200a260c34490752b863fec28187fb2b161bfc2fd971d0d1241d4b4e88db257e52e47e0901f2f2a4c0cb6f92a10efe1ca4b218ef12f5d4b464bd969d25a144be89796449d8f5dcc4c585fb2e8e261c91b951913061a2483a95c30a061fec37f8ec7202e57fcac584851de25d4437f87fb131617ec344881725a2418c2b19001108e1dfc39891b4aea325ec87b897d0762262c2fd9747130e1a2483a8f7d2e3a5d44281853f012a5eb4af895d905ae5accb4e901f27855466bb995190972262c2fd971d0b9a262c2fd90412d3a407aa8cd0f712fa5dcc4c5951913120ec42818689217225ec2fd90752e8e261cae18f7d2ea2) (ReplayFast.packedGroup 5 0x5fdc48885fb1c86530487b83c302ca5e2cac897492e5202e4b4697592d7a43747c3970903be0e9c1ff925707560864b7a4ebdafee380c2fd90f72ee65d1cbbf8ebd2c261eb43d596349c075fdc2fd97472ee643dc4c4977f1d7a380c4c493e525e643dcbb997f70bf65d1c4be977f0dfe14444c39651102e4604bc093a920c63af40b294c325da5fd446d883d1166441c8029581117e440c9d197f31fce4f9c870848b00f252e497b91791e8a468abc0d3a9130e25f40b294c307865e04a16975927ce3cf4205840d042e386c7fe833704ce554485a4e038bf614449768e032fea40fc384883d23564014ac0868b132d5e064c3897d02ca530c18b827b27525e046fe4ebd930e144413f96511d7a5fd488356518ffa0c5c818577f8a225dfaba3d7472fee140cb285747ae8e4f94bb9972f2e3a5fdc2fd89872a524cb4943571dafee5d1c98c971d2e8e4f94bb9972f2fee43dc4bd86ff2f163d5485e9286ae3b584c3d69634ae8f2624bb9897d2fee17ec87b816529865d1cbfa971cae8f4f94bb986ff2fee17ecba387970fe66004281980f0fc54f969f289892fee260c48896dd0f561eb4b1a53e5a7ca5dccbfb85fb21ee5fd4b8e53e593064f94bfbd7f71fde53fc4c44fef9fde50f498897f721ee262c20d908f130e0d0434386ff0a221fcc40b900726b64c027f7d7f71fde4c44bb9943d131643dc1a095552fee1a1ca3e8eae9fdf53fc4c4555592f602540f1898b083643dcaaa85ef26b63fbc84096b91fda4f84c03543da6225fdc4c590f7287a58a421b85110dfe5f244c3952d21a158a6a7f8988a87b5fdca1e9629130e43dc988898b2fee1a1c868955528fa3abaa1ed4ff131158a6988897b012a078c4c590f7086e1bfc20d97732c5255542fb85ef287a4edcb5c900f300e4f840238fed29063882b14d7f728fa1a1c7575311930617bcbfb868728fa3abe37f93010a263aba75ec97d02ca440c75e57f7afee4c44b1488170a224e9c75688db2ec65862bfbd3112c52205c288898b274e5dccbfb90f7131220ac8ae8ead0e2640044c488bb2baa1cac3be93371fed58a69888511131658a420d90f712fa059497f93a7130e09fcbb994392fee262475683c3298252846fb882b102e236ca79961911761ce43a0872f2c923fdcae685cb110a1ba4b3491e91d824b947be974aac534c44b148982a74f25f4bfb94391d5a4bfc98893a72ee65c94bdf898717222f7c4c5841b04fe369440b981d0dfe205c80087810ef652ac4c3908b1a0633cc8ac8cbd183e32a4a158fd724d249cc7e8927d21064a044c490c91ab635a47aa8b1b1f925ddc5f496cb2b964b0c6858d1d2516)) (q (ReplayFast.packedGroup 3 0x5a744c25747ae8e5fdcb9397472fee17ec28892ed1c06244441695d52efe261c75e9063102e1bfc94a8e032fee4c64ba3897d0dfe205c75e94e5284258d294ad2952c263ab49f2900126b240c2b09c6ff102e418caea882d122217ecb0997d7200a40b4800848b203e162caab887d10d621bcc0653e5afee24449f2977321ee5e2c7568f5520021df43bd877f205a43f499b935f20de3b2490c54e5a1ee0f0cbfb89110bf620b4bb997470a225dfc4c394e527ca390caea81652aba4df4b0997d70fb624ccb5e90b51efa078c0ef81e521c24b9c99e9743291a555c16e82e121b65e229bed773062e4df419793e525e6) (ReplayFast.packedGroup 1 0xba38985130225fcab2969d297d559634484ff0b9a5594ae1918eae8f26144c0974712fd52fe28194bead3b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008800800a000000040002000000000000040008000000410000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008800800a000000040002000000000000040008000000410000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008800800a000000040002000000000000040008000000410000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 58, 87, 102, 157, 174, 205, 207, 219, 231, 235, 250] 0x40008800800a000000040002000000000000040008000000410000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)
