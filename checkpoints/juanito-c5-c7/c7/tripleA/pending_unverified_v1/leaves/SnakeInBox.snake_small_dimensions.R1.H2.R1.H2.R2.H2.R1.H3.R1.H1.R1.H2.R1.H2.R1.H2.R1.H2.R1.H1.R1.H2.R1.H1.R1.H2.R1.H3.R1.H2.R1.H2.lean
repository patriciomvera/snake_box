import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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

def mult (z : Nat) := (adjacent 6 z).toNat + (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 40 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [6,40,48] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [6,40,48], 2 ≤ w.countP (adjacent x) := by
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
  have bound (x : Nat) (hx : x ∈ [6,40,48]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 6 (by decide)
  have h1 := bound 40 (by decide)
  have h2 := bound 48 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 6) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 40) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 48) (by decide)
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
def ports : List Nat := [6,40,48]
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


namespace TripleALeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0xbd5732e4)) (leaf 0x1a62cc4b893)) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x11462126a)) (leaf 0x1ba36c698cb))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xe95cb252)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x14d69328a)) (leaf 0x4007f8fa1ec3b86f07e)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xd5da4246)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x12c651278)) (leaf 0x1fa3c4768ad))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x12f82e)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x1021e43b859) (leaf 0x184f022aa)) (leaf 0x19a32c2684b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0xca58d240)) (leaf 0x3605c0a01322584a088)) (.fork (.fork (leaf 0x9a12422805) (leaf 0x139842)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0xf45e13c0)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x14d86a)) (leaf 0x11221404805)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0xdedb624c)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x13766727e)) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x109e0c416)) (leaf 0x1ba3346284d)) (.fork (leaf 0x3105209411021441004) (leaf 0xb255d2b8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(prev h 3 6 (by decide))⟩,(up h 73 [75, 89, 105] (by decide))⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 28 5 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 16 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(inc h 44 7 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 10 6 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 35 4 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 60 [59, 64, 44] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [37, 38, 101, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(inc h 7 4 (by decide))⟩,(low h 76 [75, 74, 80, 68, 92, 108] (by decide))⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(prev h 19 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 52 0 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(inc h 13 3 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 38 5 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 25 5 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0xc357f2fc)) (leaf 0x13a25442815)) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x11a62d26e)) (leaf 0x3b83806e8da1a83304e05c))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xefdd8256)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xc217c2e821) (leaf 0x157ea8290)) (leaf 0x78070)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x12581a)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0x1a218428849) (leaf 0x130e5a4b2)) (leaf 0x1e23bc748b1))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x131832)) (leaf 0x1b2344648c7)) (.fork (.fork (leaf 0x1021fc3c861) (leaf 0x2b9)) (leaf 0x1d232454889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0xd159b244)) (leaf 0x1ba2844e89b)) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x126e4648a)) (leaf 0x1de3b4758e3))) (.fork (.fork (.fork (leaf 0x1521a418829) (leaf 0xf8dea25a)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x1da1f43682d) (leaf 0x176ee62a2)) (leaf 0x13a2540e815)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xe3dc024e)) (leaf 0x1d22a444829)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x14267d284)) (leaf 0x4007e8f41d83705e07c))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x10e615266)) (leaf 0x1ba354698c5)) (.fork (leaf 0x1922a444885) (leaf 0xb7d68236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(prev h 5 4 (by decide))⟩,(up h 74 [78, 66, 10] (by decide))⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 30 3 (by decide))⟩,(low h 110 [109, 112, 106, 102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 18 2 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(inc h 47 7 (by decide))⟩,(filled h 55 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 40 [36, 48, 104] (by decide)),(prev h 36 6 (by decide))⟩,(up h 120 [119, 116, 88] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 100 [99, 104, 108] (by decide))⟩,⟨⟨(up h 64 [63, 60, 48] (by decide)),(start h 4 (by decide))⟩,(cycle h [68, 84, 100, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(inc h 9 4 (by decide))⟩,(up h 78 [77, 80, 110] (by decide))⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(prev h 33 7 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 52, 84] (by decide)),(inc h 20 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 54 [62, 22, 118] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 14 6 (by decide))⟩,(up h 84 [68, 116, 20] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 41 6 (by decide))⟩,(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 26 7 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0xc057923a)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x116e2626c)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0xecdd2254)) (leaf 0x1e230458891)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x15369f28e)) (leaf 0x54028)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xd85a9248)) (leaf 0x1101a1)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x13d84a)) (leaf 0x1e23bc7386f))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x130830)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0x1fa2043e87b) (leaf 0x18c7112ae)) (leaf 0x1ce38c33863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0xcdd94242)) (leaf 0x13a26c4581b)) (.fork (.fork (leaf 0xca13422805) (leaf 0x13a8c4)) (leaf 0x1ee39c718a7))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x12d8aa)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x14f86e)) (leaf 0xda1341680d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0xe0dba24c)) (leaf 0x34c2d8570a814e28843026)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x13be70280)) (leaf 0x1fa3ec6d8bb))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x10c611266)) (leaf 0x1e234466851)) (.fork (leaf 0x13222443885) (leaf 0xb4d622c2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(inc h 4 5 (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 29 3 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(inc h 17 3 (by decide))⟩,(up h 88 [96, 72, 120] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 46 5 (by decide))⟩,(filled h 19 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 11 4 (by decide))⟩,(bitC h 15 1 1 (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(up h 62 [61, 64, 126] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [49, 51, 113, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(inc h 8 4 (by decide))⟩,(up h 77 [78, 69, 13] (by decide))⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(inc h 13 7 (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 39 7 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(prev h 1 3 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0xc6d8630a)) (leaf 0x16e25c49817)) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x11de34466)) (leaf 0x1d639471863))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0xf1ddc3b6)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x14b866)) (leaf 0x3905a0ac15021012)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b809) (leaf 0xdc5b1360)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x133e604be)) (leaf 0x400788ee1d83a068070))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x107607262)) (leaf 0x1d633c668cb)) (.fork (leaf 0x12622c42883) (leaf 0x2023f4788ed))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x123896)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x12964b494)) (leaf 0x3e8770ec1d63285506a))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xfb5ef25c)) (leaf 0x1fe3045f8af)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x17def42a6)) (leaf 0x1c628c31823)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xe6dc6250)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1448d8)) (leaf 0x1fe3ec778bf))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x111e1c268)) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x19a27446885) (leaf 0x11c888))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(prev h 6 4 (by decide))⟩,(up h 75 [73, 91, 11] (by decide))⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(prev h 31 3 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(prev h 18 6 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 50 0 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 76] (by decide)),(prev h 12 5 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 37 5 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 24 7 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 65 [66, 69, 73] (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 34 5 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 21 4 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 15 5 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 127 [125, 119, 95] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 27 7 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(pinD h 3 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0xbe57523a)) (leaf 0x2c84d09612824c41012)) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x11562326a)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0xeb5cf252)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x15069928c)) (leaf 0x2023f4788c1)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x124898)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12d653278)) (leaf 0x1fa3b4668ad))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0xfedf625e)) (leaf 0x1ca32462885)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x188f0a2ac)) (leaf 0x1b634c2d853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x121812)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0xca12422805) (leaf 0x12263d272)) (leaf 0x1ee3bc738e3))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0xf55e33c4)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xd219424829) (leaf 0x14e86c)) (leaf 0x1322240c809)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xdfdb824c)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0xb215c24819) (leaf 0x1408d0)) (leaf 0x1fe3f47d8bb))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x10ae0e41a)) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x12e23c44887) (leaf 0x11a884))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(inc h 4 1 (by decide))⟩,(low h 73 [74, 75, 77, 65, 89, 9] (by decide))⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 28 7 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(inc h 16 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 45 6 (by decide))⟩,(up h 128 [126, 120, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 35 6 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(inc h 22 4 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [41, 45, 105, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(inc h 32 5 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(prev h 19 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 13 5 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(prev h 25 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0xc4581300)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x11c63126e)) (leaf 0x1fe37c6b89f))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0xf0dda3b2)) (leaf 0x3643c85d0b616628849032)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x14a864)) (leaf 0x7e07c)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0xdb5af35c)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x13e8cc)) (leaf 0x400788ec1d034058070))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x105603404)) (leaf 0x3a06c0c918c31044048)) (.fork (.fork (leaf 0x1021e430841) (leaf 0x63e)) (leaf 0x1a2334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0xd259d338)) (leaf 0x1422744a81d)) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x128649490)) (leaf 0x1de3ac718cb))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x12e8ac)) (leaf 0x1822fc5b8af)) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x17a6ed2a4)) (leaf 0x7a0ec0e81b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0xe55c3250)) (leaf 0x3a0580a914c29044028)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x145683286)) (leaf 0x4007e8fa1e83b05e07c))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x10fe18268)) (leaf 0x1be3646b8d3)) (.fork (leaf 0x13623c4688b) (leaf 0xb956b2d4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(prev h 5 6 (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 30 7 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(prev h 18 4 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 49 0 (by decide))⟩,(filled h 61 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(prev h 12 3 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 37 1 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 24 3 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 64 [60, 48, 32] (by decide)),(finish h)⟩,(cycle h [98, 100, 102, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(prev h 9 6 (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 34 3 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [13, 14, 29, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(inc h 15 2 (by decide))⟩,(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 42 5 (by decide))⟩,(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(inc h 27 3 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(prev h 2 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x11e88c)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0x820f41681d) (leaf 0x118e2a26c)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xee5d5254)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0x1546a1540)) (leaf 0x43)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0xd95ab248)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0xc214426849) (leaf 0x12fe584ae)) (leaf 0x114a27))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1025fd260)) (leaf 0x1ae32463847)) (.fork (.fork (leaf 0x1fa1f43a85d) (leaf 0x18ff1862e)) (leaf 0x15229444885))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x122814)) (leaf 0x17626c4981b)) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x125643274)) (leaf 0x1e23a4728c9))) (.fork (.fork (.fork (leaf 0x1520a413809) (leaf 0xf7de825a)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x150870)) (leaf 0x19e23c2780f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0xe1dbc24e)) (leaf 0x1d22c4548a7)) (.fork (.fork (leaf 0xf21842c819) (leaf 0x13f6774ec)) (leaf 0x2023f47d8f5))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x10d613266)) (leaf 0x1ae34c49853)) (.fork (leaf 0x19224444885) (leaf 0xb6d662ca))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 29 7 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(inc h 17 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(prev h 46 7 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(inc h 11 6 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 36 4 (by decide))⟩,(conC h 9 (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(inc h 23 4 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩,⟨⟨(up h 62 [58, 46, 126] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [66, 68, 82, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 77 [73, 93, 13] (by decide))⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 33 4 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 84] (by decide)),(inc h 20 4 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(inc h 14 2 (by decide))⟩,(up h 84 [83, 88, 116] (by decide))⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(prev h 40 7 (by decide))⟩,(up h 126 [125, 128, 122] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(inc h 26 5 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 68 [66, 72, 100] (by decide)),(prev h 1 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x120810)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0x18210418821) (leaf 0x11f637270)) (leaf 0x1d638c51863))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0xf35df258)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x14c868)) (leaf 0x10a20c02803)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0xdd5b3364)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x134e624c2)) (leaf 0x1fa3d46a8b5))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x108e0a412)) (leaf 0x1b632c4584b)) (.fork (leaf 0x12621441803) (leaf 0xb0559232))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0xd4da2246)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x12a64d498)) (leaf 0x1fa3c4768e5))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xfc5f125c)) (leaf 0x400608bc1702c050040)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x181efc2a8)) (leaf 0x7a0ec1682b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xe7dc838e)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x14585a)) (leaf 0x4007f8f61dc3785f07e))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x11361f26a)) (leaf 0x1ee35c69897)) (.fork (leaf 0x1a22844888f) (leaf 0xbbd702de))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(inc h 31 6 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(inc h 19 2 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 51 0 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(prev h 12 7 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 37 7 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(prev h 25 3 (by decide))⟩,(up h 101 [109, 69, 37] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(inc h 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(inc h 10 4 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 34 7 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 21 6 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [21, 22, 29, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(prev h 15 7 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 44 0 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(inc h 28 3 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 72 [71, 80, 104] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x11d80a)) (leaf 0x1a62cc4d893)) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x114e2226a)) (leaf 0x1ba36c6989b))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xea5cd252)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x1468dc)) (leaf 0x2023fc7e8c1)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0xd65a5246)) (leaf 0x17e27c4d88f)) (.fork (.fork (leaf 0xa21342280d) (leaf 0x12ce52278)) (leaf 0x1fa3b4728cd))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0xfddf425e)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0x1021e434859) (leaf 0x15687c)) (leaf 0x1aa34c2a853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005802) (leaf 0xcb58f240)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0xca15424845) (leaf 0x12163b272)) (leaf 0x1ee3a4738e3))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xf4de23c2)) (leaf 0x16e2cc53837)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x168eca29a)) (leaf 0x11e21c07807)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xdf5b724c)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x13866927e)) (leaf 0x1fe3f47d8eb))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x10a60d418)) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3104a08c11021441004) (leaf 0xb355f2bc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(pinD h 4 0 (by decide))⟩,(up h 73 [77, 89, 105] (by decide))⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 28 6 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(inc h 16 5 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 128 [127, 126, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(inc h 10 7 (by decide))⟩,(up h 79 [77, 71, 95] (by decide))⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 35 5 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(inc h 22 2 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [41, 42, 105, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 5 [6, 1, 13, 21, 37, 69] (by decide)),(inc h 7 6 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 32 3 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(prev h 19 5 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 52 6 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 13 4 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 38 7 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(prev h 25 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0xc3d802fe)) (leaf 0x1aa2d44a885)) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x11b62f26e)) (leaf 0x1fe37c6d85f))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0xf05d93b0)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x1021842f821) (leaf 0x15aeae55a)) (leaf 0xf3)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0xdadae24a)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x13165b4b4)) (leaf 0x1e23b4748b1))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x104e02262)) (leaf 0x3a06c0d019231044048)) (.fork (.fork (leaf 0x1021f43c861) (leaf 0x2bd)) (leaf 0x1e23a4588a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0xd1d9c336)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x13b8c6)) (leaf 0x1da3ac718ab))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0xf95eb25a)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x152874)) (leaf 0xc216410819)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x128820)) (leaf 0x3a05c0b015229844028)) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x143856)) (leaf 0x4007e8fa1d83705e07c))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x134838)) (leaf 0x1ea35469895)) (.fork (leaf 0x1922a44c889) (leaf 0xb85692d0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(prev h 5 5 (by decide))⟩,(up h 74 [66, 90, 106] (by decide))⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 30 5 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(prev h 18 3 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 48 6 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(inc h 12 2 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 36 7 (by decide))⟩,(up h 120 [118, 116, 88] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 24 2 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 64 [62, 60, 48] (by decide)),(start h 6 (by decide))⟩,(cycle h [84, 88, 116, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(prev h 9 5 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(inc h 20 7 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [12, 16, 44, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(prev h 2 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0xc157b2f4)) (leaf 0x13a2644a885)) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x117e2826c)) (leaf 0x1fa3746d89d))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xed5d3254)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x153ea053e)) (leaf 0x5d03a)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0xd8daa248)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x12f65727a)) (leaf 0x1fe3c4778af))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1015fb260)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x1fa1f43d83d) (leaf 0x158900)) (leaf 0x1021fc3c877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0xced96242)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0x18a15422805) (leaf 0x124e42274)) (leaf 0x1e23a4738c9))) (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0xf75e725a)) (leaf 0x17e2ec5983b)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x16fed829e)) (leaf 0x13e23c0f80f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x12781e)) (leaf 0x1d22a4538a5)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x13e6754e8)) (leaf 0x1fe3ec5d87b))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x10ce12266)) (leaf 0x1aa34c49853)) (.fork (leaf 0x19222443885) (leaf 0xb5d642c6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(prev h 4 7 (by decide))⟩,(up h 74 [76, 78, 66] (by decide))⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 29 5 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(inc h 17 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 46 6 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 11 5 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 36 3 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(inc h 23 2 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(up h 62 [61, 30, 126] (by decide)),(pinD h 63 1 (by decide))⟩,(cycle h [59, 60, 63, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(inc h 8 6 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 34 [42, 2, 98] (by decide)),(inc h 33 3 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(inc h 20 3 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 84 [83, 82, 116] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 40 5 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 26 4 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(prev h 1 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0xc7d8830e)) (leaf 0x13225c4a819)) (.fork (.fork (leaf 0x1822042083f) (leaf 0x11e635468)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x12c828)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0xea19431845) (leaf 0x161ebc296)) (leaf 0x3906a0cc19021022)))) (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0xdcdb2362)) (leaf 0x16a2a452825)) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x1346614c0)) (leaf 0x1fa3d4728d5))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x108609264)) (leaf 0x1d63346588b)) (.fork (leaf 0x11621441803) (leaf 0x119802))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0xd45a1246)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x1961342580b) (leaf 0x129e4c496)) (leaf 0x1e23b4758ad))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0xfbdf025c)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x1548f8)) (leaf 0x7a0d416825)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xe75c738c)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x14968b288)) (leaf 0x1fe3bc6f8bf))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1358ba)) (leaf 0x1ee35c698c7)) (.fork (leaf 0x19a2b446885) (leaf 0xbb56f238))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(prev h 6 6 (by decide))⟩,(up h 76 [75, 74, 12] (by decide))⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(prev h 31 4 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 50 6 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(prev h 12 6 (by decide))⟩,(up h 82 [84, 90, 18] (by decide))⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(prev h 37 6 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 25 2 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(pinD h 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(inc h 10 3 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(prev h 34 6 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(inc h 21 5 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [18, 22, 26, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(prev h 15 6 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 43 6 (by decide))⟩,(up h 127 [119, 111, 95] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 3 2 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0xbf57723a)) (leaf 0x16a2644a893)) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1368bc)) (leaf 0x1f636c698cb))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x12a8a4)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x14785e)) (leaf 0x42004)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0xd7da8248)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x12de54278)) (leaf 0x1e23bc7586f))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0xffdf825e)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x1578fe)) (leaf 0x1021fc3085f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0xccd92242)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xca15426845) (leaf 0x12363f272)) (leaf 0x1de39c718a7))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xf5de43c6)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1d21e434829) (leaf 0x16c6d129c)) (leaf 0x11e22c0780b)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xe05b924c)) (leaf 0x1ce2dc53887)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x13ae6e280)) (leaf 0x1fa3ec758db))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1338b6)) (leaf 0x1e2344678c9)) (.fork (leaf 0x14e23c43883) (leaf 0xb4561234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(inc h 4 3 (by decide))⟩,(up h 74 [73, 76, 90] (by decide))⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 46 0 (by decide))⟩,(filled h 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(inc h 11 3 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 35 7 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(inc h 22 6 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [47, 48, 63, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 8 2 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 32 7 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(prev h 19 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 52 [60, 20, 116] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 13 6 (by decide))⟩,(up h 83 [91, 67, 115] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 39 5 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0xc5d84306)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x11d633270)) (leaf 0x1fe37c6785f))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0xf15db3b4)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x15e6b5294)) (leaf 0x2702e03c04005006)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b815) (leaf 0xdbdb035e)) (leaf 0x16a29451885)) (.fork (.fork (leaf 0xba15429815) (leaf 0x13365f4bc)) (leaf 0x400788ee1d834058070))) (.fork (.fork (.fork (leaf 0x620b414811) (leaf 0x106605262)) (leaf 0x360680c918c31044048)) (.fork (leaf 0x14621c42883) (leaf 0x1e23b4688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0xd2d9e33a)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x128e4a492)) (leaf 0x1f63ac718cb))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0xfadee25c)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x153876)) (leaf 0xc21741081d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xe5dc4386)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x146685286)) (leaf 0x1fe3ec7b8df))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x110e1a268)) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x15623c45883) (leaf 0xba56d2d8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(prev h 6 2 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 31 2 (by decide))⟩,(up h 111 [103, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(prev h 18 5 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 49 6 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 76] (by decide)),(prev h 12 4 (by decide))⟩,(up h 82 [81, 90, 66] (by decide))⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(prev h 37 4 (by decide))⟩,(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 8] (by decide)),(inc h 24 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(prev h 9 7 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 34 4 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(inc h 21 3 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [14, 16, 46, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(prev h 15 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 42 7 (by decide))⟩,(up h 127 [125, 123, 111] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 27 5 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 2 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0xc257d23c)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1378be)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x12b826)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0x156ea6290)) (leaf 0x64048)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0xd9dac248)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1306594b0)) (leaf 0x1e23bc768d1))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1035ff260)) (leaf 0x1ce32463847)) (.fork (.fork (leaf 0x1fe1fc3d877) (leaf 0x2b5)) (leaf 0x19a31446885))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0xd0599244)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x126645274)) (leaf 0x1e23a4648a9))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xf85e925a)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x173ee02a0)) (leaf 0x1a624c29813)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xe2dbe24e)) (leaf 0x1d22a453829)) (.fork (.fork (leaf 0xf216424819) (leaf 0x1428d4)) (leaf 0x1fa3ec7a8dd))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x10de14266)) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x19226444885) (leaf 0x11b886))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(inc h 5 2 (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(inc h 47 5 (by decide))⟩,(filled h 35 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(inc h 11 7 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 36 5 (by decide))⟩,(up h 120 [119, 118, 104] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 23 6 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩,⟨⟨(up h 63 [61, 59, 127] (by decide)),(start h 2 (by decide))⟩,(cycle h [66, 70, 98, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(inc h 9 2 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 33 6 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 20 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 14 4 (by decide))⟩,(up h 84 [83, 116, 20] (by decide))⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 126 [125, 122, 110] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 26 6 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(pinD h 2 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xc958b240)) (leaf 0x1422644a819)) (.fork (.fork (leaf 0xaa13424845) (leaf 0x11fe38270)) (leaf 0x1da394718a5))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xf3de03be)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x1656c3298)) (leaf 0x5209404805)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x12689c)) (leaf 0x1ca2d452885)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x13f8ce)) (leaf 0x1fe3dc738d7))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x10960b414)) (leaf 0x1ba344668c5)) (.fork (leaf 0x3105209411822042804) (leaf 0xb155b2b4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0xd55a3246)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xda1442684b) (leaf 0x13c8c8)) (leaf 0x1e23b4728ad))) (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0xfcdf225c)) (leaf 0x400608be1782e050040)) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x15587a)) (leaf 0xa213424845)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1298a2)) (leaf 0x1622b45582d)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x14c69128a)) (leaf 0x4007f8fa1ec3785f07e))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x113e2026a)) (leaf 0x1b235464899)) (.fork (leaf 0x1a62cc4a893) (leaf 0xbc5712e0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 7 2 (by decide))⟩,(up h 76 [74, 80, 12] (by decide))⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 31 7 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 19 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 51 6 (by decide))⟩,(cycle h [2, 4, 18, 20] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 25 4 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(inc h 10 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(inc h 21 7 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [34, 36, 38, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 44 5 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0xbdd742e6)) (leaf 0x1a626c49883)) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x114621440)) (leaf 0x1f63746d8d3))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xe9dcc252)) (leaf 0x17e2c45788f)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x14685c)) (leaf 0x2023fc7e8f1)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0xd5da4346)) (leaf 0x1be2844f88f)) (.fork (.fork (leaf 0xba1342580d) (leaf 0x12c6514a0)) (leaf 0x1fa3c47686d))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x12f8ae)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x1857032aa)) (leaf 0xc21742884d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0xcad8e240)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0x18a13424845) (leaf 0x120e3a272)) (leaf 0x1de3a4738e3))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xf4de2258)) (leaf 0x17e2dc59837)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x14d8ea)) (leaf 0x9a11406805)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xdedb636a)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xf21842c857) (leaf 0x137e6827e)) (leaf 0x1fe3dc5b877))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x10a60d264)) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3105208c11021441004) (leaf 0xb2d5e2ba))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(prev h 3 7 (by decide))⟩,(up h 73 [77, 65, 105] (by decide))⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 28 5 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 16 4 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 128 [127, 126, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(prev h 10 6 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(prev h 35 4 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [38, 40, 46, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(inc h 7 5 (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 32 2 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 19 5 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(pinD h 52 1 (by decide))⟩,(cycle h [2, 6, 34, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(prev h 13 3 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(inc h 38 6 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(inc h 25 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0xc3d8023c)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x11ae2e26e)) (leaf 0x10f1dd))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xf05d9256)) (leaf 0x16a2cc51893)) (.fork (.fork (leaf 0x1021842f851) (leaf 0x157ea854e)) (leaf 0x73)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x12589a)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x13165b27a)) (leaf 0x1e23bc688b1))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1318b2)) (leaf 0x1b232463889)) (.fork (.fork (leaf 0x1021fc30841) (leaf 0x2bb)) (leaf 0x1ba3344e88d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0xd1d9c244)) (leaf 0x1422744d81d)) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x13b846)) (leaf 0x1f63b4758e3))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0xf8dea3d2)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x1776e72a2)) (leaf 0x13225c0c817)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0xe45c124e)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x142e7e284)) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x10e615428)) (leaf 0x1ba35469895)) (.fork (leaf 0x15222442809) (leaf 0xb8569236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(inc h 5 5 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 30 4 (by decide))⟩,(bitC h 45 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(inc h 18 3 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 47 7 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 36 7 (by decide))⟩,(up h 120 [119, 104, 88] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨⟨(up h 64 [63, 48, 32] (by decide)),(start h 5 (by decide))⟩,(cycle h [70, 78, 102, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(inc h 9 5 (by decide))⟩,(up h 78 [77, 80, 14] (by decide))⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(prev h 20 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [11, 12, 75, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(inc h 14 7 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 41 7 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(prev h 26 7 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a0940a805) (leaf 0xc0d7a2f2)) (leaf 0x16a25449885)) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x11762726c)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0xecdd23a2)) (leaf 0x1e230458831)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x153ea028e)) (leaf 0x5b036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0xd85a9350)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x13d8ca)) (leaf 0x1fe3c4778cf))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1308b0)) (leaf 0x19e32463847)) (.fork (.fork (leaf 0x1fa1f43d875) (leaf 0x18c711620)) (leaf 0x1d638c35863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0xce595242)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x18a13422805) (leaf 0x124641274)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0xf6de625a)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x14f8ee)) (leaf 0x12223c0880f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0xe0dba372)) (leaf 0x1131a7)) (.fork (.fork (leaf 0xb215424819) (leaf 0x13be704de)) (leaf 0x1fa3ec5d87b))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x10c611420)) (leaf 0x1b635469853)) (.fork (leaf 0x15222443885) (leaf 0xb55632c4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 18, 34] (by decide)),(prev h 4 6 (by decide))⟩,(up h 74 [73, 66, 90] (by decide))⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 29 4 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(prev h 17 3 (by decide))⟩,(up h 88 [96, 120, 24] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 46 6 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(prev h 11 4 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨⟨(up h 62 [61, 58, 126] (by decide)),(prev h 62 7 (by decide))⟩,(cycle h [49, 53, 113, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(inc h 8 5 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 33 2 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(inc h 20 2 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(prev h 13 7 (by decide))⟩,(bitC h 18 1 3 (by decide))⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(prev h 39 7 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(prev h 26 3 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(prev h 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0xc758730c)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0x1821041f831) (leaf 0x11e635270)) (leaf 0x1ca38c51863))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0xf25dd3b8)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0xda19431845) (leaf 0x14b8e6)) (leaf 0x790da1ac35061092)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xdcdb224a)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x13466127c)) (leaf 0x400788ee1d83a0680b0))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x132834)) (leaf 0x1b63346584b)) (.fork (leaf 0x14622c42883) (leaf 0x2023fc788ef))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0xd3da0246)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x129e4c276)) (leaf 0x1fa3c4768eb))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xfb5ef3dc)) (leaf 0x1fe3045f89f)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x17e6f52a6)) (leaf 0x620b414825)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xe75c7250)) (leaf 0x1762ac5188b)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x148e8a288)) (leaf 0x1fe3ec6f8bf))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x13583a)) (leaf 0x1be35c69897)) (.fork (leaf 0x13a2344280d) (leaf 0xbad6e238))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(prev h 6 5 (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(inc h 31 4 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(prev h 18 7 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 50 1 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 12 6 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 37 6 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 10 2 (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 34 6 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 21 4 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [18, 20, 22, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 15 6 (by decide))⟩,(up h 85 [81, 93, 69] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 43 5 (by decide))⟩,(up h 127 [125, 111, 95] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 3 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0xbed7623a)) (leaf 0x13a2644a893)) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x115623444)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x12a824)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x150e9a28c)) (leaf 0x2023f478881)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xd75a7248)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x12d6534a4)) (leaf 0x1fe3c4778eb))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0xff5f725e)) (leaf 0x19231442845)) (.fork (.fork (leaf 0x1f61f43d83b) (leaf 0x15787e)) (leaf 0x1021e430859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x121892)) (leaf 0x13a26c4981b)) (.fork (.fork (leaf 0x18a12422805) (leaf 0x122e3e272)) (leaf 0x1de39c718c7))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0xf5de4258)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x14e8ec)) (leaf 0xd212414809)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xdfdb836e)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x13a66d280)) (leaf 0x1fe3f47d87b))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x133836)) (leaf 0x1e2344678cd)) (.fork (leaf 0x12e23c43883) (leaf 0xb3d60234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(inc h 4 2 (by decide))⟩,(up h 74 [73, 76, 78] (by decide))⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 28 7 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 45 7 (by decide))⟩,(up h 128 [126, 120, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 11 2 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 35 6 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(inc h 22 5 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(up h 61 [62, 29, 125] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [44, 48, 60, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 77 [78, 73, 13] (by decide))⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 32 6 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(inc h 19 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [4, 20, 36, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(prev h 13 5 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 39 4 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(inc h 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0xc4d82302)) (leaf 0x1ae2644b887)) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x138840)) (leaf 0x1fe37c6b85f))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0xf15db256)) (leaf 0x1141b3)) (.fork (.fork (leaf 0x1c619431823) (leaf 0x14a8e4)) (leaf 0x7f07e)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xdbdb024a)) (leaf 0x15a29451885)) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x13365f27c)) (leaf 0x400788ee1d034058070))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x105e04262)) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0x12621c42883) (leaf 0x1e23a4688c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0xd2d9e244)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x128e4a276)) (leaf 0x1de3ac718ab))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0xfa5ed25c)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x17aeee2a4)) (leaf 0x13a26c0e81b)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0xe5dc4250)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x145e84286)) (leaf 0x2023fc7d8bf))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x110619268)) (leaf 0x1b235c698c7)) (.fork (leaf 0x13623c45883) (leaf 0xb9d6c2d6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(prev h 5 7 (by decide))⟩,(up h 75 [76, 67, 107] (by decide))⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(inc h 18 5 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(pinD h 49 1 (by decide))⟩,(filled h 62 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 12 4 (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 37 4 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 24 4 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(inc h 9 7 (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 34 4 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(inc h 21 2 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(inc h 15 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 42 6 (by decide))⟩,(up h 127 [128, 125, 95] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 27 4 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 2 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0xc1d7c23c)) (leaf 0x16a2644a885)) (.fork (.fork (leaf 0xfa1041e82d) (leaf 0x13783e)) (leaf 0x1fa3746685d))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0xeedd63aa)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x1488e0)) (leaf 0xc3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xd95ab354)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0xc214426811) (leaf 0x13065927a)) (leaf 0x1e23bc768e9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x102dfe260)) (leaf 0x1ce32463887)) (.fork (.fork (leaf 0x1fa1f43685d) (leaf 0x2b3)) (leaf 0x19231444885))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0x122894)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0x18e12423807) (leaf 0x125e44274)) (leaf 0x1e23a4728a9))) (.fork (.fork (.fork (leaf 0x1521a414827) (leaf 0xf7de83ce)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x1736df2a0)) (leaf 0x3205c0a813)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xe25bd24e)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1b21842c819) (leaf 0x142854)) (leaf 0x1fa3ec7a8ed))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x10d613424)) (leaf 0x1b634c49853)) (.fork (leaf 0x15226444885) (leaf 0x11b806))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(inc h 5 1 (by decide))⟩,(up h 74 [76, 66, 90] (by decide))⟩,⟨⟨(up h 30 [32, 22, 62] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 110 [102, 126, 46] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(prev h 17 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(pinD h 47 1 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(prev h 11 6 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 36 5 (by decide))⟩,(up h 120 [119, 118, 116] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 23 5 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩,⟨⟨(up h 62 [54, 46, 126] (by decide)),(start h 1 (by decide))⟩,(cycle h [66, 68, 98, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(inc h 33 5 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 52, 84] (by decide)),(prev h 20 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [9, 10, 11, 12] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 14 3 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 126 [125, 122, 118] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(prev h 26 5 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x120890)) (leaf 0x1b22844c895)) (.fork (.fork (leaf 0x18220420831) (leaf 0x11f63746c)) (leaf 0x1ea3a4728e3))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0xf3de0258)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x14c8e8)) (leaf 0x3205404805)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x12681c)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x13f84e)) (leaf 0x1fa3d45a875))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x10960b264)) (leaf 0x1ba334658c5)) (.fork (leaf 0x14621441803) (leaf 0xb0d5a2b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xd4da2342)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x1961ac2d84b) (leaf 0x13c848)) (leaf 0x1e23b4728cd))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xfc5f13e0)) (leaf 0x400608be1782c050040)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x181efc5f6)) (leaf 0x15a2ac1682b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x129822)) (leaf 0x1da2c4568ab)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x1458da)) (leaf 0x4007f8fa1dc3785f07e))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x11361f43c)) (leaf 0x1b235c64899)) (.fork (leaf 0x1a625c4a893) (leaf 0xbc571238))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 76 [74, 80, 108] (by decide))⟩,⟨⟨(up h 32 [24, 64, 96] (by decide)),(prev h 31 6 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(inc h 19 3 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 51 1 (by decide))⟩,(cycle h [2, 4, 10, 12] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 122 [126, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 25 4 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(prev h 10 4 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 37 [45, 53, 101] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(prev h 21 6 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(prev h 59 7 (by decide))⟩,(cycle h [21, 22, 85, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(pinD h 44 1 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(prev h 28 3 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 3 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x11d88a)) (leaf 0x1a62cc49883)) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x114e22442)) (leaf 0x1be36c698cb))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xeadce252)) (leaf 0x1e2304588af)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x14fe9828c)) (leaf 0x2023fc788c1)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0xd65a5348)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xba1342280d) (leaf 0x12ce524a2)) (leaf 0x1fa3b4728ad))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0xfe5f525e)) (leaf 0x1aa32462885)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1887092ac)) (leaf 0x1ae34c2b853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xcbd90240)) (leaf 0x13a26c4988b)) (.fork (.fork (leaf 0xaa12422805) (leaf 0x121e3c272)) (leaf 0x1d239c718a7))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0xf55e3258)) (leaf 0x1ee2dc4b837)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x1696cb29a)) (leaf 0xb21240c809)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0xdf5b736c)) (leaf 0x1ce2a453887)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x140850)) (leaf 0x1fe3f47d8db))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x10ae0e264)) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x11a804))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(pinD h 4 1 (by decide))⟩,(up h 73 [65, 89, 105] (by decide))⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 28 6 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(inc h 16 6 (by decide))⟩,(up h 88 [87, 96, 120] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 45 5 (by decide))⟩,(up h 128 [127, 120, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(prev h 10 7 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(prev h 35 5 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(inc h 22 3 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [41, 43, 105, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 7 7 (by decide))⟩,(up h 77 [78, 73, 69] (by decide))⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(inc h 32 4 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(inc h 19 6 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 52 7 (by decide))⟩,(cycle h [4, 12, 36, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(prev h 13 4 (by decide))⟩,(up h 83 [84, 67, 115] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(inc h 25 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0xc458123c)) (leaf 0x13225c49887)) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x11be3026e)) (leaf 0x1fe37c6b8cf))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xf0dda256)) (leaf 0x1762cc51893)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x15b6af55c)) (leaf 0x7c078)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0xdb5af24a)) (leaf 0x15229451885)) (.fork (.fork (leaf 0x1a615429813) (leaf 0x13e84c)) (leaf 0x1e23b4688b1))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x105603262)) (leaf 0x3a06c0d019231844048)) (.fork (.fork (leaf 0x1021f430841) (leaf 0x2bf)) (leaf 0x1fe3dc5f8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0xd259d244)) (leaf 0x1ba2844e895)) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x128649276)) (leaf 0x1f63bc758e3))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0xf95eb3d4)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x1528f4)) (leaf 0x14226410819)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1288a0)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x1438d6)) (leaf 0x4007e8fa1e83705e07c))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x10f617268)) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1922a444809) (leaf 0xb8d6a2d2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(inc h 5 6 (by decide))⟩,(up h 75 [76, 73, 67] (by decide))⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 30 6 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 18 4 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 48 7 (by decide))⟩,(filled h 59 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(inc h 12 3 (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 120 [118, 104, 88] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 24 3 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 64 [62, 48, 32] (by decide)),(start h 7 (by decide))⟩,(cycle h [91, 95, 123, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(inc h 9 6 (by decide))⟩,(up h 78 [80, 74, 110] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 34 3 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(prev h 20 7 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [12, 16, 76, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(inc h 27 2 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 2 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x11e80c)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x11862926c)) (leaf 0x1fa3746a89d))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xeddd4254)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x1546a128e)) (leaf 0x60040)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xd8daa352)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0xc214427849) (leaf 0x12fe5827a)) (leaf 0x1fe3c47786f))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x101dfc260)) (leaf 0x1ae32463887)) (.fork (.fork (leaf 0x1fa2043e86d) (leaf 0x18ff182b0)) (leaf 0x2023fc4087f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xcf597242)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x124e42482)) (leaf 0x1e23a4738a9))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xf75e73cc)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x1706d929e)) (leaf 0x15e23c1780f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x12789e)) (leaf 0x15229c52829)) (.fork (.fork (leaf 0xc216424819) (leaf 0x13ee764ea)) (leaf 0x110a1f))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x10ce12422)) (leaf 0x1b635c69853)) (.fork (leaf 0x15224444885) (leaf 0xb65652c8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 29 6 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(inc h 17 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 46 7 (by decide))⟩,(filled h 31 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(prev h 11 5 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 36 4 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(inc h 23 3 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩,⟨⟨(up h 62 [64, 54, 126] (by decide)),(inc h 63 7 (by decide))⟩,(cycle h [63, 64, 127, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 8 7 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(prev h 33 3 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 20 3 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 84 [83, 82, 20] (by decide))⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(prev h 40 6 (by decide))⟩,(conC h 7 (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(prev h 26 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 68 [66, 72, 84] (by decide)),(prev h 1 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a408809) (leaf 0xc8589310)) (leaf 0x1422644b819)) (.fork (.fork (leaf 0x1822042083d) (leaf 0x11ee36270)) (leaf 0x1ce38c51863))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x12c8a8)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1626bd296)) (leaf 0x790ea1cc390610a2)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0xdd5b324a)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x134e6227c)) (leaf 0x1fa3d4728b5))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x108e0a264)) (leaf 0x1d63346584b)) (.fork (leaf 0x14624c42883) (leaf 0x119882))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0xd45a1340)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x12a64d276)) (leaf 0x1fa3b4758ad))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xfbdf03de)) (leaf 0x1822fc588a1)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x1816fb2a8)) (leaf 0x15229c14827)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xe7dc8250)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x149e8c288)) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x112e1e26a)) (leaf 0x1ae34c63897)) (.fork (leaf 0x19a2b44e88d) (leaf 0xbbd70238))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 36] (by decide)),(prev h 6 7 (by decide))⟩,(up h 76 [75, 80, 12] (by decide))⟩,⟨⟨(up h 32 [30, 64, 96] (by decide)),(inc h 31 5 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 50 7 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(inc h 12 7 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 37 7 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 25 3 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(pinD h 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(prev h 10 3 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 34 7 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(prev h 21 5 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [19, 20, 83, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 15 7 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 43 7 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 28 2 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 3 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05402803) (leaf 0xbfd7823a)) (leaf 0x13a25449885)) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x11662526c)) (leaf 0x1b634c6589b))) (.fork (.fork (.fork (leaf 0x14218410819) (leaf 0xec5d1254)) (leaf 0x1822c454831)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x1478de)) (leaf 0x4e01c)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0xd7da834e)) (leaf 0x3403805089e13826048020)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x12de544a6)) (leaf 0x1fe3c4778e7))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1005f925e)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x18bf102ae)) (leaf 0x1ca38c32863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0xcd593242)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0xaa13422805) (leaf 0x13a844)) (leaf 0x1ee39c718c7))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x12d82a)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x16ced229c)) (leaf 0x7a0b40e80d)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xe05b9370)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xf21842c855) (leaf 0x13b66f280)) (leaf 0x1fa3ec758bb))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x10be10266)) (leaf 0x1e2344668c9)) (.fork (leaf 0x18e23c43883) (leaf 0xb45612c0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 10, 34] (by decide)),(inc h 4 4 (by decide))⟩,(up h 74 [73, 78, 66] (by decide))⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 29 2 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 48, 80] (by decide)),(inc h 17 2 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(pinD h 46 1 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(prev h 11 3 (by decide))⟩,(low h 80 [79, 78, 76, 72, 112, 16] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 35 7 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(inc h 22 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [49, 50, 113, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(inc h 8 3 (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(prev h 13 6 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(inc h 39 6 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(inc h 26 2 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(prev h 1 2 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0xc6585308)) (leaf 0x1ae2644b817)) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x11de34270)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xf1ddc256)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0xd219431825) (leaf 0x15eeb6294)) (leaf 0x670ae13c24045086)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xdc5b124a)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x133e6027c)) (leaf 0x400788ee1d83a058070))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x106e06262)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x10e21441803) (leaf 0x1fa3b46e8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x123816)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0xb61342580b) (leaf 0x12964b276)) (leaf 0x1f63ac718ab))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xfadee3da)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x1538f6)) (leaf 0x1422741081d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xe65c5250)) (leaf 0x3a05c0b015229852088)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x144858)) (leaf 0x1fe3ec7b8bf))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x11161b268)) (leaf 0x1be35c698c7)) (.fork (leaf 0x15a27446885) (leaf 0x11c808))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(prev h 6 3 (by decide))⟩,(up h 75 [76, 107, 11] (by decide))⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 31 3 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 18 6 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 49 7 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 12 5 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 37 5 (by decide))⟩,(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 24 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 65 [66, 67, 1] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 34 5 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 21 3 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 15 4 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 127 [125, 123, 95] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 27 6 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(pinD h 3 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0xc2d7e23c)) (leaf 0x16a2744a885)) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x119e2c26e)) (leaf 0x1fa3744e85d))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x12b8a6)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x1576a7290)) (leaf 0x6604c)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0xd9dac356)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0xc214424811) (leaf 0x130e5a27a)) (leaf 0x1e23bc768b1))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x103e00260)) (leaf 0x19231c43847)) (.fork (.fork (leaf 0x1021fc3e861) (leaf 0x2b7)) (leaf 0x16a2944a885))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0780b) (leaf 0xd0d9a244)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0xa212422809) (leaf 0x126e46274)) (leaf 0x1e23a454869))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0xf85e93d0)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x151872)) (leaf 0x1322540c815)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xe35bf24e)) (leaf 0x1d22a452829)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x141e7c284)) (leaf 0x1fa3d4768dd))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x10de14426)) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x13222442809) (leaf 0xb7567236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(inc h 5 3 (by decide))⟩,(up h 74 [78, 66, 90] (by decide))⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 30 2 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 47 6 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(prev h 11 7 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(inc h 36 6 (by decide))⟩,(up h 120 [119, 118, 88] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 23 7 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨⟨(up h 64 [63, 62, 48] (by decide)),(start h 3 (by decide))⟩,(cycle h [66, 74, 82, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 71] (by decide)),(inc h 9 3 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 33 7 (by decide))⟩,(up h 116 [120, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(prev h 20 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [10, 12, 74, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 14 5 (by decide))⟩,(up h 84 [82, 116, 20] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 41 5 (by decide))⟩,(up h 126 [122, 118, 110] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(prev h 26 6 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 2 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0xc9d8c240)) (leaf 0x14226444819)) (.fork (.fork (leaf 0xca13424845) (leaf 0x11fe3846e)) (leaf 0x1ea394718a5))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xf45e1258)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x165ec4298)) (leaf 0x9211404805)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0xde5b524c)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x136e6627e)) (leaf 0x1fe3dc738b7))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x109e0c264)) (leaf 0x1ba3446688d)) (.fork (leaf 0x3105209411821441004) (leaf 0xb1d5c2b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xd55a3344)) (leaf 0x14227c4d88f)) (.fork (.fork (leaf 0xa21342580d) (leaf 0x12be50278)) (leaf 0x1fa3c4768cd))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xfcdf23e2)) (leaf 0x400608be1782e058040)) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x1558fa)) (leaf 0x19231c24847)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0xe8dca252)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x14ce9228a)) (leaf 0x4007f8fa1ec3b85f07e))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x113e2043e)) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1a626c4b893) (leaf 0xbcd722e2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(inc h 7 3 (by decide))⟩,(up h 76 [80, 68, 12] (by decide))⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 31 7 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 19 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 51 7 (by decide))⟩,(cycle h [2, 4, 34, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(inc h 13 2 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 38 4 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 25 5 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(prev h 10 5 (by decide))⟩,(up h 79 [80, 77, 71] (by decide))⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(inc h 35 3 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(prev h 21 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [35, 36, 99, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(inc h 16 2 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 44 6 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(prev h 28 4 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x343c6868d0911ee239468c8d1311322204441886f10c602a442c4d139a16343c6808d051772342467f88f71a3223e44708d17119a22cc689881f10623454420885110c9346647388e50ece222268bc8e711ca22ec3b788bc9a2b34046828bb919fe239c47288b3116a2284451889510fe344c40f883110822144430885910b6037422e870e9a27228c45088e711ca205c40c80df08be1c3a687cd0b1a1e238a685c8d519ae235a687cd0f1a12343446888d3117622f4685886311062ecc4598d1191421dac4514bb397662262685c8bd117621643b0885a9a1b342468688689a13342467f88529a1334245dc88429a13341468488329a1f34046874d059a0234144104d019a02340c4064d019a02334467e87f70ff21fbc3f887e10f9a1f1c3a087c89a1f343c6828d091a1a33fc5dc88b91766226445b88a311422084419884310a621a4441886310ca216442d8851108220c440f881710320384232870e976734346808d031a0a34245dc8cff18422ecc68388670fee2204406889b104221f441988631086214a686cd0d19fe2152686cd0d17722112686cd091a1a20d2684cd051a122092682cd051a06203a682cd011a0a1ff2680ccd11a021f8a668c7db19a21f72683cd071111343e6878cff177234346848d031a0a227444f8889184222045d9886710aa211441a8825101e1fec683c7ef0e921fc25d9c88910b21d7c42d4c21911221bc3b188709a1f343c6848d0d19fe2ee46818d01110a221c43788711842203c4128835108a2154433886910b2214c4218833104220345d987e30fee02ac3f74bb38fb62ecc3ee4c219a0a34043fd87fd0fe21f8c61087dc9a1f343c67f8bb91a1a34246818d051a0233f4435886d10b2215442288351046209440b880f0ff61ff43f787e500221f1c3e64d099a0634244084d03900a334c4034d0f99fe343c42b4cff909233744254d0f9772343c4234bb99072335441d4d0f9a1a343c41b4d0d9a1a34244138829102e20444028bb9100d343e6878d0d1055343e6878cff1029343e6878d031005343e6878d070fd9343e6878d0b0fb1343e5d38ba50f89343667f8d09102533fe6818cff1001340e6838d030fd5341e6858d070fad342e5d28ba30f85342667f8d050ffd33fe6818cff0fd1340e6838d030fa9341e5d18ba10f81341667f8d010fcd33fe6818cff0fa5340e5d08b9f0f7d340667f8cfd0fa133fe5cf8b9d0f7933f65ce8b9b0f7533e667c8b6299f72d8467cc72316bd33b66768a4c99ef33b45254cf599da2922679cced148d33c66768a4499df290c676c719148133ae0048793001533a600487910015339e004878f001533960028789000d338e0028787000d33860028785000d337e004877100153376002875d000d336e00087590005336600087570005335e00087550005335600087530005334e000874d0005334600087450005333e392871b0e6d333639187190e69332e38d87250e65332638c87230e61331e337800a998b19b40054cc38cd6002a660c669001532fe333800a997b19940054cbb8cc6002a65cc661001532de328800a996b193c0054cb38c9a002a658c64b001532be324800a995b191c0054cab8c8a002a654c6430015329e31f800a994b18f40054ca38c76002a650c00b0c72002264fc00b0c6e002264ec00b0c6a002264dc00b0c66002264cc00b0c62002264bc00b0c5e002264ac611000d324e3078006992318340034c8f8c16001a646c609000d322e3038006991318140034c878c06001a642c601000d320e2ff8006990317e40034c7f8bee001a63ec5f5000d31ee2f9800698f317c40034c778bde001a63ac5ed000d31ce2f5800698e317a40034c6f8bca001a636c5e3000d31ae2f0800698d3177c0034c678bba001a632c0070bb60012631c0070bb20012630c0070bae001262fc0070baa001262ec0070ba6001262dc50500053166281800298af128c0054c558942002a629c49f0015314624e800a989f126c0054c4d8932002a625c4970015312624a800a988f124c0054c45890a000a621c483000531062408002987f11fc0014c3d880e001a61dc405000d30e62018006986f10040034c3587fe001a619c3fd000d30c61fd8006985f0fe40014c2d87da000a615c3eb000530a61f48002984f0f3c0014c25879a000a611c3cb000530861e48002983f0d540044c1d86a6002260dc351001130661a78008982f0cf40044c1586760022609c3390011304619a8008981f0ccc0044c0d86620022605c32f001130261968008980f0024195800a980b0bb40024c0385d60012600c2e900092ffe173800497fb0b940024bfb85c600125fcc2e100092fde16f800497eb0af40024bf3857600125f8c2b900092fbe15b800497db0ad40024beb856600125f4c2af00092f9e156800497cb0014155800697c70014154800697c30014153800697bf0014152800697bb0014151800697b70a4c0004bd9823200225ebc11700112f5608a800897a7044c0044bd181f600025e7c07100092f360378004979701b40024bc980d600125e3c00100ce000a5e2c00100ca000a5e1c00100c6000a5e0c00100c2000a5dfc00100be000a5dec00100ba000a5ddc00100b6000a5dcc04300012ede0208000976b00fc0004bb3804a00025d8c02300012ebe0108000975b007c0004bab803a) (q (ReplayFast.packedGroup 6 0x3b4e09c81350e593b4609d81491999392e14e8e4a9d9f3a643d286b09d9b048c0d14ecb8b9e1ac2764c3a90e4d3b1e0d2875103453b1648e84c5123d3aae02b8eaa9d871c846e88eb29d831c7c2e387a90b893afe17982f919913af616b8039016d3aee1de870c9d731cac7288eb09d6f098c39f8d789ba337443934eb59a06346a759c6af0e413a7e387804f1d3d3ac637f872a9d5f293c2c68a509d5b298c532825704b61cb2755c71f1a2a013c2e48ea98b061c32731ce630e413a9e18b82c106513a8e7518e989d4b1c3c71a80f101223a12751c2a10e42398c38e4ea1885210b46654e9f811a38d274ec7010e55371e0d88dc70e2d3a6e39586fb0f4e1c0274cc6ad0e413a5e37287289d2b1bec3954e939c6a02343864e798e1e01ec06380f29cff39fc73c4e9186de0d9c747c6e70e513a3638f828d0e860a42745c5650ada1c540d987129d130c2c1898cc89c2f12c470b4e779cee379c743ce5d014602e2742c0c501963322741c143026e333272ece49016e1d6c72e4e818366070429f4e7f845e159c38a4e7d8e2e12242be4e7b845208c438b8e798ade1c4a73bc09700ea02fa712c58f0b2e389273ac5fb0bfa332a739c7090d021b82738c0d51bde33225dbc71f05122edc1484e6f827a05043964e6d8aca15f2735c70d078e1e6c1df4e519ca21b0c3894e698e2607040f84e678cea333a732c2890e3d398e35787ab0d5939860a68ccc9cbf11ec3874e3d8d8638ac71e4e5d810e332272dce59071a1caa72cc6cb0daa1ca41c587149cab39543944e578e521b1472ac6730dd1394e145871e9b1336241044e5186f61c9a727c0f70e1d2fee5f38bfb17963322726c7131c8e14840e087149c97174438f4e4981721cec05e4e4783de1c4a722c56d0aca1c4c38a81c103dd390e10387149c83142c28685130e2204940cd4e3f8e3e093c1444e3d8ada1bfa71dc3690e4d38e638f829904820a2271bc71f05161e0c1474bd5833606945ea8c1b199938d6076870e9c6702040398cc89c631cac36485650e0a1bfa717c2610e3938b638784790f4611ea715c68f0d16333a714c36706d214e2713c1ed0e253896222844d0e5d369e25f8da69c471c341f88e218b060ef270fc6910d1a333a70ec129096a1c4270cc1231c31386e0b287109c330494094870d1c2f107c29c4e15883e12c429f4e138e1a1d0c00b870c9b9b18646e64e0b9c162ba2704ce09166938467058aea9c1f382c5764e0d9c122cda705cae519c62b9a704cb3119d22cca6fbcdf71996381e28c853e9bb7376c57e4e059bb62bfa701cddb16013806586831b161d37fe6e3850d1a6137f667383369bf715942bf4df98aba1c526fbc4110846332a6fac1f30e2537ce30f861d0e520c1438f4df182ce1c426f7c45501b61c526f6c717091215e26f5c2650e3937a616982c91991379e16882c5199137962b6857e9bc713140a587129bc312242bc4ddf82f20d6c0ce4ddd99ce0d7419b4ddb95f2339457d4dd98e220f6c25384ec9b0713d46c14dd7868a0cda6eacc19183a068a6e9c1b3041e07526e8c34d0cbe1c426e7c70d010a04b400a4dcd8d121b826e5c12903a214e26e4c711023e04dc6984dc7835e143c3884dc58dfa1caa6e1c5150a79370668f841b082e36fe076804f0e1936f639586f9191a1bfa6ddc3f10b8536e601883e30e1936de388834b1b6b00e40b14db38d561c826d8c7130a9a152428c8daf98f6332a6d6c7130a2e132c2a64dab9a3e04a40e785389b53332c28c84290a95369e2618cce9b4b10c42a54da3844608bc69d4da1878a1c326cfc3e509c5367625c84a9199d366e0168d99810a02da6cbc36706de365637487289b271a5c3904d918262066a6c7c3890daa1caa6c6c1a31b1705cc6c4c1791999361e07081f70349361602b871e9b0713e40ba8ccf19d233326c0c2cf058633226bfc717020615e26bec105020e35ee2bc87169af3099c38e4d7797322ea26bacb9717512ece5d98ac49ae72ecc5614d7197662b026b7cbb3157d336666c898e9adb33644c64d6b99b2262a6b4ccd91311359e66c89869acb33644c24d0f9a1e246a689cd13120d358e68989049ac3344c4814d5f9a2624026aecd1311fd342e68588e09ab7342c46f4d599a1623726abcd0b11b5355668588d89a1b34344674d539a1a2332684cd091161354668488ae9a0b341443d4d4f9a0a21e2690cd2110bd3536690885c99ff33fc4274d4b99fe21325dccbb9107d35265dc883c9a0334044174d1b9a3620726a3cd1b1035340e681880a9a8b340c4044cd199a21f826a1ccd10fbd33f667e87ce9a8333f43e64d3f97361ee269ec7250a5134ee2bf87169a73006c3864d3786e21c4a69ac5150a4234ce0f887129a6305ac3884d2f8d061aba696c5cd0d261ac2695c0a300fe0b2c05e4d29898213246674d278e3a090414c82609a4b1b243724d23813e00a40604bb39576336c55e4cd9930233644c14d0d9a1222d46868bb29a3b02940538713199210cc6708cca9a1334146848d1c9a1b342468688829a0b348468288609a13341468488649a43216442d8d1f81061c3c21080890e19347643f8895112e308443c4d059a0a33fc4284d059a0a2ee44204d059a0234144184d019a36340440f4d1b902e206468ac0590e1e0fcc02a870c9a1f344c68789089a2723ec66f88fc9a1f) (ReplayFast.packedGroup 6 0x3d9e7b38e0e9ed33da47084f119e22382a7b3cad91ecd3da656b8f689e232b547884cef945a33ba7b7cf6f1eb13dc67b88f6a9ee73dcc7b64f859f0a3e027c3cf871e253dfe7bf89f71f053e264e78f8899b333647ad4d6d9ada3dea6b5cd6b1ef935a66b48f8e9acf359c7c84f159e2a25ac6b24d5d91d235726aac8bf1aa934066808d209a9335246a64d019a0233fa6a4cd491a9534066808bb89a9335244168d470fe635126a1cd431a7e1f2a72dce5b1e0d38ee71d87289aef2e4c6bb8b8f171a2e2c6ba879717293c8e02b8f229e87075c7a14f4989763d226c3c7691b0d3d467a887109d270fdc7494f3d882e3cf27a5c6811e953ce61f28f38985b39b438b4e459cfe39126ebcce71bad34b669687209a5f1c2c6974c5b98b630b272cce591ca134e62bf87169c27384c69c500f99ca0bba806ccd30089402e6758356a013082c38a5007840a1c52802ccdf0235400e1008714a00315f438b4fff8d621c827fec57b0e2d3fee2ad87149ff3098c38e4ff78df21caa7fac6f70e553fce23c870e9fe300643864fef82d21c427f6c1630e213fae2a487129fd3157c38a4fe78a9e1c4a7f2c54d0e253f8e23b870e9fc31b843944fdf99d619c27eeccdd0811347604c8d1c9fb733a43294fd98b521c727ebccd701f93f5667182be9fa7080c38a4fd18b921c7a7e7c5af0e393f3667386409f970efc3864fc98dc61ca266accd500d13f1e27587109f8b0e1c3934fc389ca1c427e0c4ed0e213efe27187109f7b139c3884fbb88ea1c3a7dcc3c70e193ede1e1870c9f6b03c43874fb389d21c427d8c0f30e1d3ebe07a870e9f5b0a3438f4fab99c20ac27d4c2910e3d3e9e077870e9f4b00543864fa38b5a1c727d0c5a70e393e7e2d5871c9967169438e4cc3998632ca7cec721053a0a6435486590e39360e0bf8d829f3706d429287129817067c0cd817902e6302c6664f998b861c7a7cbc02f016d363e72d8d8f0e293e5604b80a319913c0e67085e697ef2fdc5fe8e8c989b1a4c34a872e996732cc6264f4f9e9e3c0a7c9c5151c99334666887f49e2b3c544ca4f919e2a265a7c7cf1513313e364f289e89f1727944f54f8993ca279a7c3ca0d14213e165068a129f0728345074f139e2628827c0cf1314453dfe7898a1e9e233c4456f4f0f9e1e2c1a786cf0d16593c2e7858b3c9e133c245a24ed59daa2da2771cee316e13c167828b809efb3c544cd4f7b9e2a26727bcc9e513d93dde4f289ee9eeb27944f84f73941a28527b8ca0d142d3dbe5068a189edb3c4c5124f6b9e26289a7b4cf1115c13d9e7888ae29ecb3c3c5844f639e1e2c2a7b0cf0d165d3d7e7858b3e9ebb3c245a34f5b9e2a267a7accf1314513d5e7828b829a27344c48c4f559daa2daa7a9cee316e5343e68789329b3f367c3884f518682050c0b44beb97ea2fac05e4f4f86e61c9a7a6c36306ca33326c2c6830cfe36140ce4f4b8d0619fc6c2819a9e93162433e86409e8f0ecc1d6872e9e8b00e401d85a49e871c5405181dd1e833a141034f3f8e421a0428586a89e7b347c20f80b7005a1c3263ac4b10e1931c63958c7118ea1bf279dc4bd095a333a6e8cdd10e413ce61f083e70e1a3cde03e80b69e6b1c442728c4709c53cce15082991e3a1aa2798c50d09c53cbe35487209e5b14f461985389d271c3c68a83f51d253c8e68a8f291cbe18547914f2b8c2a3a82794cd1500ae11d2793ccb3199d3c960458cc89e4730ec6654f2199d2333a78fcbed199131366268cce9e3b19fc38f4f1b8a32103429f4f198d6e14e278bc2a10d621e947514d539986333a777c5191ddd3946728839d0e0130de61a8c371bf1343603f80b69a83145429f4cfd8892114c6654d198e3e014c71c4d0b896612947154d0387821c3268dc26904de1cb273cc70f1cf203cc68bc0cf1991341e68388909a1f343c689cd131a2e34146908cff1772340468d8d0319a21fd43f78d0b11e623946a780af10dd345e68b8d091a1623cc68c88909a2f342c47a8d5b11e6345c4644d079a0e30846a788929a0f341c66887f51a06346c6808bb919fe3484610887499a3334467e8d3f0f6e1ed46a087c70e721f22685cd0b1a1a354445188a11aa622ec3b588bc9e2b26446e389929e273c4c38a8f150e2e28741128a1a9e273c4c3958a1d0aea286a78aca1d1cfe286a789ca1d1cf6286a788cadb19c22b72787cf0f0e1e2c141808b029e1f2c146f98b029e1b2ca46738b2a9e172cec3908dd116713c265a08ceb16853c1678287151e121ca45bf8d8f16f93c265be8b7f1e0a3c1e36987149e0b2dfc72d8b7c9dab2d9476a87290d762d9a771cb6d16de3b8c781ce510e553b8e77187269e033324744830f1d39309617f83011d2d30b66168c250e5d3bfe1f084b109c53bf66008cc89df7051c09f872c9df3293c2c28a509def298c532859f0b261cba77ac09b013e1cb2779c12d03393a1e0168e869de33a0c70d4eef881a14ea776c54b0e253bae38a84590a3e37e2774c02d1c922fc472e4ee799ca332a772c51b03821c4a771cb6d06e62dba770cb8d1721360606380cf1b013b7e088848d0e2d3b565b28e3b16cd3b7639486191d2d331e6618cbd0e42392c74c86b11ba2331c3938edd1daa15dc1d08eb89dbb1c9c16c8387074a1ca435d8d949db7320c6654ed98e4e0ddc1c34ed784121c5276ac3a90e2d))) (q (ReplayFast.packedGroup 6 0x4256093811d1d06415470d5093847e37f2848c4f909ea333a847c23d1f553ade75b871ca0db3efc79a906c9a4f00cc6934e459c9a391473d872a9de31cf40958ef097932f245fa8cc8a11b00ec1ed8e1aa11708e46bd50898e1e33f472f5087882a1c32842c7ef00761fc2841c9a11dca268a70fcb531c3e2d42840c91f028a247283fc1230252049429c841b0e1941f638a8173037a402283dc70d1a2a015c75d858d0e3d419e0bb9066a0f32b247258ac69cc3392c7974de39bc6398283bc181201141d645180cd114141ce7158eb8a0e30ec4626506f989631247f4506d994e38aa835c4ab097638aa834cc4b188e3f92827d04f1d6536be61a8daea0cf011c0ce4d038e1a340c3ce8fb89e3f0ca47fc8bff1e3d40c668a9030a0cb143438850639c563ffa830cdb319563ac282fcb0d208e2c3a82ec70d07ba416668a8057009e4162710c71f1c421c3282dc1230335416675d85830e3d38861ee8e20a08f18ac82350578246075282ac34906863332829cb530d2e2d42828c773033d413e3d68db2a09b09446fe504b8b9e1c7a77dc7071c563a62769ced31df63332824c59b0b221cba823c625199541165d8872ca0871c546c18fe8a0832ffc664503f884e332a81ec319063a1cb281dc1c51a6540e654985b3152140de53a8a71202e2a245428a9f15363e3c81acf7d159e2b3480d8d4b163e3482816d02d0e2140ce2b28714a06313fc0cd502f816a3fb2816ce831fdd40ae7cc8fd118ce321466550299b8e1c446ff874b1fdd409e61e8ccaa04b01e40478cc897d71c9c5f5902385963f12680ca7f15313d7653f8a9499df29545334d499a9229b2679ca5514d93dfe7bf8cf29c17382c6774f8b9efe33ba701ce031f15357e4db8f8a9f13380c7c44f0b936e3e2278acf15134d3d7e7af89549c1b24ec4aa4f0f9276256a7c0c9111245357648889289eab3d546ae4d559aaa35727adcf5b1a9335247c08e0b9c1638167028e039c063c3c7068f0b1ebf3d7c784cf091abe3d547ae4f498cb23d227aacd071ea939ce739872899a333446804bb999a22ee2682ccd11a094076668901c9eb733447ad4d4999a235227c0ccd11f01382e6688e0a9c0b33447024e0399a2380a787ccd11e1d38366688e0c9e1733447854f5f99a23d7a784ccd11e11357e6688d5e9ebb33447ae4f5599a23d5275accd11d693b8e6688ee29a0f3344683501f99a2407a6a7ccd11a9d408634c84d29a131b5c3114d059a0a342280ecd051155407e682901e9a9f353c80e4bb99a9e2ee275aceb5114d3b8e77188a69a033404453501f9d6a22b280ecee311592ee668088ac9a0f34046834f579eae2e226a6cd4d171133e65ab8cf89ec33d845a74d219a422d3a7b3cf67177135966b28bb8a0373d9c58b50199aca2c5a5d9caa517653e465528f90a02f2a8c7c8501594f22a32809ca771519404653c8a8e99db33b45304f6f99da297a7c1cf8314bd3dd67ba8f6e9c2338447b74f6d9eea3db2728ce111ed93c1e4d889c69a7f26c44e44cd992ca336276ac96719b13d964b38f649a1f343c4a64d5b9a1e252a6a8cd511ab534266848ed49d6b3ad44464d019a022232771cd011dc535165c58b909a871f1c6a14d478f92350a7a9c7c71ea533fe3e48f529e1b3c345a64f699ed233fa5dccf691631352e7b48b129e233c445884cff9e222c52680cd0110e934166808d049d6b340475a4f5796f63d5a6a6cb791ead3c165bb8f0499f32d7467c4cfb96b633ea7b0cb231ec134865908f609ecf2b4c7b34d6595a23d9a5d9cab917653e4655b8bb29ae72ad46b94f8f956635ca6b8cab11ae13df65578d709adf2ab46b74f7b955635ba7adcf5b14d135266a48a569eb735245294ced947e33b27c1ca3d19d933de51d8cf69e2728e467b4cf5946e33d2679ca3519e533c65198cf29f033e046784cef945e33c26a4cd4919dd3e066a48a309edf282c7b74f6d94123dba7b8ca071ee13dae5028f709ee7280c7b94f5994023dca7c2c9ff1f093e1e4fe8f849c17382c7c34f7f93f23e1a6a4cd491efd382e6a489fa9eeb278c7ba4e1193c23dd27bbc9df1eed383e4ee8f769ef3276c7bc4ddb93b23de27c5c9d71f153e364ea8f8a9c0b38147c64f8993a23e326a4cd491f1138164e98d499a9226d2701c9b91a9335244d24f0f9a9226a266cc97d19b13d964bf8cd89adb25ec6b64f6392f235b26b5c9771ad538264ba8d6a9ad325cc6b44d6792e235a2706ce0d1acd3c564b68d669a93352478a4e0d92de35266a489529e17255c6a4cd4912713d7e49e8d499a922482784c9251a9335244874d5f9a92244a6b1c8f11ac535864778d609ebb3d746af4d5d91d6357a6a4cd491ab93d766a488ec9ab7232c6ad4ed59192356a6acc8c71ab1355e4628d589eab3d546ab4d559182355a6a4cd491aa93d564618d499a922292683cd49115134166828d069a9f353c6834d499a92222a771c88f1a9335244394eb59a9221da668ccd11d6935d65ca8d749a871ed46a14f538f6e350a67cccf91ea533ee67d8ee299f333e47aa4cfb99f63b527b0cf611eb93c367868f089ec33d847af4f0d9e1a3c2a7b0cf611c193c367868e089ec32c9c7b04f0d964a3c327b3cf671ec53da67b48f649e233c447874f679ece380a7b4cf691c093c467888dda9ecf3d9c57b4f699ed22bd2788cf1115e5) (q (ReplayFast.packedGroup 6 0x468e03d809120814686532859914c5378e6f1891ca33b4674727519f85fa38d28cec2f91d09466e8c983671fc1358e725872099b3158c2b2871306e21caa7adc4150e1d40d67dd8c351cbd46266bd810f1bda02e289fc02f1f2a030273dce7b044e400289bd137227d461e8c39189206940de8c39189206d406e8c4918720353da68c48f68a10b421489b8f5a9c0b421489b8e049e13421489b8f089ab7356c66c4ed59ab63b527b2cd5b1ec9334689b8cd0977344dc5dc4eb5a26e3ad2771d1371dc5341e89b8d069a9f44dc6a74d5da10a35727aad1371ea934166828d62a03b44dc80e4d65a31235926a4d085226e3522701d085226e380a7b3d1891ecd3d868c38f609f0342147c04d21a30e3482786d1871e1940668c490189a9746246a54f11a3123c427afd137210a3d7a7c4d085226e3e22705d137210a382a8ccd0851229465e84289169a27344c4984f1d85fa3c7418082ff1fc130d661a8c891995465634091770335464e1b787269b7336e401d8710a32339ec395856d0aca1c4c6d18714a20f1c8434091069b4b3694389518f883e12c42a0518d952616dc548518b823a049c6664d519ef635bc7aed1411eb92f4e5e98ccc9a231854687c6d11d2d3e6e0dd8f9b0e29356e6898d5b126e24d4687891d0eee247a682d1371a0a22f445d8d111aa1450655391411551462657782db15e1461e3908b4b22ee2d22689cd13210b242c70e890ca26f1fc489b871d210a1c441f387eea26f1fc401e87ee9a1f24bc6874d51a03a3542851d0a3226e1c72636cc6d18d63aea8c2cfef0e9634c28a5d0a122961c528c1c03905ae03028c0c5831f6d45fe1f78fb4a2fb293c1258a50a2f704cc6fe4da79b4e45ea7a0cf410e2945ee8748d32976b38d45da8fb0a03f3d4c1da8d429a9f353c610901ea2f32f347234e539ca61df47d6517786c21a0c39451758d3e1a6c7df5173987230f46fc517180ae069a8b7c1231e9545b68608fe4a2d705dc7e9516984861c7288dd11b0e39459e1bb8d32a2570d1c895516586b605e40cf4d89868236228b1c35d17a942e61a38341217245728b0cd151cd5457e28b913ca2bb0d1c1a08d8c991b323437686f31b61456e0b981210349446e388911b1f8d3c867908d8ca1531c540de90a89b1342e460550aba156450c6c44d9396a6364c5a850ed85ee43b28acc2970e59362638a909303663622849c35d2125455e532877f14c54556527825314a139a66dc83e11cd202da8a9c8a301a6228289fd01d1146228422b913ea2a33d3c7e2514386ee450a8a7c8a308aa22828a6c9ab1375452e4a88d83129d45260ce8ddf02e63332849c34506d604bc849514790de029443851458e4e0ea438b4ecf9d9e1c828a1c33f1f8944fe4448bb9227e21ba8a0ca930f022a4289fc8891772407443888a11bde445289ec72b199e38ac35f8eb0a27705dc024819ea2733d4c1dc8d42a26f293c2c58a50a26b1c846678e2b0caa3ffa899c6590b123f32898c71d069600e405c8bf3225f3fe43be8dea9a4b3494394512d95262a4413a826b0e5944ae1a08ccca20300e48804caf9d2a32bc6e25129848a375a893c3791c8d449632b865b199d448e48f8d291239448638a868f1c56424428e8fe8a23f299412c8a62a23b338c74251119a2a43ac888511b8f423f02877d0ef0e5144667c38acd19e23df452c8a9d222f29ac540511588623472889cf530776350a888c4731c69443e71a876b01f144362188ccaa2173ae47e25109999e38ac32b8eb29f7b3f043d28fbca1e726ec87951079c563aca882c0470192393a881c3e11b721c74880c2dd016d43fe25984a5199d43f60fd8e4ea1f71c446dc802f18ea3efa87cca9304e62a4287bcf95017943d6437843110e143ce7c68f86a1c7115c87150f18d021c82877c6c91d1d43b61788cc8a1d737cc30d870f05fa1c7a874cd2919d6378a873cf8d1f0e33c281accf3150e2a847c78cef15062a7481a50e585323a9a871ce710896338c66550e1953629bc54250df87aa1cba7a4cce71e91437601c8de9016d436e024804d0e5943660538cc8a1af0fbc38650d58cee1a1c6674ee788663b9c66450c1899e4302869c027017243465d78d30a19f1cb481e829506513ece7d98728a19b2a4c1388a90a1970b4c84750c99a2a015c7f150c7876e39aa862cbef1c8d366638890ad1f861c346dc8d989b5f247c768891ca03729c45428aa11f1e2b3c80d8d21163e352c5668f7d15362a745498a91150209c45358cc914ca09745314c8f991e36ba861cb0d161e0c3c18b8cc8a0ab00e482a8feca183132c66750bf8e3e173c2c18f98a17b173c2c18f449f671b247474cc38e2238ac2538cc309e63eca85dc09f0136346c7ca4fb39f660f5c1e98c4c9e9b2d4c7a68b50a1730d6c66650b78cfe1a0c38f819b00a63ca420f870ca16b1c343878ccb19fa103c72f50b3861e0ca2753c2d71d4e0ca41878cc8a16302f43a380bea15f115c2258cca9b7f104c6df50ad8e223f1c3cc8fc29b9f1c34017824100a6373a855c715036e42a60b98ed6a13f110c84f50a785320ca2852ccf91a99428e527824314a142864a8817b129d427e223872ea13b320c74b4c31986630c2734c0850e1930c66188eec9a6b34d47348714a13708bc73450998e1e3a147d84dc19b82105c38750978aca3a2c38a822f1a65) (ReplayFast.packedGroup 6 0x1434388872b0e4e40a41a58fc51e9e3bb67768dad1d4238ac6de4ea98a1a1c440918dc7016e3aa47118e78a437486c3884e9f8a1a1c440918dc70cfe1c2438a86c91a4a343c76e90eb0e1e3ec471a8e9f22223bac3868ea91996338c8bc8fab20f6486e1ee83df0e3a48661a58feca36f311c39087170e121c9c69d856d1d161c4c8db87270ada1c4c2b287150e421c248c8808b24322f8c1bc91aaa43301dc04585651d161c8438491910cfe311c66492171dba01fc38752178e42396c3788e431d322fec6008e4b0651485633f87170e12142c69d91910aca3a2c90a92171cb6390c76b91cb07ee3a4c071870ea42f3b7403f870ea42b07540cc81891dae396c74b8edd21d638d28dbc1d520ae0484097812d0e221c348818fc11f7e340c65690e918a2425c6678377236d484e38e82dd1f8948466c58ed69e2f07540fd81a49cf3345487ec1d521fa06928bcd1791cf23c5c38a4de78e4e0e943944ea99b8e143438881231d5202dc1c28fec9d5300e4754871ca41b4834389520fa41e022c03b8f951bce02e2907c0b7017e025c6f34ea99b7200b47548ebaa41b10cc776520b9d523d12904cebd0e39481e1af871ea2ef45dc3905205805a36e47df4d139a2625228cbcd13128d34166829196a22b21bc4389147222a1c4a901d0eb060e1ca2623c1030e1e123408687169b130d1c6c450b78d0242da84ad0950e21329e6538c46a12f15b484b4ef19de21c4282ad0550e2140a628690289df73bec3904e23805a388a8fad1f50e1d47c68f8870e9a2334443944e6987ca39a287dc03921f5440e1ed9102a0f7013c83d4e61a2ee398284dc543213536163408d84a3bf022c8ef5185a30a1c42818ce1d2061413e8278720a227444c38651999dca3b5a884c37919913ef67de87109e5b19fc7f051fda3fa1dd42118e1d0a721ae439483a50e4d47f63ba8e1d0e3e47f42088f2d0a7e147c2918c3b0e2a083410a82130e5218647f1872707e21c34092910923320e8439551998e3e47fc39051098e221c9c38b86b70db21b6c1d0872b0e421b1428691089e2f1b246fc511983ca3f128fed1fd074a1c9a7f3ca8115063f9c53e4edf8e2e14343838d389c4736e401c8e230e3936ee33f85cf1b7547f68fe872b07421c9a8fec71f0e5218648fe820d0e2a1b248ff8720a3fb1c7c394861923fa3b7c38b84890e0a1c8433f91ff1fc2349472d86c70d8a1adc35d8ccb2232173c6dd870d024a1c4432e850d0d661bc469c51198e4e1c541098775031e061470e91190e1a107c1f88fe30e1a107c38e872705b21c5c29f8f170e2615b43608d3b0a1a1c4401c834b0172386c21990c11fd53c5e38e872705b23c5c3888039069602e47e281e51c353c5e38a8ee50e1a107c38e87170a1a34e46d186f120063c5c8719199007236e487d8d0318ae44928ccc2d9016e2fa48cc51198e3a0b6438b8125005e1c442868d390de23c5c05b801323333b0c717520199a61cba8fec71f23fa1cac900871723321c5410a82130e52186438291f50e1a049438891f70e4146668fe872b24021c5c61687070e41358680e8d571ac2466438989cd228e376c6688f591aaa33d46ae91bd14b625645378d67150a26ac55089bb1f1e3e3488c8f66a40347f410d820d0e3e1cac39486190e2a1b2439091ff8e5219fc3818e96a3f30ea439351fd87461c7c8fe872099673e7c6398cb2a3fb1c5c8fe86190cfe1c248fb8711024a1c348fa91f90442084c74b87150aae40028fec39f0e5147ee6ad8f071a0a465c689894712c23d8c4d789c31eda3e0c80e8d571ac24664496894312ba38244d689bf1eee3dac7898a5d202a3ad46aa8d5d127e25646b389ab13763de47ac8cf514b640dc52c8cf11f0e3e346af89cd13963c5476291471ebd47de8fb8716a3f3107c1f8847ca3ef14346bd51f5883e47ce1f88fba9df3455477c871ea3e3122420b8fbaa3df1c2439051eda02640da6dac711024636d28bcd1790e1d30365ea8c0d033547ae35d839323d3396c6ca51e78e2e158c80051e58e2e15b480051e380a606828f0c9a11f36268a8d5c713036646aa8efc2d506da3eaa8eecd632399473e8e7870ea3b71c3c8ed804f1c69476e109870e9fcf29ec8ab8cee988f333c6238c4b1fcd45e610890989fb33f643d48fa0979f2f3c8bc51d9959a3d9a8ebc6131d2d30d661a85609a2f031c68b51d5995a333a8e9cd731ece2b348e8cf7d1ae2450454b4e9f8e1e087474f4d0f8e52184c68751cf9f5e1da471a51cd8f1a0ca28e5c77b0a01471e18b91c6a393313c66751c7861e411c66e8cc89d4b1c3c1088ea49fd31c543648fe8a38b396c76b51c38d8e332a8e0cbff1c8543165f890c4a37f1ca486a8ccf0d8a3652693cd270e3936ee38f85831b752f365e68cc8a1a7434c3884cb1996232d475851bd927e250449a90811f01311e6538c47199d46ee7ca8de9017146e66dc80b8a36f33ac6664bf797ee33228dac8a31142453c73887149bdf228c6f788a0a3672c74786cf0d16a946c6437809910e146be66d872ea35b35848cc51ab9f2a391a8bdc25122f546a6129870ca34f2544278894e9ecf2b3c7b38d4b234d428e532859d14c545568aa90a30e19469e58f8d20a34b247c860891c9e6f00b479b50839342268c84185210e29354e7468fad1f52345475d858b0e1932be6578d531d29)))) (q (q (ReplayFast.packedGroup 6 0x3f147f78fed1a2a30546dc8d8b1d76162c6ee50798e22048c393835d06b61d448ad8d89199a3f1460a8feea4431c440918f5124420d741ad875122b633328f0c71102461c9c2448c470f16366c1d283a10e56442c85089690e521c141d48b1b0916121c38981b320ae022c03b91e113ea15943648d251a7611846e38561244205ec6adc751034947868aa8727075228ac4e691e111ca341449b919712c23d8c4d787110e264204495894312ba38244d689c51c1e22248a38bb91aae46b4493893f12b2359c4d589c11bb63dc47898a5d1ab634fc7ba8f8321861e2c6cd83a10e561c848298b59074a2e145ba87290e0a35d46a28d4d19f241e47ac8cf514b629d4808922306fe0de48da8cc91f12334486691131aaa38ac7c08e0d1e2a26f47c68f8719e2296481b8a7d14f6398c6e38db4a447430c38887132102451c4e68d9b0e1a24dc39090791112239439391e11f8a37441a5871d1a5a488c5f18f891ea6350c88983b5075e38ac39785071cc5488e389920f1f2a055c713521da1fa1c9c73c90cb07421cac390905316b20e945c28b750e521c146ba8d451a9a33e483c86b70d720ea4515878b16361224444848b090e3c5c45d8de715521c7c62388e50a6e14d4298919323c245dc34086db0ce625a48bc90a1243a34ec8c885650ada3a2c4fa8713139a451c9118e2b0dea2c3c8ba8711126e366c82b90812226022c03b8f8917c60de48d54f89a2aa356c6828bb91aae46b44968d1312c23d8c4d78d3f1ca23e0c4a1895d1c1226b44e28e0f1ed63c4c52e8927127e25646b389ab1382376c7ac8cf514b629d48088d071aaa3e047068f15137a3e347c38cf114b229c45458f91236a33247c490cd1f1640dc8c3922594fa455c53d51758e4e0e8439586f5161e1c843498e2b22aa0ea4515856d139a15944fa83a50e521a044b490a11ab647844728d0511121c4c8a38bb91aae46b44968d1312c23d8c4d78d3f1ca23e0c74585710ce645dc8298b59170a2dd43828d751a8a353467c90790f162c6c8918927128a257470489ad138a383c7b58f1314ba45d46cd812320ae48943869113011601dc7e28ed91e8e341c1bc8d55236a33248de8f5f219a256478a8d67135627044de8ddb1f1a3d647c38cf519e2296c52c8a75202240dc53e8a7b1cd6424c68a9148a2eb1c9c390869b07421cac2b687130aca0e9439486730f1645d46cc8db9237239a469480b7241e025c38e909701160bc414c90ab06fe3c7a911c9cd0e2642844b4872120f21c9c9119123244e48a47e28d331ba234a46cc5229926a41e444491e1245202f405b80971b72439c7df82f7211e4562914d1e1011601dc87352278e421c9c82b808b00ee48947e28f4f06f23c0474e8cc905e24394194871d1c9619746d9522582c24852911c9cd0e2642844b488890e4e478438889371b36415c840808b00ee48848738fc502a634ca873d1551ab6239468291471772355c8d6892d1a2625847b189af1a7e39447c1894312ba38244d689c51c1e3dac7898a5d124e24fc4ac8d67135627046ed8f5919ea296c53a901121862c6c7a783791d3a46d46648cd105e243346aa90e51f0229ec70690371e2a29644de90e6a4431c3438881231ea248546db819b0346362c7f6871d1a2a37746dc921f8b163aea90ed1770e4e371c2bb850d0d3e1c4475c92151f8945e639587050e2a37e42b28cfd1a76417634f8e259c6231e474a50fda1961c9c73c83a50e520e8439587050d721c843c583a90912122c6238531038e072405b8db921fa1b6c10787151bf2159467e8d3b1dbe31c46e385070d4a1a9c6db8fa11c4a1c7287ec20f2215456632e871ca2171ca438287151bf2118469250cb8e4e0ea438b4f178e4e3c5c1d487169a57396c74b4f179cf2118c3938de70e3e311c29a85312326122403f83a507520e843c582fd0e521cac05b87210e0a36e410e8df91e2e15dc2b68e8b0e260754695807f00ae048c07c87111f7e3a1432e90cb0e393c5e69d8edf1b8e142c388805702463c5c07c4df99bf21c5273cc70f043a39e2654cf2f19523a62890c379058e3f1282dcdc70a161434388805720b539e66f3871f0e1e015c6238e7905fa38d2752c72118a238ac6678cad1d6539e603f870ea42b048c8ae4de79bce485410b8716a0cb077c7f752159bce072439385370a6a0e94394921520ca08743875065988e12243c580b70e42388c8325215846e48541d0872aa42b1c1469d8565041e1c526f3c5370a6a14c48c98de70d721adc90a4df98d9215946fc4e9f8cba3efa8dbce5b1c8548566238727074a0ea41d0878b0e2e1cac39087090cfe48548db8dc70a1a1c440918e9f1cf2366c03f8db70e1a1c3c38e86191dba0fc471185cf0b0634943628fed1f3244d438a8cdf217139e603b808b0a1a1c4409185771b8e1c243958c4709121c3c046870d1cf2066c0d28ea50e2a3fa43648d83224230248854e798e4e371c286921b0e2203ac070804b008e416438e9029069639e40a0813d1f8a0de40f281df19924564754c30d06121cb28acc3291fae4562752c70f0e22048c393819b034a456c60d912b1f8a3fbc7a78eed06f23afc7524eed8e563bb43894e9f988e1c9c1d283a90f160e843958721242a1c5c8db850d0e22048c2bb8dc70e123a7c6e98ea909121c3c87e8e79009e417438e4e798e26) (q (ReplayFast.packedGroup 6 0x1b24665871519c648dc623919da33a38d291bc7270e1247dc6bd91e50e22371c2858e410e2604940d28c1b005a48b291ac1251fd9336666c8d8b0e2948ce38b921d87521c9a792c0771e4937366e68728a06f301453a8a7115162a7c7c78bb31ece40dc56692252439407e0918d8c9e633cc43884e678cfa399a7b7cf651a0a344c77c917d210625847b189af138640746ab91ad125a250c4ae8e09135a26fc7bb8f6b1e262974493893f12b2359c4d589bb1ef23d6467a8a5b22ae3c1c7b68f6f202a1c346688d551f02383478a8d5f1f0e33c452c8a71150a2a845d991d3150229ac6798ef71f16407c7024de39bc6247a918ca6b245f2a048e9cc0523a535466808d50a32f34148be90831df23014495894312ba38244d689bf1bb62ee46ab91ad124e24fc4ac8d67135626ec7c68f7319ea296c38a89f520ea3e1c6688cf11aaa29647c08a711c1a2a1478a8aa11e162ecc7c58cf31502474e54e91d2a3b31c540628e429dab1c3c1fb8fe29d5f34147b28d1321063be460289611ec626bc4e18d3f1eda3e0c49b892d1286257470489ad137e3ddc7b58f1314ba40546ae893f12b2359c4d589bb1ef23d6467a8a5b14ea2a243888eaf1f0e33c452c8a71150a2a845d98ed514d6450454091d89d5f420c7574ed59a0a344c7b28c051df2420c78389611ec626bc4e18f6d1f06404c49b892d1286257470489ad137e3ddc7b58f1314ba29cc5448f910e22357449f89591ace26ac4dd8f791eb233d452d8a6f150a2a847c78f67159a3df454e8a8114d629646788f871d5f3e346af89cb1e2a42047c08e0ca25f44bc38e4f659a263d9475787151daa469c4b44eaf9a2642847b24d139a0a344c4958eaf0e26465c84089349d5f3414689892b232e455676289369df33be438e91551d5e1c7a7b2c9611ec948b67f68dc9225539b67368716a4570a648ac8e60a1230a5414d872c9b2338748f180530ef23642682cd0522fb239c62388e4a29b301484189b312b235ac4d689bf1bb63d6467a8a5b206e29646788f871c1a3e346b4914c9d5f3abc8be870c996b301453a8a891f22420c4d99037153e29647c78cf11ece3e1c5668f8d1efa26ec54d89ab150a359c537895914ca25444a78cb5212133fe20b8538998331e46654cc5998a33047584edb98f23b6a6a3cd47001a33fa873c219020a0bf46e0522985fa473a913c45b0e2942ae6b58d99a14225628abca7515122a2c53d915714dd45d64df8ddaa367352c7888b1f23653d4e6e38db297c735dc67d8f05170d362630a8e96a3130d746c54d9f8e22197428484af1b3d3cfe39087091e7d354e35b84bd226540ae2c1902a9d3f1c842e7867f1e5d46a62c591a8a3b32a6c54b8d731ae2476286bcdd1220d483e8528720a2131ca430b86b51fc130165648d63158d43ae7e38c4f0a7d478668f841b1d79481e1f892069b7f1c3c68f8dbe99773f8465d8e8e97ab1ca474787af1b293026609819b18122f5290eca6b1efa2a1c54d4e4b9be6392c8e64c0d8e2238b46068feea1fb1c5c3828c2c979302dc5e480b89c771aec71d4bb5976a1cb25e6cc47021635ea5f8cc0117e22f32845cc471b8e422a865c7111d06461290cc7110066486278bc2d91e6d39e601680b6a42b485476851918466371c8c88d3aa443107c016870ca0830e843954f5b9a2a015c7ad8fba99db2734682892b1a26250c4b18f63135e270c7078f6b1daa3c1c7288f1319da297480e8d57235a249c49f895f1c1226b44df8ddb1eb233d452d8a75202233446aa8f811e1e359c4d589bb1f1a3e1c6788a5914e22a2c7c88d60a4070b447d54e538e521a046ca50a58e56351482990a4983f1c7c60d8c1f1ca53fd63958dc50f663fd2714c5391c521aec3944df39be6480c3874bef97de41028bdce230e3d485667590c0a3eb142c390519385b2464a8b6d16d0e2538b66e381ab1af541e63838d7b185a371c38a915b9b16069260ed009183a390a8c9c7111bce14dc29a9193074a0ea41d087290e561c8435c8705185a35ec80087151b8e142c2b68e8b22b61c4c1079057045e41e438f861923fe396c72180e51c5a47d487180930e1941e63888123041e41e490a8d8d22f648826f3c5370a6a14c48c98727188e379c38f8e791e2e22ec8658489074a0ea41d0878b0e521cac39086b70e0a43f490e910b23c2142c69d91910aca15b4745915b0e2643ac3888d9b20ae1c34045807707de472c76b9009180a44248d550eba1d6483c6cd8123068e435c74f520f8e2643ac6c590571dae40240458c05241e3e540ac8df4a3c31c9c1d283a10e56442c39487050e421e2c1d4848915521c7c62391e10a1a3b7c8c885650ada3a2c389915b21d6366c09190571aa6057c0b09189241e028c90b8e9708d63a7c6c5908f9dae30148044e9f8e1a424c6ee871d0b1639a475d50eba1d6424c38e8e691d3d43ae38987291b163b5c8048e5b180a3a5c90790eb1b723ef47df90e90cba37d438e8f950156423a8adc56d0e261c9c1bb8fc51826425a6a9c71f0e4e366c82b870d011601dc6a9835d06b61d448ad8d8924473b646664d5382461c7c39392150346066c7e28ed906f2362c6648ddd21260bc414082850e3a0f846a951e18e4e0e941d0872b22161ca4382878b0752122462387111b36048c38691e10ada34ec6e38db70e3a41e490a81a30336) (ReplayFast.packedGroup 6 0x2ee445e8d57235a249c49f895f1ada49044e18f65139a383c7ba8f830e56417c16c80bd0146025c75f80b71b721ca45ba8b851aea35146a68f170e1a2d648528b1b0e2e1adc8808a7b0e3a42fc36e923712d2382492189bf1bb63dc4789923d202a4604755871513e637e46bf90fd0aca3d6461f8c890a2233d42478ccb247e12446388d090c4231f490586a11c613aae6e08943248a1c4c8a38bb9117a355c8d68927127e257c6b6924113863d944e68e0f1eea3e0c53d8e09248626fc6ed8f711e2648f480a905f0e3a41d48e782132142334468a80571d563ec46aa871f154e16ec64280cd1f023edc6658cb523424634602913513ea31542b28560a3031cac16c87171ac6173c194871f208e015c93887151afe15943518e94a46f1c3438b850b246e398c02b8d151c561c7c2808c55230142fe6928715239e345402b90bea4e3473c109830305ea393c93890f69e8b3d141d487169e8b0ea47a28dc71a7615b41d0872a9e8b347c92d871122021c74394872107420b6478b872b016e02f479e870d0ada36e43cf8413084a3d1478e8c910e2a370c364821d22de3652648c70d0e52084c8e78fb11a2a015c065871f17aa160c33f85cf19221b147db91331996347489a8c5118ae1b042a84f458e5615b469d850b0a22496c78b870d084a104c93b82d91e7a347c05e80b722021c743948e3b0a5e1adc7a287151bf21b2461f848f0922342490691770cfe19cc34f871f227a3ae402b927d1e0d4836394872b0d9248346928c251f8a32246e88ccb0c4231c485e4f458e5238ec1098f450d3e1b6c7a58eb924f93d16109852f1c7610942098db90e3a48347e28dd106820d1c0ae8d8b034a345402b871f0b06173c7a28cb32055483639587291e9e07ac9068ccb0d8e42747fa527f94f61c7444489370e22451c8408f6ea4fb05747e250b1a162025c86e527b817a0e047235279837a34ca93bc7170ada4002811c37920453d9e54f8a851f1e2a6c7be8f66a4eb1cac74a8ff70d8e1b04665502b8e3e104c81552739d163b9429e527185960b547424ee790de21c487a91b11dcd49b66aa926ca4df3b4c7f7526ba4d63e2a936cf8b1f0249ae7ec8f0aa4d3453c668520b9cf2482c05b4f7d9efa48ea933cd551f01496e92d8726a333466438a5265988e0bf471a50e79afe410290ec6cf1ca9496e92d921d21ce1c7a931c6c5224949663888fbf1f82313c89250338d8e3a3a5e7cc01179e3322606cc0d0e41496e1d2925aa46f1c5c2858707246e34ec8e790329aff35fc38b525b8e52496c92c843d21f949861ad925f86ba40b292ec95102ea253a83cc71f06ba0944732525987421caa6bfc7051bf5496e38a87170e52106c386921d0e3e014420b8d1f05fa473c623925b0e0a35fc845925904261c84720914d06ba061c83c5259a4b21c8292dc3a10e5549663849236a43b487439052558e2a49547a052539c1a33c478a92491e1629c47c59252a4af49245389252a4ab06fc6644d77970e35da929ca8b24a333cc5438fe7249f2a849274d479a8e1c32927cbb323a549367bd92469e0f1c5438b85651fd234ec27a8dc7034133b67ac922f99ea48fa918c71d14f63bdc91850f3a492359c678924b21e548c65429230a30f461c6799225150e48ba8becd672495360667a8cf1247e3602841c7290e0a1b245ea4eaf99a235547574c779f0e3b06678924899231ca43098fc919223b027d3ce4f0eda3e9a6c0d249206d489e91388a0996b3c3c6b3924b13763e347b98cf5247e40dc9248cf11f473e1c7c289f31e1642847ecce0d1e29487690e8221243a08640808fd89a1f3a7c38e4fd99fb20e843934fd98e521c5c384872b1fb21c546168565087610e46878d3a9fb3084c90e4c7d8e3a173c53d8c7d1fb23e8c35086590b8216ec5ac8b53154e2a4c65a8cf89a1f1074206921d0e5219fc38482130e2a343c6658ce308361c3402784171a3e1cac3938d250d9237cc6ca8faf1c7614bc6fc8d811a2e3eac12382550e3a173c6598fa30d4231dc63e8ff6a29b371c28681a5024a1c4277ccef9229932d677c8cb4980b3014841917d1df233b28fdcc051df245f484191fa9fcf3be47f351ada2fa46b28f6cc0523d93586841917d1df230146b04f89980a45f48418f889ecf30147b351879df230148c3501b980a406a842d08322fa3be48424e05a10645f47024f09a2fa3c227aad17d1ea935568be8d5499df3be46774d65980a35926a4d08322fa3522679cef919e5380e841917d1c05406660290189ebf45f47af4e0ba10645f47054f839df23e0a78ad0831e293d967b290831e0d34fe8418f651a7d492e84189aaa4933be452c5247980a2b2a689cd1312c13416682892ca48b344c4b15243a10626b2920d083135d48fe77c8a5aa47b3be452e523b980a2b3291ccc05159d3706682892a981b2d648525237820a1c5c2858d7ca4672a14535922f954248ba88bd1a1222d489e4519075244d41e68fb91e520f23d44389521da43a0e94393521da43a48cc394867f083a103491b8df30c26332c6068c471b813036671870908361c3420b8d1f23ee35ec388850b009e04946e08fa71c820c9c3938d7b1b8e069460d871107421cac73691e50e2a1c4c74281731ea244ac6c58c0d181e3eaa91bc7290e12105c20d870d083a103468f8e97009e1c9c1d0872b0d8e))) (q (q (ReplayFast.packedGroup 6 0x2f4c8044f7b9ef633ea90bc6eb242d35966b28f609a4335946905019a03234826b7cd6f248d49169228d6c9a27344c7b14f81a48a3d8a682cd051289357668289429b8337044a14d559aaa35727aacf551f013dfe7bf92489ae735cc91c4d719ae248ea67bccf7247935b66b692409ec73d8c9204d6b9ad6490a704ce09248535666ac91aca3b737cc8ed4cb999721c82743cc471d0d31be6378716a497371c925519fa33e1c3a890d1210e4d48a6914870ea29b142c8a651dd988e477291bd1930e4d486e1ed921a9b9738ec6e55283a5061c52943cd09250d3e9e7d3870e9aa719e46a94f2d8e5218647964fb792a205fc4a752338a1a1c442858dc70076486c7f68dff0e1a013c604511f8e3a29f488f92329aaf26ec49f8d569b7f0e3c7e9523f961a471c5874cf58e3e0bf438f805705323992637c4892001455e544915714f9492e27e817f034535a66b4924aa50b0ea476f4ff5989a3a728cfc057233d3c167bd8cfb1e0930be17e82992399475e36391d699b73b7438f527ba0f637f27c7cf8f24713c4e789923ca1571c9c1a090aaa4e7471c8a0cd630651493e540924ea27344e43864ef1847e432a916d0f9206d37266e4922d22563bc28d9c6c52349459e3898e8322ce33326a8cca31e5d47468e88d5123652ece0158e2e9dc7396c7a04c21a4ce383275aceb518423b8a5eecbdd2479449e0519126a1632f8401c90b100e646ea7c8cf911766450454f4d1d8e3e2aa468e50dd816237d288bd05f222d2f865ef8be101024372863d0c70e1943d687a8ccb10de10cc4384c41a06e2ff4548528986f23f126f2cde50e2d355e4ac917ca4e31c847158e629ef733cc7f38a87153a2a5c8e88f7b236748ec92391b2a4af15b492b8712a12f159438a82111d1639fc389837d06da0dac84b8e4723563a0c1c78f42a503379438b50ab86ea3f1292bc3770286425a678ca7519e2404492b503f885640fa815cc551cd53d367a68cdf1c3d42fe92d90bea207320474e52539f0e494a5eecf6b1e2542fe39383a9217d42763628e96a4db334493650bf82021c5c85f909d1a122f74389856d1a7614343904bdd8e2e42fc84e8d0917ba15b469d850d0e412f7668f8727217e2f74027870d220612c402580471a2a1c5c81590ab213a342494092710e3e084c6ab87210a1a4a248fb8d7f1a76368c62092730ae249ec9438ed702de3bd466d83a51b2a3f8436286f11d9e3acc61785bd1fea4492943ce5b072236525eecd1f0e4e42ac68492810426473c72780cb018a2f7475f502b8e4e0e943944bdd97ba40aa6abc1011aae42ae2348d09217e47dc3904d578e2e427468490bf1aae1c4c2b68d3b0a1a1c828decfab2131355e3908a2b213a34249409075203a22f46ab91ad1a0a22248a38cd11aaa35744a29245237a257c6b692412156490c4e2853713663d944df8f771eea3e0c3939287170a4a1435b85330e2e31bc71d8b751aea42fc68f850d23ee34ec6bf856d13ea27347b58ddb1e263d6491e8cf5247e29d4808928916361e2c1d08b59016e02f48528db9012e028c75f91cf1a2a015c027871f154e1c3410990a11b7e42644ac905f240616347db923712d2359c92589bb1f1a3e1c6789249206e463475284ef1f7a197490452378e1a34ec62087171a3e140491b8c550e3a3bec8f085cb185e316c7de52898cfe1c7c938c05724e14a1e1d28726a50b1c9c1d28728a507084c0648177201134266848720a5031c9c1d48715213a42fc38b85650e42143469d4ff59e8e3eda914c05724513c9e6898f632482370480e8d57235a249c4a2895d1c12490c4e288891d6a35547c0894112b2359c92589c11eee3dac789923d1c1a3c544de8f791eb233d491f9037249233c47c38f8d1c06451c4e54cb99e5e36cc79a8fc3197219e4793509d8e560e8439352139ba21974909502b859643da85ecdc71fd945c685b91709e0f1c7c554912d206d483648f921512393b4e5498a9121f209d41358ed298a3355c8d64d1da19a40da6e1ce7f1c8532467cd8e8b1fd132d66238ffca4cb015c932520b9d161caa757ca91206d2fce80e8d57235a22240538bf310e2298c7574c7d84ee3bd285fc721217e34263938d090e521c0c8204d09874a1c9a638c95922fa26ea88bd1d3222e332a773c86f10e2029c77350fd809e3aaa85fd0bf074a1c9a755c711024a00b491a8c091a6148d6388802d24694536027914ca3031c4470d87731be142fe08090bea16f0d741ad8e82a2671c4470d8fed024e3a0a8b7c21d22dd456e1a083472316456a7a2ced9231542fe39383a9217e3d14389871124b61ca43908717226642dc38a83a11e2e1cac38690ef0d9215946bf8413084a1a7c74a8d179db63ac285bc67f0e3e015c92d8d1f24e2084c23884691c3238b485b5133a17e3d143898d1f24b61c44880871d0e521c846ca8fe11be611c41d082d91e2e1cac05b80bd0e1a1b243628db901461e7c8998715239e345402b874f0e3e42642c185cf1f6e44d462b853d02460db46e94fa18b2a3e8285fc3a90a5e31bc29985371c763d143898d1f24b61c44880871d0e521c8438b83a105b23c5c39580b7017a3cf43868db9012e028c2098ebf217e19fc38f805724e23ebc38a8df91a2e116c6bf920319961a9435391a9196542fe51589b3126e1c4438990811b82250c9228889228e) (ReplayFast.packedGroup 6 0x32c6df4d0d9a1a1c9a691ce7f046a34ea643d04724e937868a88eeca0ff084c73f8d871cfa3ed2813c057034a46240cd51a38b9e44d2923c091248e43148d14c6d9f7231b481351eb8b9e340c62b91349e3b16f42df8eba9a1b34343848f1d0e2a084c08091eb0e22143483f84b10e1a013c03e8e350752378283fd1eb0e221434686925b0e1215041d083a507521cac6ca8d7b0d8a10fc92c51eba3d64a4c686907f02021c2478e871504260e841d283a9250e1cac6ca86c5190e348c6e3850d1b6e43f438e870d1aa612b479d913519d2173c38f8057241246240d24d2382020b6438a82130e1234ec6f092810de238d47d887131cc63a647618eb30096030c38e8d6309be00e46db8d2306523fe45ed8bb4990f41fc92d8715042601fc03e8081016a14ec3868c4b1dca12c425e8e2b1d4a371c6ff928f1b6e3744604871d20973ffc02b904a9d4b34ec9408e7f224e3d028f5c1011a1a496c3848f1d25261c5410985390a8236ac03f91eb2336365c8888ea5190e477c84bc3a10752425c39551dfa4b614e403f907f0426143491990fd1b6e477c38e50979a764a0484b4d0d8e120b6408090bf07420e941d4872b170a36543628d0d1e2e2dd46064dab8a72150403f81231f360752686c7110a1a34ec3788eb3224a129429c85411a1a36e492c4f17a5261c54109810107421cac38483a51b2a1b147f08c87075242fc16c8f1d1e2e1c346d58ebd016e444438e803b1aa6477c70e84b1095a497c89a87130b9e49dc38f846f233d477e38682130a7215047358ebb20b231b461e858b01f2332c8ef911c9b57040478b870d25261c541d0872b0e120e946ca86c5075228ac7f090bf05b2222478e90a120ea27d458d896900fe01cc0408dab136614e429d90c3096212f42568f3b1dca24dc7158e27250249dc2b691a50d7e371c283851108de3fdc6db88bd18861c7453d8f6f226a46c46b190b29ab327d46898dc112ba38244e28e0f1ed63c4c38a9075203a33446ac8927127e25648be89c11bb63d649178a7513763e347c38ec114e22a2c5428aa11a7e39447c190111f2249448cb91d31f1622f45408f0b14d63c548518e0d1eaa444c89c8ccf222e1b146c45187a0be461a92fce2b0e221c5410992871b2a1b147a18dc71b6e1c7489a85cf0e3e015c8b2819b22b6497a7a1c7110e2a084c8d68ec30e3a00e45f080b91e864602713c9f5139a344c38990811b82257470489c51c1e3dac7898d3f1ca23e0c38a9075203a22248a38cd11ab2249c49f895922fa27046ed8f59245e29d48088b1b00fe01cc0408e271366430c30c89bb117a3e3493392529c4f2aa438f8101139a1c4c4fa8715163601fc03980811366430c4dd8f8d1f0e3b0468e90371c663e545498a91224e0de405c8e2704d609d411680351cdd4a4e94987269a570e446955293a5261a0428587090f160ea41d0872b25021c4c87384b9095212bc25b8e2b1df6441c93887110e1a3b0c6b1871d009e00cc8c08e2f0492091c7418ceb1b3a32ac718871500fa040489f8f171bc24a5a873d0e70e12142c1d483a10e564a043898101074a1e2c85f92930d0235ec69d8dfb1cfe1c5474091271dc645fc05b8db9239642646be836d1c51472e237846d1d2e472c8e24d7d820242fc94d907b2379449e8938712a2ff01f438680810e2a38cc742908f239606348bf50e78e12142c1d483a10e564a043898101217e4a4c8738d3b1bc235f438a8e7f015a3a0472383791c664a6c0c6908ea36f48ec07191b6a2e31c4c1bf8341068e343c6998d8b0e3e054c0a791709d2730f48234ee3a4760be47714d7d8e12142c3409293217e0ea48738d7d1a7639fc1d0872b25021c4c38a8e811bc2467c38f8e93074a1e2c92487111b3e1c7494e8dd106fe3b0c1a28fc71a661bc487486b724813a4e71d91eb23c238a476b8e9323954926384850b1afa4a4c1d48de1233e1c7c69d8e7f21ce0e8439592810e261e2c85f86811a1e4a748f58e2906d6492294ec7151d023f141bc9299233a1c340ca8199031a486c804907b01ce3eac7424e21a4b6345402b804f1c414a6e94b8e3323394a660279295252f0bcc0658fb4a52b013c812919ca3d30e548f452938e4e142c384823704261c546fd83a10e5536a66d48712a52330246984bd3824e2f4a947ce1d09623fb2797cdc71e5d4a3638884b107c248e2945d0911f59316e77287149c9b02b47264cbf997e3a62752cdc7035646446f08ea4976b371c0d581a91bc22ed28f0cdf307323f82904d19f00ae38640cd4ea59c6a06048cc526fa4de1c428c6d2810e55359e3818720a35b1c843819270a4870d9c39486c91b2d30260a98c089bab375481652418e12394a91ed12b1a1e371c6ea4de58e0a379291cd2390e2148ee17e871f0e1219fc61252398cba3cc2687cdd10696343a924c715036634ec6d19257242137166e2872aa21f013c8874d759afe1caa606cc0d1ae9483e9078d74a14b42946ba4ee19dc235d26a2cd451ae93d8e6b18f3e9b8b1b242b28dc49adb0bf402b80f8a48f43147a04d49a10a35245418a9d1a0135d66848d74a1b325749224d71924e3412680cd011ae133ce7aa926b19e546c64378871236243627f3ccf31fcd3d86549827b152135be1b591669ebb009c05b4d719ae2348458f8f69249a3d746b74bd38e2a0de41bb8e85183a)) (q (ReplayFast.packedGroup 6 0x1c248db90750e3a2f2c78d85170ada49dc7159275190e0ca46b191350d8a331c7ef8e971d6232146604bcb9b7e41d438e8e21242e496c29f872725261c541098bcb18130dfc69a814f18112f2e38a8d0d1c761adc6df925b0a7e485c94982131dca46dc83a871d17961c9c38983a10e56411471083a50f161c2476c8fc51a0603947218c1d1cb6462c76e819b24c21c7a681c71306f21c54109929aa08b14341f2904497971c9c3898e2107421cac1d4878b1dca496c94982130e12371c3b98ded235a45c494b8fb519be315c7e28bcb06f2332494c8be90e1a0f74681871f1bbe37748b350758e2a084c90b8dbf24b614fc77291b71a1a1c9c1d0872b07520e943c586b90d6e38ec38490751e36145c940856d1c56371c2869275190e0ca46b18fff1e82475468b8e96a3ab1ae435b86c523aa32327a0c72706961c547728bd31f8941d6686872706964a4c38a8213242e36fc92d853f1dca46dc94183a10e560ea41d2878b0d6e38ec384871322423b6483a850d1bda4a6438683db1e8249ec0d481ad02be055483b8df51f6a030c7428be91bd6411632e91ad189e13ba6f5ce2f1bd60a5c8224f418a1a0d2c38a8ee504261c2476b8f4102f2362c5f4918b1bae377438f8d0318ae3bec7158f1d1a5e498c74b50759a1a1c9c1d48a2b13ea4a4c4b487152142344c4d989c3139a383c7b58f131c760d2c3c587131db244848408213242e36fc92d853f1dca46dc9418d3f1eda3e0c5ba83a1074a2e14606872b0d6e41d480e8709126e37044ae8e09137e376c7ac922f14ea404471e8dc7035206b43b98ded117a4a64628870d124e24fc4ac917d13763e347c38ec114e22a2c7c891cf20ee3ed40618e8503fa3ab45f4819d14d630645d991ad07ba328466f91eb22ce377438f4bb3963629f45428aa11502474c5868b0f06462ecc81e50778e2a084c0709076a39f1c541098ed71e82362c0c18be91bad38f66868e3b0e4e1e2c1a587131f8a485c6df925b1c7a14fa93dc71504264a64386927b1f6a3e9e0fe81a5033e30648c5527b8e26496c38a821301c23074804907d22ce462c0c5921b24f538f638a8ee517a71c54109808117a636da90bcd0d0e4e0e8439583a91b7e496c29f86b71c761c5410987091cfe46446918e7d2002143490b8e3d0e3a38847d391cf03ee453438683dd17fd38f63938e7f0f1638f4393834b086e00e46db8fc5180646040938f4f1fd538f6393834b0f161c4c01c8c02a42f485c3848d0d0e4e0ea46df8e7f1cfa46441d0872b0d724a4c38a82130e3a388494b8e3d1e3635f4092929520fe338c8e1923a9afb343439383a10e5636fc38e8e210e12348c28683a91cfe40048c8878b24b614fc35b8e3b25261c54109870d07ba35f48ad902e9c7b1c743848d0d1b7e464492d853f0d6e38ec38a871300fa388439383a10e560ea43c5925b2526084c384870d07ba2ffc83f8d7d23f7456c7a24d7d99d645946be4c039f8a077c8c04bff8e1248ec17e86c51afb47ac38f52179a1a1c9c1d487091a4614346df8e7f200246443c586b71c760d2c817c437016a40bc7e29181024e3d3c0ef87131fd748547f54dbf936634345ba87271c761c54109870911120b6485f83a1074a0ea429f872b170a3b946068dbf0e2214348fb8de51a46449c7719217016e36e492c8d7d0d8a11bc74b5217a5261c541098d0d0e4e1c442868de5224e3b8c3848d3b23ee24d451582d90d6e428483a89f5163625a403e808100e638cc90b870d21863a945ff8c031d2e4a341948a9108de1c7453e8d63053222f477d8aa7222647ea6dfcd0d16ea1c9c949871504260e841d28b85181a3b941d48a2b0e5642fc16c88890d721adc71d90a1163625a43848f370e1a36fc71e871d14f6487c05b803b20b245ec72d8d2b184a44448b091cf1cd614342378c3d126e49dc82f8daca2f71c54109872705b202dc79b870d007641648bd80c51dae05e40b9912b17d63afc7a0919d2406388c2c5871f1d760934236927722cd487e6868e3d0e3a1c9c16c8f3716ea4a4c38a821307420e945c28c0d1dca0ea4515872b217e1ae435b8e3b214225a4384921f1cb634ac8b0850d126e389c28b85190ada393a8b0cee51af64a048d6846f224e315c8b0929aa43f020439387151dca1cac1098e431dae3a947a080e102f2371c671912722b6145c28c856d1f8a38ac6658f4f1b7938f638a8ee525061c9c10983a10e560b6435b8e3b0e1244041a58be1007201cc8db8fc501722f245fa908f1e8205bc72d8bef06520a7c14b8ef50e26145c71e4dbf9a1a1c9c16c8f3716ea4a4c38a83a1074a2e146068ee5075228ac39590bf11121ae435b8e3b21422c6c4b487091cfe464469190010a1a24dc6df871d14f6487c04080731b0e430c72d8d2b1b5a145c28c8e4f9c56345c93a521f8e4e0b6479b870d042602dc01d905922f603140fb81a502ba2fac75f8e85233a480c236921ea2f735b48bd8e4e9b0f1c9c16c8dbf14f61c7449b8f370e56222438a90a1163625a404080732186361c0938dad1dce48346ac89cb03c2078c93e80b89b5b1c4c4e69081228e35626c3c9370e4e1cac38a90a1042625a46c38fd302f205cc8958fc51fda3fbc7a780ab03be36b44378713139638ac6ac91b31d7136fe393871504260d2c6db8be100723f14093811d23022f2460a8d8b199a) (ReplayFast.packedGroup 6 0x348c6bd8ded248e4992828d0bf2526015c38a82131c76415c29f90510e2214341ed9258a0a30d2c76c8d8b20a2452283ac10120e9486638881252431409e1099026a0eb41d468687270d6e1e2c1d0872b1bc23d0c388850d096212948d6870d0e3a01f401780b69e8737844448d0d16ea1c9c1d083a5170a2d6485283a914561cac3c590750a6a26cc2968e1d0d721adc71d8715252625a43848f370e1a12c42568e2b1e86371c6db90d30e3a45347e28fef1e9e36b42b691211d721b148b64dad8e4e3fb401a8fef1f8a36dc53d871d126e1c548508b1b0e2636b4832813d03b24a0c60e4f439a1a1adc39383a10e5641d46f0878b1e6e1c342568e2b09620ea438492811df646b476187131ac61c748588f4317c200e45f282f31e3d3786686872707421cac1d4878b20ea1adc38a82130e123784388850d096212946858ded0e1a3bec8d68ec31d66013c6b19125252e3adc3629295184a2fb41944de19bc2343439383a925261c5483a870907421cac6bc92810a1a38ec35b878b2242371c2b6852d1c3a1ae438e8eed229b371c70e82131ba20d048a64eed9f8a3bb47f74de18e124a4c38a8d0d1c761adc83a87270f160e843958d7907524a04890850d1b8e15b42968e1d0d720d2c6f04fd197d238ba6f0cde123093bb67a78eeca24314346e38e1d0e4e084c7a891210e3a3f448edcfc503d23fba890c727069646140f48fc49af3343439383a10e561e2c83a8e1d0d6e38ec949871504261c243898d792322348c2868f5122421c747e89065a0ca3f12890c727069646140ef8fc49af33434393871307421cac1d483a520ea387435b92930e2a084c3848d7922421c748ed8dc70a1a3d449198fd19ba245361a38d8b229a06943868057095a1c7c7d3ce2b1d9548ce38a82130e4e387438486b7074a0ea41d0872b23b648cc28885070a1a371c3c585331c763f147f78f4f03b23e9c68a804f00ae1c3438f84ad0b9e160c8d18fd11f3236846428cc50b6216d42bb85730e5e308c1d58e750881476e69d8ded24e2398c25686f10e1a476c74b51219af23434393871307421cac1d2878b20ea387435b8e3b25261c54109870906963b648908fc51b7e371c286902924323fb40ec870d1dc6484425680571c561c7c82291bd04be44126dfcd0d1c761c9c3c5871306963f148908d7907521c5483a83a10e56387435b82130e1237b46df919d009e1c342568e2b1d4644140ed9182a20b4a4c38a82131c761c9c1a59121233a012c882878b1f8a3b641d0872b0e123b8c7d89099237a0ca406182451b163b5c6ea8e5903520c6481e8e6f005646026bccd0d0e4e4a4c38a90750e260e843958e1d0d6e084c3848d790e3a49546e3850d1ea22f4c1a38d8b034a015c070871f200e41f491e4bd3816a3fb292ad271095a01f43864d799a1a1c9c3898e3b0e2a084c384834b224235e46f982f305f234ac92a4d799a1a38ec393878b0e260d2c7e2907507421cac70e87091af207648148dbf016a46026bccd0d1c761c9c3c5871306963f148908ed920ea1ae435b87091af2371c2868bd2983b2c3481e8b0e9af34a0c1a583a10e560ea43c58e1d0e2a084c6f68dbf204a1c342568e2b235a3a8c1948d791c863074804907d1f6a3964666818b2252471a6bcc0c31d0a2fa47178d79005600dc5ed8e6f0e5a06a48c250258426013c94b90249b7f137c6858eb2a0eb343483a90579bce1c9c71d871504261c241d083a90e5640048fb8e8b0e2201fc82b5075a0ea36fc388850d0e2a496c29f8ee50e4e084c38483a107521cac8db8df305f234ac75251b78e2a36fc83a87110a1a1c246868727075246dc1d0872b2502348c16c925b0a7e3b9471d91271fbd46de3848d0d0e4e0ea483a87110a1a0e8439592811b7e37b41d28d2305b21c5492d853f1dca1ae435b8213236e37647158ea31d660ca489286c51d2e39346318c65224e496c109929917961c3468a83db18d92f2e109929a9c9b1c9c1d4850d07421cac9408d23208e3a747a78e4c9bb3313c6ec807d0e1941d66df925b0a7e343439386b70e2a084c38483a107521cac83a8bcb0a2e15b473e92290e3e3c6c38e8e21234638d4362923a9e371c2468686b71b7e496c29f872707422f2c395856d0a2e38ac1d48715250239f483a8f1b0d72321c93a8dc7242e1e2c7728e3b04260d2c8468fc50e561ae47a78eb91b7a396c8ea8da923b23ffc6718ebf22814236393834b24b638ec38a821322423e9c7e28ee3253207a48de870d211a41ea5e5d075242e3434393878b0e2a36fc92d853f1dca4a4c10987090e262f2c38e8e212512371c6048fa78e4e38ec949871504263b647e283791dc603e47428fa71f563b5c0bc8d8b2316303c0cd52898e4e1c4c1d4878b1c7637b48b8928923392f2e68687270e2641d490b83a50f161c546df925b0a7e3b9471d929304261c241a591211db23f147718bcb2422015c38f8cc1208b03a47218e5b1db9484638a821301f23a147d38fab048a4842660c71524b6084c8ce9299237a1c3483d803b211a07940604fdfa4b6084c2868ded233a4a648de870d07b641ea5e5c7150426485c6df925b0a7e3b946868e3b0e4e0d2c38991211dc60ea483a878b0e12371c7168ded233a46f421f907aa0eb485c686872707421cac1d483a50f161c546df925b0a7e3b9435c86b70426))))) (q (q (q (ReplayFast.packedGroup 6 0x38ba779c0531de5439639085650d92389474a8ccb238e337419490e51ac61c746d986550cba333c3888c551892366c7354ffb86ce1ca49218e3b20ea1c3c7d987210cf2118430b8df30aca1b2416c8c4703960db41b58df91ff6314c65e8d831c56333c1d08cae9b0713ec6e391770cf214346c18ecd0e2132be6578e31238e32ac8a051a5a34a448c38990810e213cae30b8f2a986b358c74c524386ce1ca43829242a04b1ca483a870f0e123cb28abca7522ad30963848d7a9b2f15b49424d2580a61c342448f5a9d77083c80f506ba0ea1c3c1f787210a160e843958d091cc641ac2808e6b1d7631542c48d24996b41d438783a91a121c842858cb50e2a37b46cb4cb58e42142c6ba4d97a0ea1c3c1f783a907421cac68487210a16398c83585010f164a346a99281024634943898c551ba639ac6cb8e790de232d2692c3a10e421cac28591ac9de3390c3bc9002a3c338ec8f04fcf9f9e1c5a67ac50d19ea1c4260fc51f1fb933d6741918b1bfd31f613c8c7c9f9f41d439483a50e4d319e1a0834718cd49e6895813724f131ae1a5918098cf462c6c650439bce1502703c71d059a0a6411e8e2e9a432a6c7068f7d1e2a34847858b1f1f16381c7b44cd986ee336283ad0750e4132c60f28df0a1570b2c8555027a31605b2737c5431395381e9268fe7152d3e5e16e8f9698433e346af89cd1e2a3b146104c319862381a65fc673197e39528d7d1af1cdd41be930819aa2df1bcc3955291a5223fb285fc517095a14fa949c7951f89302e70e81230a7d43ae25290eaa0eb0404393878b20e936167609250a0eb41d46c287110a1a35d26c2cd85181641d42b1867f0e3e19e4339917725261c2485f83a11aea1cac6e386c922de44f46a084ad20de36443864c0b9b0a2734389867f0e3e0bf49498057155219e4339917720ea2c6c38490bf074a0ea41d08d75170a28ac3958dc70a1a1a9c352869f0aca1b2438889371c623ae474a908122de31e46e08c0b1c3a06847a8902720de333c65890431d1e14ec76d8c6718d63f3c67a8c1f1de1410e71d852d1f8a0d1c8214c0b92d23e044d989c31eca383c7ba8f830e561b2429c853f1c521ae428e851f1f8a2dd46678ccb20be0d2c1a08347181a32c46458a7b22962994549895d2026382480b89bf1bb63dc47898a7315122a7c7c79019163e352c7be8a9b150a29bc9178f5913e6084c6054d859b0a41d49498709217e0e941d483a10e5615943648e6d1a4a36546128de708de1adc35c8edb0a7e40943898c351c5644f47188e9b0d82320c6658fb504261d3c7f48eeb1f5e331c1948317061e38ca7dac3a507421cac69287130aca365485f8de70a7e30d47158e9b1906332c75c8e1d1c7611bc612850d1b8e3ed402b871f1b6e3f1438e8dd11d953ed60d28fb503fe3baa61ac713193e32848348c49194e1b0461a5025a17e0e94384907507421cac3648d95075239b46f38d250d6e1ae476d853f1c7611bc61285651b0a4a4c81282130e9e37e47f4906f191232bc7158e311d7231e47e28ccb1ba23bac7ff8faf1ac60ca418b830f1c65409628687111c3a309439585651b8e40947e28dd106960d1c38e914d20de410c715904b0349409639583791d7238ac2568c4920de1c342b09025221d3b6e39586c90aca1c2428e851f1c5638c476d8e949b0b41d46bac3a9074235d283ac10120ea0b643934f4ba51a1c3283ad0750e4d415e5f89091065141d6384907525261c5410990571c3a3d2c11d8dc71a7636140b991910cfe1c7c02b8ddf22ee419c71c871d05fa19e433983a10e5615b4389905b225649cc8a48d3b07421cac2b687130e2a05bc0b990bf0e3e0bf402b837d212e14ec7728d351c8a459c0a0809b18224244732514984261c7c02b82fd1c3a3b647e2914906f237f4826824d0e1a3a142568f3b1ada38ac32a8db31ac638cc1948bfd1f5949ce33f871f0cf219cc8bb8e3b0d721b6c939505b9c3a1c7c388928d094a342c32e870d199e36cc6748d6320f24522939c72b1c3a377c8958ed91f8a45247a78dfd209a093438684ad1e7638ac32a8db324e63a7282bd0750e2a084c82b8727217e19fc38f86790ce645dc38483a907421cac2b6928120b614e429f86db22bd415e39390bf1c721c7483a867f0e3e19cc8bb87150426415c29c854120b635bc3888e6924b135be85f87150e263a049498709042641d48bb867f0e3e415c29c905b1a46015c0918d851bbe05cc6b78daaa0af1c4c94990750cfe1c7c02b8715042638ec82b8dc70a1a3d2c8b291fb0e21415e85f90570a7e38e438e90750ce645c43888f3924b145c638483a91af6348c1d090bf20ae14fc83a86db0d7238ec39587150e263a0471c871d0cfe1c7c17e80570cf219cc10991711f8a3d3c1bc8d031e6e4a6c2368e6b187a315c7158ccf1d3a19548239141a28236ca681c71f00ae37b46814e39a0ea19fc38f82fd2526015c33991770e2a084c67a8e39053230bc11f870d0652414470e8f3b19d24522828c72b217e1c54109870920a215b46438d3b07521c9a643c72b0ada19fc38f91770e121a7c82d85390a7e1ae428c8c86a0a319fc38f805705fa45dc14c8fad17fa38e43868cf5047e08f433987270e2642fc82890f71f2a01fc71991b9216238a41bc8f3124261c42828c3a9217e1c543898e8104261c24828853920b6) (q (ReplayFast.packedGroup 6 0x4316387861708323eea920c3a924813a2673f8e890e5615b47458565218a3bf47215241a482353c09183a10e5648740e583670e5241d43878e3b0d923ecc92190830aca185c30a871f1ffa371c39091950d3e34540298e252169490692087151a9e048c1d0872b243a072c1b3836b1c761c84812871f1dae3b1c6c5925720013b5e6a7921d1c5949063908e3b06ce1ca46a783a10e5648740e5836b0a1649047fe8e5b0d9239fc92b8e8b1dae362c38a4d4fa43a1c448fb8720a43b48741d0872aa43b074c390921d1a9e1c5472983670e5241d43878e911cb63d746f287130366122416c8c4703960db41b580bd21ee028c1788edf1b461bc476b8e4322b233645e783289ebb14343904d4f86ce38ec38f90250e41394e1b38e3b1ca61c7c81287209ca7074c515921d13ea24dc1b387291d221b147298c9b234a370438a90a121b234fc4ae90751176311c387848905b21c446cd91131a9e3144493893f12b235ac4e28f6d1f06337c72d81cb170a0db41b58e3b016e02f47ae8ebd006a1c7453d8d930e4244ec8128aa9205625a409190b91fde45f41d089c116ea3ddc6068f6b1e2640548b58bbf178a2f1c0b7926f06b6068a8b5c9f50e2a222458d916b23c23c9c45188a101b2034c82b51e1a3c2079c4e590cd1da646c404e80951f1140ae386872920ea1c3c73986810a160fbc255850108ce40aa89dc36d06ce1ca483a870f0396311c244871105b20e8475e871d1eba394c64d921d0e2a428474886c5234a366c889870d126e396c58d88bb170a38ec390902516ea303489d8e730d02119c65a513b816e00d405e89f5035245ac4b4913aa2d71c5458690c3183a2fc40dc916aa27728ac6e38aa9017a222494091e18e2627348a3809701463e226c9c3670e5241d43878c4709121c4475e8a7b05b202dc01a8f5d145648744fa89371d221b147298c9b234a370438a90a121b234fc4ae88bb1b36444c6a78c51124e24fc4ac8d6b138a3db47c1836b1b2622240e58b8506da38ec6f982f123c246c487b91771a0e1c4c4e592670ada383c7068f6b1ad23c4c4e08ddb1eb248bc3908b59204a39cc55489691e2a26f47c68f871d8244ec6e38d38a277455c5388a8515423e3c38881231636457475d913b1fde066c09f8c17183a0a0c5318a9114d647b454d8a8119f23df454b8d4b249a2c7c7888b1d1e1a33ec7ab83a11a89394e62383670e5241d4387848905b21c446cd870d1d221b1c24584870e42394c3788e2b0cf244248cd846708d634e46e386a30d42048c6db871d0b1232cc6dc83831fd932ce3868f9f1966368461390711995394e71d83670e421c443948e910d8a487438a81cb06d6394c6f991e11ce645dc33c8ccf1b9e33a480f8dc71a71394e1b583670e52072c83a870f243a1c5474886c50e2238ec39090250e3e394c72d848905b2311c1b68329239a0e0c79f8ff9199e1954655871d22623af403b81c31e4a3a9c6008dc31fed3fe6388871505b2311c1b586590e3a44c475e8039039a070c7928ff91be2300460b8d8b1fa53cfe62383670e5241d4387848905b21c4439083831b361c3479f86791d66371c6da8d530e393cfe1b583670e52072c90e87151d221b143888f3f1c761c84812871f199e33a47908eb31b8e142c80f81231b16356a790c711243a1a9c6e78d389e7f1c8479f8db31ffe371c8bb867902463c82729c7211ac60a6438e8e5322ee1a0433c8ccf024633a432a8f531b19394e39091350cb23ffa748d21d0e2a0d9c39490750e1e0b646238a2b03960dac71d8e911b2a37cc30b91770e42394c72a86791ff62f54388914b0246373c66791c719d20ca46c683a11ac6371c8304bd59ff60d9c39490750e1e3a4471d8bd50e3e1c8430b8df3243a1c5416c8c4703960db42868de50e2606cc8ac832906fa471c73f912723562f3c8e051598e42358c14c91591b65452e66f921d13ea38ec1b3872920ea1c3c7488bd50e3e1c84729896906d6365433c914b1a2634fc45d8461114640746288e55234a35c44ae8e09138a3db47c1892706da185c91f8aa90c2a37cc24482d911122c6c6238b850e2224dc6cd893f2226256475a917d24ce27047068f771e2a3dac4de8f131ef23d649178a7522ae40447c88dcf238e0ca41d08b751d2a3ac46068f27053231e487c90cd14f6332c66691b119ba406c7018c769b9f1c541b3872920ea1c3c24482d9188e072c1b6836b1cfe3a2c2b69257224e373c3894ffb9c760d9c39490750e1e3a445ea87211b2a19e48bb846b08ce487438a848905b2122c2438c4703960db41b5869f0d3a1a6c34a86931c563fec73f8e8b0ada449c38990e50e22495c6e7cd8b211e3c9487b50e58e3e37cc16c83670e52439438e82991a32373c1c18f47094e3f2a872ce691972366c3868f47094e39aa7fdc3671c763654390869f1a753f2e7e5871ca38f0db48e383a11d2948761b3872920ea1c3c71d8fb321061c7c390921d1ff6490c33c86c91ca645dc235846108ce185430b856509120b642438c4703960db41b58383074243946e38d830a1a1a7c2b087111c4a3aec6658ce90a4e333a872c7210cf241d438786150c2e37cc2b286c921ca3b6c2b04fb99c5638946654fcb9f963ee41218db91c5d4396390867922ee05ec872869b1c5631546248ef30e1a3f2c7358fb919861c7401d82990486) (ReplayFast.packedGroup 6 0x3e4a6f2c4891bca374c73687149ba71c441078dd322ba02d47f650899f9241d42448d150c321c7c029870d082a397c6e38da30a1a185c90d87510c2a1c4470c8f232112332c862853b0e2a30e4220820f1b420b6c763817302f2415438e87270b1649046338dfd1fde3f1460a8ebaa437014c38687111c32486c3934c459f92186438f86170a1a1c4470c85110a0e368c6e384890e1241d4720820d0ef2083c3869001034233fc20a84ad1cfe3454024804d0a76397c62d85551e4630ec6228fa123d2400c0698451235e30dc90d8726986f11042fd8c370e4d46be795842f08561c4c8d78df49f4318546e386a70d4a355c393921b1b6e1c7473a8fa09f9314343888e191b46371c3848fc90e2a31bc8128fe10e3e45dc692916b983e066a637cfc90e2a14343888e191b46371c6374fc98a1a1c4470c870920ea3f248b584170e22368c6e3848920ea3eec68a9207252200b4386516b9b46371c10f925b22d614ea7e4c50d0e2238646d18dc709121c2483a90251fc23f2438f91771a4a066c65a925b0a763fcc10b8e90996b368c6e3916a98df085483a91f11a2a0e5c0cd516ba4b645ac24491f11fe634546378e8f1fc215648bb8cb498df085410d87150aa631ba67dcbf11de13c366e88fc498273fb46098d309a6f44e475a4ec5927e250449b8ec524cd3e4e7c985151a6d382e68392671c1a3c547858e0a9e2307244d94fc98e523f243d88e8e9a83387409281231a821c328f6ccf10e1939066d18dc71c821de48f14cb583421de438a4d939e56364a714d2411c7638a470b8f279a3e3c9a714d2411c51316e2908c5aa3933efc7e08cad239146c629c8cff1a3e3e5a77dc7111cd248e26a8c7210e0e354477d5057a0ea1c3c16c8f3c9e4f3e5c3865043a08614fa8f0cc9b19424692937cc97193a469267eca7119f940ce8198728a3af475c3944bc79b4637b2695cd091a55318662e8c60978b1ca472d8e8e977f37cc17d8fe0a44f1c44389814509a134f63898715038234f26c0cf0f1b0145e68bc8716a0d741ac3864cbf997e1c828d1d1a30e4137e66fc8716a5234a443884cf18d0233c292bd2570e51336e1ac8cda9f4b3e943864e6d875239b26e4cdc90e213af675e87289a9f353c3934ef19de21c52691cd091a45408e8118726a3bb37cc8ee4c6198c2489a8aacd5d22aa35c25fecfad1cca2ff4664516b9c3a071c29c513b8052027c05c4d219f6e43e46904c4b8a72312c29d4d93886a10dc7f95227a44e42bc3874ebd8ce61b3474b525b882e496a756c04f00a61c3c796871e98430cfc1a28d8a99e345dc33f8d910e3d33fe67f853924b7496c3874d578ce619e46674de393ea1c548508d13138640746288d5d12ba38244df8f771ed63c4c4448d3f1eda3e0c38989cd228e378c6ed8cd11eb2355c933922f1f0e49ac6784d579aaa355c6104bcf99fa29f48508d131a7e270c7b68f83202a1c745e7924f24ce3ab466888a301b2228283cd0790e3d30966128716979f33f4928924f1f163c2c78a8e0d12a2253c0be81711d59350620f8d409cdf39bc4e6509d807637442708feca1ab1ca486a909d199d368e2858720a1ef18a4313872e9c173e2c705914f13e93f2e7358fca9bcb490439350e3a1c6228a7aecf3d0a7130c661887129d23155c8005207a40e34541f7819aa14f0b5c853522d8e3e2aa491650af914642bc4504e53a49e33e292bc6190d0a3f82819c615206541e60299078a2df2c3c700916e9daf03fc04d80b8a4d32f7c91f8d1c9f4b093c0438fa4a1bf0f6486f517398c61c542b286c922e53c3e5dc8c51124e24fc4ac8f0f2142499c934871498e33d647b989f31f1a4284638524f94e629ac544924e9b0337045dc8c51124e24fc4af92451386383c6b589bf1bb63dc4789917d13763e347b98fa31b01335601a8109035a013414d8cd4a16b1c4c116809b1be938963888027028246026a4cdc117723144493893f12be49144e18e0f12b235ac4df8ddb1ee23c4c8be89bb1f1a3dcc917915714e233f45508f8f1eca3dd47c190151f2244e46a488a11c1642147f38a9d20b93ff6115822d22593eae12780871f55399638f82f7053208f47324c1f8ef2068267eca87150a48945354e4180a6390291fce01247e1caa911c7272256488a61bcdb70e3945ce38a9173186e33f460f4e2d805a04940b64fe39a5213ba619cc3318763f8a935c71513ea42849354d49977231446ae895d1c1226fc6ed8f59245e249c49f895922fa26ec7c68f871d8229c45428d131386383c7b58f131eca39447c18a752022455c7c891390896228c6a4526da47e447e5dc8c511aba257470489bf1bb63d649178927127e25648be89bb1f1a3e1c7608a711a26270c7078f6b1e263d947b68f8314ea40448ab8f91223e49448da926c9cdb34241d08e6d0e5547be8f78e2ca18b431481a51f5875234248fa8d7aa1c7438c4504c258a1a309282ecb1b1a013ee688991391f7137e6395872920ea1c3c38a8df90d9215947d98d950c2e118467e905d1ff9420e142828706513e8e7c38fa313ea49a49335243841e362c76351f38e1e18648f9525d9f6e4974895521da45e43ca7cec6791f3943ce33f86811a3a25a487951ffa3fe1ca26ddc71f0c3236ea6a7c78b1f89336e8bb835b19b547fe30c91fea48334249204e439a2a3bf638f86191f75))) (q (q (ReplayFast.packedGroup 6 0x1c847ad870d246a37447504f5ba07241d43958e1d0e221ae435b8e3b24b636ec25690b71c5645ac60f8f5b1cbe40d436e8c8f22053a8681c90750e521c9c70e8db70e3a1c8435c925b1dfa33c48b58cdb0e263a847958ecb1b25348681c848923ea1c9a90dd0391fa21ca490d87209f6f40e439384890752400264cd0390912326480083a90e4d405e7e78aa90e3e43e48ab8a9f1f1e405c7db901d18a2249c49f895922fa26ec7c68f871d8233f46904c99a0ea40e47e78e7f1fa21ca464c8b750e4e31a471d925b091240c48f98aa90e3e0b6c5c291bb1c861c7453d85fb215e2c6c80e83a923ea0e847368c51145637b439089690e56303438a89f50a1a4a34768856d214224dc8c98713139a344c6ae89b3210234fc4ae89c3124e39447048e0f127e3e0c4df8f6b12b2376c789917d1eb240544dd922f1f1a455c7c38f911d8233f45508f8f216e3abc7a28d21a45a348482f8d3724cd3abe1a381271bba45ac1268281247e3aba7a2c7270e263a0c911811d037a3d147f750b78e4e1c4c1ad835d216e488c08e81bd24c23d161bf8d329c8741d481c8e431fa21ca464c8e3b24b6122481891f30e3e0b6c8dd835b06ba1c8439383a9074247dc39587110ada0d2c3898f452059390e39090391c861c9c24483a923ed390e83a90391fa21ca464c8b750e4e31a471d925b091240c48f98aa90e3e0b6c5c291bb0e2224dc8c9834b13663d941d491f5074239b451589690e56303438a89f50ada428438989cd1a263b648408e51138637047c18e0f12ba3dac7048f13137e376c7ac922f22ae29d48088f911636390c63185fb18e6417c53e803914ca44cc53790f91ecd390e7e7903920ea26cc4b490a11a26270c7078f6b1e263d947288f831b82257470489bf1bb63d649178a752022496c8f9871f215e40746288927127e25648be89bb1f1a3e1c7608e431e4614fc01c928e9c8739948b5923f245a462a64cd0391fa21ca490d8720a06340e4393848920620ea480050318e1a40c438e8ed10e413bf683a90391a2a014c77e4c1f9a2a307a768d0390e4e12247688e6d0e293b4683a903909123b448fb8711024a37b45e387271fa21ca48dd925b246a0d041a38d8b193206847208e42993340e439384891da247dc8dd92351ba2336c389856d07421caa765cc951d2d336e81c91770e2204940168d310742372485b872b19b61c7c3788eca9da30ea43935031a0721c8438687272376122481891f7243140c61d48726983f387460f90309fa30e94393503f87a240fc22051bba072371c11d8dec9bd337a48dd8fd1016d3eee83a8fbb206214e2622d039188e0b6479e4ce7a482075292bcdf322ee0e6c7f04fa985b21c9a7abd0391eae3ea43888715041e085439486b71c3234c468492570e3e339c78c8d1f083e384c3868bd7a46a2f5c8954ce79f9e40e47d48715042a1ca410786b71a12495c554871f0e22339c7ab8c450e2e38646988e8313961c4c76889b3170a28ac53d8daf126e325c64c90a113ea329479d84b91fc23654884870d12d22c6c30a80530e420e843c590f51f921cac4449277191a3e9491a8c47161e2dd4871912b016e39246068d4700ea2fcc7c44fa9a0723d5c38e871119ce1c547d48be31c32304c7f687211b1633346e88bd721b612e47638d090e3e0e9479650db992e326c86d871f1d8e3d24733870d1f9a014c8d48ff0a1b7160433d8fcc9f531adc1d2872897c71c4469891810682462a6fbd03918c631946fb4f578e3a1c9c1d28f56a2a3371c0d58d390ada0e843954f578e221ca4016870d1aa61c8278ccf190e513f3e83a88baa07341d4387505d9f1e4172676cf811a7e270c7078e511ed63e0c7898e09202a26fc6ed8ced207141d683a8fce9dff3bfc3885075a0ea0e9c3944c07807242546034cc98e2e368c69d50cb9b724722603d055180e432a620d0c3188233227bdcf7b1ead41ce3819072a0eb1c9c83a83a90e2d40e638f8aa7207240dc7608f871f1a26ec8be90a112b136666cc8d6aa0c7418c3905143a2861c9a7ffcfff1d3a37448a84bc7978e1c5a8e8d1d117c5469e7048d6b12d2469c4ac4e5396b21c8464f90a31c3e394a71bc71f1c6e3ea414a90da988b0ea43935163a2c6066a90dc7270e12486c1d48dec9f931c2490d8ded07521c9a90dc7270912486c7368714a437486c7e486190e3e185428687111c32368c6e384890e1231148c487131ea241bc1a583470e3a490c6c58e75034a0684205820d06b642dc29d900119ea316c73f90dca3131c4470c918906820d2c1a3871d24863bbc73a51898e2238647f791891b6e1c728c4c2db1cea3bbc920820f1f8a3b1c0cd8c152311311690d8fc90c2e185428687111c32371c2448709188a1c4c75091e51fda00ec2209235210d479628687111b46371c1a083471b16069410691e507421caa622d21b1f92186438f850d0e2238646d18dc709121c247a8906f068e490c6c581a50342496c106835b216e14ec8008cf518b639fc05885431be941be90d8fc90c321c7c28687111c32368c6e3906f24c2311290dcfc90c321c7c28687111c32141c6d18dc709121c243a880530e1a105490d908918c630dc7958c81085e31ec2158c7f0e261c9c6db871d1bca33fc29d8c4b1aa6371469e852b2042489c1d0872b1c563a743628f3b0caa3f6a6e2cdc51cf6) (ReplayFast.packedGroup 6 0x49048fa82d9038a02da920d241005a1c3401c871d23ea0ea41d283a124161ca4390872b1b4636ec5ec8d4f075247d49058da30246403c016870d0e4200e438e83a50e5236ec28683a10e562f647f78e8b1a123ffc7cd8f4f03b21c4c7f284cf1bce150472b8f3aa01f47d41d48dc7241734241d0920b1a7147d60918ce71a1247d4055900f232245440a88df4a3eb47d4623902aa01f048c6f383a50e42409438f8cd507421cac3948d0919ce021438683a905b200e401380ab01661c746a98df9201e35d49408d230e2637d4893813d1e4a0bc484781771d520ca484880d11fad403e0918de7074a1c84812871f1a12339c80782f1177e3c943538ce2a01f048c6738de7074a1c84812871f19aa009c1d48d0907420214386872900721c746a98df91b463b1c0bb816f1d5202cc05582d90652358c8488ce31e4a03447eb81f9201e09f413f819a99c7048c67392411bce0e9439090250e3e335401383a91a120e84042870d0e5200e438e8d531bf2368c763817702de3aa4286817902e644ac7f780b301561cac72b8d1f05b2338c68a90c7232a420c6ee8d8b182e30547ea50c78e421c343948d5320663f8489a8ff5095a431c6654d1582461c8428683a92482379c68483a50742339c042870d0e5200e438e8d531bf2409438f8da31d8e05e40b9912b1fde345485591629d533aa47928311062a1cb2815c1231bce0e9439090250e3e0e843958d091fa2339c045807707520b648fa902b21761c7489882991e4a0bc48538f1f1d1234ec94290bca177048c67391f520561c846f38d09074a0e843958e570e52021438683a905b2354c6fc90bb1fda4a3c0b6850d1cd219747f150bb85b234247e880b90246379c1d28721204a1c7c66a872919ce022c6e3919122a206a46ba91270e263c9476b90bb013e0bc48478183030205dc945502b9bce0e9439090250e3e0e8439587291a120214386812307520d2c1a0834706fe1c746a9902b1bf2490c8c8915102a640ea6fcc72b0e521c546fc90ef1db73fd476d502b86961c743948da32056435a8facde7074a1c84812871f0e52342409183a923ea47dc8f78e6d1fda304c38a8347248542e61a5871d1b761c825ecc1231b8e3b1c5ec912b2172306c9258c909cb7371c11d8d7a9b1f363c72d8728a46f1c5c6d18d7a9bcf379c1d487269bcf1c846848de70e2e47dc91b4fcf9f9e382c81c4d419a8240e270bce1720713d767ae9038978f2f1c81c4ec59f9e3b12714ce292071438e8719038979f3f3c5e74de39f9e378a83ad075186536ee6dd9038a3e741d48f9526da0723f3c9364d499f9e352481c51ffa3fe40e26c0d0391f9e36027d1d0391f9e3e8a787d0391f9e3c3a8b9d1732071447e81c8fcf223d42be8579038a06740cc81c4f2d9e5a40e2933cfcf24cd35567e78d5498a33f3c6284bf39f9e2fca93fcfcf24fd442688490389a23344481c4dcd9b9a40e27b7cfcf1edd3b5683a8ed4980b3f3c6025221a44240e28fed1fd207135867e78d60a2f345e481c510ba21640e291bd237207137be6f79038a36b46d481c4fff883e40e28c7d18f207144de89b9038a29f453c81c509fa13e40e2842cfcf210938167e78e049e133f3c7844f5f9f9e3d7a76ecedd2071386670c90389e7b3cf481c4f299e5240e2738ce712071313670b90389c2b385481c4ded9bda40e27f9d0751fe53fd630b9038a12b185481c4c818c3240e281fc3ef2071397e23590389e47119c81c50f7891640e285bc487207147c620f903898b3112c81c51bb889a40e264cc45f2071348622790389f6f118481c4f5ba072049420f870ca327009c5d780b8a4370ea43934fd1a07212243908fd123ee0ea43934fd1a0ea40e43888fd10e52486c393872124b6464c7ad853f05b23edc7378c5b13663d9449b8d2112d22dd435c8e3b1cfe32645c291bb09120ea41d08e6d145637b43958c0d0e2a27d462c85110ada15cc8508e510e26344c7c1908113863704707895d1ed6382478989bf1bb63d649178a75202247c436e86150c321b7c58d871f216e43dc68a80531e46397c386903f19021c7401c8db70696425470390e3202d3206386872b07ba39ac2208c2b191e32047fa50f7a07225a48508d131386383c7b58f131eca39447c18713210237044ae8e09137e376c7ac922f14ea4044395872705b21c848b5811d024a049c8b3870d202e40fc45188a1215e438c22890f71cca1cbc626871d0b9a3ffa8f8d03920ea3edc90d87270e421c4492d91931eb614fc1d0872b0ada1c4c2448e6d0e2a348473f8c99237647c468a8c3b1ba20d2c1bf871d1c8a34d43b1814f088245ac1ee8cdb0e1930ee83a90391fa21ca490d86b90e4e1c84388925b23263d6c29f83a10e5612247f98c3b20be47c46148d15075228ac73689f51f6e39bc4d98d2112d21c548508d131386383c7b58f13126e15b438990811b82257470489bf1bb63d6491791571eca39447c18a7520223e442b98ded0a2231645c28b75181a0b6471d8e7f237648d476c870d23e61c7c55490b722d6462c87c8a9f1f1e2c6c80b901921c62c7c7328d4b0e3a29ec7be8ef721c13d6e81c8e1d0e221c846908fd10e52486c3938fb71cfe32648dd925b091236dc38e83a11cda1cac38a856d0e263d6c22083dd213a1c3477e8cdb22d53d6e3948727074238746db871d05b2)) (q (ReplayFast.packedGroup 6 0x495e78c87151b1e083c1068c4b0e4245dc7d487291fc2320438f9257179a365438992810e5647347258f9d197e32a46674d958e4e36541d0872a9b2b3c6438a8d8f041a083c69c8c4b032e064c39491771fc2320438f87211b2a395c3788eb31d8644949304d8f9b361c8480a91771b2a363c8a28fa90e523f84640871f06b60d7458d92571e3225a45c2872716ea47d44d985390a76316c7638bcd075228ac7558d391af61c4c73f916f1f6e42a445191670e2224d49158de3239a3032755d28107421caa763ce1d0e4e366c3909177228a1ca47f08c810e3e1d441ae8f190e2a371c2868ec71d56362c3868ce91e76395c82050159fa2486c38b4bcf9b8245d49178f0f22fa26ec7c68f871d8229c48508d131386383c7b58f1322ae29f46068d4920be2f3a808d011202a48945394f199e3245148fa8726992f325c7294f199e32486c38b4f198e4e1ca478c87210a1a35d278ccf190e22311429d872107421ca439586c91f66365433c8eda9e3339b43934d9ba4361c5c394872723ea48dc6cd868709723f847918f189b371c5c39391f51b361c346d192371b9a1c7c39487210d0239cc7918c4b24e20e8439550f5a1ea451c38951a9a35245a2693c71d0696349a656cdc71a461c5a7b4cdd10cba3da25e3c7270e2e48dc6238da3178e32b48fa82d9095e328c29f8d1f188a3f046dc80b699471c5c8fa84af074a1ca491b82d9188e332473f8da3178e32b46518bf51eba46c488d4bf585b2392462d8dd11c7614bc6a78d7517ea1c8438a865d0d021c747b48f970e3e021c6408ed51ce234ac7784ca38e2e47d491b8c470e1a385c1d287290d72328c71d870d23e240fc25782d91b4637449498d4f0e563d3c39086570d02140462990d51aa238ac6f98c810dba358c194871f1d3a3a4c7e54cad9ba2137426d84d509b232b43938bc30e5234241d0872b07521e2c38b8ded1af61c848fa8bcd2472196c340871d1c52353c7a78f27189e496486a8e2b0d8a320484a8e5f1d3a1c7c7b491bf18db37cc2978d511ac60ca43158c6c9e4f3854793853e97870e94393513ba2761c82875d0eb0e2145d65dc8c51124e3c3c49f895f18e235ac8ba4dcb9fa249dc62382d9017144ee393913b07421caa905cb75241544ee8fa89b31eca308489d8a7b0e0e414c7e883a511121ca46e582d9177231445e18c4716363d2c04f8bad175e2ec45d587131396247453180b70ada45544938d1f1b2e1c4449b918107523c3c49f925d14564a04664895f16b243646e38dff12d235ac4e18be31c3204946a08c0b22fa26fc70786b90e1a350c4fa85191376376c7ba8f6b2172341c7e7905f1f1a3d647c18f1321f23f646778f87245e404c7bf915714de494467e8fe7153e33e45ba8a9b1a9a35cc8e84f4ba2761c7405c8e49004e3d2a5e1c7071fa20b645e18bbd17762f0472d83a923ee400493b87111cfe1c4c0138ef5028243446988df518b6302a949d2930e4d30861d28b84a04b2c3c1878b0ca0bf380482f872a9fb3027c5d789cb123a3f626e5c86f014221c28c9cc4721160e9490c872923e61c32868c7111a3e3d6c86880ba9c4b311c16b80b6a27734243938fd100520b7489d871107520d2c6358e2523262ebc3898c47211602ec93b8db71a3e1cac6e59292a2771c842868fd1179a0ea469c913b0e2615b41d0872aa2770b7489d4c6b98d61c4276ec7290cfe3b728c3c4f309ee333a8f1c12523c549167878dc117723144493893f12be35ac4df8ddb18e248bc8be89bb1f1a3e8c7608a71248a270c7078f711e26455c7b28f751f0629d48088f910e2a27d493590a11a92461a792c9cd0a8a272a73bc02d1ced3bee69881e70171463e7f3924ca30b1a9c352850d1b8e37fc8c28db91f3d339e9338e0ca417394c6a64d9b896e47c429c4f058d6e1c9c1d28728a4e349c47158ec31ed135de1d287269ed31c74120802f05320b5c71750cb9a120e841d48d951cc61cac3788d3a9fb33c2c9338fd89937328464f8c9b23ea312c87f8d1f188a14f486580b6a49b2a5c9268f69163e359467c8d4d1a8a35dc7008f049aff14742569042a3eb0e9439491f50e2235fc623810b184a1c826bfc3a91afe379c6cd82d9074a1ca439087091fa202dc6dc91f50e2214341d0920b0e56339c72b8e1d025a49648c7870c9aff0e94394872123ea1c44286820f1aea1c526cdc3a50e5247d43888d9b0e42143410782170e2a35fc1d0872a9b37366c042870d074a47d438882d91a120ea41d087210e5614346cb8edf0aca482c5e68d230e261c548938efb1bce463c792871d204a395c847871f24b230840b98179212636e48978ccd19b2305c81d4d9b810a1c348fa84b10e2132c665880b89d733ae46a751f5875247d4107821f1a12366c01c8721005a1c3438e83a10e52379c6a98df89b3747d41078715229e4074628821f0e5234247e8888913e62e141d48a2b02460b641d08e6d1aea1c845ac872b188e42dc87b8dc71b46141c28686c91b3602e405b8b1b12d224dc7f68db723fe01dc0458f111aba49741a38a7b16ea430c7b28f8112ba42944e18e0917e649fc7b689bf1e4a1c4c4e58f831eee376c7b58f591e2648bc80a8d1d1d823e1c7c689bb22fa256449f89271aaa4784937920d19a2355c8848ee6a3eb47d41d48d092482311c8008e8b07421caa920cd091fa2) (ReplayFast.packedGroup 6 0x316c6258a2b13ea25a48508d131a7e26cc4e18f6d1f0644ec4448b851c56395c8d28f3b2182428c809920f1fb63d3c35f8e4716ea1c4c4e68ed3228e04f460e83a11b023032907d21b0e2e1c9c8fa91f10a72366c70c8f190e2a363c8b587211d5a1c3425e8e5721823cec6268db70e3a307c3948595241e3fd42c38f290b463c0a907d21b0e2e1c9c8fa91f10a72366c70c8f190e2a363c8b587211d5a1c3425e8e57234a2d64796871f192a40546268db714f624dc5548b1b0a7626cc515888912d22e1487a8ccb215e44e428c8f09139a49141d08b75241d4a3e8f88d9b24361c5c39391f51c323c6438a8d8f22d61c84796871f192a4054756870d189a36dc53d871d126e14e425e804919aa2aa460f8729163614ec62589b3227628ac44490a113ea25a45c2928f1fde36e41d0872b1c56395c8d28f3b0caa428c8608f291fea43d46028fdb0b2a332c85791390a323c244e6924516ea3032602c72b0d7e1af45ba8713215e303409e8c1d18093ca638e921b0e2e1c9c8fa85391d5a1c3472b8f3b0caa312c25e8e2b1e5a1c7c64a853b1d1e3f848648f2920ea30fc87b8c2b1fb61bbc35e8d3919961a9c2c38f9ea18343040a287129857195438685951996161c6d08f031856168482485071b65325639490951d1e325486451f18e4e486c38b8d9b1c320b646c78f190e2a3cf48f8908b0e1a45ac756872099031c9c90d87171b36386416c8d8f1e321c5439487211902488479e8c45211630948ae8fec9903366c3938c810e3e1c8480a921b0e2e47d470c82d91b1e3c6438a87290a72312c29d8c5b1c3e014c6c88e41005a349c0ce8ddf195a422c1d080b7219605cc39580750cf2355c71592810caa449c8b38db321da358c83c4e1fa4361c5c39391f51896366c640871f0e4214e438684bd1c3e313449b853b18b6405466a8aa91c3228ac78c89f512d21c548508d131a7e26cc4e18f6d1f0644ec6c78889170a1ca458d8b5920aa068c0ce8dc7195a396c0d480491a720e848cc908f183a39bc3958d45178a4a1c70790331cae4a047db8d571ed644548d2871311463c4c7878dc119a240448be917524ce26ec917926b1f1a455c7c38ec119fa29c49288aa11e4633e47c7912d1ef5415658d921b0e2e1c9c8fa8c4b1b36320438f87210a721c3425e8c4d126e14ec80a8cd514563c644fa89690e2a42846898d3f1366270c7b68f83227622245c2816f02ee307482a8dc71a720e84737872b1a8a383c72b92811ed6469466787131e2637048a390111e1e45d48be922f13763e347c38ec119fa3c8c7838b7518193c8e16c8f23241541566cd8f190e2a05e43938173202a320438f8cd524361c5c89d817702de307458d91f50e1a313449b8539097a14ec62d8c4b0e422aa470c8a2b13ea25a48508d131a7e26cc4e18f6d1f060b646c788890e5245ac82a871d14f6335c5e28fe1197643247dd8d57234a311c8518dc10742404c4ae8e131c1226fc7bb8f6b1e2629cc5448f911aca3d649178a6f150a2a847c79019163e352c7be8a9b152244b4141827f01a60ca45e88ef09acb376c7bc89cb1376451c787917c99af29ec38e921b0e2e44ec6cd8f190e2a05dc0b78c1d16361c9c8fa870d189a24dc29c84bd18962aa438f8a2b13ea25a48508d131a7e26cc4e18f6d1f0640544448729212a3fd487a8bb918a235744ae8e09137e3ddc7b58f1320220e843958e57234a333c78790a322fa29cc4dd8a891ef23e447ac922f14de2a145508f8f19ae44b454d8f7d1a962c7c6b28e1299af29ec38e921b0e2e1c9c8fa85390e1a12f4625872b1cae333c8518a2b1e3227d44d98d9b12d21c548508c4d126e40544448729212a3fd487a8bb918a235744ae8e09137e4694787917d13763de47ac922f14de2a146a28d131a7e270c7b68f831eee3dac78990110a762e1466b920b1a72400428885071f6e228c7b78e12a41729ec38e8e6f1f1a3e1c760920a9c272e145ba8c0c99033cb43904f2380723b5a723c713013608b47234d8fa436363c8f8870d22ee3f847918d1f0e52320438f835b0e421c5c8fb87111cb638649108e130e4e2f5c6984d8f9b361ca48bb8fe119021c7c1ad835d15523fd484a90f516b21c8480a88891e321c544b48b851b1e064c107820d032e26cc38b8a2b227614ec6258c5b0e4e2dd492b850d0e2224dc66a8daf1b6e3d5c70f8fa90e264984741918f20020dfc84d518f93ea1c548508d1313862ee46288d5d12ba3824787917d13823ddc7b58f1313763de47ac922f22ae27347c68f871d8233f45508f8f14e21c4c69f8f6d1f0640447c88b1b1f6e228c668926724d63f9c54e8f7d231e3ff41bf8d329f53366c78c87151b1e083451589f512d242846898d3f041e26cc4e18f6d1f064054444872922ee3f847fa909521ea2ee462887210e2e495c28689371aba25747048c810e3e0d6c1ae87111b5e3c3c8be89c11eee3dac789901113763de47ac922f22ae3e440c98727032e36dc53d871d0a0e144429d8fa915522c6c28c8ccb20be46845378a8515423e3c8ee9019249e2c7c7608d4b1f0e3df47c68a9b139639bc86690011d0e42dc7db88a31edd47763908f190e2a363c107820d0e2e312c39491771fc2320438f835b0e4e495c2868193032e36dc7ab8e1f0e3a2dd47d48b59170a303467c8d4d1dc249dc72b91dd2269)))) (q (q (ReplayFast.packedGroup 6 0x3d947288f8320223e448be89bb1f1a3e1c7608cfd222e2a6c63191391ae642bc8428cf3150634025f8cbf117de3bc278fcdd105b200e485382990172025c0ed81e518d619747038f1f19f53cbe16b90a706521c7c6b1867f1e5d486e90d83a50e4d469e390904f1e6a38aa7d3cfa70e41394e38e8a7b1ca5339e78a8cd119cd344639383a51a121c846888a2b234e27d46c789690e2a428468987270e2e47d44d989c318c240746288fd11112451c6688d551a0a3fd44af8d99137e3ddc7b58f1312b245f44dd8f791eb248bc8ab8d3f1eda3e0c808872924361adc71d8b75212a2e148ff8aa918ca317482f8ebd05b2469493383a10e561b1c74b917723a62c6c6458edf0ada15c44e68f8d1f0e3b045388ce5126a49ac9288c0c99cb455c67e8aa114e22c6c87b90b7188e3e445ba872715521c7c6328c5d20be33946228c0d206e2a4c5488c930b724324918834b007239945e48d4e99171cac8ab8a2b13ea1c548508d131a7e1c9c38b91f51366270c7b68f8320222dd46328c5d20be24dc7068c0d1e2a357c7c38ec114e240dc9288a9324d6322c4e692810d3e3a6a8e9c729212a486c3938d110e2e3f446c791a70e2a0e84395888918c2451c66886b71d7a46949338a2b13ea25a48508d131a7e47d44d989c31eda3e0c80e8c511aaa34147fa895f1b3226fc7bb8f6b1e2640444ac917d13763de47ac922f22ae3e445ba8b8518ca317482f91f724ee24dc4e68c0d1f1a3e8c9358ec11fce33f45508b1b23a534461d48726a34f1c9c8d383a90e2d469e68483a10e56469c623810b1859469e3948d0924361adc84a8c6518ba47fc7e883a10e423af48d28b8516ea303458d8d8f12d2318480e8c51228e22246688d551a0a3e047fa895f234e27147968f65137e3ddc7ba872b0aca0b6468886d11552417c67283a91aea39b49428a2b0d3e1c4449b8f831c623a5479e8e771aca322c3868f71152635fc78990112029363e3938d8f21e1359e6b39106a1e30e9439490950e5234248788e969b1f0e9439486c707421caa8ffd1ff074a1c9a80ad1a5199e360435f89cca3ff1ca439383a10e561b1c8ff87209c2f1ca43848edc9feb24fc4a089352102499a796cde713652f767c18e0f17ba404292dcd1f24b602da90dc72724360e84395521ba4361c7c7968720a437486c38b872723ea3fd43888e170e1a014c80a82d91b1e1ca43908f2d184a14346cb8c4719361c4c7248097014643b468c871d219619e471591591c7e2fdc1944ff58e4e2e147fa921b14563c644fa87170e4e47d48f8853b1c32371c69c8e6f1366366c4b4871521420e8439592810e26420480a8889228e2ee4628892719c22e146c78c810a72312c62d8b1b195a1c8479690331cae391c63190af19a2499c4a0895922fa26ec7c68f871d82449c38f8cdd21da30f416c90b51ae2257470489bf1bb63d649178d131a7e270c7b68f831c1e3dac78990110ae2396c85b8191035206b489d8f0724d22c34587916f183a3a1c191862d17fa3a3c6698bb70e1a1c7472f91a921be3682723c1a9227606b438f871505b242d489689f52142344c69f91f51366270c7b68f831c1e3dac78990110e2642048a38aa907421cac39088891996417c7fa8e471e9e360449b8e17224a43fc26b8d0b0e1a3f6c2ca8d26a16b1c4c85a81511dad391e3899081228e06a40d68d331c8e055489689371b013fd61d08b751819338690d8a2b1e3227d46cd89690e2a428468987170e4e47d44d989c323e214ec70c8dc71a7239bc7078f6b1e260e8439592810e26420480a8889228e2ee46288d7112ba38244df8ddb1eb248bc4938d3f1eda3e0c8088c5b195a449c3908f2d1a8a06a40d687291636312c89d8b8519c23fd48da8e8f1fc233448b786791aae499c4a0895922fa26ec7c68f871d8233f47918f0716ea303270cc7291b363c6438a8d8f24361c5c39391f523e22c6c29d8c5b189614e480a8e19145627d44b490a11a2634fc4d989c31eda3e0c4448b8522d6307c3908f2d1d5a1c7c3868c4d097a24dc6db871d14f632549478dd1218224746988dc11b72257470489bf1eee35947b58f591e2648bc80891571f22404c7158e571e76428c5378a851542483c1bf8b75181a461469991370a3249dc94086bf18a242dc87b8927127e25648be89bb1856332c88b85951d823f6c7c38f251f1946165c28727241e2dd46069013218224748f88d9b24361c5c8fa8e191e321c546c7916b0e423cb438f8c95202a3ab43868c4d1b6e29ec49b8aa9163614ec64089b3145622244b481f51142461462f91390a3243d478489cd2489461690d87170e4e47d473f9001216e1c8469185070a22320478c871503ea22845c2920f16ea3034860891d23e2366c70c8d8f22d63cb438f8c95202a3ab43868c4d1b6e29ec38e8937163626cc5158889214227d44b4918521ea417c7b75185a4361c5c39391f51cfe400485b87211a4614448f885391b36386478c87151b1e45ac756870d2026395c79d8c4b097a38ac62690c11a6236e4796871f192a36dc38e8c1f0e5230ae7fa85871fc243246159184a41f0e8439350138e4e0e8439550c18e4e43041d0872aa1831c9c94783471ba2405490d871723ea366c70c8f190e2a363c8b587211d5a1c346268db714f61c7449b91f10a7212f4796871f009233545548b1b0a76) (q (ReplayFast.packedGroup 6 0x3ccc6da8d111ba23f4438e82d7243638ec286872723f247d41d28d7b07423f143958f4f18ea137426d84d51e4e4964627868b0ce61b1470b8e971d3a1c7c72f8f6918d931d67e8871d05ae247c63a8bc7017131d66dc8039005e31d47de4bc79fa23ccc6da80971ba2486c71d871d05ae1c9c28691f5231a27346ba871521421ae44fa8c2116ea0e84606872b23f22f1c4b491431f8a348c69d8d7b14560e9481191471b8e3cb44448e2524b649b476781db03ca025c38a90a113ea451c38e82d7163622248618f95223e2fc449a910102da429c093918b23fa362c1c79198a4db2c6c29f8e1509be1c3449a808724d936d66e8871d0e2636d4286918d0e4d36d66e38db524313cce38e921b1e6614348e68de724331c4c38880391b8e486c71d8f050d721c9c1a5921920ae0e846a78fed1c361c3485f872b1e9e387409392151c5615b46188dbd1b6249d28e6c71d1fa21c4401c82d7243638ec05c872718d60d2c0f28d4e9e671c7479991cd0e4e2f9e7e882d721f60e8405b80b924b61cac5f380a3012e348c6ba8f9517f643b438a8bf91de21c7c74081d7209e342c63551cd8e4e1c4c8c6c3a907424632799c71d1e660b5c8e6872b1a3e2f7c389856d0e4e0ea469d4d1f9aea1c9a5efcfd10e3a0b5c79991cd0e562f7c87d80b71a3e32b490d87271e0a348c71d8d4f06960d1438890eb1c56413c7598d2f0ce6346438690ad1c2a316c6d34cada3ea1c9a5efc71d1a4643ec7e88bdf06fe1c9a5efc71d05ae02e40ed809717be0ca26e3d21b1c763f446e3823b195a396c8458d3b16361c9c61082d9074a0e845ba87290e5630346ba856d0e26273468891471e3e359c622908120d602e40518097196205846a781db1dae1c748808f2f06462f7e5f88bdf1bd13b5e7e887270476371c1d0872b21160b6458d8c2116ea30341d287291aea34ec2b689cd0e2634448a38f1f1ace396c622908120d602e490d8e3b196205846a781db012e028c76b80b7035206b438a8cad22763a7c38f90ed24021c347438053010e346c5f883291cc2424471b817701ae003c80652018476371c7e88d3b0e4e0e84395856d0e2647d484582d9163630845ba8c0d074a1ca46ba89cd1a22451c78f8d671cb63114840906b0172025c0518e9f0e3e43b490d8e3b196205846a78f4f1dae06a40d685711e0a43dc85b913b1c2a12c41f084ef189e38ac8d68db30db6355c2e68e9d098e48048674cb18476371c7e8872705b234ec1d0872b0ada1c4c58d8c2116ea30341d287291aea273468891471e3e359c72d8c45210241ac76b908b017206a43b981ad13ea1c545158cad243638ec49b8cb106960d041a3815306fe1c7453d8d8b1a663a040de912b1a1e1c7c90d8f2d21423f444449147177231448408d7112ba3c3c6b589bf1bb63d64917809701463d947288f8321b2270c7078f6b1e26404468886b9227644b487691531d0e014c1c78c7d06b6402c812869721e630d47d651538e1a33cc25b8968996332c46a7506b835206b438a90a113ea0e94394921b0d7208ec5158dc71e5a3f44444913b02be00ec0168039126e1c3438e8a7b1e1e36ec74f906b155225a49228cf324ce44b48a98cd09acf3c7c11d8dc71a761c9c1d0872b0ada1c4c90d8f05074a1ca47e882d921161c446b38db91f7e3cd48d38fc320da32e4258871f1d6634bc6b1870d0db6355c7248053196e028c04b90ed065238fc7804d67847628ac90d8f2d1eca371c69d872707421cac2b689cd074a1ca46ba89f51ca23e0c38a90a11fa2222438991471772314449a8d5d21b2270c7078f6b1e2640443888f1f23ea3c146108b75181a0b6458d908b195a02e405b925b0146025c8758e2b1ace36cc8278eb312d2358c38f8aa90ce643b48d283291e1e45d48be922f13763e347c38ec11882021c38690ad1c2a3bfc6948e0706fe34d278fcfd10476371c69d872707421cac2b68713228e0e943948d750e2a42844e689f524361ae46108b75181a0b6458d8a2b21163cb471d88891ba2353c78f8711126a19745e3871d12d23f0405c809703ca24749368ecf97be381c6f4871f1ac63b7433f86f11d9d3f0678f87110cba1c7411d8dc70e4e0e8439591f5243638ec6e88d4f1e9e34ec2b687131a223c141d2872905b2422c72d8db9005e1c3470a84b11f824724627868b0ce61b1474b8e9d1cbe31b278fd21b1c7608ec6e38d3b0e4e0e84395856d0e263f446e890231a9e451c1d287291aea1c5485089f50ae230845ba8c0d05b22c6c72d90f7216e28ac8458cad1e5a22243b98c4521023c7c18f8b0d22021c7453d865d126e32c401d802d0e1a41ac6dd896905ee46d47b75101a20200e45f38bfb01723e540ed8bf91de13c7e11d8dc70e4e0e84395921b1c7637446a78d3b0ada1c4c1d287291aea3f4416c908b195a3c7c38f8edd0cfe1bc47318e990e3a358c8808039065238bc05c8be9012e076c5f84f1f8476371c69d872707421cac2b687132102396c62281a90ee606b490d8e3b1ba2353c7e891471a220e943948d750e2a42844e689f50d723c146108b75181a0b6458d8a2b211632b4796888922763c7c38e8a7b0caa197449b8f0f196200ec016870d20d625a4679912d216a3a042568d57235941ae340906a99e72ee46288d7121b2270c7078f6b1e2625746b589bf1bb63d649179157153e) (ReplayFast.packedGroup 6 0xea4515872b1aea3b7c49b921b1e5a3f448c68713210227348a38889199225a46e09175245e3e044e18e0f17723144493893f12be38244df8ddb1ee23c4c8ab8f651c223e0c8088f0f22fa26ec7c68fa31d8229c46168c4518422dd460683a50e521ae458d91131afe12b4683904324ce148c935905f24a135d63938c2d1fa21cac8c68c45075228ac6108b75181a3ccc90d83a50e521ae416c8c471636371c7968f65111215dc6ba856d0e2a27d438989cd214234448a390811ca22ee47c18c511ae2249c86c895d1386383c7b58f13202246b466f837f1c5a1c3488984ad1a0e410c7fa852318ae25646cc905f199639ac4df91a1193240fc6ed88a312d23d647af917d245e3c544dd915714de3c2c7c68f8b1f0e3612716ce4903ca38b266fd1ad19be1c9c1d48a2b24363cb47b28e3b1fa20b641d287290e5630b42bb8d7513ea15b44e68e511f061c54850918d0e2642044449147177231446b890d91386383c7b58f13202239fc8fa8c4518422dd46068f330d722c6c6e38f0d1a9e3a7c1a0834b068e44ac5548a7b1b160d6c87c8d351d0e478c178826d1ec63a3269ac71321022ee46288d7112ba249c4e6870d222612b469a8d07208624dc7fa92670a46417c77c51ad9fa21c9c395918d0ada1c4c84091471a22486c71d83a50e5230b42bb8d750e2a42844e689f51cfe0ea45158c2116ea303479991f50d723c1458d8dc71e5a22248d691770d02355c4b48ce91b66353c1a5834714f6362c8f1870d1a6a24dc7878cf321f249e269ac15b1a6a38526d9c727075228ac90d8f2d1eca38ec7e882d9074a1ca43958c2d0aee35d44fa856d139a39447c187152142463438990811112451c5dc8c511ae243644e18e0f1ed63c4c808895d1e663c148d6868112d238244df8ddb1eb248bc8ab8f911c56355c32a8db31ac6428c674867f15521b6c8bb905318422dd46068b590d72311c58d8dc71e9e0dfc1bc8e9d19aa2c341948be705ee29ec8da8d6099ab3d947288f83214242044449147177231446b890d91386383c7b58f13202225744b48e09137e376c7ac922f22ae3e44537892719aa411c315830f063a42bc73b8cd122723fd47af89591ad23c544dd8d5f1e163e1c7c58ec11fce33bc67e8eaf153a2a846b98f7d1a02493453d90f91da643ec813518da31a1c9a799c727074a3ccc3944c2d8e4e0ea461687131fa244dc628915513961c9c8fa921b074a1ca435c8f0505b230845ba8b1b1e5a3d9471d8889145640046bd91f7246e49dc8f3856b0ad21444388893712d21cac770871513ea2d647368f331f0238046a690a11ca24a4c82b9219138625747c1834714f6383c704920d1e9a3dac4df892719f23c4c6ed893f20223d644ac922f22fa455c4dd8f8d1f0e3b045388cfd249e49448d08ef724d642bc9338cd121ea42546908ff2985b1c9c90d83a50e521ae47e882d918422dd458d8dc71e5a3d944448d11228e0e845dc872b18a20ea4515900123ee48dc61692770e2224dc4b489f5139a42046ae8e6d1e6630347c08e511e1e45d482b89c31f0645f49178e0f13763dac7c68f131f0e40448ab8ec11f2229c467e8aa1244636dc53d911718c642bc668926724d64944586902522de3ba470b8aa92489488e7968f651ca23e0c80890811c760494093811d0e1a488c8f9922d202e2c34587862b215d301e6038710a31b0e9439487110a1a35d438a89f5179b42847e887110a1a2f341d2872905b2486c8fa8f0516ea308449a8dc71e5a22241d083a9231a1cac5158713139a303458d8f33228e4a3432e8bb90e1a31447248d5d014643644ae89c31c1e3dac7898db924b639748758def235a33446b58d551fea25626b5d0251eca39447c190111ad626fc6ed8f59243936e6388865d1b72481479a8cf1235935d66ba87269cdb39b453d8c471fa2042c91b8969184a24dc388900114561d947998b591636486c7968f651c76222478286b91aee1c9c5ba8b8519ee1c4c4e591370ada479c628872b1dc21c544fa8d5d1c024a4c6a690a11ca23e041a3895d1f06270c9068f4d1c12383c4938cf9137e3dac49f8ddb1e262564638901122fa48bc4dd91571f1a3e1c7608a7119fa49449278c9724d6468493390af1d6a334443790f51dce02a484a8ebd19da0bdc9018ccf049e444a67bd21b1aee2e145ba87270d723f440858a2b0eca2c6c7968f651c762224688914721020e847878dc10e5630348be8f810ada15944dd89c3139a1c544fa8f8d1c1e3db48ba90a11f0e3dac7c1922f19ee3b048ab901114e233f47c88aa1222e318c8578cd124ce49ac9288b0d247e45bc1908e170e3e2aa47d58d489cdb311c7e8810b246e25a461289370e224004515810901fe1d947998b1b1b8e486c7968f651c76222401c8f051aee1c9c5ba8b85069631ac1d08e6d064a36dc91a8fc5182a1cac606871513ea2c347ad812723161c342b690a1232633ac6dd8713139a344c55491a51da6451c72889c317ba3602799cdc71e66311c0858c250e3a3f443888039188e042c91b8969126e4004515810901fe0b5c58d921b1e5a38ec4448f050d7235dc3938b75170a0d2c63583a11cda36dc91a8fc5182a1cac38a89f51eb6462c2b6919319d61c4c4e68aa9234a451c09e8bce9e673f4438e82d71b8e486c71d8f331ba236d48fc8711007202e488c8e1aa3f3))) (q (q (ReplayFast.packedGroup 5 0x3ac474a8eb91e1a33ac360834720c636bc6658d631f460ca4760830f19fa3ba455091391f9d327e64f8ca1217e41a4653870d0d82443472451ed8ce644f428b90bf23da410a8bcc72b0e521c5428a86c922f2442a635cdc11aea1c9c8fa8c2d1fa21cac8c68c451e66486c1d287290d723c1416c8c47214231ac45188a11bde42bc8718c591cee1b0417b870d217e38ac93a8eb1208e1b6c36283291ac644d2635c727075228ac3958fd1231a35d476f8dc118d629ec444921b1e5a33244b48937228e420489b8c5122aa249c49f895f1c1226fc6b28f59245e3dd47608f0f22fa26ec68883a50e521ae478282d9185a311c6e38cd124ce383478a8d5f1f0e3e144fa8e051a821b2477d802d1f713d66787917d13763d647b989f513e6357c8a790a119cd31ae393921b1c760d2c01c8c6b1a9e07946e54f7599fa1c9c1d48a2b24363cb46ba8cc912d237047e8913718a245547c089c30e563b7c49b918d2102249c49f895f1c1226fc7bb88891aca3dc4789915715423d947ba8f8320223e448a38d1123ea30b46228c2116ea303479983a50e521ae478282d9188e2c6c6e38e3b222e318c8b98df70a3242bc8508e1d1ea23bec8ed802d02ae37441a3870d2272362c85f8e051c5645ac89581bd200a0ee46ab8c9d0d7e428c89e8e3114d61b6c4fa8a811f4e3e2c54e8aa919de41726abc72b1c561ca46678d570d8a3a5c7588fb70a8e3f728b5c72b24361c9c8fa8f051c560e9439486b91b8237dc70e8519185a46346229173075235d469d850719923ccc87b8dc719d60d6c89e8ccf22d61b6c36e86bf219234b47fb8c8f213e13342a84dc18e561c9c1d48d751dbe24dc66489691a76141c6168fd1231a31145158c2116ea3034799921b074a1ca435c8f0521ee42dc58d8dc71e5a3d9471d88890e262734688914721022ee47878dc118a245f47c09175124e26ec4e1922f127e3e34707895f1f4638447048ec11f0626fc67e8ddb1ee23c4c80891571f222a846a28d4f06820d2c1a3925d14f6445c6319173215e362c7e79139005a37241ad91e29f9f3f3c7f38a9d1ae63404677908521463bdc4fa91bb230e1b2428f85609a8b1c9c1d48a2b139a486c7968f651aea33244b4872b1dbe24dc7e8918d0e2642046e08f811386383c7088f831112451c5dc8c51124e24fc4af8e09137e376c7b88f1320223c3c8be89bb1f1a3e8c7609175245e2dd46108d451a9a303479983a50e521ae478282d9185a311c58d8dc71e9e0dfc71691131c5641cc7188ff70db61b1438a89f52346333c8508aa91ca62c3482f862b1a9242bc53d9017180d394e67e8e53245a301a889c70d0e4e) (ReplayFast.packedGroup 4 0x314473c802d1ae2249c04390d912ba48fc87189c319a23db49338f83128236644df8f771ed63c4c80891f50e2627347438cc90aee1bc47314cc99456332476f8969126e37247b08d80a3eb1c9c1d287291e6643dc6dd870d1fa21cac38f8edd0d921c544fa8bcd005a04948fa8c2d188a19fc90d8f050d8a173c89a91d70d720b646238dc71b2e15b428b8efb208543de39383a914563f443958c2116ea303479991f524360e9439486b91e0a0b6461690f7216e311c58d8f2d1eca22248c68c451aea34ec6648edf0a0e25a449b8dc1226e31448aa8f81138645e48508c6b12ba272c90c8e091c1e384453d89bf1f06376c7b88f13202247b436286c7234a43d4787917522fa48bc4dd91571f1a3e447d18ec119fa2a8488b8c631bee14648578c9f1f9e333c89c86bf1b4a39228f6cc2d188e1c9c8fa872b075235d476f83a50e52486c35c8dc122f231ac90c8a7b1396428449b8cc912d234ec2838fd1231a31145158c2116ea30347998f0505b243dc85b8dc723da3a5c7db90951146355428b9043993e410a6aad21b1e5a3f4489b8c5122aa3e044e18e0f1eca38447c1895d1c1226fc6ed8f711e2640441d287290d723a5c84a90f5111233446aa8ec518e248bc8ab8f9112b245f44dd8f8d1be61cac78282d9163638ec7159073227a)) (q (ReplayFast.packedGroup 1 0x3f4416c8c2116ea30b46238b1b1b8e3cb47b288890e5630341d48a2b21ee1c7c5538dbb1dba19fc8eb870d0d8a1b2487a91a50e2a27d45dc90a1179a) (ReplayFast.packedGroup 0 0x1d921c5c68487210e4e0e84799872724360e9439486b91e0a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x100000100000000112000000000000200010002000000000100200002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x100000100000000112000000000000200010002000000000100200002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x100000100000000112000000000000200010002000000000100200002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 45, 56, 97, 112, 129, 181, 184, 188, 224, 248] 0x100000100000000112000000000000200010002000000000100200002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 64 ≠ false
    have hv : Q7.OrbitH7.ext p d 64 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 112 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 124 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 59 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)
