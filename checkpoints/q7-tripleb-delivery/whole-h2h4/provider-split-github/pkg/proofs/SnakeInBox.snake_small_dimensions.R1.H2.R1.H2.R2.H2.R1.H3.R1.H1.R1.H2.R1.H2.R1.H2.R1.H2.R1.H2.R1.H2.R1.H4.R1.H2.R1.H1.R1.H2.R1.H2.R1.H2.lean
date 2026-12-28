import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d633c6584b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1be27c4d81f) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1f636c4d85b)) (.fork (leaf 0xfe1ec3585b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17e2dc53897) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1ae35469853)) (.fork (leaf 0xe21bc3384f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x17a2b45588d) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1d239c53867)) (.fork (leaf 0x14224447889) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x17e2dc4f83f) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1de37c6788f)) (.fork (leaf 0x1d21a433849) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1d6394718c3)) (.fork (leaf 0x15224444809) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1622b41882d)) (.fork (leaf 0x1f62f45d83b) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1161fb)) (.fork (leaf 0x1762d4598a3) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1722644b889) (leaf 0x1388c0))) (.fork (.fork (leaf 0xe619431843) (leaf 0xb2d5e2ba)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 95 [91, 79, 31] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 0 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x2023c4778d1)) (.fork (leaf 0x1822844f891) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1be36c6789f)) (.fork (leaf 0x1021fc3785f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1822e45b899) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1aa34c62895)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1288a0))) (.fork (.fork (leaf 0x107145) (leaf 0x1fa3ec758db)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1aa2644a893) (leaf 0x13683c))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1f63ac6d8cb)) (.fork (leaf 0x1ca324628c3) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c2344678c9)) (.fork (leaf 0xda1ac3284d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1d22a453889) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea39471865)) (.fork (leaf 0x19a2b44688b) (leaf 0x133836))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xd219c32863)) (.fork (leaf 0x1822f45d8b5) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1c23646b859)) (.fork (leaf 0xfe1dc39867) (leaf 0x12c828))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x4e01c)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d632c5586b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x125643274))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xbbd702de)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,⟨(up h 98 [97, 100, 114] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 3 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1da374688cd)) (.fork (leaf 0x1ce1dc34867) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1da3345686d)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1f61ec3585b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x19222424809)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b635c69893)) (.fork (leaf 0xfe1bc3382f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1da2b45282d) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ce31c53867)) (.fork (leaf 0x1a22c448889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1ba354668c5)) (.fork (leaf 0x1a631461883) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d61ec35863) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e63ac718a3)) (.fork (leaf 0x13623c45883) (leaf 0x10960b264))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xde19c27847)) (.fork (leaf 0x1f62ec5989b) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1ea1d439865) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x2023fc60881)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1f63ac718ab)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xb6d66234)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 97 [98, 105, 65] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 1 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1be3446788f)) (.fork (leaf 0xd219c32829) (leaf 0xced96242))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x2023846e8a1)) (.fork (leaf 0x20220430841) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x14227c1081f)) (.fork (leaf 0x1f22e45a899) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61d439833) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x105147) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1e22c456891) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d239454869)) (.fork (leaf 0x16e27c4b893) (leaf 0x13783e))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1ea3cc728e3)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1c2344668c9)) (.fork (leaf 0xe21b42682d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1762b4558a3) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19e2444788b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1be33c4f88f)) (.fork (leaf 0x10e1bd) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1be3746d85b)) (.fork (leaf 0x1021e43b875) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x6b056)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e23b4758e5)) (.fork (leaf 0x14227c4d81f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xda19422825) (leaf 0xbfd782ee)) (leaf 0x1d636c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(bitC h 29 1 0 (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(prev h 4 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x19a32c6284d)) (.fork (leaf 0xee1a433863) (leaf 0x11f80e))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1da394668ad)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf61cc3583b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x18620c21803)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1e6354698c3)) (.fork (leaf 0xde1ac3382f) (leaf 0x12781e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17a2c45688d) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ee3bc73867)) (.fork (leaf 0x16224446889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x2023045e8a1) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d21a432829) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1e638c69873)) (.fork (leaf 0x1ca2d452825) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1922a444809) (leaf 0x107607262))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1722dc1c837)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1e62d4598a3) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1b22644a889) (leaf 0x11f637270))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xb4d62234)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 96 [94, 80, 128] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 1 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x121892))) (.fork (.fork (leaf 0x10b139) (leaf 0x2023c4688b1)) (.fork (leaf 0x1c22844f821) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x2022043e871) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xba16c0e81b)) (.fork (leaf 0x1822e45a899) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ba35462895)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1ae2644b893) (leaf 0x11762744c))) (.fork (.fork (leaf 0x10c15f) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x1aa334648c5) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1c234467851)) (.fork (leaf 0xda1ac2682d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1722c454889) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x2023e440879)) (.fork (leaf 0x1822f45a8ad) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1f23646b859)) (.fork (leaf 0x1ee1dc39837) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x5a034)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x10d19b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xbdd742e6)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(bitC h 27 0 5 (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(up h 98 [100, 102, 106] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(prev h 3 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1da3746684d)) (.fork (leaf 0x1ce1dc37867) (leaf 0x120810))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021f43a86d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1722dc5a899) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1e636c69893)) (.fork (leaf 0x108a0f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x2023e46c8b9)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1d239c728a9)) (.fork (leaf 0x16626c49883) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1a632c61883) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c2344678cd)) (.fork (leaf 0xe21b435865) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1101a7) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1da3a4728e3)) (.fork (leaf 0x19626c45883) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1762ac4d83b) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1b235c6a899)) (.fork (leaf 0x10c175) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x5)) (.fork (leaf 0x17a2e45a895) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1d638c5586b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xb8d6a236)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 97 [101, 105, 65] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 2 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1de33c6588f)) (.fork (leaf 0x1d21c434867) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1f63dc798b3)) (.fork (leaf 0x16a2b4528a3) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e639c728e3)) (.fork (leaf 0x14624c41803) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xe214426849) (leaf 0xee19c1b827)) (.fork (leaf 0x17a2ec5589b) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b235c698c7)) (.fork (leaf 0xe618c29833) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3f43f87e0fb1e43685d07a)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1ae27c4b817) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xce19431823) (leaf 0xb0d5a2b2)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xda1942682d) (leaf 0x12689c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1d62b45588b) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be36c4d85b)) (.fork (leaf 0xfa1ec3985b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x610a212422843084)) (.fork (leaf 0x1722dc53837) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1da3ac728cd)) (.fork (leaf 0x17e27c4d897) (leaf 0x13c848))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x11e80c)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 125 [126, 127, 121, 109, 93, 61] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 0 2 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d636c6588b)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc4581300))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13e25c4781f) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x12620c09803)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xe21bc2782f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1622b45288d) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1a224447889) (leaf 0x11161b268))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x2023045f8b1) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1be33c4784f)) (.fork (leaf 0xe21a432829) (leaf 0x123816))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1e6394718c3)) (.fork (leaf 0x15226444809) (leaf 0x106605262))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xee1cc1b833)) (.fork (leaf 0x17e2ec5589b) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1422644a889) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x11a804)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 96 [95, 88, 128] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x2023c4748d1)) (.fork (leaf 0x14227c48821) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1be35c6789f)) (.fork (leaf 0x2022043f87d) (leaf 0x130830))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x4207c0e81b)) (.fork (leaf 0x1f22e45b899) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b235462895)) (.fork (leaf 0xee1d439853) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x10615f) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1ca334628c3) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1a233c64851)) (.fork (leaf 0xfa1b43584d) (leaf 0x12589a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1722a452889) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1da3a4728a5)) (.fork (leaf 0x19a2b44680d) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xee1cc33863)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b235c64859)) (.fork (leaf 0xee1cc33837) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x5602c)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xbcd722e2)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 98 [97, 102, 114] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(prev h 3 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1a23344684d)) (.fork (leaf 0x1ce1dc33863) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e23bc758cf)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xba1340e80d)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1e635c69893)) (.fork (leaf 0x1de1bc3382f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023e4748d9)) (.fork (leaf 0x1da2f45682d) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x13625449883) (leaf 0x11462126a))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x1be35c678c7)) (.fork (leaf 0x19631c61883) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1d61ac2582b) (leaf 0x124818))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3c43c8730e41c630851062)) (.fork (leaf 0x19623c45883) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xda1ac2684b)) (.fork (leaf 0x1f62ec5983b) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x102175) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023e478881)) (.fork (leaf 0x16a2cc52895) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1d638c658ab)) (.fork (leaf 0x1b627c4d893) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xb7d68236)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 97 [99, 101, 65] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 2 2 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1de3446784f)) (.fork (leaf 0xe21a433849) (leaf 0x122814))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ea3cc59873)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x14622c41803) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x15a29416825)) (.fork (leaf 0x1f22e45a839) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e61dc39853) (leaf 0x129822))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1e22c456831) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1ee3cc738e3)) (leaf 0x19e324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1c234466891)) (.fork (leaf 0xfa1b43284d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ea3545a875)) (.fork (leaf 0x1762b45588b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d239c718a7)) (.fork (leaf 0x19e27c4788b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1822fc5d89f) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1021e43a869) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x79072)) (.fork (leaf 0x1722dc53897) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e23b4758ad)) (.fork (leaf 0x17e2844f81f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xea19422825) (leaf 0xc0d7a2f2)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(prev h 4 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x19a32c4684d)) (.fork (leaf 0x1ce1bc34867) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1da3945686d)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1f61ec3985b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1322240c809)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b635c698c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1da2b45288d) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1de39c53867)) (.fork (leaf 0x16228448889) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x3045f0bc1702c050040) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1d61b43582b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1d639c718a3)) (.fork (leaf 0x13623445883) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x20230440841)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xf21d439865) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1762dc598a3) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1b22844c889) (leaf 0x139842))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xb5d64234)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 96 [95, 94, 92, 88, 80, 32] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 1 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1de344678c7)) (.fork (leaf 0xf21a433865) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1ee3d479873)) (.fork (leaf 0x1c629c51883) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x116a2b)) (.fork (leaf 0x2022043c841) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xea1cc29833) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1f63cc758db)) (.fork (leaf 0x1822c456891) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23a472869)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x1d239c728e3)) (.fork (leaf 0x1ca354648c5) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1e234467851)) (.fork (leaf 0xe21b43284d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1d22e454889) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x10f18d) (leaf 0x10d613424))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x2023fc4087f)) (.fork (leaf 0x17a2d45683d) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1ee1dc33837) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x6604c)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x14227c4d897) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xea1b432825) (leaf 0x11d88a)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 98 [100, 106, 114] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 94 [90, 86, 30] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1da3344684d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1c22844f899) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xde13c1780f)) (.fork (leaf 0x1722dc5a839) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1ba35469895)) (.fork (leaf 0x1021c43786d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11562326a))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1da3ac668cb)) (.fork (leaf 0x19a324628c3) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1a233c66891)) (.fork (leaf 0xe21b43582d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1622a453889) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1d239471865)) (.fork (leaf 0x15a2444688b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xf61cc2d853)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1c23646b8c9)) (.fork (leaf 0xf21dc39837) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x7)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f63ac6586b)) (.fork (leaf 0x17627c4d81b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xb9d6c236)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 98 [97, 100, 102] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 2 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1de33c6384f)) (.fork (leaf 0xf21a433829) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ce394718a3)) (.fork (leaf 0x18628c41803) (leaf 0x1318b2))) (.fork (.fork (leaf 0xc214426811) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1f62f45d89b) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1e61cc29833) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd212422809) (leaf 0x10ea1b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1f63b4758ab)) (.fork (leaf 0x13225c4a889) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xd619431843) (leaf 0xb1d5c2b6)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1da1b42682d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1d62ec5588b) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x11018f) (leaf 0x110619268))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1f636c6585b)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x12e82c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x640a813024043084)) (.fork (leaf 0x1ee2e45b837) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x13e26c4781f) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc2d7e23c)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 0 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 5 3 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d636c658c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1da3ac6686d)) (.fork (leaf 0x17e27c4b88f) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1ec3583b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x11620c05803)) (.fork (leaf 0x17e2dc4b837) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1b6354698c3)) (.fork (leaf 0xe21bc3382f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17a2b45582d) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee39c71867)) (.fork (leaf 0x16224447889) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1da3ac568ab)) (.fork (leaf 0x2023045f8b9) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1de37c6784f)) (.fork (leaf 0x1d21a433829) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1d6394718a3)) (.fork (leaf 0x19224444809) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ee3646b897)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12a824))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1762d459893) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1b22644b889) (leaf 0x11de34270))) (.fork (.fork (leaf 0xe619431823) (leaf 0xb355f2bc)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 96 [95, 92, 128] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 0 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x398370680ce18823026) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x2023c4778b1)) (.fork (leaf 0x1c22844f891) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba3646a895)) (.fork (leaf 0xf61dc3a873) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1368bc))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1aa334628c3) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e2344678c9)) (.fork (leaf 0xda1ac3282d) (leaf 0x12581a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1622a452889) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ca38c52865)) (.fork (leaf 0x19a2b44888d) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xea1cc32863)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfe1dc39837) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x4f01e)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x125643484))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xbc5712e0)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 98 [97, 102, 106] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 3 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ba3446688d)) (.fork (leaf 0x1ce1bc33863) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ba3546685d)) (.fork (leaf 0x1f61ec3583b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e635c698c3)) (.fork (leaf 0xde19c2782f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ee35c5b877)) (.fork (leaf 0x17a2b44682d) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x340580a012223846010) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1c631461883) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d61ac3184b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e63ac71863)) (.fork (leaf 0x15623c45883) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xba16c2684b)) (.fork (leaf 0x1762cc4d83b) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x12b826))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023f478881)) (.fork (leaf 0x1722d4598a5) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f63ac7186b)) (.fork (leaf 0x17627c4d893) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x11b806)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 97 [98, 113, 65] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1de3446788f)) (.fork (leaf 0x1d21a433865) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x2023846c8d1)) (.fork (leaf 0x12622c41803) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xe214427849) (leaf 0xda19416825)) (.fork (leaf 0x1722d44c839) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xee1cc29833) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x107147) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1622b448831) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1378be))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1de3ac738e3)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1e2344668c9)) (.fork (leaf 0x1da1c43684d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ea3945a875)) (.fork (leaf 0x1d62b4558a3) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19e27c4888f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x1ea3545a895)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f63746d85b)) (.fork (leaf 0x1021e43b839) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x72064)) (.fork (leaf 0x17e2e45b837) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e23b4758cd)) (.fork (leaf 0x14227c4b88f) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xc05792f0)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(prev h 4 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1da374668cb)) (.fork (leaf 0xee1bc34867) (leaf 0x11f88e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1da3946686d)) (.fork (leaf 0x17e27c4781f) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xf61cc2d83b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x12222408809)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1e635469893)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12789e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x17a2b45288d) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1de39c638a7)) (.fork (leaf 0x1a224446889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x2023045c8b1) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1d61b43584b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1e638c59873)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1d639c718c3)) (.fork (leaf 0x11e23445883) (leaf 0x132834))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1e62d459893) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1722844c889) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xb5563234)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 96 [92, 88, 128] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 1 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe21a433865) (leaf 0xcd593242))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14e29451883) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1be35c4f85f)) (.fork (leaf 0x2022043e841) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1822e45a839) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf61d439853) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1622b454831) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x16e27c4c897) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1ca334648c5) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e234467891)) (.fork (leaf 0x1da1b43584d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1d22c454889) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x10e18d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x2023f44087d)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1dc33837) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x5b036)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x11519b) (leaf 0x13b846))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x11d80a)) (leaf 0x19e3346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 98 [100, 102, 114] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ba3344684d)) (.fork (leaf 0x1ce1bc33827) (leaf 0x120890))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1822844f899) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1021f43a83d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x10a16f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1d239c72869)) (.fork (leaf 0x1a626c49883) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x1a233c668cb)) (.fork (leaf 0x388690ca18c31061842) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e2344678cd)) (.fork (leaf 0xe21b43584d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x10613d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15229c52889) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1d2394718a5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1a233c2884f)) (.fork (leaf 0x1f62ec5583b) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1b235c6a859)) (.fork (leaf 0xf21dc39867) (leaf 0xf15db256))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x85)) (.fork (leaf 0x1722d452895) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13a844))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xb956b236)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(low h 97 [98, 99, 101, 105, 113, 33] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 2 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1de33c6388f)) (.fork (leaf 0xf21a433849) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1f63dc79873)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ce394718c3)) (.fork (leaf 0x18624c41803) (leaf 0x131832))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x620bc1682b)) (.fork (leaf 0x17a2ec5583b) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1e61cc31833) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xa212422809) (leaf 0x10d1fb)) (.fork (leaf 0x16e2d459893) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xb155b2b4)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ae354698c3)) (.fork (leaf 0x1da1b43284d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1d62ec558a3) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1de3a4738a7)) (.fork (leaf 0x10d18f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1f636c6985b)) (.fork (leaf 0xfa1ec3983b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2402803004003004)) (.fork (leaf 0x1722dc4b837) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1da3ac728ad)) (.fork (leaf 0x13e26c4b81f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x11e88c)) (leaf 0x1d636c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(bitC h 60 1 0 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 0 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1a23346588d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf61cc3585b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x14620c11803)) (.fork (leaf 0x16e29c4b837) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1b635469893)) (.fork (leaf 0xde1ac3384f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1da2c4568a5) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ce38c53867)) (.fork (leaf 0x14224446889) (leaf 0x11161b434))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x2023045e8b9) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1de33c4784f)) (.fork (leaf 0x1d21a432849) (leaf 0x123896))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f63cc59873)) (.fork (leaf 0x16a2b452825) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1e6394718a3)) (.fork (leaf 0x19226444809) (leaf 0x106e06262))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xf61cc1d833)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762d459833) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1722644a889) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xb4561234)) (leaf 0x1ae31c61847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 96 [94, 92, 128] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 1 2 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x121812))) (.fork (.fork (leaf 0x102139) (leaf 0x2023c4748b1)) (.fork (leaf 0x1822844f821) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1be35c6785f)) (.fork (leaf 0x2022043f879) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1822e45a8a9) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ea3646a895)) (.fork (leaf 0xee1d439833) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1822c4568a9) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e23a472869)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11762726c))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1ca354628c3) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c234467891)) (.fork (leaf 0xfa1b43582d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1d22a452889) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x2023c440871)) (.fork (leaf 0x17a2ec5a83d) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1f23646b899)) (.fork (leaf 0x1ee1dc39867) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x5702e)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3343685d09c1362484501a) (leaf 0x126645274))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xbd5732e4)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 98 [97, 106, 114] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 94 [93, 90, 30] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 77 [78, 73, 69, 93, 109, 13] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(prev h 3 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x19a3144684d)) (.fork (leaf 0xee1bc33847) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e23bc738cf)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x102a03) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xda1341680d)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1e636c698c3)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x2023e4748b9)) (.fork (leaf 0x1da2b44682d) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1d239c728c9)) (.fork (leaf 0x13625c49883) (leaf 0x114621440))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1de39c678c7)) (.fork (leaf 0x1c631c61883) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1a233c668c9)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x124898))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x10d1a7) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x10f1e3)) (.fork (leaf 0x15626c45883) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xbe16c2784b)) (.fork (leaf 0x1f62ec5589b) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x108175) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023c460881)) (.fork (leaf 0x1ea2d459895) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1d638c6586b)) (.fork (leaf 0x17627c4d88b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xb8569236)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 97 [99, 113, 65] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(bitC h 48 1 1 (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 2 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1a233c4784f)) (.fork (leaf 0xe21a433829) (leaf 0x122894))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1d639c728e3)) (.fork (leaf 0x18622c41803) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xde19c17827)) (.fork (leaf 0x17e2f45d89b) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61dc39833) (leaf 0x1298a2))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1de3b47586b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1f63cc758e3)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1e234466891)) (.fork (leaf 0xfa1b43282d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d239c71867)) (.fork (leaf 0x19e27c4780f) (leaf 0x134838))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1be35c4f897)) (.fork (leaf 0x1822fc5b89f) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1021e43a839) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2102202402803004)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xc157b2f4)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 95 [96, 91, 79] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 4 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1a23346284d)) (.fork (leaf 0xee1a433847) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1c23746a8cd)) (.fork (leaf 0xf61ac2d83b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x15222414809)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfe1bc3384f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x15a2944682d) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee39c53867)) (.fork (leaf 0x1a228448889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x19631461883) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d61bc3584b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e63ac718c3)) (.fork (leaf 0x19623445883) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x108153) (leaf 0xda19426845)) (.fork (leaf 0x1762cc5583b) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xfa1d439865) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023fc78881)) (.fork (leaf 0x1762dc59893) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1b22e44c889) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xb6565234)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 97 [98, 101, 65] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 1 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1a233c6384f)) (.fork (leaf 0xd219c32849) (leaf 0xce595242))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1f63d479873)) (.fork (leaf 0x1662ac51883) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023846e8d1)) (.fork (leaf 0x20220438861) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xf616c1d81b)) (.fork (leaf 0x1722d454839) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e61d439853) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x101147) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1822c456831) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d239464869)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x10218428821) (leaf 0x1da3ac728e3)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1a233c48851)) (.fork (leaf 0xe21b43282d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13e2444788b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1da3345688d)) (.fork (leaf 0x3783f0600bd1742b04e03c) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f23646a899)) (.fork (leaf 0x106a0b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x6a054)) (.fork (leaf 0x17e2e45b897) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x14227c4d88f) (leaf 0x128649276))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xbf57723a)) (leaf 0x1d6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 94 [93, 96, 86, 78, 126, 30] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 4 3 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x2023c4778e9)) (.fork (leaf 0x14227c4c821) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1021fc3b85f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x420740c815)) (.fork (leaf 0x1822e45b8a9) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ea354698c5)) (.fork (leaf 0x1021c437851) (leaf 0x128820))) (.fork (.fork (leaf 0x102145) (leaf 0x1fa3ec798db)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1f23a4738c9)) (.fork (leaf 0x16a2644a893) (leaf 0x115623444))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x1de3ac678cb)) (.fork (leaf 0x1aa324628c3) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1a233c66851)) (.fork (leaf 0xfa1b435865) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1722a453889) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1da39471865)) (.fork (leaf 0x19a2444688b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x20238440861)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1c23646b899)) (.fork (leaf 0xf21dc33837) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xa213425845) (leaf 0x87)) (.fork (leaf 0x1ea2e45a895) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1b627c4d81b) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xba56d236)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 98 [97, 100, 106] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 2 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x19e31c4784f)) (.fork (leaf 0x1d21e434867) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ee3cc71873)) (.fork (leaf 0x16a2b4548a5) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e63ac728e3)) (.fork (leaf 0x13224444809) (leaf 0x105603262))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1be3646b897)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xeadce252))) (.fork (.fork (leaf 0xd214424809) (leaf 0x110a1f)) (.fork (leaf 0x16e2d459833) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1f63b47586b)) (.fork (leaf 0x1422644b889) (leaf 0x138840))) (.fork (.fork (leaf 0xd619431823) (leaf 0xb255d2b8)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1ae35469893)) (.fork (leaf 0xe21bc3584f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x15a2ac5282d) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ee3a473867)) (.fork (leaf 0x12223c46889) (leaf 0x110619430))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1fe2fc5b89f) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1b632c4d85b)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x17e27c4d81f) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xc357f23c)) (leaf 0x1d633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 0 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 95 [91, 79, 127] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 5 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x207a1d1cf7b044e3df21d0c80b102221321b6c89506d90e565538acc870f03f4108438383ea08f21b6c893042107660ec8ae686d7216442d8b0086bb0d745764147828e08521b3c84b173621220dfc1bf15dd0d862dd8af086bb1f8c3d1882086a30b1c160820e869f085419587bb10a10b4e2d38aee80c32bcc1ff840700c210bc10942cb85a60b2a0ddc8c50376232a1a6ca850e110d0e0ad841c867f087431c86730c61091e1238b470481074e0e98ae6866f1c9c19543358ed21dac580432d909a2e5c428432b90ba215c10a432595da158c42e882486430f1418ec4e5097d0c4646a8310863324244828b00862b0e241bb8313868e0d2410741bf837e22c4188c8d904290b2e165820e80ff01fc371430f89ca139c387430d8b4e2b8407a8309823a0c1608f8212860321ec43f8210807b00f41c48ae0837f2bbc45681bf11610bbe7ce8fac84b309646ec42eb84b2375a173c2591ba90b9612c8dd285c709646e84109821233b216fc10919d50afe0848ce8857b042467342bb82123392117c22f19bd0ae61178cdc856f08bc66d42b5845e3362159c22f19ad08c61188cc0856308c465f42ad846232f2150c23119750a6e1188cb8853309cc62f429784e63172146c27318b50a2e1398c588513093c61e425d84ba30b2143c25d185509861308c1e84f3098460e4237981e09e411b8c00850b09e45fe428395be15e2140cadb0ad109fe56e82ac81072b64041405395ba014a01ec5a7007909ee14b87b315e500f6570803d01d909de31086231601099e10d85a3110e167212dc11515c509666e680011b9d08e638a87170e321c6c10a887510ee2c020e7c1cf15cd08ce4a78951042108c665a821d196d08be6698cd502bb0574573422d99862cd4662418d99de33c40c68ae6821333841108ce281f7322407d8c8a8017002c64d8c89191608b4005826904e6326c0848c4f18be31c40058c9d18f2320a116cc63165a3192084cc8b191231145918c46801709ec084827318c209a46298267188609746198231045e08cc11c8259045a002c7d58fa91785002e0058bd0845b08b45ef425984b22fa211cc23917ed08ce1198c06845f08bc60b423184b63092084c27304d2093c12e826118ea31dc6318c6518be313c6288c45188e30fc6168c1f021208dc1188bff18022fec5f780a517d904266078c091816042413b427b98f2321a13cc27917d608645f6427984622fba13bc5f715c509ce62a821f18ad09a612782671881093e1348273049e08dc1188c111826302c5ff8c0117f62fbc0518bec84e70984610426984ba30ba133c26704c2096c611426784ba30c2130cc190006306a12ecc27043630a212dc22f049e3052117c233045e3012119c23904662fd211cc25904722f9a12cc25904b63ea47d38bc084b7002c5e74259845a2f72127c22f046e300a117c233045e2fca119c23904662f9211cc239049e3e9c7d28bbe849f002c5e64239845a2f6a11bc22f04622fc2117c233045e2f8a119c233046e3e947d18bbc846f002c5e54233845a2f62118c22f17c208c41198fa11f3e2ee2119c00b178d08c61168bd4845f08bc1188fa31f422eea118c00b179108be5eb822d95ba2f4a005cad9178900260048b6d001508a60048b6b0015089e0048b69001508960048b670015088e0048b5f0015001e0048b4d001500160028b11000d08860028b0f000d087e0028b0d000d000e0028b0b000d00060008b09000508760008b070005086e0008b05000508660008b030005085656f8adb15f9084e56e8ad915f5084656d8adf15f1083e56c8add15ed08360058ad10011082e564800a840b2b1400542039586002a0fbca99001507be54b800a83db2a5400541eb944a002a0f4ca210015079e499800a83931f7400341c78fb6001a0dfc7d7000d06f63e9800683771f4400341ab8f9e001a0d2c7cd000d06463cc800282db1e4c001416b8f12002a0b4c7870015059e336800682cb199c00341638cca001a0b0c663000d057e330800682b3197c003414f8cb6001a0a6c62d0005052e31580028293173c00341478b9a001a0a0c5cb000d04f62e4800682771714003410f8b82001a086c5bf000d04062de800681fb166c00140f78b2a000a074c58f000d03962c6800681c7162c00340e18b0e001a06fc585000d03362c180068167160400340b18afe001a057c559000502b62ab80028157155400140a98aa6000a053c551000502962a680028147152c00140a1800e1524002409f800e151c002409d800e1514002409b800e150c0024099800e15040024097800e14fc0024095800614f4000408f800614ec000408d800614e40004087800614dc0004085800614d40004081800614cc000407b801214b400540798a42002203bc4f5001101d624f800880e712740044071875e0022037c3ad001101b615d800480d30ae40024067856a0012032c2870001018e13f800080c3059c002405f82c6001202ec0ad0009016e055800480b30294002405781460012021c077000100fe0398000805b01bc000402980ce0012013c0650009009602e80048047016400240218052000200fc025000100760028021000d006e002801f000d0066002801d000d005e002801b000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x17d64598aee8be7233457845f1918e2bc22f7c8cf15e117b64578aee8bd3000414745e591622bba2c9c0030b25088e11189348b9f20a457645cd904e2bb21ffc3ff15e5172e10e81388b93088433740f581ea2b822e3c0ed15c117160778ae081e703cc57042f785ee2bb22e1c219005507560ea8ae68b830bd45764407880e2bca201c40315e510062008af2880b101457945bf844a12820e8c1d115cd01ae001806a8b7b0874318427d800e09f217fc2ff15d90bf617e8aec85f30be457645bb92da2bca2dcc96f15e516a640f8aec8b4325c4579459d90422bb22cdc229158d16664128aec8b2f232c5784595918a2bc22c8ca5115e9163e52a8af48b1b0024566458b949a2bd22c4c6e315d1161e4b38af28b0b295c57a458394a62bd22c0ca4f15e9044e0898ae28223044457144c189822bd22bfc61315c515e610d859c8abb183457145238c2a2b8a21dc60f15c50ab63088ae2851b00242914261886a10ec57f40bd855a02f46548cab1942327c63c8ae1024a32246478c7d04c2032e63180cb18c902f61468c890aba2b8463c8c7d04c2318c05e8c648aef0e3c4838378877f0efc1074117822e2b8a2b5cae10176048c07745698052084a2b3c9eb173a278a290c52118190a361468c92882b10547b84565882a3dba2aec28d192914162828c3889f713ec624455b95de1ebc48988ac8ab32ba42d285548aaf208c576455595d21c64373455395de0e241c78aed0f5e22d2198ce3f066239022a8cd770e3a35e22a7cae90e2e1bac0a787108a9b3a4446d8e9280db2bb417b806d05f1152e6d9826f1b6115266c28d771af22d222a3ce3f10be39022a2c37516520dfa075cae101da2c94075454382b6109217dcaed05fe2c5417d45418626132a027c04f0aee2b8a29fcaed0b4a244c279c32b09e6085229ec0d50a1609220ebc1d715cd14ee137877915ce2b8c249804d039d14e60ab8ae68a6f168c577453586f62d4c1ba453391ae234c580431d863a2bd2298caf3052a10bc201452f8b4e2b8407a8b1501e10d362db834c8a5b12340bb84568a571fd42b088208a5319cc33c82108a4f02942f382810bd2149655e856a84df09bc3c08ae28737093411f4323849a08fc18bc1ff03fa083a14bc39907362b8c144c5b70c1909ce57680e101d2207a134c8db15dd093e33d867d042108c610c855a845f0c8c18b8374845b2bb43f389f91051042657486eb16fe1b9a07dc63d0dc503e632787170e19037644388830421002e1168525021208bc12e8cd104620a5c144800b049e09a41398cb1193e32cc6318c7901f2318c64f8c3501ba2b8207ccc3d18a203ec6328c631942327c6228c4701f217b457140fb98be313462e8c73190603ec64b4289851231b463c8c80852f31e414b8c831932002c6594525831a33ea116cd0f1a1a14941168cfe8a4b097466682b905be0ac60c68cf884bb0ac4292828d1932097414b8c848a4b32bc1468c931912322c6568ca11662327a146c25d18f23202130c23718d1097611b828918dd08de14685250a4e09741308521046d149e2828c3a8a4b13ec62545218a422b8c604857718151486604804f1815147e6df80071b81146e6fc80051bf5146670385191c0e0b44704451995da1fac70443b187622b8c765839f1d990ec676583b11d9911ce28c847315e63d0c5058f408a332bb47a0847d1e8511ce7a084471e85105620a8f6d08e63daa20ac41515e9144e7c682291f1d0a667ca80091f2d0a5e1448c73053213ec1348c4e85130a5c28985050511144e27d8c4c8a0b30d457482d3186d140e5788deb0f9637b2280cae914c213f632286e289f731141b08c4689ef38e47268e4f1c7e39047198b5b1c5513d610a821f042513ce3d4882889e324444878b0089df11cc51684c889d71c6438b832a89d321ac58044e79092214c2b984d5042a218c58044e38392085226fc853109a06f42b9821489ab218426a44dd942a27d44f444d993d62e7c4f244d78dd22ba226ac8670429134e23a84c689a31f9c4fc89e8898f1fec4008376898b3c7c21c8f2089872ba40ac814f0dc912de579896d172625ba258c49d0e520daa255c8ab15dd12a63708ae8893f2ba43b786e8893b1cb4398832a891f0d1419d821289172bd45268ba714a911ce268847315e511fe2628af488f725044a1821088eb1f9c1c48aec88e729cc574446d8ece2b8401c80ee88cb1fe43ff821088bf02ec571404f809e2b9a22dc42f0862084a05fc0bf0186083a22cc45d08ce2bfa228c3b115c504365718611021a1832227c8ad15dd11364b48af288933c7c4cd8f20888f11ec5018aec888b2bcc2188143080910a6135841b82e6091a20bc427166e108220acf6b1eda299457744118fde253c4f2440f8e4a2c02204c8c915e10ff64a6894b04210fee6958d4087eb248448143f38b561c3a08cc11915c50fc645a8aee87df233c5bc88cc83b32b9c0ec8b3703a50fb61b5882282372b8c135811a87d73d541128f5687d32d0c11f438384ca0e0a1f0cae307bf09c408d43dd82362b8a1ecc2150f5222d208acae3164204521ebca51171e295a1eace631cf10f4e76c82231db50f067bb83c0878f0c4446443a387463e021e0c3a31efd0ec64958af08403080457483af8e2e1c4a1d6c7c111990eae4f48bb713cd0ea678f84331e410e9657688211736)) (q (ReplayFast.packedGroup 6 0x16e2062caef14e2156a060c0c1018a083a370ca1513e227b236fcaed08d200e417b46dd818203141e546d78c9e1c42369ca1d0b191b1e4a78233049e08c235ac1f50d411ace0d88b33036d183e036868d036104de19587230c1d04d609b813515fd05f60be820e8d6319d433882108ac3158411843cd92a60f3457a42f985f22d3c17e457d95de168c5388aef0f5e15f21d7c64f075d1abe10a832b0f7a214a2dccaf30b4216e43d586ad8c860852355c6430c011aa63b186770ebd13ce2798aec8d4f16ac38c86a38e262e0438743b992760ee2350c0c70c551a7e4cb899904290efe33b89fb13dd0ee63d383b8877b0ef41df469d805e03140ba85c28d371d7c3bc469983f607e4107415582aa172a1e5c3cb0792083a34bc1ad167606ba348c1b70d1b07740f082128d1319dc50084d88c57099412681730491189e57a8a5f127e160230bc5d30af118564898aee8c270b6c16e820e8c2325144a382108c1f0dac38f832a8c1b2514304c7c10bf517ae4858aee84f709ec3d88aec8afb2bbc483844e8a973c8c24045219dfa3c42173ceed1d820b9a28fce971d55146e7368e868a3339b474045179c8a396a289ce1b1c5d141670d8e348a07147c28c44fb9afa364227acd7d1b2d0aee15d8d6689d335446b344e79aa235b2159c2b31a8101260248d1c88bf340c68e42e38092345a15bcd031a2d0a2e1458f250c563c3a145c28b0c563c4a145c2b70516189c77742b788be3bfa145c28b05ce185c761428b85161854756428b8516184c74c428b85161844741428b8516183c737428b8516183472e428b8516152c723428b8516146c718428b89ce0a2c15b82e31bc5139e2818e1c8517126414586091b5112661a885211b250d461a885131afd0d4615d85051ad10aee15d84fb1aa50aee15984e91a850ace0c682bb1a59063602482b31a31012614d818d1a0900ae007800d043201241a8802a88e70d14432886f067613d2114c76b045224445078a6f158d105649685ea874f2afc2be429f957a1dc2045c3a70115015624c8054850b145c14f4237846e323c14284e7194d0a6e11b829b08e632421f5c3eb082919061f586408c6318c432046879e3a3cc2341cf1b1e611a0678e8f2e8cff3c6c79746799dea3c2a339cef51e1119be75b83d28cdb3a3c752466b9d1a3a92334ce8f1d45199e7468ea28ccb398c73d46639cca39e2330ce3b1ca1197e71e8e508cbb38f4729465b85ca389a12ccd9d04b119666cf82588caf35d46c446559ae63622329cd751b1519366a48d5c8017002c69c4649801634da11bc649046e31aa324cc6718fd0a667c2829885bf3e0c14c42b99f0a3e22158cf831f1102f605e8d20850f02f468f400b817a002c691425d850e341a05ec64905620b7c15c80bd04ba333a324c2871a15191e1438d0885333e1c14c43a39ef20e8a20acf69082919067b384148acb3d942b2463b9ec615921f5cf3f07d518c679e83ea89433cec250462f9e721282240cf37090118b679a84808c573bec22fc6271dd50f4e764845e85d73b1c17543b19d8a0f4c1d88ed287a70f4c77046278c2e189c75f83b11d9d189e1e98edc8c2f3aa430ace950c2739fc308ce6b0c1f3964306ce430a9738b428dc5031c310b966f482e4857f379c15f42bd9bca0af228ccde1056d140e17185190a36377c2818dee8a37146c6fe45198a32382a12ccdaf04b10ad66d682b4854336ac150451f9b4e0a2a171c60905c6147c6d2854b1b69147e28f8dc28c13363c290cd7b0a273594282cd4f09f734fc274cd2905773454159c18d1a010a6e6528284831b139c0c682bb0566331c651829a831b063467944e7991a11ce6338c7a84f32fec13c42ef97f209e214cc2ef0532144c7c9429985323e6a177c2ef08e6144c7c8447385323e621f5c3eb1ea611cc7a443eb87d63d72250c4a11ea211cc7a344a187d63d6a240c4811e9e11cc7a2448187d63d6222fc45f07623b5a22fc3d31dc90bae17583b11da90bae1e98ee285cf0b9c1d88ed085cf0f4c76f42e585ca0b9c2818df685cf146c70242e58a32384a15fc2bf05ca140c6fa42e58a36380a15fc5191c210af615e82bf0a0637ca15fc51b1c010af628c8e0e856f0adc15e85031be10af628d8dfe856f1464706425984b20adc2a58dbc856f147c6e542b585d60ad42a58dba856b147c6e442a185ce0a842a58db88543147c6e3428b85ca0a2c2a58db68517147c6e24287850e0afc05e8ccb056d0a1e0c68cf6850b0a1415e82b505423322142c18d19e909e614584fb0a0a0a1c13c82850a4111463248ae8886b3af41c58eba85eb249c57840ef8e2a1c6438d871709ce1ef410a8573109a135427440ed95da2b8401c80ef01da0bd458f848e877300043fb87c30f350ede1148a9d158d0e7e1db839f08a10ede478837a827308741dc813f02710a3e0008293076e0a3a1cac91b124e249422f837c866708740c28157027100260048394840307d4100432186422bd2112c481044a10d419984a084cf17843618266848708fc59f82428c0b2ba43758b730dd105be110843102a207740a1816e822b045408c41bb83762bc225fc4bf15e913262648af48c071b9c57446018dca2ba22ffc6eb15d117f6003878c8bf700043cd45f9844a28aa113c227153517de00287e08a3b08a428e40f181e22b822e8c21f0ba1) (q (ReplayFast.packedGroup 6 0xc442cb401f803e031c121824c803f2b9c57a801f15e2031c4928ae30851007e00f8aee853f0cac10a814f8f76214a073caf116f216bc2f7401f818e127c1bb8af503ea2ba4576802115e209342148ae30de616dc5498a7b151a13bc00f8a01029e2ba457682050ed21a4c395836b0dc9007e57a8ae903ea2b8c3798af1152613bc2db814f15ea2ba40fa8ae30de62bc454984ef151a16dc01080c7040a2ae455d8ac1053e105400f8b910ede039c1d6816b0402179c07b84c2803f00841028af115ea2b8c2db8ae9018e007c37880f70ede05ac2f3414f8ab2053c10a87a901cd053e57487170402053c26b449f95da185457a81f515d2008457880c7049a10a457186f30b6e2a4c53d8a8d09de06fc37887170402168c0a784d7040a2ae455d8ac1053e10542f3816b093e1a5439545e795c610ec2bf85750bcd0086063802107120ddc57382cf15ea0b2418b80c704860932010c02115d11ba657a831704860932010c021018e2b9c121824c8b4f3c1478b8f2a80a32b9c214402180422bd40638af10b6e2b8c573842880432bbc57a81f500422bb406385a704a218541c2838d0e4a15141cc839700a1169e57a8af1018e169c49286e915c5169e57a8af1018e149c2cb88d70b4d1d3e1cc85448e871f2450d885286073d2c24a8f4c855718c431783a30c760ac41e082de80a30bd457886f515e61cd42cb85950e1e234c46b871515ce1cd4384815d15da2bd40b986ef049601441558985131616343a789ec85570aac24984db0e85014657a817304961cd4384815d0e621324266830315fe262c24281e303aa1634028872c8e9f27cc4fe8b008e87108c215c42b15fd1cd657a8a8f15261324266830315cd1cc606f80e908750c0e249817304962bfc0f1842b08de105c18185be8e5b2bb4571843b01c2155c4f982768dd32b9c214c24d0851169e36983a08a4f2bd40638a7b151a0e86576885d15ce09342148ae30ae610ec42680e10c46188450a8b0109e227f42ab40ad8f821e944a085fa80ef1c6410a4021818e2b9c39a8aed00ee2b9c577802115e22bd406381f5049a05cc214824b048e2b8c13689250de616dc5478a9314f62a3426484ef015a05cc0ff81fd15de031c309848906ee115c30a8463037e2bcc10087af0c8627e437440ad815a2bbc5768af1045228043958b9101ce1c5c31f86050ed21a4c39640ad8a4e2e44073820102ba192c26180f7114617cc3e087cb0422107405380ad092a0e844f3452795de2bb457880c7037e1bc410085a702ba192c293874313f22bcc26784cd0e3e2bfc1c2873106f51d0e07b855706ba167410888a5015a17cc41689e68e6b090c126473180de03c2293c0f7018e00ec293472d86d61662395caef15da06fc38b863f0c0a1da434983ec8dd3057c2c344398c2a0dda03bc0c715ea2b9c03b82f506ea0b6416a83170486093203bcaef018e09441c6838515da18545788af5049a1ad40b9823f0852092c1238ae304da1bcc2db8a8f1526132437484ef00ee06fc57f8201087210ac0a78af30f5e27e42c3472585b20b5418b425186f62d5c1bb402195ea2bc406380210b6e2b8c3928ae680432bd40108af1018e09444928ae315ce1c92393caed0ac61c9a128c25115ce1c92393ca010dcf155c372cb910b31153e2d1857884a32b8c2b9855c80432bb45788af5018e2bbc0108615073e153c25f8a9304a22bd457680210a9e139425f42518dce16bc2f78ae70e2e090c38882510dc9051e5788ae30b6e165c0dd81470afd1c9612684288e471c64387470595da0cac10a87ab04591c0e2d288b68dcb053c302454f818e18541cf8aef17222bc40fa8ae7075a153c5778b91075a2bc45498b7909de039c38b8201029e181412884288a9f1b9c2d785ef0e2e1c440a7860504a210a21d6c1f515de2bc457185b70de61574549857509de039c10084c30c96168c45183ad0421039e5778af1062217b42f985a50f760852010c0c70e0a2bbc5768af115ea031c0fa870315ce007c010872315e22bd40fa8aef0e06031c576801f00420f1c2db836115ce153c17a837b0dca039c2144723837e1c5c388814f0c0a0944214470595ce090c12643c795e21b9c3878b950e2e0f1a010cae715262de42778704803f2bd45788ae703ea2bbc57189250b6e1bcc2ae857f151e2a4c2ba84c909de06fc37887170402169c2d1815d0c96053c108860500021e8c3e085fb1282094418b8af30042007c26784cd048e03d413681350e3f10ac24184248e0f1c642d7870e8e072bd40fa8aef15da2bc4063854505ea2b9c383854f037e1c5c3828b790e061c42383c1f515de2bb45788ae30de616dc549855d09de013c2ba81bf0de208042d1864b0422000418b869c8e0b2bb40df871715de0804381c14f0c0a0944214454f95ea07d457886e316e6132454986e70b5e17bc2a78251085117be5788311042a1eec2f746ff889a05942d046fd8abe08c213bc9fd04ed1bee0b3815f0e211be638d870e8deb2bb44fc83d98f5e038e2ce80e30b9d06fe57781bf062216941ec46f395e216dc37346f18de206fa2adcaf313f224dc2ad46f189860802377c4630a591bae2d985788dd3124c5788417084a0aac0ae85f304020c42373caf10b2e1b9c387424b8496097c12346e78e2e0c42372cae301aa09ac08b46e394ea2bba2adcaf30d3e) (ReplayFast.packedGroup 6 0x6441c347839c56392472585471c2e144a0e3c5cf01c6071a379caed0f5e27e42e786f5038f071c10a45d58baa1baa276caf509da2bc4447858280b7171c02d85c480bf06bc02f81b0855b2b8c1568b750a4519d6090812315fd0a6e11b829b0f423222339c5d70cea15d42b0466f84420852155c2ab06061e0a155caf306063c64343844905550bae18184350f8638e432e83d50cce19bc33986f31e0a3bcc1758eb31d3e3a2473a84f71cc109763748d1315ce33fc0f2825d1a3634ba405c3030de5201e18182aa900310d433742e78f8610d4173454b8606152a316c3030c590ec621a83b08c8f1ba43234503885a140a15ec42d05790d46374827906a2365a15fc42d057d196e216865a850f1ba414347fd8dd20972024c2790dd2012205ec6e901790aee374827905750b8e13c86e905c51266374827909310ace374827905650636374827903190a6e3748279053508de3748279046d1936005864c8c630c0c31843eb86060faa320c3030c81128618184a08c5f0c0c31746798f8619e23fbc7c30ce51fce21a82ea87a710d475c83d28fdb1f0c77847e38f863bca13dc27b15dd1f86570811f006a03d20c2c1850312083a399c9f113ee2c02397c7330e5e08523efcae90d6e1c6408440f3849a06040d740f181e62c4c07845e58bda2e442f2459194be16423eece3f08e63902169c2d315d11f6e16482cf041d162e57a86d1150a162a3ecc5af08111f5e0bd839a8197032c57047d584ca0912224cf2b1e5a11247868f148fa709e43748d1305651f4648d89028eb71d6c5784331866238cc70a8e1e82770c0c78c813b0d0e190431787cf874618ec1e087b88f9b1f8c3f482108d7f1afc57447c78fce27a2324c9f913d9002e3748649001634440f2400b850e002a3e1cee7079a3ba2374ccc30dd2330c66281448dd32bcc2288cc486070c0c573427984f22b82216c42d15dd10d621a86e915d91ee67c582988b6317542d885788f6b02e413583a08f670624126879d0741121e24384568f6305fc3cb47a5936226bc10a4495892a12244f34429817210a23d0cca1024a327a2cfcae90b3e155207bc0f7014a08423cfcae30baa1764108479d8f2e00bc0e186b28f3708441fe8651067d1e665428a9309911e5e01785c281cb0334072843a8f2b0294051855c8aff15fc059855c8b732bcc57682150b721eac0e485ce8dcb2bd454286e48e4716ac39147938912115a0e5c1cd03961092355cae90e2e1aaa3c8cae90e2e190c26b44479416111c57943b793fa0eda0b1c58902c6180a3c7c2a70bd11e3601985c28f17187430d8b008f1315cc573826b15c5164649c85908daf1b5c2e746f995da217437c44cb89ca132a3c3c10f028210ea3c2c45b08051e0e78c8687055604ee1d48f2a820304ec080843a8f033c547934777838a1aca3bacae90e3216943b7477195d21da438a86048edf2ba43008b7d0c050fce19584eb07e508de63c823685df00ec2e3427985de00ec13c476d86561b9a3b3c36b00761b9a0f2cd2503ca349a210c42116a210923adc8d90b5a165a14ecaef04f62b6414e47579a9a355239ac85d0e4d002600480c7049a090c57346338a5218ca0acc70f02b21c22378ca0113c9155e574863f0ed2135a028c3f1027a113a00fc49515cd002600f8af100a22bbc378800915d2298c0fa86e5150900265748af1150a031c128838915da18545778a630dca1c942a282f507322b8c2db87310b2e1c3c20a87150aae27f44f98533154e00244d98a588de301445778af1003e1bc40fa8ae914c61b9454246f195de2bc43788a6315d11cb616c82d5041d1bc654280c704a20e2457686e50e4a2ba42a286f107320d345714051803e01441018ae915e22a143728a6315dd01460288b43018e2b9c1d0405180a22b9a1e3c1f103e6083a0fbc84d172a213a028c72d003e2bc454283c7018e014457481f715dd1cb6574801f15e22a143728a6315dd1cae2b9884c8df32bb42b18a110dcd0e861268173048107de578842915c607dc2db86d30df20e82379cf0d075219fc78b8f2b0555039e0738af08dd33aec30a8ebc885b376c13d8ddc878f0f1c00f8af1150a1ba4372442b885a10aa378c615037d1ba65778a6315d118ce31985bc869b2a142db834d02b21c3a372c583176e16421e3cae7003e2bc40fa8a8515d2031c57783c70b6e2b8c21444c38e2a130a36bcb6f0b991a5638b86d68d232bb43d7822c8c4705cc34846218b4608420b5c16b040a2c02099c2d30b8d04b66508c9f025a04cc10945ef82ca135a293c52715c5179e23d84d08a4f09ac088401f818e007c57382430499130e38d8b00855339d4105ce891d3d008674f8eb2803f007c57a80c704062bb401082510e4a0e141c686150a8a2bbc573839905ea2bc457a8ae30b6e1cc420a85cd04f60e5c39280c70dea2bcc39a85950552127c18b402195ea2bc40288ae7003e00845778aed10ba2bd457880c708522b8c2b985b708762134293859701c218844da820b142a235c2788556893f012c34e42a9855217a220ac0e1016210ea101c0c707120ddc16782c9062d0146063892515c601420fbcaed10ba2bc457185730b6e21342cb870f041607dc576885d15c615cc21d884d0e5a18843118a1504062c0200fc0c7003e0e241bb82cf05921ba4573401f803e2b9a073c0e7075b)))) (q (q (ReplayFast.packedGroup 6 0x1de38b8076931304fc2e548dd8c06181437188dc930b00cc0694983828a16223e7c31309811b7e57683890dbd1e964af86410f9d1a861e68792878f0f1c35044418882087c3d2497d93f619dc4f24979929a032c17183fb03c925de2b786fc92e313a427ac4f5054125be01c896d827e11e40d7496b93f224fc4f246a98ef21adc354490b8f5e242a4b4caed08f217024b3c51f1c55257e7b985df1ee925665778e5515e2220472b49579ae209124aac15d0bbe263c21045ef82ce17ba139caed04e603a45ce85cc92a705e45734155827e05524a6cd3b0d7e34f24a3c0c707120dda493caf5124e12fa013c027042525161c4837c9273208c78b418395e6265c2d0417d830605f227dc4fb0a0524d628c82e692670e6405d837886fb0e6405d837c831b032c5718c8b0f420632498c46503ed24be1a583748537032c14d48e19aae35ac470492d8f3e38da495c7ef0fea0842493cb6308fd246636086c30421242e577890707e1230e18888bd118615fa199c3cb066516f633d85bc91f7061c0c7831287230e441c2837891e300ec01c85cc90230514168472f9c9a13dc71f8e4111c6387c432872f054236046ca46599c7e123c72041638aaa058a2e1c13f07fd0a8646682a08a07233428142b5919a0ad223ec8cd0cb109664668258888f111c23e8aec81a7034c02385c28f13223c4084663865a1e2435745a79c3e38e427b865d1cc2198c73a86671d12200474f867f113e169c40348ef95c6013429348eb9286225a3abcd85048a15443ab48a58006116a221caed065613cc2b186e6827b04f445288a3038d11062208443042523a65788a8f0b6a17c2473caf10f7623541f748e39c7e21bc72048e19b06352c27448df9dee3c02406c4431019229e45388a50b0d11ae235844715d923761ff8144901b110440642238a66088a1a1c01f14360d0a46dc4930685161657a893f155a1612467ca790e361c32466cda304ae368205ec0bd1a26346a465cae914c2162230fc61f0c4a08522f4c5b70afd0a8e15185e891931f2c1538848868713941a148c78ba6175c10841e383c6077c57f48c596021c6c53486028be32bc42ca8ba30be1226617a892506ea035457148959cea3cac7448f1711273a7c44f8822911b33fc22f8d2f1a62079468882b687d3031c12683e904810e2e1c58aec82c7058c10a488584de099438747cb8f962bc2430c8a1089916164428a5f0b09195e53382268ca7195c3298d771af235bc5a48d608fef2bcc530844c8b0b2bd42c08b8d0b091f8e2e985d7046519e607480df0a450f4e1e98678857b0f4c3fb42a185420af2143c2871a6502f605e8d348cf31f8c33c42e58fc63c1a15fc2bf085a0b9471447f3857e38923cfc2bf1c45036e75a87f281b3036406d45df95e22a4a06bc0d70bbe2b8a12bc25715c1177606b85dd15c5032640c80c9048209ac3cf4015802a2262047c08f10c1175643c85a30ba9218e04788948d6b21f444644ed89ca13b2101cb47040502b63f780ac8cdf142c35a460d9126183230bc6c30b46185a295c52b15d9150e27285428233025408c44c5808e218a247c865091e21bc337443f9e3e3c84262843e8bcb179457747b181861ec2373c6e715d919c636086390ce216f217cc2f915d90ee644183b881070b4c041445f8c8e117a45fc26f0ef2091a29dc6bb0a75200e4028803042122d63d789f90b3922ce0ff86e515d122c64928ae28b07298c2c148af950a160a456c6c50b0122ae3d78a71116d0fbe1f78af091531ebc576459195ea21f45408590913f3acc3f9489b8096170a44cc3cb0f1d1b9657a887d14c61af4372459795e221f45428596912321f444840db81b6083a44bc63d0b792256043887b0f8a21822cdca6f0b352246119888d94c61af4408487782320842168cae905a21622254c4a915e514ee2d1853a8f370e641c04119811a021435c879a822f2b8c08b8b190231200640087f690eb385c70f4863816e05d43cb42b3831a0acc1fd81e51a21112677b8e731d163a7c75984488fdb3a6c1d8c7ed1d5e0ec2224c7f30fc63c1422487ed0762218c757486b8ef21d7a3dcc6cf0d9a084200ec01d003604b4570444995e63bdc7808f190d0e18c41d187b9078218ec224862e90cf29ac2cd40219d1200843f948639d3639f4742486188f61e9c2fd451f9c7e2d6c72042e78a3e0b9a242caff090a078c0e948559006093a426c5e30bc20ff20a7c91b029d210e33d894d13c520f60db8b1703691b8e3718ae882a710c40a984208fd705ec0bf820e81e303c457044a98c8a27ec22642d1970e12a2098c2d10fd62bb2095c42b025604c422d48399ac215446b58d8085372b8463c829a906b18bc2d3c7e30b4d20b6795862e80d3107403484248af315fc0ac81468a93223444882108a7722442da85788a7314e429d42618242048c1308308848b361c2a48d611ad508f61228b270479034606885c29053083c05f85c2887f10fc57f472f9aee1cbc6bc4827849a06c2412c0b5016e083a411c7e31e0920863b28a070b35207e244841c903b122421248198bc61784108411382222c94089481586c21652408ca8514b1203e3bc8708901b1e9400182128a031b145318a5888a3038c2dc43878f8a17ea0ebcae703aa2c640eb419195d21b14280405984b601640884145828a114457940af815e) (q (ReplayFast.packedGroup 6 0xae2158c3a30561199646e866492bf237473b493d91ba39d2143c287133502f605e899a856b366c15a48b19a6226423f4c4cf13bd15b63b7856c8d37241c17a891306f62b8405d88b08ce71afc34d45b18fce2832047c87b12bd021e043808e802b004400a44f9876605dc231879284e7221c2d841558786055212ac4f904a902de49e89da805702dc01540e181c209ca1fec7e90ce5014e027805284ff1f2c13f406b806a047c0f0804100d50fee1fe83fa909b2ad43f8884d0bc6178442183fa8fa3241c3e84969849e24ac4f3480f9342089a328c651067504b66508c9f140604b219dc5b7101d03b64b48aed067611e402d80ed0d1a050c0d6486f859e261207dc0fb15d11ef644c87790f7a21bc4624a5f8ae207da52ec5b50a9d296e0ba8171041d25161618389128a2d7449945f78a16031c2fb824890c7218c127498582ea261252bcab50ff6278a514c6b70ebd22566c084f48fc339f4742419b86221a7c0cd821486a3237444a42a186a20a82394c72904291efe57989f90f5e11322d4c5cd173a16a21b8c91b0e850bde1b882f68f0b247c4eb45f78a1607f439283130a890fee49587a304210f8e02d808287b70fec273432386920d1c3f5832283371efc3d685f6832b0b4c078811d15e604cc3f0819503361e12154c8dd0552227a0daca29141d06ce1ed83e3036a2c4c0d9425d84ba2642446c88d132128a64fc867b0cfa24ac5144a5582661aac30f4a5395c200e412685c4915b2bd411988ac94a3208c1814a3f885628fa527c3cd076a22b24b7c123149d05ee126817b12dd293e57983b50b4e0182526c5511b01292e0a488b6933b3a6c4ce4a478a62084a521c7db0f1929065768479049a287c4b787da93830f341da83cb15e600bc4fc87af14e2270203ac0750b8128fe2d38406947b01dc387440795e6101c599840094771b8c227425588ee133c12a451d84d6092212ac38d04aa14722adcaf314e2156a51cc3fd0acd22b657a8aaf11592316353869504291dde4628ae8845705cc1158776946f27a435989c114e22bca501c0050c3d270635981b7028a11323dec7bd13811ab63f5823e82ab05c40aa44b78d5a12da016c02d0b8d27ae4f58a03141d28d655a87fb141d28ce1728f16945f07141244283809e0a0a4f6c0c700720e840e2882690d338fc4348e4093b71ae44ed48079c7e39044718806933b036c411478399fe2b9c68981e513d9164e07285928a3f267428f8782945b031c1cd4a2b9c66282a512c3cd144928a623d89e0944f1e7c15941bd839206f2097c12f025528961da864915e5288e74f8e71113e3a141e987ed055528866cc82b4943f2bb401c89b8942334bc4c84a0f93ce2ebc4f145b18b4616c2506c1311371282e724899c940b00e44134a038262111c4dc49ed856e0fea4f4c03b007216722d8c6bb0b6127864f48b8513d90bfe4fc893705fe2e144f449998fce27822e4c64f1332190c38b85c893ff0fec6ab456587f613a21e0c565078127d627484fa86b7208c7b0835a93df297c52c45039b2a0a821adcf171e5618bc3d242fd85fa2bb217fc9370c910bde1ad82f685fb0bfc58b82fc8933126428149e1926e278450d8b850c91278650d84d08f530c4414f821506562e543d485f688833c7c2208f2090cb1224573414f90ca053a490cab50bb624844eb49df899a169c0f182530361276e3288896938b231c10888cd8aea08c22b6c6030c02095c466449d8f5e27e44e2415583f2055219bc49d066d0e9e1d3856c93b318fc302402b806200aa4ebc9070fe2240a4eaca6f14d22c024e8c31306e90c7e1bb837906260c7c3cb413d871227e453880c50aa6168c495813c8c2f08442d9c5b30c2d273e57989c98f5e27e4538844c8a0325245578a810a01156e2ad8af2938b190c4b949c38a26145a3d1c7a3070d27064328898937b1ae435d8210937723642f249b995da0e2417b411382262b8a456caf514c622b227ecae914e213f24d9cd770e3a35e21ffc4af07fd24d67338934935f101c20186e3130526b63d784aa8fb32bc446c87d8934f2ba4538864505a1058657982150d3e058425b40fb94e203ea4cfc317097d156e37a855a8c13119430447b9865620aa367c6cd0d9e11943dc847b12bd18263d389410c11257e3d3860892b327e43f389ee929b24a42c6418395e61eb40c141bd837a2262306c7a70c19237e48f8902919b05140da46638656198a44cc84f16e2214a3e1c7c315e1202e48d8898900f219410a47c38f921f0a3e9caf5099a136c26447c395e22494374c5b7151e17c231dc63b0781169e26684cf15fd12063718a7107fd0ace4ac895f0b4d0aae4af82e50556202c46f40cb929a032c159444992be112221ac95f055504ee4af813a85d725644af82ea885b253406587d28607257c405428b92be201a13cc959129a032c46683030dd21f0c21a842d04f20a2c240451792b2145a1a8c0cb129a0d42332c9590cc90f564ac83d48093032c02442bb8196253415d42e381960b8a24cc0cb129a126211bc0cb046d0fee4a683fa8c9b2534326400b929a002c6a48d5e8747257c1d143c192be0f024cec9591cbd266e4a68d46932325346a248dd92b23982258c10911b9102e203840b09910cde258833706d5263e57a84c9168a13021bfc37716560dfa4c5c39901aa0dd2019c03305ed) (ReplayFast.packedGroup 6 0xc0a2e6cab50bb61e122cfc361022d155618b80b88a9f1adc2db8779113213ac387451d95d21c5c35c86350c01139e3718a63131d134e3718a630815131e3218586898302c42e6449b862e28b224bca71038d11c615a82be838f16944dd405180a2071c1f844418f2a23321fac5db07e9106619586af0ae60cb2122ce9b01b502e605c8244882702ec3cd43e983020fa21f1c7f31c6d0aa672682a8870f2364381432196f21c4a18fc8f101e9008e432802285bf0c5c126824885631adc03b8604855b139c52640eb8f221aac12b82d301d5099e355831083f707e419041cd83f60c820e2c7a7070d05fe57682cd0dbd040e35b80770dd9034615882de81133a7c74d889f1405020e41c850280eb328430f8c9e8047099c0118ab500ea2e144fc801f15e2142c3a087550eba1d345748a7114ba1f9c4f08941128611ec57080c70ab21e440418055065624c457380a3048a0344373408389262b9a02acae30b6e24943ca89c480a72e543ec40239b1a01d41338af10a9a3ccc2858cff0ffa02f40058ae1018e093402a86bf03ea07fc5748d4b1ac215446ac8d6f0caa361451082bf004610a4573402395c6322411b845f00462b8c2db8ae90d7e093406387af13f2240447b88f311fa14ec4f489df00a60b4c224859d15ce05cc1d081c5117e040c51b405395c616dc5748a710f5e22dc35588d50622187c33c82ad016220aa011cea70fce008c70a879f15ce124c0f28173074207147158a11117e27042a38d550012197c41c84bd0a06399c73e87c300a50156570824d018e142c1218ae680a73d84263402395d207f40ff824d018e00e41c484490fb60c544ef805b010605fc3cb808904820c7c0e6802300aa014a081c79508f5034657481fd03fe0934063803904060e243ed89df068e0c4c1bc87eb020603421a2c5a50b5e174217ec419082612fa045cb65098101e630f804f087501d657080750cde2b9a03acae1018e399c576850b1e662bc4570826705fa2ad45578f6100ea2b8c57384931c56385c67f87fd017a002c644823708be07945088d5b0ca635846b787570cb62ba46a58d5510720ad43cf85510f0613a427a8e370cba2aac35b87791d4e0e2401c8e171c3e2ba453889250b6e2bb42a68e7d0f86239c1858e3f1c82238c434886d068a01dc220870f011629ec46c807887031a7418a42b39282023a03acaed04ce0bf4159807510de2b8455a8203068e0c5a0c9c19303b101d61598ae104ce0bf455a850b15da01d416482cf062d0ace2858ae101762b9c122c24d02e614720b5c12508d9022e7868e171c3e33fc3fe80bd0016352c6ac86530536117c0f28a111aaa35c4122865b1c6e197418582b31c82201c77b879104ae03b203cc5a50aaa05ac2e8407595da0e244a280bb007201d400f837706f20d2403c84970936093404583e301d501d6576847100e90c1e11b82b685fb2bb457083890072007c578850b060e031c12682fd15c210a457342fd95c624942a786bf03fe07f457487db14e204cc2db82fd0d5617145738173074222fc0e281cd107a1a740a28313062a180426983808a9f0934063824315cd14f671b85179c9a24f206cc34706920364356451382e61f52263ce1f061738dc72686650cce2832133caf1003e099c18584c70fce283c32481b515d2167a263c49315cd112601c83890b8d0c2e2858af1003e2b84133854d1e6633fc3fe80bd0016363412680c706160e6c1f482410d7e07fc0fe8d6115d2352c1378d130aa2356468d86551ade361451082bf0892124c57344499c56151c3f380ad0cc22894324893f12863d8429e87db1c2a1e7c71b8e4d0cca2b9c0f287b5142232246aa823710721e0c28184e91c3e13ec282851312be145c3348e731d163a7c2638ea70012227c18983d3005e08ac224453d803e1f9c3248943015a031c126824104de0e6c0fe86bf15ce073434e83130012131e06487d08617254c3f38a0e84cf2bc400f8ae115da00e4304830b01021b3c2da8ae90a9e1d64578801f15c22bb401c86090616142c04086cf0b6a2ba42d98ae304ce0e242a785dd0436283c09884c706f20d1c51f8105020609343d887eb0a7928fe12685c48a7b0c5c29e46098a162b841838aed00722ba412680c7071204cc2e28a71003e2bc4304842915cd182657185b7124a2b9c1d08173048607140e6826f0d7e07fc0fe883d0d561f6c414814505fa1a741a38601062a131c1c0c14f06472b8c30f80770ae610ea183c0c715da0e241834135994204d464f430b8a6a1822183c2c305fa0c1c18583810f620c8a306c7f90c191b0657486c101f518de4a186cd0c6e192c2de4a2381b60f4a506ce33127a282c7448a2294070ec415549f595d2352c2a889f493d73bdc29049df81ea171416980c493b728fc57949a18cea03c24cdce8b1d3d2326464820e932307dc05886e6930b1f2c20b496f89d60dac5348a7b044d2376546894c8a0b14142a38a0a8d8717843e8459f8fce168c3618a710f5e27e42da86ab0a9e1d1439c81090b12167c38a871b09d6256c0fb87a90162033441585f909e2248c369ca8d0da51e3e08e8121023e25ba2facb730be9182650789eb0ffe11ea2f9c8d90be514d633d8609049d11f6189853486670d1c3c7401383fa004c19942bf88fa0afa12cc259057d196e23e865a8747096432d42b98746))) (q (ReplayFast.packedGroup 6 0x36140f28c89046e117c5088d5510720ad43cf800b0caa196c2d9814f1cce3d8457982551d4e0ed477c854d0922120c79987d3026a31e406584e909ea387c73e82ea832b276c0f187e904a6065440881ac83671adc54787c90f79053e5718779155e1ad4038894f12a219f402a40ed95c22b9c43284930a8e38ac2d5802315d215446b08cff0ffa02f46a58d591ade3614005865503ca0a6c22f8a111aaa20e415a82bf0cc200cc7538ef915e215347998e6707aa0bdc0768e7d0cce20043c183ae81db00cc17b80bb0f422b9c4328483092216ac011878f0926151c7158ae90aa2358467f87fd017a352c6ac8d6f1b0a002c32a81e518f20a6c22f8a111aaa20e415a82bf0cc203b473383d51ec22bcc12a87e71d4e007c06486b7076a2bc42a68f330fa6134c304840b038e276c0f18d130f06094c13184e904fa13d438e87f31c6e393449e82fd0932322c0b980b9104e22cc0fe87790b6e24940ec81b3094e00bc0a7804f1192105a1d7cae90aa2352c2498e2b1df2358427484f50fe638dc726893d1d123a7c44f88230c6a02e217ecef90cd220042a38ae91c5638847198a0b1ce23a2c17e8e9f081a227c2018823028a10d43008f010a5e0ec470a8e9b0d5e146a17bcae315ce219424985471c5616ac0118ae90aa2358467f87fd017a352c6ac8d6f1b0a002c32a81e50536117c5088d5510720ad415f8661006603b473383d51ec23a9c77c8af315e215347998e7d0f8606c633388010606208c44f8e9f1d1224f47268e370fe613d43c184e8829f0ebc20c40ed8b56008c019886515ce124c7538d4b15d212442418af11e66007c0648a63155e1ad428080db0f1e03b470a84930a8e38ac2a88d6119fe1ff405e8d591ade3614005865503ca0a6c22f8a111aaa20e415a82bf0cc21e7c71b8e4d0cca3c3457983a91df21534733893d0f0619a4274880109ea19fc70f8e33141639c47458e9f113e208c78b8f2b0c5e0fac06883c10c5a3c9c78a8f0107623a6c73e8e8481db02ec579825515d21adc1da8039071211b407885c505a6094c4d782d1085605141ff860881b72a143f386b715c61de42db8925069a1f8c391857f053d01c6557889080672b8406d8a1f003e2b9c06485ab15e2008c24984830922036c0198ae115da00e455a8ae90d6e2bcc5318789129e254440c838905ee2974448824d01da1714498878f0cf100ce5748ae115da00e43fd86b715e60ed40198ae115da00e43fd8ab5076a0fd40b9824d0bd6095417b8369036217142e087d300e100ce571878f00660e2417b83630b8211b40788117029e0b4c02b8163114a26ba038c07103c519e62ba8ae281b721942d5802315d215446b08cff0ffa02f46a58d591ade3614005865515ce079400f80c915e2124c63c829b08be28446aa8839056a0afc57087fb156a246c7158ef915e6153479985471242275c361866115c6322c42685e30f42032c44884e91ec213d473387f307aa38dc726893d0cd2036c689849881b7151c7158e211c66282c7388e8b1d3e0af4181882301b63a6c73e8e84817f093450281ff017e28ba331c7e715d916ae57486e515e106365708c790319159e5248a4513c514165248a450acd08ae726866481133a1404440c98192198c115834b1b1a2b9c0f28cff0536117c5088d610ffa02f46ad8d6f0eae28845748d4b1aaa20e428187f30016194c15f84931c5638dc32e84891e66142c7538af11cfa153443e8f610f0616ac71084f70cca199c3818aed1c2a1abc2828e7312be19e47428e9f1d36227c1d883d305ca10d449a8f028e0705cc35c8ae084572b9c33180c900462bcc1da8ae10a1605cc12687b5145a031c1d08ae30d7e07f40ff88bf0456290401787e706260022331cae90dca2bc2064c0c901b22ba22c2c5471c2d036628586e515e10326064887915e103263818af115ce124c48d87fb1c5615342c28ef915e63ccc0f28cff0536117c5088d610ffa02f46ad8d6f0eae002c3298d8d14420afc5748d4b0dca35546b588390a061fcc71b865d0eaa2bb470a8547120e387c3978e330cca282c4af8669019219e47338e9f1ce20af433186bf01b22b82331c70315e215346c68ae703ca33fc14d845f142235843fe80bd1ab635bc3ab8a2115d2352c6aa88390a061fcc2498e2b1c6e35ac3aa8e150e5e2bb42a38e1f1c66282c4af85851df22bcc3fd891b120e032433c8e9f1cce3d84799866315c20e8606383a08cc736340f28cff08be28446b087fd017a356c6b7875714422ba46a58d551072140c3f9800b0ca60afc7158e370cba35ac39786650a8e387c7198a0b12be19a415e8e7104de1e0c2d586af0a363a6c06d882306062a3c34a8662819305cc55686b50192240a3aacae70b0a2bcc23c8ae102e627b2064cae1129e254412680c88e071224573466384d6198c3538ae28dbf22a42ce46cf8f5e20aa35cc50b040628b2357ce2b0a8e270a356c2530b8918261c2839306f512061c2842a86af355441c42fd9df22bcc3348e8b0c1100ce57983b515da2ba423c848109a604fc1b4835700660c4a06cc0c7049a1f5c73e80d91d0a267417e433385aa0cca2c2c0230b09182640086088cf339f474445ab9ac227d215cc5ab0e250a6615c82988c931fc455a89e68c6b2bcc1da84bd0c690bf67b082fd060518d62568f61080e103418146099126) (q (ReplayFast.packedGroup 6 0x83a0bdc04d0732217c193416d81820c5206dc87d15e103666a58d55055a2ba2064c50d155e2bd203dcd81056900ce1278a38804705bc1094007800e0364574400795e216ac0198007004621e41a58ae10fce2bb4098894680e72a3c328402380462bcc23c8662800f2b9c249801f10ca00cc0648af10b562b9c0b6800715e63bdc00f844713c224dc43f847b043221ec0a7887906963ccc57081b315d221e457080bb14e21adc1a5844700e6007c3d780db00f60e341bd82f5032a0a8203dce2b15d215446b08cff0ffa02f46a58d591ade3614005865503ca0a6c22f8a111aaa20e415a82bf0a8e198470a879f1c6e39343328ae110f20d2c05d86090d6e12447868ea710fa3d845d1854d1cfa06b4333880102f601ec21f867f0516399c1a841b395da0e241bf82c90aa905ee57080bb0cea2bfc12980f50b8a0b4c1c784aa81b70bb41798376800f2b84578816d10fa007c4328033088e03244f083cd0b560d2c57384790fa6124457486b715da11dc43f887b049e279c5518aab10f22e8c03980db12c225744b1814f017619d43048aff03c6001c129826304fa25bc38e8691113a180206dc01f15ce0324019807315e205b42d5834b10f211dc23c8aed15d207944328447092221f44f083cd0fa639f471585471c2a358467f87fd017a002c2a886551a9635646b78d850cb619847538f610a9a3ccc77c8e6707aa036c33380bb0cea200430489db03c6094c131827d0e3a05ec1818823113e3a7c744893d1c9a38dc3cf82b5107235545088d131a3505b6570801f019216ac4328033088e2bc40118af308f2077c57481b31ec23be40b68ea70a9a2bb473e8e671c56151c70a8d6119fe1ff405e800b0aa219546a58d591ade361432d866107aa199c4008f3315ce0794175801f10ca00cc22380c913c216ac0118af115e611e40b68ea703be036c57383cd081a101c25680b885d70c0c411889f1d3e3a2449e8e4d1c6e1e7c15a88391aaa28446898d1a85531e7c29e41b395da2bcc4f083cd146212bc0d981c7080e13ac38b843303ee1b9c05887a883bf2b8400f88650066111c06489e10b56008c5788af308f22bb40b68ea701b638ac2a38e151ac233fc3fe80bd00162ba42a886551a9635646b78d850cb6198473e84771df22b9c24883cd0a9a01cc79981e5017618244ed81df04a60484131827d0e3a06cc7b08e6707aa199c400817b0606208c44f8e9f1d1224f47268e370f3e0ad441c8d5514220a6c22f417b8d6e2a3c3e487c3130e05ec38682f506c20d9c02783dc81b738ac0198af308f22bb42a38e151ac233fc3fe80bd00162ba42a886551a9635646b78d850cb6198473e8ef915e215344328f33003e032457381e515c6322406d87c3046e3d8422f8e6714220f546aa86671072200415a83030f3e208c71b82a883671adc4f08aaf150a0eac4a7895112d216d452e87450e1d05ee35b8a8f0f92261c2a7859f0e1905b657689e112362ad449089070c922b84361867d049e1f040b6835d06ce038c4f48281074e0a0a065c0990c86040a05fc9f90fce2782019cae115ce124c2d58ae701962bb450f82c9059e15540658aed003e03240198a1f05922bc443d887f049e16ac0d98ae702f608743ed80be82f721fc43d80550601053e127894300aa11ea065c01f0192219401980cb02f606cc57882ff15ce16ac73e814f1d4e3ccc175801f0192219401980cb02f606cc578887b10fe093c2f384d11286015410c8ae70b560d2c1c4837f05921552175cae90a8e38ac70a8cff0ffa02f400581e50536117c5088d5b0ca635846b787570cb619842a687831c2a238415a879f0aa238542a38f611a9613a427a8e1f1cce0c2a150cae914e215643c8832b14be0a7a02acae30ef20152052c0fd014a11ea0d9c1310fce287a05fc173017d06b601d89e90dce227442e885702c606563a0873b092905ee441888701db093c51a40cb81962bb401c8af315ce03b42d58ae900660d2c432801f019216c40a7848309220ed43e9840b09a61e3c2678af110f202ec1c4860908da0652065c0ed0f42358467f87fd017a002c57385ab15d2154432a801f01921adc77c8af300660d2c4328f3303ca032c7b0817b1d4e095405d86090926120c24883b50fa6134c4ed8e2b0f1e352c0f18e6704a6098c2a3827d1ab21c746b78d850536117c5088d5510720ad415f866107aa2bc473e854d0cce20040d98af10a9a151c7158d610ffa02f46a58d591ade36140058655056a0afc33083d518f21f0c6458d1309320a8471087f3035a0bf20d9c3031046227c74f8e89127a393471b879f1c2a06c601c83890b8906b627b893c82f700cc43c8af0826b1dcc38840ed95ce16ac579813515da287c164817302f603b20a7c88b1112093c2b34135826a3a9c00f80c910ca2b8c573849303ca33fc644823708be28446b087fd017a356c6b787570016194c2d58ae91a96355441c82b5057e38ac2a3866115e600cc0658e6707aa3d842a88ef91e661f0c5788e7d0a9a06c209ac03310f22bc2076c0bf1481032e4458889049e1412019cae10b562b9c0768aed0066287c16482cf0aa900ce0768aed143e0b3c2d5802315e600cc0bd83128067007c064886515e22b9c24985ab00462ba401980ed143e04c457680390712170457181b31c2e15446b08cff0ffa02f46a58d591ade) (ReplayFast.packedGroup 6 0x25245788af50ea61d74540848b15dd06e610783bd1311050e0ee81430371171e42e872a8b832bb448386de8b2f17b416985c682a713941da8152851739c4745866d100219fc2fa828a8abb2b8c13785b70ab90a162e08af284ff0cac34f864f1325018e031828504fd014e57885af11b22a1443e80530b2d1926542864888ff1fe4159408b95ea022c23f464990fa24fc4f7464182ba056c38445cd955e08cc303459f82ee1e4a2b3c09f013a1e8403a8ae2850f0a1c69280bd0ffa33fc5a08d2685032b8401d82808a5b0e24296413d827a2bba0a7c941029d0a36161828c864f0c9c57744fd849e159a046c08d0b990046008859e8197028406542b185622ba224eca710939083610684fc8807057c201440b90f2102a0d8c1b115c106b60d68ae283670b140d9444988922b82311c87f14b9071e0e38aee892f125c577458f90f61e8a280c87d0a0116064858aee87af2bd42c78bab0b010b061eb8af4851f0b04147432186421c4202fc26f00bd0fd61fa8ae2893f0b6424f45b38efe2372199c3c90665004e43f85b2801f003c009439f871e0e7a097c12f1d21158657081450c8a093402d862280ab0154108410d821a1e1c39e87510c0513be06e892087d32bcc77c8a5080fb2b8408e807d01e106460c884ee874b09ec1d243bb8a1e0fa2191c3bb0ddd09a61de86ee8357093c108892b118e1582097c2691d2504ae38b8322825304ac097812908b506960d281ab0b3118ce287863280b32b8c1cc804d00b1067e0d0819f0b8d18ce16b898a8b9b192c319426390f21732093c263024e09f22d5c5ab13cd18fe15081d19676074231acaf1151e16bc2f8462183ee028c37343d187a22bd22c5c55d024a18621e8c3d11762162a147c2a7051d185e15288da8c1f130c35b86a28c0f19dc37845f59e563c5c411889f0fc23a822cac3dd04b62bc41b082f5150a223c2ca42a383222a1425f404b8612098402540db81b6084a148c291054501865798213052a01822f5cae1006e047c2e245e795e2246c1f745e1902a0f722e1cae70d1a084c0a881d6842f056c13882168b8319143fb45b18b862bca2d5cbb313c9103657687e5088508e620688710471106e126841a8b3f061444d42ed8c8e2b9c6898d1b05d9160e6aa8d710ead15f648d87fb0f9221221c5c9130715159e23289c48a9f2b84576803900b6183a064c4a1019114f60a2825700761a2c0d7453b9e5618bc064452f93f6279206acae307320354477434d8ef20d32263caf315d217bc263452d92260142295c63d0c41023e3e6808e8a4704cc4c1451b873a0e4c0f1450595c6322c3d082e289fb1c8409b44f79c2a1aba064c6410f4a18ec06480d089eb0f341da87be871f0e3c57044d3878a207a02fc3610c0e0442013c6b300be009a268c90910cd11de4958087042110fe7868f031e2a3cb432080d10c7612841a889eb1e5105f60be846908ad0eb657881590759005616b801488331dcc2fe440d898621cc11c40db88b6012e1528426802b005457a8ae914c6012c06d83d115e1102e3f287d081b7005406d8af487f7141c15743ed86020fea181c87911bd005600a83bb0a0e1bba17ecaed0fce0fb2179c1bb00ed0a8613782f283232a4c578401595e627ec5798ae9002a2bd43628763032229c4322804b127e21842c04015878a2bcc4fd8ae905fa1adc00a85090365005600a8ae90ec62bcc27e85a315da1ebc48382a0802b2ba43b18af309fa2b842d1801515c625142838399018e2bb43d7857705410bf657989fb15e62ba45388645089a1ebc576850703650056574804b05fa005457980db0d8a189a17ecae915e6005453886450a120f14579893f0f7e2bb40d942898ef228a20c7c5db0d510056570801515e2063c181817e831f2ba42d98af314e219143b1804b0f5e282422686770ef21adc17e401595ea141c578834b10f2251c5788af50a0e0d2c43d887f0d622bcc5748a710c8a1d8c025830315da1ebc504844d079a00540c784bf0d6e2a4c144428d87120c4c209427584ea0a320a3c57f028d100e0b383210df50ffe2d2810287fb1dcc29941c592760712025c04b155e2bd20dfca63037d0f661ec8aec83f71ba457841cd95e22a3c3ec404b878a012c16b80c90365012e16b80c900961bba0c3c63f0561012e5768af30f5e28045748a710c8a274c226401585ae00540fd81cd0182083c0c3804a85130cec0a6828887eb148c5bd843a87a32bd436888ae8757062c1d543af8f9617c21d5c50f08ad0a7657a86c50b050a16142829c86072ba41818af10dc90c0e16b8ae904f60c0c1e683bb15e629c425443038a0e0c0a1aec5e10a750d4678683a90f010c0e18186ee864f06fc18885f48097012c3cb430b8602185a181c1b306062bc443c8af304f627ec574864514e21134576890704f615f4150430395c22bb4579827b13f62ba43228a71089a0c0c5748af314e227ec13d8645089a274c579827b13f62ba43228a71089a250c4a088c70d510c0e57182af12660d2c1c780c50b460a820c7c18f0ce50bf63af818f8bae11ea0c3c18f030d0bde36b8aec85e705740e742ed83ca2842175c70b0e1a2e2a157c2d70e9d0a1614282ae855b2ad44018902854314ac23d428995da0ff418041df809e15820b6c3d102d906ce234852c835b1de4144419582a210c42104187830e))))) (q (q (q (ReplayFast.packedGroup 6 0xa65748a710d6e135a012c02500520452209c3890825115e15388da826f04c416b82cd15da0cac3a18af0826b04dc09a836a853b0b34283845683a32bd443e829c839f07440e741e9904607a2297c8b515d9144e0bb86a108c624fc579450f87120b0c49945098c3a1742281c38f04a10ff6190877b07f9116626184590da5131e10e892a898b197432f89671c6d103e6a58582856f0e6405d84c4836f0a6c4468783036d083614d82b6826f216c42c820d081e04da23ec86f08f91316396849f13a10a7e3f3829e822701341cc81128413177c104448b95e61eac4cb833485a336341688502890f346c508448185a20ad219ac33515e506de5748d4b01b207d40db44598ef6130a18fcaef07e20e2c2cb406d8b8a01b418f445183ea144a02dc38d0901009e2e2805b004d1126577887907e110f66b78d84886f26944d58b0087af11ec29743d19c56151c515433b8ee61d7a0f0c1450d2d076e0638ae0808b01140f081da84130574104833a86db0db457343b781be214a0ddc5b7123e06ea0acc7790b6e05621b6c493039d069e0d38cfe866b16845bf85ba85ef19ec05b42ef95121df450c894c8303060457a42619436295a119c0c715c108164a8823306da1baa0f7c805046106e61e281b883db098421b843d0ce907ae428832d130907a678b86810a75079e42481e910a105a657189250359043e388810f0e11059e57983b5085610120a4caed02921afc36286cb0d9205a4570892b02ce079c126824315cd079e287851512d505a6294860d15e1052657687e70291059e0638ae082932bb45308ae1018e079c1c58911121e052457681e714c20f4419a87af127e0c943d7864512e607ac0e481ed02ce19142d2860082cf08544d5855709e105263738727040a29841e88ae1066a1ebc322893f12e607bc0b381490076031c3228169049a04cc46541499602268c10a85a502921792102c03b0c8a0934099860083db07ac0e481ef02ce1ca427841e794c20f445768ae1018e0cd43d78645127e25cc37a86df05ee07240f38167042a169452541e78f5e2984322893f12e60f440f682d315c2081417781e70aa50bbe12682ee840b298410287af0c8a24fc4b981c907a207b42d28215135607ac58087af14c2191449f89730392155c10a4335927e2a9c52c8a7e840b08a410283b683db07ac45b86ed03da079c19a43d190fa2bc21dec87d15dd0d1603b8311068a08521d9c94b0b1d030e2d788d911a10046061803100210eae3e18aee86af1b44435431f80b615a417c42d183ea0b2e5748d4b06ad0b1635f86c50639060649f818083f729c438d88ed1352089a0f9caf10f7617c20f8caf106221eec43c85e683831c1c19541b988d20b1424341b79ac215444b8418194c20f5a0bec707053d02be23d895880df01bc57740a785ba0b6c0be861280ff285450e84c280df0604570824d0bae01bc28784f9059a2bb416e82db015e04c41d980a70ea61cfc2ee874b15e221f444085b7124a0c0457a81f1043a03f418b82a315d21b8c30987070676056438785f102960cac3dd82d100fe04ac450889d063d06be33886390dee18120c0c06f0a1e13e416d80af15c62bc443e8af501fa2b82057caf115d201bc28786e509f20b6c0db818100de029c2878ae90dca13e416d82dd062e06bc16b82cd02620ecc3a9874b0eba175c2e98ae1112202e449285b715da1b9425f82a3061e0eb427585c7082a02ba0dbcae301fa2b820d7c349062605f60ab81b8815f26dc373406f8a1e02bc579875d036e2bcc057806f068e12241e2834902fa2bb40d78ae313f22bbc57485d315e6175c23d87af15e229c4226863d015a231a0dbc3d115e106be07e8ae082fb0b340be40fd8aaa01ce16e84c480df0f140578aef15e612243a9873f0bba07cc5778af30bb62b841658aed0f5e27e45748a7100de18f44a1844c80df1d4c577873f15e62ba45388559030201cc2ed8ae105962bb44fc87af098e09341e280af0912177446380010fce0cac296859906f60ddc01d82dd13be04cc18b806f0b12269c12481450ac2097c13681af036e11640e080fc83e72b8c5748a710f2215641d58aef15d229c41e287af15c202e40fe81ff03ba07ec47f88f503e50eae576846904770b341d541f38de6160207ec4db00d102be57780af10fa2bc2057c23b15c6176c2eb8ae1049a2bbc0f9834b078a143c57980a70ea61cfc2ee8ae914e21e442ac83bd15e629c41a5850f01fa07f40ff82030c262bb41bb89f90f5e11ec1c7844d0c7a02bc22843bd897e2bc42ef833b06020534360863d05a62284226844913f22bb2165c2cd128d08ee5708aef03e60d2c1e2850f15e61d4c39f85dd01722ba40fe81ff14e207743c8855915da1ebc0fd887915e107ee576861313f20ddc3f3832b071e173a0f9caef15ea21f457841f195ea0c5c04541dd88d20b2c2cf40a795de029c0fa8af5047607cc0f8875d0ea6184c27c8af30c4e21f457840a78a1e17743158ae080e717740ee850900e607d43158ae080e72bc405385d70ba61d4c039892504221f140fd8aee814f122c57087590bba07742848ae315d22bcc05b83bd03fe07f457887c90c2613142aa80011436206418a831315de2bb4405863306ce23a40538210891707741de81ff03fa184c0ee850909f10ef60ee850915c602e457041dd95ea) (q (ReplayFast.packedGroup 6 0x65e0d1819703b109d6270839d04e90cc61f18330880b1b8c0a284048bd3387c19444d589aa1d0a2f0c575061516c623f830a8767004c1f6432987660ca2145ce690515166e50d884287870f0c2d844539246245c30743098ef61dcc4ea41e195c6024408e83dc82131d942cd401995d229c4084876f03c2180200bc019002e2b8c18480bb08a510b65788e7d0a9a3a1474f8e9b144504be0978f008663145c198842c83d33a243348e9f1002227c0f445d389c2136c57f41bf837e2bba2beca1b0af916ee33d89e48b1b2864544858c8b2f02c42cc441f883e2d94211458f8ef217a229dc70f0a761c3225ac7a1009214dc24080b888d33d8425a8f5e882311a414e43df845602d42084037871200da194c517085a02d64b38e3281272b8c049804d061202d41ef42fb8022083a175caed06520bea150c70f05420baa14dc29b1162344c106439585ea0e545ae8378888b2bc42db84c480c3111403041cf839e2b9a0b5cae90d6e15640b582848ad31cf436088c683c3095c0f0456395ce19ba2aecae908fe2464108863d0c0900de01b82f8825f0ec40978e9a8a6f28440f244e995e216b42f944c595e224942f844718f5e241c2e74405880a2d3c200408f9ad601ea021c08f042100b6021802c835f06bc4588d13060d117e17783570ca616842f040498ba20122216ce4f1279104e727895e8823393c33243f99c9a257a1ddc7f309890ece3f98e38850f1e7c262400b850e002a05ec0bd1ab10d5e05e8d5a85df02f400542ed885a13a2166c42d1aad0a6e14d845e846f0a6c32341af846e117a086c6cd035d029e0bb80a68203040408642cb87f22bba163c2c30825044e0898ae2837706ec57842b594da20820f8c0a103e10256135855c80230b1c008408d812a023209cc17102710a162d782cc84b32aac177406380ce018a11dc7ef0765071643d81c4840b1aec311408195ce0a6c32380bd01022bd43378d610ad20bb42c782cb08e1062657888d50f6e0fba096c5631036205c19340d381a6142c05c8555068e080a06cc677140216aa040c08115ce03641e6893f15e61184244823a81b3344c14380d91b1a062406c812c831315a412c8a210b42352c6ac412d81020eea06ccaef155e1ad457840819a260a1c14d82ed0b2e17d4689828705360bb42cb80d90bda2abc0c48e17140219dc20887630d8a344c63c8ae7025a1e844bc8c8b050a1f8c4a8875f0c1606ac3f186c5010214dc1028af0850b2abc344412d8bda2abc0c48e17140219dc20887630d8a31e46898ae715c632244bc8039049a05cc1ab85d70fc6231c15a808d101204b40a18284856b19dc55785cd0ba60d5a06cc5bb057e036415a45f58f0616ec15f80d9056917be55787e306ad17b6689828705360bb46ad85971b1a09645108d4b0b05178651082588313062405e829b0c8d06260058d4b1ab2194c32d85e10b05034e0188189059e034a2f0c29b05d9174611b86468b77356c6ab89568b530f142cf45a19ac2154421e418f956a063a17dc29505f5165e0058d5b0ca5050e23c81428b1f356c6b787568b132b8c64587a1009116061bc829715e115a66b0800b0caa194c2a88d4d1ab113de43e8af08273055c09c43e989ee2bb2010cef90cd2200401083e88ac30b5c499455786d62c0450b88528a772b9c137815d0c7d147e12d82f50bc1135e50c823888ab16a457641358ef604d2229c04107c10d0e1a18ae687f329c44d6417f84f61ebc0bf42c195ea21f454282c0876f267c57a433b8d6e1d8419d4337876e2122166c5a50e3223642e8423f8d6e1de435341658a3e282a0a4c6ff00a103ce576885d132100a6570802908aa0b7416d851104ae2ba45788741018e08fc18b86e4805305240798029028a2b842b040f381e62bd422a82dd05b6144424d8ae0829305940798af515d229c41668aed08aa0b7416d85110c060524159849b15c10ace5558aa3066d05960798af515d229c41668aed13a614442d282b307f22aac5518149066e0cac26b816509390fe6570845505ba0b6c24d42b395d22b840798af508aa0b7416d85110daa126c014cae905ae0b3457689bf139627745558aa315e20acc48c80290c41052657080f315ea2ba422a82dd05b6144424d86b715d205242d285a313ba0b344df8aed0a2203cc57a89d31396155c24e853b15e105261668aed15c20b7428880f308a6274c2b08af515d229c40a287bf0b120fe409f86bf0f9d03ce57482cd15da1ebc225845505ba0b6c4df89dd0a222abc0a480f3059a2abc57684550a222b845748a71145a1afc2ac8791065503ce37385cf07162b84063824d007604cc516849b01e61afc57a8145119515865748a71059a2bb422589bf13ba158435e814901e600ec2ac87910ed915865748a71059a2bb43d7845505ba0b6c4e989bf139627742888af509362aac551856115d20b5c1668aed137e272c4ee86430ad216941958af1056618842954569859a14444ee89cb137e115416d82dd15ea126c16b856915d2190c1668aed06561f7a2b4c6e70ad202c40fb8af08ad30b5c1668af115d218f43218a7115da1ebc3108311060217b22b0c9730052158457486b70aad158635b858880532ba419b80288aaf2ba42d285a315ea29c42f78af10a770b3457687af0b9e1b9c16b82dd056607dc31080b104220a7c10e83130d35) (ReplayFast.packedGroup 6 0x2bc42458aef027a125c05581610b91040e0158aed133200fa06ecd4b093100ae015803f075500ae05f801915c22b8c01581fd051902fe00c81f515de00fc17b80190d7e02fc01f87c315c203740698ae2817f2bb44fc87e70f5e02fc50d893715e2133c3e48a8f07da188413f88310c69037601f82f701ba2bb41ec808a81bb286c1dc82a101da0d7457840c186ae103c24040af8f6e0854054c403093901ee5518aab047100fe577801903ea29c457880a900321afc0818aed13f21f9c3d7803f0aea13bc009863d128618dc47584f512e611340ae843302d61f1c057802909f100fe7338ae1003201ec578810315c639f42a68aed0a8e31e411b82ef1ac2154432a8e150b12322c29b8357081e196c2408287007e03041fd8e2b125a08ac33385171d123a7c753889f07a605dc3d083f11ec23c340f2804f1a9603746aa8d6b112a387c7198a0b1ce23a1474d83b105ca3c5c343843f05ce14641f4823503fe07f430985a91a2607640d3849882d7007c42384250bbe0752060c04f15c200fc16e8019068e0c5a01fce6715c201ec571801915e2040c5768e1513f21f9c3d780bf18f208dc2c485370aa20d5c207848105de358432a865b050e030479983f11ec215340f28e7d046e0bbc6b085510caa0d5c207865b09020a1c1ea866715c6151c753804f1a9603746aa8d6b112a387c0448a0b1c6638ac11a81fd007e262a060cf331cfa151c3f389f907e23d8423f854d14e23a9c35f83470696399c311849707aa38ac333892d0a2e3a2474f889f07a60aac1d88e9b1d0a39c45058e331c3e06dc18b87630c8a0864060821108f618dc20c410395e201ec00c8ae1009e05ac277821d0206080a0b5c07b15c2034c57140899cfa0ca47388e89085a0222081c34906261f6c34e40dd9a962b846b08c790aca344c28240a98cf602a457884ef15dd032e0ac817c81532bbc03d80a90cee03743f389f915e22b8c33d83010f5e032c0698ae0819702fc141857b0a4a0a042cc847f049e125c19585a314e2081439c80ca81bb2b8457180d315d9033638c82b880f701ec57740b3878a077203dc07b15da022c1318af081172bb43f889f90b82028c3d789070b9e2ad441988310116250c4a0881901b9022e57687f113f2170405187af120e2ad41df83a6805705d4015407b95c20e24045857315e207c42778637018e01ec529408b8542022c05980cd02062bc41ae8454821b2ad43b289f709a1022e00c8ae115c600e453886bf071202ec0758af103e205ac10a40198032137c3e18aee80f7187c1a2401998f208dc570808b15da2bbc20884df017232246898d1b0a6e0d5c5b885750ae60a84799803903ca3a9c0408e17009e154435b877915e2153400984ef0b6e0fc423d821d0c6e3d8473e8381058638ac6a58d55003201ec18382e319fe01d43b1810c80f7158c2c1866107b6358403d82e087030e0434e86dd062612fc1518570821b04340f940198fba006c00c4571861e07cc03b42e1858638ac4968d4b0456159433388951c3e38cc50583f91d123a7c44f83d305560ec474d8e851cce39c200cce3f0cb20b842d287190031137e5708ae30171133e5788a8f0f9221fc2da88e9039a03e4418819a88ab2bc443c8ab50ae21fec23f853508f603b426c86e1107628744fb85330bcd1046570841101722b8a208c41115e1112642a88628823247c57780130bb62b840458aed00722ad43fd857508fe13bc1c483030542246423d85bb049a241448486e1088e031c099845900310fde2c78ae2854312241e28410816315bc1d940ab8162037c3d781b313f202fc22a82f7047602ac30a830b0ac22b8a10dc9070891057e35b85af0e320a82081c7610ee61c542fe40bf81be165a045caf115c217d4577808b017e250c4a085f501162bc45778ae102720c4c10c830b01722b8a05fc34b092e0ed4027813906260b744cc80bf0832007c24e89b10a86057a060c5a30bca2354081408b8bda17d41da8af115de0fc418e808b07ee133c49384e105461ebc53889f915c204e406087e7043618dc31e897303aa02e4571421b95e22bbc57084ef01722b8a0eac6b70ef211145b8872307e620ec26f40c1876a0fc43e986b715c2124c19980cf093e0304107821b0c0e0944281838503c6189c33d889702e60752313c3890f5e29c44fc892b0a5e028c180852d02be1272303c7af13f22b8455a8263120e1fc43038ae313ca0b1c05483a68bdb2bc45778ae1128613bc05c8ae287e32abc49f86b482bf057c4d589a50e2e1ebc53886b708061dcc3bd84f107e217b41fe4623908a20dc41f89450d220fbc37388a30162099a306c4f10a5d17962d1887f0bc917d65708af115de17d44a184ef01722b8a305cab50c07206420545f595c22bc45778a710f7e18f427780b915c510664fc87e70656278450a8a1d107621041f788d311ae0c4405980cd01621b3c48884f109861d8420c44ef88fe1782208c17708210b7616e869c87b315d427743a787b2167414183a7050117ce1da88fb0539118652183ca853b1224230829c89af278426b85ce81bb03744eb41d5809e05740ea45ed95460ad22c6ca8f0d29060655781808647130c19041119246163201bcaed05860cbc01b40cf85ae141c191403f95c60e6439680cf007e04420dfcaef10fa06fa0d1c9f908f627920cac19501b5))) (q (ReplayFast.packedGroup 6 0xe0421d40ad91b2169424b82cb1102140a055c7791282250c46382970b0224bc09e409d95c62bc405b81030571010e577803f02ee2bc4014806903722bb41e282d70f2611ac1cc80bb02fe0aa424f8a710d6e1f9c0558561055e24bc189852d0aa6031429c86430806229a01fcaf100522bbc034803f00862bc40148aef00d200fc571892500261de42db8a710d6e05fc1508aed13f21f9c081843b0702027457187790d6e2bc43218403029e25ca04ec34f074a186c06685df151a29ec0ae84d30f9621440f3836b09e20422034caf5150a074201fcaf115de00fc00c80690f9202ec49b82a10fce27e450d884901e6213c04e849711b21694440839f0595027634f849d065501a61508aec807f2bc45778a7100521adc24483c502ee05fc1508aed0fce27e408180ab007e1d94056885d09d602c404e821f092e16bc46c85a502ea21ec44082cb0c2a204c1bf844b049e18042b6863d0d1a0c04118873700d102c61508aed15e21adc5778a7102fe27e4081803f0eca02b442c876100e60cac32180b10b0e13e416d855480d30c84187815d00d102c6201877b086d02b612b817705422bb43f380bb03ee1b9c2e7803b0c2a243c2b581330b8a02b409082a115da1f9c039848904ea0f1405d845d08ce07b42e981eb103a0e7c0ab8312815b14f403f8600807f2bbc53886b7007e2bbc53886b70f2100fe2ac802915de05fc1508aed0fce27e40558ea71cce151c71585511ac22bc463c823705de195470a803f19fe0a6c1ab85a10cb619841ea810303ca3c342a686b7065607dc73e86670c9227347b08d13041a27fc047832904f2387c74483d11d3e39c444f842d1d0a3a6c1d882e51e2e1a1c21f82e70a320fa4170806f051102ae5768a710d6e2bc443c890706ba02ac205821b016201442f1885b09d60ff432580ac807f2bc41508aed020627e43f38aef02fe01cc05d8a710ec61914192809f007e2bbc04c403f88860d3c1cf83470aa900a601f802900862bba05bc49f05ae06cc1e7816c80871f0c571402995e200fc5478ab50a221adc05d8aef0b2200a416b848d0a1e0e6402682af02ee127c576857702be0d2413489dd047d00a6578803f15de144435b859100321f2405d82a115da1ebc0718af115da1adc2c889370f92144400c87470e9202dc10287cd00861bf44fc8a1b109e2a8c01484f9021d038e09b81490d6e2a3c383858d15da04dc0cd87af026204040fb8923122e285c4c68323140e2444071414982920bd42bb822c829323a419683670f9a273405b4137951e16340e04101951e16343838136807f1444578803f05ae2bbc53881490a222ad401f810115c62bbc0bf82a915e2004c24f8a710ef216dc16b82a1137e2bb44ee89d313921bfc31e8103028a17742eb88c7060211dc24b852d0f6e0de410a82f507020fd20a4caf50a260b020a2c145052e1514007831282031444578850f055e1584576861515de29c444087af01be033c4fc89dd13a6052201fc511007e2bbc0b4810302022bc4571801314e2175c150816115e9040657687e715de2bb457187790d6e2bc44fc81010806274c24e410195c624942db877915de0fd41c08aed14e204041a7438181d20e021d2caed15c616dc492872307e60d3c1c0c4150dcd05a6578810302d100fe578803f01bd0cd632184030b0d00fe19a8aed01762ad42888af113f21f9c4e589d315de29c43d7802901e613e437f803f062207dc19584970b4a0d2c21c82ca8687153473383d504f219a45768e151c3e0f4404443399c3e0f44044409f813e0ffa19acaf101be0a82191c6b706450cbe33e80ac865306dc05c40ad8a9202b410842e195c61e846458d4b09310ae648f82aa856b0d7422442ab95c6176c0d642a995e2033c06f429387862bca0edc17303b621bc167878d009e06b2145c34906261cb444d428383fa04e2047cd610aa2023a09dc1f710a21f2c1a1402b9df22bcc7b08af51ce63a2c74f889f104604ec78083b100563a6a140c5471c5624b41158f0d15e60ea477c8f611c3e0f4405a828b0a9a39f4010418395da28040c1427f8eea110a13cce1515da38ac2a382a8803b083457685471c5638542b284fb07d2146417385211e5212841f580d10782152c00e827883072bb4483840c812f026435b87630886025c04f85a50e320ac4258868f074904d670f83d0821f2bcc3d786b7126e060c19a897f1302265409a810e81572a94055423f8ab62bb211ac3390b7d060e5798a7103061a7c25b40b587f202d420941e9865e01aa0c3c3bb02d60f540f4413b8276143421a40a1859207ea04cc763013202840c3401d9e3e3c8400e8567101905ae71583e302d507ee01c8479052626e20eec8c70461076627d81659c4238cc0b24143849a00e40a141d5812e026440341a7813e028440341819ac2154406e417d8032037c578417595de0c442f2416b8a2e16142f441618c220b02081c01915e2037e57a86c5030102fe27b8a85075902c62388aec814715446b089ff1ad622546a585648117037c260402b9cfa3a1200cc01903ea2bbc0458779007e08fc0158aed05ee006435f8af104b202c40098a8f0b6e0ecc2c6819b125623140fd86a3014621cc38a860c8157243415a408b80562bb44fc803f05ee02fc49b801915c22b8c08180ab0056022c57740ab8ac20fec067834b0972) (q (ReplayFast.packedGroup 6 0xa4007899915da2b8c06980de810b04c43e4847508ca00fc474407b95da1c6c38a84f109ad01a649b8a1b13c227dc02881c5151e1adc507824f040a16d43a280f902221c1c307845309a9014649b89f11426278201ec259126e286c49289e113ee03ba007caf101be19bc57880df0a1601ec5948af1010a16dc0348aed15de098c009800f0d6e1ebc4fc803d0926127c53880df0206014404387f5125611ec10e863d0b7a0c4c3df897302ba02ac1ba843305ea0ebc20f408795da098c59480ad071e16dc3bc80130d6e1ebc4fc8a7101be14bc37a85cf010e2e8c43d892f09560bd414b879501ee0294295863709c625ca043c5b70ef21ebc4fc852d02b21ebc4fc85530a5a22f446086370f2a11da03dcaf101be142c03d808500d22bb45788aef04c6004c007803d093e037c08180c706ee021c2db877915da098c00986b713f2037c1bc8377015a160417a88810626175c062821d061611ec1c080af08ed021e2638312810b2bc406f8ae30a16014203dcaf10052037c0288b5d0a1a00f40078aef00d22bb404f837c80a300f41cc80bb001e1adc577806915da1ebc4fc849f14e22bc406f857700a201ec577806915da2bc40148ab5013d01ee2a2892f00f60c4c22789e9043a168c495407b81760e6457685770f5e27e4249849f14e215144978313089e08742d1892b027a173c110879102f6095c152830c80a302ec1cc8aed0aee1ebc4fc879b06f222043f889e901d60142007caef15e2003c33d867d0b622bc406f850b15c600f416a8af1093e155406f400f818e2bc406f806915da04c40428aef0a161ebc4fc803d093e003c576826305aa04c43d789f914e20e3c1ac83550dea173c05680870e2e01dc2968311039221ec25586d90db625cc4a1807b0161021e37a85b70ef20fc435b8aed0f5e27e453880df06421c3c18780ab066a16e41e683b6801f003c01d89e9122204c457689f90dce2bc42db877904c6004c16a86b70926037c081825111020d2418983cb14b608740ab80870f96069420e84b3061e172c03b8239034203a449480b70189021e04381dd08ed003e042802900d22bb45788aef04c6004c09886b70f5e00f453880df01da01a45768af115de021413186b7007a127c06f851504a20c4c57880df15de29c412687410a46003a076c24d034604cc2eb89770a1609444408267063d02ae1da895507ca1e62042caf101be142c571803d05aa127c578855501bd012e0f6849300960544210406995e201a4042891f015602ec1b98103055502ae03480850bb609343bc8af10b6e247c06f81b10b16142c0be408595e2037c28580c7007a0b0c57880df15de01a43bc8103128a0e2424f837904a20c542c082f51102087446380c503121adc01c8a71049a2954529406995e200f406f8ae30a162bc406f80bb05860e2424f879b068e155201ecaf101be19bc0348aef15e200a423f8a71007a004c3bc85b7124a093c063824d01562bbc578802908fe01a401e80850d6e1de40638389049a00e409981b1124a16dc53880ed0bc218f44a185bd0c021bdc0f9812a81db11fc009824f124a16dc3bc86b714e2162c06285d7118e18a423d863d01f61364300876513e21162055caed13f21ebc3f381b513ca068c50e8a151286175c2ba80b109fa0cec2c58765007603d429985c505a60e3c25540858ef2031c12681b115e224942db80df024a041c28581030c32176c463821d08f900f657880df0a162bc4577854d007a2bb401480691a26027c1f88f6101be3ccc7338108807b2bc406f850b00522bbc578847f007a2bc401480df15de01a404f80d315c500f6055835d01da00a45cf8af115de02ac1ae88790a6a037c571810310de0e2405d8069007a11ec4be84d9088e05cc12685550592153a01eca15143a0d7443c85351236043435b8a71010a178c0f782ad0676093448283190a6600f403f8a7b0cae18044ad896509b102ae57880df01a62b8a04fc47f0c060d744a18100811319a47b08e67011101a657880df0cde08dc17781e51a26346c50883570ca62bc40878aef0a2a040c71585a1013e2bc408789250a2a031c35b810315de11fc538838900d22ad457880d301bd01a60d680c50e7a231c31e80690155027e5768e150a8e196c330809f19fe08344ff808f00522bbc55a8ea7155e3d8428a8af11e66028c1a1409f95da1f9c3d789f9002611fc53887630c8a06ac192809e815711fc463863d0e7a175c0098aab14e215a42ae82d30e361c5407886250c521ccc055409f813e02aa087cd1315e2037c3378e6700522ad45578f610a2a2bc4577854d01be3ccc084c1e518f208dc2c48a110a0a27fc1ab8957011e028c0b582ef0ca60afc1dd83d50cd23a9c08480d315c504265768e150671028e0f280a282031fec55a89f90b760cbc26c40e38792115a062cae30b6e0fd205bc17102ae075a058c8c7051102ae49289430c6e08543d687bb12e607240218b9f109502765768e15026900a657880df005219ba034cae30b4a16b4376814107e9010e4928850807f246c1ca402995e200a428380de80532bc435b8aef14e200fc154817f00862b8c3bc82d7005201a404e8aed13f20cd4009849f04c6040c06380ab139218f4056892b15e22bb40818ae304c61de42db8a710156272431e81450bae231c18085fb0a5a1edc1bc821505ea) (ReplayFast.packedGroup 6 0x2041c483a91e1a2bc4577854d1d4e3be47b0805f1cce0d241a3818714b6093414181b704920c4c3ed879c809319f42eb87ff088100ae15081e515e20054577800f01a6026401f8af30a160e243b180c700e6399c64485d1124a38ac73e8f33076a1adc2a68ea7005600fc28583890ec6031c0398677124a16dc3bc801314021f9c024888111ce04b404289250ef21adc009875b09d20a140e380cd151a1f0430d861d13aa01540a684dc810b0cac10a857301ca010c35287c10c720152024c38900bd00ae70b80851102239c03a8c790092284401088070b4a00aa042c38900bd01ce49285b70ef21adc2ef830f03e604ac529406995da1f9c039821480433d842a88d6105de19541ab85a10cb619841ea80210a2e24b40478d4b1aa9017e5798377124e0b3c164831680a73ccc0c3403f8cee1d8c55785ef0d69005600a8ae315da034a015caf303aa069c3ee82b102c610c420240158cde2b8c00a849f073209ac0b9824d0bed0056285801515c6003c57984f905b603f200acd611916174417785510caa017c70a801519fe06bc1ab85a10cb6151c715866103ca2bbc57880530a022b8c2a68ea7001e3be47998c79031a12d4051892d1c3e08ac1e880b50cd22004753802b07d215446b08ae30f42322c68980dc802b2bbc029805f007e01a400a87e701b101a6577822915e2286c3f3811914021d8c35b8099010a0c04310813710b2216c19587730ef616943bb40538a162b8c0078af300a613e416d80fc80a72b8c034834700a6127c2aa406995c6014c1cc849f0a8a0b542aa405380be014c01f8aef1d4e352c73e8d611916174417785510caa385467f81af06ae168432d85471c56198479981e5001e2bcc1d48f0d15c61e84578854d1df235540478329125a387c11583d10cce02d44008e890cfe3a7c44f88231e2e3cac31783eb05320f0431683511e020ec474d8e851ce60fa463c8d130931014e571800f15e6014c27c82db01f9014e5718069068e014c24f855480a701a47338aef001e017c70a8d611916174417785510caa38ac2a38d131a3614dc1ab85a10cb619841ea87e71cfa399c7998af3076a2bc42a68ea71a9602646aa808f04f200847b08469097a12bc53180530272150419582190e4e05d42e6406980d22b8c1cc849f0a8a0b542aa406995c602ec3f38f3315de003c02f8e151ac2322c2e882ef0aa219545788e2b0a8e344c68d853706ae168432d86611cce0f54034407b89260652039c32b0e4d01a673e8a010a9a3a9c6a580991aaa023c13c80211ec221f4542805308860cac1cf872701cd017e57180d2807f2b8c01f839900f602ec0348349068e017a034c03f0a2a2b8c1cc854505b20b542aa405f95c601345788a8f0d6e1d3413588ef030a0d84320836c807f352c0078ef91d4e01cc73e8af115de15347338e2b0a8e358464585d105de154432a803f1c2a2b8c05d807b1102017c67f81af06ae168432d866107aa199c4008347155e3d8428a8d55011e0ca413c8e1f1d120f4474f8e71113e3a144118e9b07623c0421a80fd1e65017e03482f50fce08ec5478b850d6e02142c680f90e9216d402f81df10ed02163f38a1b140203cc3e481cd04762a3c1958311081218842da887680e7352c28a8af115de01ec03482f50a8a003c77c8ea71cce38ac2a38d611916174417785510caa00fc70a808519fe06bc1ab85a10cb619841ea854d1cfa199c4008aaf1ec22b8c6aa808f065209e470f8e8907a23a7c738889f1d0a208c74d83b11e0210d4799807305b61552042c00f1df23a9c7338e2b0a8e358464585d105de154432a803f1c2a2bbc28a807b18f2162429b83570b42196c33083d515e2153457184b504f219a440087e714022bcc1da8aaf1ec202ec3d08e7d00d23a241cf8e9f113e208c68982e30146387c1e88e711d0a3a6c1d88f01086a3ccc2318096807f01ec28a8ae301762bbc0078af10712251403482f5007e0dec1748af308f211f414984ad027101a63e487e7151e2aac55186b700d101ee7338aaf1ec2145464585d115c62bbc753800f15e601ec1a483471cfa352c05e85a101a60a0c07e82b71e660212031c34915e60ed4231859f0912021c0538157095a12cc20e8063052501ee28a8ae300f6262c39280b880f7322c2e8807b001e2bcc28a8aaf1a9602f42d08af115de2b8c1da8e671ec23a9c05c82831166021c7998e7d0109021e23186130b3d021671585471ac2322c2e882ef0aa2195470a865b0cc20f540078ae315e21534010827918f212d203dcae301a501a63a185f10c6a0acc09b885910b60cac38083fd0ee60c24407855680a3171c065403d9c2a0a02014caed02aa07ec107400f95e2037c337800e80330124508400f801e2bc417b8aef00d2004c23286b715e216dc00787790d461c5438d802904b2004c17b80df038a014401e88c7049e142c00c80c7052e01ec1c482c306f22ad418c830280f7014449b8aed13f21ebc4f28aa300f501a6577800f05ee2bc406f8ae3017602145778029001e24dc5788069010e0ad4130408795c60134014800f00a22bc454786b7126e037c4a28aed13f21ebc17f801f1432021c5768af1038a0bdc54786b702f219f4127815f0602168c2da80f90a761c6c38a84f10de622aa043c9e5154601ec29d836101a901a65778029001e2bc40348ab515e2)))) (q (q (ReplayFast.packedGroup 6 0x3c5798a4f004209c40ad84e50006124c07181530c2e036c0498a5b0089000e0078af300162bc40108aef10f2293c3fd8ae301762bcc272815b0e3e2b8c001803500d6047c00b8025040e0d7c1b28393073a0d4c26586ad0b4d000e57982551236000c272815b0e3e2b8c138887908b6150c20b801f09221f2c1f788490622013c110821300ce101c28584cd0cea04541ee859506be081c18e402195c62bc4577800b001e2bcc43c8a4f0d6e02ec010826b15c6124c0288399009a0954089825b06c2047c09081230096177c26d85d30a76078c237871d044a008a010caf115de15340208aed0a8e322c2e8803f19fe06bc1ab85a1010a385432d8ae30f42002c63c8021011e0a1c715892d045635846b5855103ca0d7455a840b0bc6344c15d88951c3e38cc1e884130cd222440078af307523c347998ef903020fa4739899b057a19fc039829900e218bc7958939048a39f47424041801e2bcc577800b15e221e45278ae3008207a403d8061094612941634041807e33fc0078af31a962b8c05d83a91e1a21bc04b8b191cce01045788aef0a9a322c2e881af06ae16846aa808f010235846b5855115c61e840058c7905da22541dd83d51c5600ac334835d03ca2ad4799800f1df2102c2f18d13112212640b28e7113360af433f8073053201c43178f2b1272091473e8e8480830284020409795c602e401f800f15e62b8c5788aef001621e405d8a4f120e02c41c48af304aa120c2488007012e09ec0308a3b099a0b4c4d040b184d6003c579825500162bc4577887901761adc5278051012e018426680b0817309ac0078af301422b8c43780bb008102c60078af308b60e2401c8479039e054410980b904ae11b42b580b10ce902e601c8af308f2116c1098531052a26bc1698133033e064a058c1e30469025e1c48af304aa01ac2f58341067a0bc412989da80c32bcc23c8060807f003c579803f15da2b8c13580bb014221bc020c1730a160b7a01fcae300162bc45778879156a1fec05d8677001e2bcc527890714021254058804108b600fc579845b0d6e1d8c23c803907120124096809715e611e40d481990a62170a04bc1b1026604944d7828504f61ee201fc049007e025c37186f91666100413d832681632bbc0058ab515e22b8c33b87fb140212540078af304aa09ac1ae80b90bc6224443c80bb149e030405880c506be0d941a980ff0fa6146c0e98199033a1712062c25b024a0a14024818281632bbc0058af115c602c409282850092060a060cae304d62bcc06080c506be0d9407f810b0fa606c428d819903a50306579847915c602c4293811f020a073c0cb80c0818b2bcc23c8ae3039e065c12d81510a620c12060c151148d02e648d840b0a162bb405c81db01420c5a05fc20b1d0a0af405f400389ca000c22d8543082e007c3e58336817f19fc122835a814f091405340b795c609c40fc8699104a011c0f040ab80e602aa058c233023500660f28018815f01cc79580ab81560342056c82d00e102ae3178070814f20d403840a59c5619842c2828681473a2c750409f9d1219aa04dc2ef0ca902663268654810b0bbc329407f8c9a194a039cf610c6101c67b0863a80c71214573405f866a2bca02ac0ad15dd014e0b9814280a313fc13a404981322ba2008c09b03e10036006801080570cc40b5402185360b32005caf100161b94577400b801619ba00ac0871e65002e00a800b15de1f0a005c50b018e39f40078af30016127c010800b093e003c579802b096604e4189402b89c2003c579825509b6002c128838503c6005457886b70bbe16dc3bc830f0e3a08242498aef098a1f2c20f81290856094c12f827c8043008414183128043399c0158aed002a2bbc5788503004215446b0823705de19540078af3076a033c799802b1c2a0ea47868af115de15347538ef91ec212fc2648d4b0dc602f42d0865b007e0122010c6b7069a0082024c23719fe06dc14d80c1144d00fe57687e70d6e280404c827e8043004c55780710d6a06fc2eb856f0abe1fd4363400b9cfa00ac70a8aed03ca2bc400a8aef1d4e003c010802b15da1f9c5788015124a39f470a800f15e60ea4786825503ca16dc3bc86b70aa23584577854d1d4e3be42ef820909b6138418781590e0e17c40f980510e361c743e5806900ee007c50e8a15107605bc20f8cff0006344c12e842f0ffa084c005820d06ae19544ff85a1011e196c02a83290092399c031846900a5008601087e7124a16dc3bc86b7002601c405f867d0bae017a010ce67007e018c79985471c56153411b80211422344c68d403f9cce3d8457685471c56385457983a9076a3c342a88d610a9a3be401f8cff0ffa0bbc32a84bf1a9606dc05e8e1f0b420f4432d8e710cc23a141ea8e9b0cce0ec44008f010cfe0d4414d80c104f23a2474f889f10463c5c79580c880bf15d437e403f95da1f9c49286b70ec600fc50084c901321b8c2ac832b08861c9c373890f12220a7c347807f0c09015657687e7124a16dc1d282770875012630481e30856094c093402b8056127c161800f15e6142c0638283062900ae2858aef15e2005400987790b6e2494069804900e200ac67f8c89035e39f41c48055124a16dc3bc86b70bbe0c3c0f9812b00ee0fdc2ee8a5280ab031c67f87fd001e2bcc6a580bd0b42355404782a11e66) (q (ReplayFast.packedGroup 6 0x32242e880bd0b422884496822b0cce093445f81e503fe07f435f87af13f229c475387e7124a004473381c71a26121c16880071e66021c4e5805f01e60a7a009caf10a9a399c00382d11a26121a008ce2b000238540018d8d018e0e0c6a584291912174405e85a1144224b457687af14e22bc42a683cd076a0f142548f33036e027470f801b0111001e7158006801f16dc7488e93117622e4472888500ee13ac2b98042800f0274003400b9e1a1a0c00780731dee004c068400180422bbc3e18003018e00040b9850b07350006001800b15de2bc4063802104e600442db8025124a1afc0fe81ff004e000c0ff81fd168e07d435f800b00022bbc57880c7004209cc00887fb0b6e00944928173049a00e420d80b3117e09b4019802915e60ed41c487db04aa06c401e812b02521b8c387830f0396105c3cc80651051009e0b9824d0072106c45f803300562bcc35983b508f2070c1c487db0d3a20a40138313052100ae538847f042218f401c8389036204cc01f400b8006142c063800b04860932005c02515de142c0058af10a9a322473e802103fe080c01a8347030a00c2000c0030a1a05cc51680c70a1a00ac0018af115de009400580210022249420d80330042000c0b9824d117e106c0ff81fd0d7e09cc57888790a1a114401c85b7071224043ed8133012a15fc2bc804f00ee1a7423088290e260c4c00081910422052c300403f82561802005c0031b1a32242e8824d08a233fc0d7845f06ae168451080a5007205cc578854d004224947158e7d1d4e1ae40638389145a0a841a584bd1a9604cc35f81b7006a3ccc4738e6707c6007c53886670d56001c03a800a80571434001802b02e628b2015c03f15de0044578802b15e60ed40108025124a1afc0fa81fd03fe05cc01c8003049a2bc443c850d004216dc063838912021f6c1d088bf026602542bf8579009e01dc34e876f0626064201fc02b0a1a2bc4577854d004a322473e8003018e00d4121824c801731e400540358ba2000c6a580bd00fe3a9c57983a91df23c346c681f50406168425e85f31442399c79982bf014a0f5433388010cfe01cc06880710c5e3cac49c889f041605ac16881e51a26121a015c50d15e200842db8aef004a2494001847f007e1fec43c801104e600d4550852902e601040b98af115de11fc010803f04e60044538802500061afc3ba824d0055010611e826f006626f4108847b067e02340ae80410afe035c1cd404195e216dc4928037042a0d142ef8a7b09d21e2c3e584d309b900ae2db8925018e240412388bf006615fc108847b011a0852003cf0d1cfa00ac105889f07a639c47428006807f2bbc2868021004a000c0b98a2d00630e240638a7115e216dc49286bf03fa080c1a5831311ce00c4126803d917e1714099812b0edd00de1798884806b2aa450e85b2806724942ec85750129005e0398e71002d00b61e58008805311fc29483d6804b000c21440238e2e2762010c00315c610a200dc3f9003602d200fc22b07be006e2a3887480333a9c101803d15d9001e00787ed1dee28cc1d48006802f034474280a680270ea4056400f9cfa2bc47868e850146227c49c8683000a02aa005c1af1aaa3584041855105da0762003c67f015d00167868f2d025e3c52001caef00162bc43728003001e2bcc43c8a4f156a01bc0c5840b053a2bb2001caef00162bc4001826315da003c57980a1007211e40028389002621e4063824d0cde014c456821900da0dbc1e3400595de002c578800304c62bb41c4891f0bb621e40078af30d6e063c3bc85b702e6093423c803912da031c0d8854f004e162c1b783690fb6001414a804f0ae600b40038a4f00ee0a8c29d4003802e2b8c00180bb04d6016200bcae300161fec5788aef10f22ad448d80bb0006047410f800f15e6005c04883e1022e013c023836306be0d941a9807d01e20b4c02e8a4f058a139c27682170dca04ec01480b70656102c000851d1031005e571800b0ff62bc45778879156a02ec001811d00361adc37280190afa1f242cd8371151e013c00b851f00422bb4137858d08e500660078af315de2bc4372825515c6002c43c80bb00060474527801f001e2bcc1d48f0d15de002c578835d1916174457187a118f200641ab85a11ac2000c55a8e6703ca021405d89b31e66153477c840b0bc62244689850513fe023c6b582bf014a0f540118aef0016000c57180bb043e009408e838914a500960248182804733fc15d889502d619a40118ae3023a09340d840239c2a387c1e88e711cfa02fa00fcaed01420e2423c81b110de01f40788253041e015c09f81570272045c1c9839d02ce169c253871e80072bc457786e50cde2b8c0018023001e2bcc00f8aed006e11e416182eb00a6084a00fcaf1151e2bbc005835d0d6e2b8c55a87f10476093c2d589fd13e6007c48a891d11f2130c135833b022627542998b0106c2089c467897512f6278a00fc00b0fe22ad45778af106ba08ec12785ab13e627f45478ae310f2275c2f18033003e2864135800b15de241c57183990176013435b8af10226096c1b081250a761c5411c82230985008e5788a8f00162ad4577887912361fec3e4859b06e2030c00b8aed091e0086578800b15de005c5768039001e2bcc050886f07120be41b78554802f08ec305400395c6002c5788aef10f2) (ReplayFast.packedGroup 5 0x7fc0fe83a104de079400a8af100422494001866f00022bb43f3850b02e628b41d0826f002606dc04e8e2b1c2a36342a88d61085232242e88d4b017a10f4510892d003639f42a3808507461984115809f15de239c2a685b703fe07f435f80c71d4e093401289f90c9229c43d7801100120c4c733802f000e277c799808705ba017c03c401595e60054013401380022bb42a38e2b1c2a000c6c68429191217446a580bd010a0e8c330866f0aa2358421e8a21125a08ac57880210a1605cc51681ff03fa1afc1d0826f1d4e07943f38e7d00560d2c007866715de13dc01482d1003213dc5768a011b1a15446b08d4b017a10f451081ff03fa1afc28581e50fce2bc4009864514e21ebc79984f50eea021c4e7858700be271c0de806880332bcc00a8018805700045768a01000619bc57880210b6e142c0b98a2d0d7e0e8413780250fce249457782290062239c1d6807714f62a34015864516fa2bcc1da8022802b0ed400a402b95da1dc4302836b0d261b9a012c00115da1f9c5788021124a000c57780c70852106c13785b7004a171c42e8415136a1b9a012caf100022bbc0128aed120e21e42868003018e05cc1c1841b04de0084019839b0d7e175401a8af3076a0ea477c854d1cfa151c7158e151b1a10a464485d11a9602f404283a30cc21684510892d0456199c0ff81fd15522a845568f0d005629ec01e81b7013a006c10582bd0cfe005e1d48f0d010e3ccc7338016807b2bb450080230ed21a4c17e403595da1f9c53889f90f5e1bd423d8387015213ca018caed0fce1cd2015caf10b6e06ec51e40298ba2344c2434025800614340b98a2d1c56000457685471c2a000c6c685511a96143406381730706358404c83a30cc2009457983b515de3a9c578802103fa07fc0f28429049a021c64488bf1e66174405e85a11442009c43e828105a2344c24340278d7e2bcc1da8ea70fce2bc400484bd05020b44689848680472bc449288e715da28042db87e7004601a42d2875b09d21c6414288d90eea186c28485ff0bbe29ec54687cb14de27541b58417142a1b9c21986850bf10096001850d02e628b40b98aef0006031c286800115da1f9c01086bf004a13dc25e84bb0012093445f4025800607fc0fe86bf1c56000457685471c2a36342a88d4b0a1a031c0b983831ac202641d1866115de1ebc4fc8a7115e2153475387e7004239f40f28429049a322445f85d1017a1684510892d0456199c01288811746004c79983c50c26021c4e5837700be03cc1c5853f059500965788aef0a9a39f40008aed0a8e38ac70a80031b1a15446a5850d018e05cc1c18d6101320e8c33080210852))) (q (ReplayFast.packedGroup 4 0x90445f8037001229ec54687670515002e3d9824d062622fc00440078a1600040b9800515da1f9c0fa872503fe07f435f8aef018e124c578802113f229c43d78055000e0d2c497822f0a060c6c37a859d0d221c1401d882f0c860934414844509ea22fc19985df00be0f9c21340078006142c000800515da1f9c0ff81fd0d7e031c010824d093e22fc189802c800b1c940fe80c70a16003418a4001804200043e18aee80030014578800110f22bba000c00302e6031c0038e2b00022bb42a38e15000636340028025018e106c1328d61085232242e8855101360e8c330802115e200cc13781e51e1a39f435f8b4703fa07fc0148357081e1204168892d013a007c00d809f15de153448382731122082c01a8af31df20ea41da82bd0cfe005a003c50b073500160018429191217440b981e51e1a000457687e70a8e38547158e7d15e200846c68ea70a160e84516866f1a961afc0fe81ff1ac202f42a88085087a0e8c5108661125a08ac0098cff036e027400d809f000e003c105889f07a6344c183856509f60fa47398e850fda28cc3418aef09ee002c79983c5010e2bcc77b8e67000a3c0463c8f150039002e2858ea70015001e0008aed0a8e38ac70a80031b1a10a464485d11a9602f404283a30cc219bc2a88d61087a28842858173145a) (q (ReplayFast.packedGroup 3 0x263988415011603842c9400783fa00040ff82fb000e2bcc1a3828e800f00140fe81ff00020bec00681730d7e00845778a7115e221e42db891f018e0ccc146838904f6093401c88bf063e04cc22786ab11ea230c0a340058006031c285800504860932002caf10042000400180c70a16124c35f8725072216dc0b9824b000e2bcc1da8005077a0d2c49787d304a208bc1cb831b071a016c20b84230bbe19041378062800b001c57983b50006142c0008173000a2bb43f3872503fa1afc06380210016001c57983b50006142c0008173000a2bb43f38af1004216dc0fe86bf124a2bbc0638a010062008c12b87690ed6) (ReplayFast.packedGroup 2 0xae915c22b9c0008aef15e21b92000c00115de1f0c01040018a16000c000817314590006001824d085200140038aed15de241c5788879000207fc0b987f1004216dc35f891f0926031c24f83a1117e126c1e582a7066609ec00480370bbe10740ae8201064d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80000008000008040001000000000000080085000000810200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80000008000008040001000000000000080085000000810200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80000008000008040001000000000000080085000000810200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 59, 84, 86, 91, 103, 156, 174, 183, 207, 235] 0x80000008000008040001000000000000080085000000810200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
