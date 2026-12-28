import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2b7)) (leaf 0x1ee2dc53897)) (.fork (leaf 0xe61ac31843) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ea394718c5)) (.fork (leaf 0x16a2744a815) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1b635469853)) (.fork (leaf 0xf61cc29833) (leaf 0x12789e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1822fc5d8af)) (.fork (leaf 0x107169) (leaf 0xc758723e))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f23a472869)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f637c6e8db)) (.fork (leaf 0x2022043e841) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xbe13c0f80f)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0x1ce1dc33847) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1ee39c718a7)) (.fork (leaf 0x13e2744d88b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b235c69897)) (.fork (leaf 0x1ee1dc39867) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x7)) (.fork (leaf 0x1da2c45682d) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ca354648c5)) (.fork (leaf 0xda1942682d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1c22844f891) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1fa3746d89d)) (.fork (leaf 0x15e27c4780f) (leaf 0x1328b4))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xa213c2684b)) (.fork (leaf 0x1e62dc59893) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(start h 3 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1822e45a899)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xfa1d439855) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2023045f8b9)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xced96242))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ee3d479873)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f636c6589b)) (.fork (leaf 0x13623445883) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xee19c1b827)) (.fork (leaf 0x1622b448831) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1d21c434867) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x17627c4d81b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x2402803004003004)) (.fork (leaf 0x1de2c45788f) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1b232462889)) (.fork (leaf 0x1021c436869) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ce394718c3)) (.fork (leaf 0x16625449883) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1ca1a432845) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ea3b472865)) (.fork (leaf 0x16e27c4c897) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1e635c69893)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1d22a453889) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xf61bc3584b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1e23bc738af)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f63746d85b)) (.fork (leaf 0x18628c41803) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1622bc54831) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1f62ec5583b)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ce31c53867)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1021e434839) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x6704e)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1c22844e891) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x16224446889) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xde1ac33863)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1101b9)) (.fork (leaf 0xde1a433827) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1de3a473867)) (.fork (leaf 0x1422644a889) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1aa3144a855)) (.fork (leaf 0x108175) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1762bc5582b) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x19631c61883)) (.fork (leaf 0x1da1b435865) (leaf 0xd259d338))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ee3cc71873)) (.fork (leaf 0x14227c4e891) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x15a2444688b) (leaf 0x105603262))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xee1cc1b833)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1822f45a8ad)) (.fork (leaf 0xf21a432849) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1422744681d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f23646b859)) (.fork (leaf 0x1f61ec3583b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x12222408809)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xea1cc31833) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16a2b452825) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3c43c8750e41c630851062)) (.fork (leaf 0x16a2644a893) (leaf 0x110619430))) (.fork (.fork (leaf 0xe619431843) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17e2e45b837) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(bitC h 27 1 1 (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 113 [114, 117, 121, 97, 81, 49] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2bf)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1ca19431845) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1da3a472865)) (.fork (leaf 0x10e195) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1e61cc31833) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16e2bc53827) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xda1ac3182b) (leaf 0x120810))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x14227c4d897) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f63746d8cb)) (.fork (leaf 0x14622c41803) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x13e25c0f817)) (.fork (leaf 0x1e22c4578ad) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1762cc5583b)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ce38c53867)) (.fork (leaf 0x1762744d893) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ee3646b897)) (.fork (leaf 0x1021e43b875) (leaf 0x12b826))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x5a034)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x10f1c5)) (.fork (leaf 0xfe1bc35867) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1822844e899) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x14224447889) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xf61cc2d853)) (.fork (leaf 0x10f1b3) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(start h 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1f22e45a899)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1d239c718c7)) (.fork (leaf 0x13225c4a889) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b23544a855)) (.fork (leaf 0xf21d432855) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x10ea1b)) (.fork (leaf 0x1762b4558a3) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x202304588a1)) (.fork (leaf 0xe21b43582d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x15626c45883) (leaf 0x103e00260))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1d21a433849) (leaf 0x11e80c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c23646b859)) (.fork (leaf 0xf61cc2d83b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x11620c05803)) (.fork (leaf 0x15e2ac4782f) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1d236464889)) (.fork (leaf 0xee1d439863) (leaf 0x12681c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e6394718a3)) (.fork (leaf 0x16626c49883) (leaf 0x134838))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x17e2dc4f897)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1ca1d432845) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ae27c4b893) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1aa34c62895)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1722c454889) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x121892))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x2023c4768e9)) (.fork (leaf 0x1be27c4d88f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f637c6d89b)) (.fork (leaf 0x15226444809) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x14227c1081f)) (.fork (leaf 0x1e22c4568a9) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xd219c32829) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1b627c4d893) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfa1ec3583b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x7506a)) (.fork (leaf 0x1622bc5382f) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1a232463889)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16629451883) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x2023846c8a1)) (.fork (leaf 0x1a22c448889) (leaf 0x10c611266))) (.fork (.fork (leaf 0x10915f) (leaf 0x2023e440879)) (.fork (leaf 0x17a2e45a895) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1f62f45d8b3)) (.fork (leaf 0x1ce1dc33863) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1d239c63867)) (.fork (leaf 0x1b22844c889) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21dc33837) (leaf 0x12a824))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023e460881)) (.fork (leaf 0x1622b45282d) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1aa324628c3)) (.fork (leaf 0x1da1b43584d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f63cc59873)) (.fork (leaf 0x1822844f899) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1c23746d89d)) (.fork (leaf 0x13e2444788b) (leaf 0x106e06262))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xba15426845)) (.fork (leaf 0x1762dc598a3) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x17a2d45683d)) (.fork (leaf 0x1d21a432829) (leaf 0x11f80e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1f23646a899)) (.fork (leaf 0x1021f42e83d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ae35469853)) (.fork (leaf 0x1e61ec3b873) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x15e2a4538a3) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1d2394718a5)) (.fork (leaf 0x16a2744c895) (leaf 0x11161b434))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1da394568a5)) (.fork (leaf 0x1722dc4b837) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2bb)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1c61cc35863) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ca38c62865)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1e635469893)) (.fork (leaf 0x1e61ec39833) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1822fc5b8af)) (.fork (leaf 0xde1b43582b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1d239454869)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1be3746d85b)) (.fork (leaf 0x20220430841) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x13a2540e815)) (.fork (leaf 0x1822c4578ad) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17e2ec5583b)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1be3646b897)) (.fork (leaf 0xfe1dc33837) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xe615429843) (leaf 0x4e01c)) (.fork (leaf 0x1da2b44682d) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xe21bc35867) (leaf 0x124818))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1822844f821) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ba3544e85d)) (.fork (leaf 0x11018f) (leaf 0x10960b264))) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0xde1ac2784b)) (.fork (leaf 0x1e62ec59893) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(start h 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x10d197) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b235462855)) (.fork (leaf 0x1ea1d439865) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x15e2b45588b) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x2023045c8b1)) (.fork (leaf 0xe21b435865) (leaf 0x122814))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1b632c4d85b)) (.fork (leaf 0x13623c45883) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xda1ac1682b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1822f45d89d)) (.fork (leaf 0xf21a433829) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1d239c728a9)) (.fork (leaf 0x1b62ec4d893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1c23646b8c9)) (.fork (leaf 0xf61cc3583b) (leaf 0x12d82a))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1de2c45782f) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1b234464889)) (.fork (leaf 0x1021c434831) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ce39471863)) (.fork (leaf 0x13625c49883) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1ba3544e895)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1ca1d436865) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1da39452865)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e636c698c3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x128820))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x2023e4748d9)) (.fork (leaf 0x1722a452889) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xf61ac2582b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1de39c5786f)) (.fork (leaf 0x13e26c4b88f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x15224444809) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xf616c1d81b)) (.fork (leaf 0x1622bc48831) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xf21a433865) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1b62744d81b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xfa1ec3986b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x72064)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ce35c63847)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12589a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1822844e821) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x2023846e8d9)) (.fork (leaf 0x16228448889) (leaf 0x133836))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xf61cc35863)) (.fork (leaf 0x16a2cc52895) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17e2f45d83b)) (.fork (leaf 0x1ce1a433827) (leaf 0x11a804))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1ee3a473867)) (.fork (leaf 0x1b22644a889) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf21dc39867) (leaf 0xeadce252))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023fc60881)) (.fork (leaf 0x1da2b45582d) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1c632c61883)) (.fork (leaf 0xfa1b43582d) (leaf 0x123816))) (.fork (.fork (leaf 0x102145) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1c22844f89d) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x15a2744888d) (leaf 0x105e04406))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x17a2d45689d)) (.fork (leaf 0x1d21e434865) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1d239c64869)) (.fork (leaf 0x1ba2744a81d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1c23646a899)) (.fork (leaf 0x104a07) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x15222414809)) (.fork (leaf 0x1de2bc4782f) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e61d439853) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1aa2744a893) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1ca1b434865) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1d239462865)) (.fork (leaf 0x13e2644b893) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1b635c69853)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1622a453889) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xf61b43582b) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x3d83f0780ed1d43906606c)) (.fork (leaf 0x14227c4b81f) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ba36c6585b)) (.fork (leaf 0x14624c41803) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1822c4578a9) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1762cc4d83b)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1762744d88b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1021e43a839) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xb215429845) (leaf 0x5d03a)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ce324638c3)) (.fork (leaf 0xde1ac3382f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1422744c821) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1a224447889) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xda1ac32863)) (.fork (leaf 0x1722d4598a5) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1f22e45a839)) (.fork (leaf 0xd219c31827) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1722644b889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ba35462855)) (.fork (leaf 0x1ea1d432855) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1762bc558a3) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x19631461883)) (.fork (leaf 0xda1ac3284d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f63dc79873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x131832))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1622bc1882f)) (.fork (leaf 0x1762d4598a3) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xe21a432829) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x10b13d) (leaf 0x1e23a473869)) (.fork (leaf 0x1422744a88d) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b235c64859)) (.fork (leaf 0xf61ac2d83b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x14620c11803)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3943a8670cc1963084504a)) (.fork (leaf 0xf61d439853) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e639c718c3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17e2e45b897) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(bitC h 29 0 5 (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1722dc4c839)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xf21d439855) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1d22e454889) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023c4748b1)) (.fork (leaf 0x1be2fc4f897) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1922a444809) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x15a29416825)) (.fork (leaf 0x1822c456891) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xe21a433849) (leaf 0x11d88a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1b627c4d88b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfe1ec3585b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xb215422815) (leaf 0x2102202402803004)) (.fork (leaf 0x1de2fc588af) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1d232463889)) (.fork (leaf 0x10a16f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1c62cc51883) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x12e25449883) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ea2e45a895) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17a2ec5589b)) (.fork (leaf 0x1ce19c31827) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1de39c718c7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe1dc39837) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x5)) (.fork (leaf 0x1da2c45688d) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ca354628c3)) (.fork (leaf 0xe21b43282d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1e638c59873)) (.fork (leaf 0x14227c4c821) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15e27c4888f) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xea1942a845)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fa2f45689d)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xc658523e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23a4728c9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1021fc3785f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x13a2340e80d)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e61dc39853) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1da394718c5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x17e2dc578a7)) (.fork (leaf 0x16e2cc4b837) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2b9)) (leaf 0x16e29c4b837)) (.fork (leaf 0xe61ac31823) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e61ec39853) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1822fc5d89f)) (.fork (leaf 0xf61bc3686b) (leaf 0xc758730c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1d239464869)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1be3746d89b)) (.fork (leaf 0x2022043c841) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xba1540e815)) (.fork (leaf 0x1622bc568a9) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1ce19c23827) (leaf 0x11b806))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ee39c71867)) (.fork (leaf 0x17627c4e89b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1ee1dc39837) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xb615429813) (leaf 0x87)) (.fork (leaf 0x1da2b45288d) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ca35462845)) (.fork (leaf 0xfa1b42682d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x101147) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x14227c48821) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1fa3746a89d)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0xda1ac2684b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(start h 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1822e45a839)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x118629450)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b235462895)) (.fork (leaf 0xea1cc32855) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1762bc568ab) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2023045f8a1)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xcf597242))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f63d479873)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f636c6585b)) (.fork (leaf 0x19623445883) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1822f45d8ad)) (.fork (leaf 0xf21a433849) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1d239c728c9)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1b235c6a859)) (.fork (leaf 0xf61cc3585b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x640a813024043084)) (.fork (leaf 0x1622bc4782f) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1d232462889)) (.fork (leaf 0x1021c434851) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ce394718a3)) (.fork (leaf 0x1a625449883) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x17a2d44e895)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1822e45b8b5)) (.fork (leaf 0xea1b432845) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1da39462865)) (.fork (leaf 0x1ae27c4c897) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e635c69853)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xde14427847) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1622a452889) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x17e2ec5783f)) (.fork (leaf 0xf61bc3582b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1fe3bc738af)) (.fork (leaf 0x17e2844f81f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1be36c698cb)) (.fork (leaf 0x13224444809) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1822c457891) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xe21a433865) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1762744d81b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x6a054)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ae31c61847)) (.fork (leaf 0x1de1bc3584f) (leaf 0x12581a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14227448821) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1a224446889) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xee1cc33863)) (.fork (leaf 0x17a2d459895) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x17e2f45d8b3)) (.fork (leaf 0x1ce1bc34867) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1722644a889) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x10c175) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15a2ac4682d) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1a632c61883)) (.fork (leaf 0xfa1b43584d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1822844f89d) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x15a2744688b) (leaf 0x105e04262))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xf61cc1d833)) (.fork (leaf 0x1762d459833) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1822f45a89d)) (.fork (leaf 0xf21a432829) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f23a473869)) (.fork (leaf 0x13a2544681d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b235c4c859)) (.fork (leaf 0x102a03) (leaf 0x12e82c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1322240c809)) (.fork (leaf 0x1de2fc5782f) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ae354698c3)) (.fork (leaf 0x1e61d439863) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ca2d452825) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x10d1e3)) (.fork (leaf 0x16a2744a893) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe619431823) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1722dc53897) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(bitC h 48 1 0 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x63e)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xda1a432825) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1ea3a472865)) (.fork (leaf 0x10f195) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61cc29833) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ce2bc53827) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xf61b43584b) (leaf 0x120890))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1da3945686d)) (.fork (leaf 0x17e2844f897) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba36c6589b)) (.fork (leaf 0x18622c41803) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x4207c0e81b)) (.fork (leaf 0x1622bc56831) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1f62ec5989b)) (.fork (leaf 0x398370680ce18823026) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1de39c63867)) (.fork (leaf 0x1b62744d893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1be35c63897)) (.fork (leaf 0x1021e43a869) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x5b036)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ae324638c3)) (.fork (leaf 0xde1ac3384f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1c22844e899) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16224447889) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x20238440861)) (.fork (leaf 0x17a2e45a8b3) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(finish h)⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 93 [89, 77, 125] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 90 [89, 92, 94] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1722d44c839)) (.fork (leaf 0xee1a433863) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1d239c718a7)) (.fork (leaf 0x1422644b889) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ba35462895)) (.fork (leaf 0xfa1d432855) (leaf 0x129822))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x110a1f)) (.fork (leaf 0x1762b45588b) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xfa1b435865) (leaf 0xd159b244))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f63dc798b3)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1962ac45883) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1622b41882d)) (.fork (leaf 0x16e2d459833) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1d21a433829) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1422744d895) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1f61ec3983b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xea15422815) (leaf 0x12620c09803)) (.fork (leaf 0x17e2bc5388f) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xee1d439853) (leaf 0x12689c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e639471863)) (.fork (leaf 0x1a62cc49883) (leaf 0x1348b8))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1be35c4f897)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1722dc5a839)) (.fork (leaf 0x1ca19422825) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xf21d439865) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1d22c454889) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x17e2dc5783f)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xcd593242))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2023c4748d1)) (.fork (leaf 0x13e25c4781f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f637c6d85b)) (.fork (leaf 0x19226444809) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xda19416825)) (.fork (leaf 0x1622b454831) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1d21a433865) (leaf 0x11d80a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x17627c4d88b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1ec3986b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x79072)) (.fork (leaf 0x17e2c45788f) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1b232463889)) (.fork (leaf 0x108a0f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x16629c51883) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x202384688a1)) (.fork (leaf 0x340580a012223846010) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x10aa13) (leaf 0x2023f44087d)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17a2ec5983b)) (.fork (leaf 0xce18c23827) (leaf 0xb5563234))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1d239c53867)) (.fork (leaf 0x1b22e44c889) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfe1dc39867) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x2023c460881)) (.fork (leaf 0x17a2c45682d) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ca324628c3)) (.fork (leaf 0xe21b43284d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1e638c69873)) (.fork (leaf 0x1c22844f899) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x15e2444788b) (leaf 0x107607262))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xda19426845)) (.fork (leaf 0x1762dc59893) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x11f88e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1e23a472869)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1b23544c859)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xba1340e80d)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b6354698c3)) (.fork (leaf 0x1e61dc39863) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1aa2744c895) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17e2dc59897) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2bd)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xd219431845) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1da3a4728c5)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61cc31853) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1822fc5789f)) (.fork (leaf 0xf61b435863) (leaf 0xc8589310))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f63746d8d3)) (.fork (leaf 0x12622c41803) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1622bc56891) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ce38c63867)) (.fork (leaf 0x13e2744d81b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b235c63897)) (.fork (leaf 0x1ee1dc33837) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xe615429813) (leaf 0x4f01e)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x10e1c5)) (.fork (leaf 0xe21bc3584f) (leaf 0x124898))) (.fork (.fork (leaf 0xa212423809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1c22844f821) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x12223c46889) (leaf 0x10960b414))) (.fork (.fork (leaf 0x10815d) (leaf 0xea1cc2a853)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(start h 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1722d454839)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1de3a4738e3)) (.fork (leaf 0x110197) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ea3646a895)) (.fork (leaf 0x1ea1d439855) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1f636c5d87b)) (.fork (leaf 0x15e2b45582b) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x2023045c8a1)) (.fork (leaf 0xe21b43584d) (leaf 0x122894))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ea3cc69873)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f636c4d85b)) (.fork (leaf 0x19623c45883) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xde1ac1782b)) (.fork (leaf 0x16e2d459893) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1d21e434867) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1d239c72869)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1c23646b899)) (.fork (leaf 0x1f61ec3986b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15e2ac5388f) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1d234464889)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1e6394718c3)) (.fork (leaf 0x16625c49883) (leaf 0x10e615428))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1ea3545a895)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1722dc5a899)) (.fork (leaf 0x1ca1b432825) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea39462865)) (.fork (leaf 0x16e27c4b893) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e636c69893)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1288a0))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2023e4748b9)) (.fork (leaf 0x1d22a452889) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x17e2dc5789f)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x121812))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x2023c4778ed)) (.fork (leaf 0x17e27c4d897) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1be36c6589b)) (.fork (leaf 0x19224444809) (leaf 0x130830))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1422741081d)) (.fork (leaf 0x1822c4568a9) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xd219c32849) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x17627c4d893) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xfa1ec3983b) (leaf 0x12c828))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x73066)) (.fork (leaf 0x1622bc5388f) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x19231c62889)) (.fork (leaf 0xde19c2782f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1c22844e821) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x2023846c8d1)) (.fork (leaf 0x1a228448889) (leaf 0x1338b6))) (.fork (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0x2023c440871)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17a2ec5989b)) (.fork (leaf 0x1ce1bc33863) (leaf 0xb4561234))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1d239c638a7)) (.fork (leaf 0x1722844c889) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf21dc39837) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023f460881)) (.fork (leaf 0x1622b45288d) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xda1ac2682d) (leaf 0x123896))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f63cc71873)) (.fork (leaf 0x14227c4e821) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1c23746d8d5)) (.fork (leaf 0x15a2744680d) (leaf 0x106605262))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x20230440841)) (.fork (leaf 0x1e62d459893) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1d21a432849) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1d239c54869)) (.fork (leaf 0x1ba2744681d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1b235464859)) (.fork (leaf 0x1021f43a86d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x19222424809)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ae35469893)) (.fork (leaf 0xf61dc39853) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x10e1a5) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1d2394718c5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1ee2e45b897) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xea1a432845) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1ae2644b893) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1e635c698c3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1722a453889) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x17e2ec5789f)) (.fork (leaf 0xde1ac3182b) (leaf 0xca58d240))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x10e1ed)) (.fork (leaf 0x14227c4781f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f63746d89b)) (.fork (leaf 0x18624c41803) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1e22c4578a9) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1f62ec5983b)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xba56d236))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ee39c53867)) (.fork (leaf 0x1b62744d88b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1021e434859) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x6604c)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ce35c648c7)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1822844e891) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x14224446889) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xea1cc32863)) (.fork (leaf 0x1722d459895) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3703e0600b916c2a04c038)) (.fork (leaf 0xee1bc34867) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1b22644b889) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ea3746a855)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762bc5588b) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c631461883)) (.fork (leaf 0xda1ac3282d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x14227c4e899) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x13a2444688b) (leaf 0x1318b2))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1762d459893) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1d21c434865) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f23646b899)) (.fork (leaf 0x1f61ec3585b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x18620c21803)) (.fork (leaf 0x15e29c4782f) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x10f1cb)) (.fork (leaf 0x1e61ec3a873) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1e639c718a3)) (.fork (leaf 0x13a2644a893) (leaf 0x110619268))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1822e45a8a9)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ae27c4b817) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ba3646a855)) (.fork (leaf 0xfa1d439865) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1fe3ec798db)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xce595242))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x17e27c4b81f) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f636c6985b)) (.fork (leaf 0x11e23445883) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822c456831) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xe21a433829) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1ec3583b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x610a212422843084)) (.fork (leaf 0x17e2c45782f) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1a232462889)) (.fork (leaf 0x1021c437851) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1e639c728e3)) (.fork (leaf 0x13625449883) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17e2ec5989b)) (.fork (leaf 0x1ce1bc33827) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1de39c71867)) (.fork (leaf 0x13e2744d893) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xee1cc33837) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xb615429843) (leaf 0x85)) (.fork (leaf 0x1622b44682d) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ca31461845)) (.fork (leaf 0xfa1b43284d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1e634c59873)) (.fork (leaf 0x1822844f891) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x15e27c4788b) (leaf 0x132834))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xde19c27847)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x104169) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1be3746d8cb)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xda1341680d)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b635469893)) (.fork (leaf 0x1e61ec39863) (leaf 0x12781e))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1da39471865)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13583a))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1de39c578a7)) (.fork (leaf 0x17e2dc4b837) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x87c5d0821a87b70fbc4f58b54869b17fc1a683af16890f6604b8b0316950f5e5a9893504d624e21e8c343067e0a321e3cb450776022407a43c5868e0d1414643b991e226ba1d9c331066e0a421d8cffb20150c6618c8e4e875b0c6472643a98632392a1d2c3191c910e8e18c8e4685870b0c6b1439f858635821cec2c31abd0e5e1618d5c872b0b0c6ad42cb859635521c9c2cb1aa50e461658d50871f0b2c6a7438d85963532167c2cf1a6d0e0e1678d3486e30b3c699436d859e34c21b4c2cf1a5d0d9e0058d2686c70b94667436185ca33321afc2e519950d6e1728cc886b305f465642d385a632721abc2d319350b5616a8c8e85ef0b5464642c998fe0bdc1648c7086ab0bdc6364353967e23121a8cb430c45026e5a0809a80bf2d0402f434d8c0617fc1a642b18562230c5aa434f85ba12821a6cb45008603d219ec6fd0efd0cee3c186e90e9d0c8e35f86c116cd01f603e828c863f045c5a343199c86000472243159a721bc469d430f8112020a022cb4f0606011418542ed8e9e2f7c3a642d7994a329c168c60116910b3e69582991a590b2e6a48d4b02ef1c245a58176858f34e45ce8d3a858b35943938d668587355c14f8d5881af194c06b8b4c8213345c68a8ce9172e33aa081ccff02063402005c00b1a2233fc68082c100160b341728d11021232fc6678ce100160b940be8d110212344c67b8cf919d233ac66e8ccd061e32f2160ccd317263352084cd0119fe32d45c48cb680170c5408482e519a20b3466182d719660b4c65182c505860b1c16582cf0582002c80490071865002e0058c4085830b0462742cf859e3162165c2cb18cd0b1e1638c7685870b0c64342c585a23252084c2e5059a05f416982d519ca339c6698cd5199e32fc6608cb5196e32bc64e8c8f02120b241628c6f18e231ac62f817f18b9042663f8c7918f60424176431585ca0b340be8cfb19fa33a467582ff19c2333c660830f995a32945c28ca685ff33ac6748cd3171e335217bc2f718b60a5462e42f7858a317a176c695168d0b96662829b198d0b360be82d7196105f617282ed059a0b241628c81190631ec6378c7118d6317c0be8c5c85db0b5464842e585a6327a16bc2d705aa0b4464942d785a6328216acc890006322a169cc97052e3262168c2c3059a3212161c2c7058631d2163c2cb058e3192165c2cf0596315a167c2cf05a2401c8028c3085a3002c61f42cf85823132166c2c3059231ca161c2c70586318a163c2cb058e3152165c2cb059a40148018c2e859b002c61e42cb8582312a164c2c3058a3182161c2c70586314a163c2c70592400c8008c2c8593002c61d42c785823122162c2c318a20b141638fff1ffa30a2163c00b186d0b161608c4485870b0c16290011ffe30aa162c00b18710b0e62382c19682310a005cb3d186900260048bdd00150ade0048bdb00150ad60048bd900150ace0048bd700150a960048bcb0015001e0048bb7001500160028b77000d0a7e0028b75000d0a6e0028b73000d000e0028b71000d00060008b6f00050a660008b6d00050a5e0008b6b00050a560008b6900050a4e5a18b3f16c50a465a08b3d16c10a3e59f8b4316bd0a3659e8b4116b90a2e58b800a85132a7400542879532002a142c9d9001509ce474800684e3239c003426d91c6001a135c8e1000d09a646f800684c32374003425b91b6001a12cc8d7000d09164588002848322b4001423f914e002a11dc8a5001508e6451800a84671c7400342178e36001a109c719000d083e387800684031c3400341ff8c76001a0fdc639000d07e631b800683bf18d400341d78c66001a0e9c62f000d071e3168006838718ac00341c18c52001a0ddc5e9000506e62f28002836f177c00141b38bb2001a0d8c5d7000d06be2ea8006835b174c00341ab8ba2001a0c6c5cf000d062e2e580068313172400341878b8e001a0c2c5ab0005060e2d480028303168c001417f8b42000a0bec59f000505ee003859d000905e6003859b0009059600385990009058e00385970009058600385950009055e00385930009054e001859100010546001858f0001053e001858d00010536001858b0001052e0018589000105260018587000104ee2a88008826f153c00441358a960022098c4e5001104be271800882570b5c002411185aa0012087c2d300090436168800482170b3c00240ed859a0012075c2cb000903a6164800481c30b1c00240dd858a0012065c29b0001030e14c8000816b0a5c00040b3852a0002058c293000102be1488000815b0a3400440ab831a0012054c18b0009029e0c48004814b061c00240a3830a0012050c183000902760c08004810305fc002407f82fa001203ec153000101ee0a7800080f3052c00040778292000203ac0b3000901ce058800480e302bc002406d815a0012035c0ab000901a6054800480cf029c0024065814a0012031c0a30009013e03f8000809b01cc000404b80e20002024c06d0009011e0358004808b01a4002402f80ca0012016c02f000100ae0168000805300ac000402780520002012c0270001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xc2c31fcb7b060d18f615683748c77104428c463996b20fe431bc4cd092d127e0b988891695125e24f8bc3092d16b65a882db079e17921b3c95f12b62d9a1b0cb4501fa2dec07c435996aa0ab4291841e86532d2c30e8474850313440c884a284fb224c5a6827d05022d2c44e8b4685ff2d3412f824e85cb07dc0fa828c859f187435042cd8e0e1dda165c38512c62d4a163c32916a10b0e5aa83e9095a107a0bec2950b59040e5a48ad50dce1f82080cb4b0dfe205440440df935a306c4d4400b858e18dc16182cb05a6351c167836106b2002c0be82cd05ca349c68a8d2919a60bfc0808cd519a6345c68a8ca5194e037c3358b44820332b4660810319aa334c68b8d15196a32dc0808689168d040e6678cbd199a338c67b81031a190d661ac8cdd06ce0424679436186ce04241b08cf71a1e002c6944637858a35c2163cd831b0218dc1638d728c6f0b4c6a18393073e0e0e1628d6e85a70e0c31b835f1a1e0b4c1b08cf88c6f34941af8d0919fe34046918d17173234521afc2d319ea33cc17f82d585923362169c2c906b2337a164c35f0c6e18e416982d50c6a0b2231cc2d7195518de3108cba8c6b18d45a38c7b0b8231e231acc7900ba31ea003ce35000e38da319ce6f000a39c2318ce7d05e239fa317cf3d139a3cea316c62d16aa3e7c5458fa08c5b3e7c2588fa08a1f143c7e585e11f91143e5aa850e8c573fac15b8fec86c73fcc0048ff486c30d6467183630c420b3465f435986c218ac16b83588c57188465e42d7994a2d2465382d708f62d12314cb511cc6398415f4215842a2d2a312cb4915aa188e37787e08c4332d404c8cb689232d2c38388890921187e56a87a91591183e2da87508c171bf43be460996aa098412c8a188c0f2d243778b4915aa21e43f346058bf21faa301c7e71691180637787e68beb19042d985ac8bdf2d2456b87e288c33e0c2308f848bd72d5450f8c15144117a63ef8b488bcf1ddc100877a869f2d64265834e8bcb2d441d9829100a20caa2f1c057064917865758b488bbf2d1c35281c30bb31ac41494111969e0c2c0228b55084e107c08885d88bbb2b4c4ef8aca8bb3029414845d7894e12cc5b245d58d062d12126cb4d03d2069c2b682790499174e22b84590521174606080c50519173e2018401051917365a88329065a2e044e98b4685e32d641788b508b972d4c49c8c151275070e5a386a503861a822e4c3b30609171e49a8b528b8b286c5aa44c392ae130c4a645c38d9e1b445b345af94ca298452f8a6305261b243658b668b573e0c5338f848b5325dc4bd82928b4f26c45fa89b2896312c45ac45a596b2127c5e284988b472d5422c815f0849017602e8b5087b70f6c24c45a19696142c27e82148b3f37a41178dea891f245c247454b8aca152c4358b4c8b2b2d3443585948a1f3f247e5850f15b22d4a2cec77f17c21df22cdc4cb0939166643588548b2f25cc4b682928b2b2d343918643111e13ea019c033169d0c9e1938b508a7b273c29e45939b3a36ca2c8c95717d6254208dc11b168d163e5a6872310b916365ac83f50b17132c2bb4589927a2d4a2c3cb5907ea13342bb458592ae2fb44aa458396962c0c28387bf09e21394228424f849e2d3208ecb4704fe04722c0c7290afb1b9436f453d913e14f22bccb59092e2f3424d453196b2132c2984577892e2d622bacfb305663ed22b9cbaf049d15be5a382790239130e0e984c28acf2d1c141811c8abb04745a345539396110a08bcb47170e045a04cc0990c3e2d1a2a8ced91ddd153e7a382a51e9115267ea85488a9b2d4426883268a9715942b38b4d0c861c8c25242b5856a3f7a2a4c2b51fb9150e5308a5f16cd1506322867e88e71c8438184728a7b2c7c59945338d4e2f84354453187c6125a297cb5109960ca2283c5071695149e31f85ec8a4b1bac149452195fe110c12d81df0525145e3288b23135d14563c2877e8a271e143c48b668a233e0c22d8f848a1f3f242968fca856b3f6415a8fda8a1b1f143e1828e8a0f2c04383880489cb244427245018f121e0c26c825b052513ee42b8c1310b913ce5a5890908ea2c0c12d880b041e0a4a278c7c10f7e0a3a274cb4d03da12a2272c90f051d138e3bb8c030ef1138643a8b4889bf07ec14944dd8e92300c3a3448189022d2a26ccaf115f62d9a264c955183e253a261c273052512ee6f482251bd512d60ba84cd039109461288b4c881f103c5a944a9849a2d32252c88f10ad12465a587bd16022012247c915051d0cae5a8832b177e0c9a195c32b16a1026604c86211695095e5a6827f04ad12063de847488ff095c5a6447d85be0b64146447b811e180c5a9447996aa107c21380a508ae0a4223bc7890e9d101e1738406811702240458ad716a5096e4a6825b12a511d65a58b03100911ce14c87b50dc61b7a238c175088911be3da846d95ae2b0a10fcb4b02d6087a228c8d11299110e4aa8c1712a5110657f88f5129910fe56b8adb06e910d65648c21158910ce4f689ef051d10be3da8c0d051e27b456544298d022d1220cc9c713922d9a20ac543161e2d2a206c95d0819104e4dd89b716cd10461a4834b0519103e1eb8939081b258414944098d0a2d12203c2e10519022e04587e0880b025c10a43ff8e0627bc36f43f18f022ffc3bd43ef8242048c14843df9182298c50e43dd9696) (ReplayFast.packedGroup 6 0x3e423c7cf7f1f211e367c08f8e8eef3dfc7c747759eba3dba3b9cf5d1ed91dc679583ac8edf3c1478d476b9e063c6a3b4cf051e311d9e7818f188ecb3b6477847639d623b1a3b0ceb31d911d761ce8e9c8633384418c475b9c260c623accde71bf51d5e6f38dfc8eab36ec6e847539b7a374a005c00b1b551d160058da88e8734141b442c98e860b2466d474399ae33c21b1cfe306c50e7e7f0836287273f8c7f343839fc23f9a160c2c11b250d561608d9080170b040058d9485a70d546bd42c18e860e0c1cf839305820b4c6a2474386aa35fa3a0c3551af90d8e7f28362856b3f5c15a450f9f8e143a39fcfc50a1d1a367e1868c8e773f0434645759f3a15d231acf9b0ae918be7cb86348c433e5431043ad9e720eb21d4cf370751153e79a854f0c5e3d022a7c54f1e991ce678587359dea1cce770871f9d9e1c7675c866f9d4618ce3148e8e873b397c1ce43979cba0e5a1c8ce5b072118c672b838e8c53001c31886331caa18a473246338c6639ca318c6311d010c66712831886db38841b6435b9c3e0d6a1d1ce1b06ad001e38d83a3000e38643378e2a800f001c71c471b9c061c666f687179bb21c566e187139b621c466cd83959b0e0e361628d7486d3346c17b42c58c5a0b141ca838d1a7a34641b442c5858a35a2316cd030c57335c67642d798d60b5a1d8cc6905ad0d8e1d883630c563fc21b1c3631ff10ec61d8862d0c563fba316c3631fed15d62ba8fb10c5a3e9a2bac5751f7518d631a8faf0c5a3e9231ac5751f7118863108fad0c5a3e8a310c5751f6d0eb61d6862f1e890eb62a78f5087530ea43178f428753153c7a743a5874a18bc79f43a58a9e3d2a1cec39d074a18a473643a58c6639ea1cec6311d110e5e1cb839d0c5239aa1cec6331cf10e5e3188e8687230e441cb86291cd10e5e3198e76872318c4742438f871e0e443148e66872318cc73a438f8c623a0a18cc319071e19bc719438f800e39021b6c3ad06da19bc718436d800e38fa1adc3a906b619bc717435b800e38f21abc3a506ae19bc7164357800e38ea1aac355073a0b046a0839086ab0b146b642f785ee0e5c1c7836d1a7d0bde1628d6a85af0d6c31082d706ae0bdc1aa86348de71bcc5a445b78b6e010c5a246499f52134c7d544a193d21b9c3da86aa89373cc4797849b1e5e0ef4798449b937e2d4a1eac9d3168e0f545a8407d96b22c8c5928b4d093612840d4807c82ab0a640ce817102a9183e5a6819705fd0f0e1dd8b53078623c449c460b8f06182a2facb4d111e19222e1c7870c1d16be14b80b7012e020a2bec2950be914f614c857c87cf297c53085c30b5d0a7600082a307ce0a72004c0090a791c3e57f8b03160a11c45a5470d85ba2d4233fcad513ce2b0a1ffc29907fd125e24b8b5888132d1433f8be508111c2e5a487e917ce1f9a08bc117023511ce4f7847289f713ec5a64709901a2d2a37bc80916951bd63f28b488dbf1f8c5a446dd8fd22d2236dc80b16951b664038b4a86eb0dd45a946d7800222da36aca1d16a915ee00288ea856f0adc2bd40f981f22d1233ec67d168919ee33d8b448da719fc5a246d190b22d32367c85516991b3649d8b528d9724dc5a9435181320d4204dc09901351b26000829c8d8f24e45a945db8006176a20fc41f16a90f8614c815486e70dcc5a9437786ee2d4a1bcc37916a50dee1bd8b52854b0a941f046c5853e1c7a360c297010503ce0798b4481fb03f45a240f581ea2d1207bc0f7168903ee07d8b4486070c0c5a744e7852a00c2180c301169d109e2138b54883b10745aa442388462d52210c42116a910962128b5485670acc273406f800601ba24cc49916b1127624e8b588d7f126c5ac46ab85321b7a10cc2191695086e10d8b4a843b08745a5430b86162d3a184c309169d0c161828b4e8d5312845ac46a794422d52352ca2316a91a8e15b8b2e865b0cb45a84325864a2d42350c85b16991a763f08b488d3728645aa4115822a2d1a089c113168d094e1298b4c84ab09545a646998d4e2d1a2f6c2970bd91a5e3508b468d2b1a8c5a3468b90ba2d322bfc6a5168d118e42b8b4c88bb214c5a64371801215fa16ac45d08c62d92021c043169d0b061b882c11a3e348468b8d1502121a2c1608d1f0212345468b8d210d6e2d1c6808d0519de0b5466980d719a91a2e5a28129168e33fc6828cef05aa0d7e669866319a90b06345835f1a0233fc160835f19fe1a5c345869505aa33c466b835b0c420b5c1ab82f70c6a0d546348b7d18d51a5e1af8cff0d162d146758cef0d2a0b52160cce919de0b0416a469599a602fc66a45979e0e165c7844693969a2154603885885df2d242ff8ad70de21f82069c2e905de0a32067c0d3019e0a32348cd970f16366225ac3ed05190126004855f0afd00be024802f0969046608c8b46867b1e0c19e45e787e2179c3c382928d1f25d44bc8b668c6b18d463e435f86be3422287c50f1f9d1a362878fcc8d170d7c68542d785ae32a2310c62119711a2675a83391d6d1a1e6f4881b1bd51a1678389631e111a0e04b89cb168d1a0617882eb135519c600282908cdf38a413e8e268cdb37dc6fc8de91bd6377c5da8dd68cd720145a54307860e2d3a32ac9bf169e0b741814653960a2bfc15d844e8c9b223c42946498cbe214a323c86710a9134e2698b508c8705d42264641969e))) (q (ReplayFast.packedGroup 6 0x2b4c0eb858912472304149491f8b6621d43a4491d9f0622d47c2491b969a09e405d8252921f3e0c7c28a7b15021062483c2d7062a0e343488592920312dc0cb88f989322f4435f48ef8f8e0ebc4d848ed969a097c0cb847e91d70c14474c333066a2d92473c3b305720cb22dcc5b911cb16c40be48e396b212dc0c8849c91c31d343c386950525237e3d487b1169607bc46ec27708fd236e7508b511d863b1446cc6891d523a2c74a48d79d7e3b043448e8b0e391b6615a873b0a922332335c6d9181219aa3d5c7ab169123564338b48918f2d545698745917a1712005c3150e8a23546c281cf118e002a46ac3550015073e0e78d728c932d647a983fb1ea90c5618a8b48876319245ac42d785ae16dc1d8483f907e2d3a24dc49b169d23367f48362918f0b4c16046178cb2185c2f6418f969a02ec13f818e918b02ec0ca80349187065c26584a29177132c22248b784ca220c34e48b5950a2a0c14948b38cba16fc0be41299a2e04a468a48b187560e82457c6590cba0a3a34ac1af0c12130c34d403580ae00d20d7c26b04b2255a01ac03509cd062e0c581af0d291a5e34c81890d2d22b65f186d2903f2d2c308881e91572d4c15888a98bfe171a453cbe50b1112c62588b548d770aec36443bd8d760ef45a746bb938a2d4a0d8c12b07160a420d6c1b1035a19ea35cc6bb0d722d9a452cb4d04be065c12848a384fe2d1a450c7830df61e0244ec9df1589226e29f85189133025c041483b969a09dc41d48958f060a4a449c7850ef5204e04c82148deb2d2440b85fd05910bde5a4887110261c2a164cb490dbe2fdc37a41098592042417b489195aa2d22441c6ef169121fe75f887b9d2a3aa2439cf83150a3e120e7cd97039e3662437c40d0b22110c4678613052521b6438836690cb11245df844c90c7258430989528bdf3d947bb41d796922d4c0eb85fd0bdd21861c1839e8f2b365c3ca8d9890bb37046e4485b82462d1a2d4cf070b523c220ebc1ff03ae1b1a42cc58903be171a42bc1e903d60a320c7cb4d04be063c1284143969220540a148559dbe3b9a41ac4551069074e4ab81d31299214e6f488271bd52146131825d16c91b8637086aa841f2c0c30e8329041e1b6a37fcb4b102a1bfa300c2650c022d220a1cb4904ca1ba4301413d9a2e345409e81430521212e355828e908f3bfc78a4845810a1b02421cf151e4d21065ac82eb100920fe72882af1ca520ee0d084a89073132c35442bd857a1b2241bc18d030e1a52274c27909d106ae3a481ab0e9d0b2e16582908e8f1bbc3a3483588a62d92419c817052520c60bb8444905f1c84392828e905b37246ef41cd839a2d62412c5f70bd9208e5ac84cd100d137e5a3861d12a6096c26f8698903f205c36d481d8bfa24fa407cb59032e20365ac84af0b4920164028b58901718642f64809968a17fc43a867c900f2d640d08576826304c45b24805834213442bb4803969a0974137825284e32d4c149840d0bfa1b32134c29304e209a434d452d95da14b45a947ff8d3a075c30147fd968a1abc2fc84288ff72d543778a8b0d4d163e433858e855f0ac41578b528a8726e44e085428ff32d3c25b804106051fde10c8b9f04351bfe37f87088fe7219c1f9c72310bd051e29183f2828b051c0a28b648fe3117460286d08e5f1cbc396828e8fd3064c1464409968a0f9c3ed85b508111cf63958729051d1cde39b873d0b891f9e1828bbb06111f965a285fb0d5e10a23f1c6ed052509b6353826d0b891f7e0d088670e4e1a2a3eec52d0a462b1a3edca6314ca0a4a2ccc1a10e4e16623ebc3fb07c60fd45aa87d595aa2b0a047c08f05a30b445a244b584fa09dc36843f38a5a2b0a063c2e3018e1f420e6c499174e1aa20b8c3eb0969056e151828d02b60fcc0f8817107c1072e0e581cd052117865a782ad09820c0a296c5e10a5a2d523e9cb4b02d608a410c43db93be0f6c2568b548fa300dc0d184e685eb195c2f642f385e60bd414647cd93ce27a414747c98f522d223e3cb4f137e0ef45a947c5937e26f45a78b45096e010418242b185622d3a3ddcb4d0e46219c35047b9969a1cbc333845c8f4b12b45ac83e3069d1e8619c8b4e8f3f2d1407e8b8301ed1e76256879b85ba12723ccc17308891e5e7b18f74874b3d5c79983a48e873c3478f47399dc63bf239acee31ded1cce75d8ed08e3f001c752471d9d223a92318ce911d550e8e1d186308e3737bc70247199bde382a38bc5811bb51c566e28dda8e2737146f04395872a36ca162c2c51b1d1c466bb8d8e8cdf0b146c446339aee3622316c6290e723c82314c6290e6a3c3a314c38f0e663be21c7c38f0e3e3b921c7c3570e3a3b4a1abc3570cde3af21abc0070c663a9a003c62906ae0e3c0038e588c5318a474943578c5a0d5c38d8e1c8c5b18ac38c8e068c57189c38b8df08c4f160438a8ddc8b0316043898dc68a031e143c385008b030e543888db4872b0e341ca8d9e871b0b141c68d8a861f0a5c00983c5061d0b161b482c51af111f60d08b4d034a191a018c00f001a0a5402b847d0061020e14b80c1011207ac0414527922217cc14b87b70c32149a2bac29913d21f0c2c044db9656189a030c4db00c10b26164874285ef0b2468282f70c5a34721b4c2c906d218ac683450f8aea143a31ac6350a1d1cfe2ba873e8f2718d439f47919f02) (q (ReplayFast.packedGroup 6 0x278c5a649fb90ce1cf4367498b8f622b5c5664983807a0c1a45cc6d517f21a923f8c7bd16022b323ccc4cb0f3a127454585c50de60f822e4c7b11691105e5a78417083605641d9830a87c30f845a6896b093e1fc2205c03d05632d3c16e85c8811f023c5a98565169a199c332840b08662c9c3cc8b4882630ac41618b4e815b02b4098479985322d343d88ad71125191e028811a8817191c2b28b4d0cce19940478b2709de13fc27c85050f321234205849f16921ec43dd440b85320a3c22683e108162d543e6898a8f332d3433382990cca0a3c5a988fd0f321f34569898b00ee01ec0b98b4b0f7a274c5664799969a2d4c47e8b490f622b5c3cc849f0f751e665a68b4916aa2d4c22685d3000627ec0ae885b0e162d3433382990cca0a3c5a987bb0f7224dc13e8b4b12c6252c10a87991172260a4fdcb4d0cce0a64332828f16a6107c15887bb0f7209f45a58963042a1e644c1498b96a622f447e896313e227ec4c586d69307162404c898312a910c61f08431084905a60b483e1014a11224fdcb53117a2b4c2c4408f811e191a4e7cb4f16aa0ab408848bf91a21b5a323c4cb16a1059e56a8acc811f22fc0478565169a2c9c27784ff09f21414323849502cd216e4338b4886bb1944334885b13e5059e5a4835d02ce01dc5a688670f620a6439189d50c6a12943348667168a2d1c4e7829107de27cc5a7435d87c20d741ac8b4e93e323444f849eb969608745c3821893cb016c5a349cf821603a409589cf084e111456a8892926f2d344bb87ba82cf2d345a487b102ce0f84484893692e72d3c1dd87f88c8f2d344fd864710ce2d22323cb49169a275c350827d0c8e199c14c86650ca22d1424e807b00f21ee44bb8215013227f414789090dde2b543e68893088a113415f80e901560a4400189eb132e09042648973116a279436a49eb8f9a1b5c5a782af007a27aa4fec359169d27ee3d88b488f332344469879893e72d1401e83bb01f527c6469844493d70eec18149e5969e00f44ecc3bb1365191e5a689d716921ec432349d78e4e12724eacb4d0f62219c34948bf811e15945a68b2709de13fc2828503091a27544eb829907c22d245a686650cce0a3c3288b450de227645aa8a8b0f9a2b5449485c5117e27924ebcb4d13ae2d24433869293cb2d3c1dd837493b312b45a749d78f622d2249bc159014a2d245aa844d0f622b544ee47f1926e1fc24eacb4906ba2d542568b4e93a32d3455f848f0e561b3a4e6c8d111a6113a3dcc9d51699059e5a6816713aa2d2a1aec07702ee2b545a687b11212274c566849f02e611d45a5861b0f721f32047c35d011e15945a688d5169e12b45aa898f939a2d2236ec65f168d0d761ae808f0aca2d3427784ff13a2263c2b28b4d164e13bc27f84f90a0a23545a689d106ba023c3128b55083e057434e8aa715421b7442d86928dbb0d744ec808f0c4a107c5aa815d0dba01dc5a4800313ad263e46a862516aa107c2138159131d278e44487b893a72c0c4e949dd93be276e57f8acc90b7194432f885b1689275e5a686930cd2275a4eccb4d0e4612945a3805116a1275e5a68723094a2d343dd827d12ee157418f894b01320f5412d49d591121eea4e9c96b169527463d88b48939f03a4095842713be113a4e6c7b10c4927165a6869310d22d22031c31f00c6044a4dac667091d02fe05f8663168d224e57f84e51599138627086249017196440547ab8a8e242456341ef8f5607bc5a5406981ea01a407b41e7910e224a0f0cd971b3207840f382908bb31abc2ec443f95aa10fc1568b5493672d3c15684ad060526965a782a70615267e092812716c9263e0958290931b12b45aa86ef15161d224c4c88f0fe5261e54586bf05ba2d3a4c2c5710aca2b0a15fc2bf16a125ee0848369025233fa4bcc56d16b125de13e8889043922ae5a7830117860c22252c65f0949229e3508bf50d151dc65a98ad7115519265a988a70d9518d65a6865116461a4a1d8c3b10c69126e24d8770874b192424d83a48c430ec4310454f8936153a3a0c3150e810e8e41f83a2800f0c5441f82d7000e3aaa1c8c83f072118ae18a82d70c56382a1cbc83f072d1d7641f875c86ab0c541aa42d3862a0b4a162c2d7062a0b12160c31505810e3e16b883f062a0e3c77b471f85ae0c5441f871e8e2f0c5416b87168c4f0c5416b862686af0b5c18a883f06ae3b42337c2d7062a19ba4bac2d7062a18ac7024395862a0b5c1ca438d862a0b5c1c64369862a0b5c1b44109862a0b5c0844581862a0b5c2c08de08eab002c3aa475380161d4a3c9c3b10f25143e1d8850e8e7f0ec439f462f876218ba3bac6490ee91dce32487728753126c1d443ad89363cb41d649718c923d624b7c6491eb503f65a28123007603f24b5c17307c1066e0cd819f051919363268b4c92d305d410e4967834e06a41464965893a2ea4354495b8cda36fc6e4493d8b8616d43c3893c929720ac4138292928f03ec5bc80f8920b240c482828e913b2c04569889c92831d4449ecbf90e9522a64de88a8927709f444b821a92732d3c19b803d061111ee23d8b48926f1ef45a54829969217f441485e8926b345c35b8d149267277c3ed86a6925f1f3414788bd144924b62b68571135d24ae14988cb098524a63e688c7051d249e5a681a104ee0952492cf8b1f1a16ac7b98f7683af) (ReplayFast.packedGroup 6 0x28fe56b87a9142103ce07d8b8d01e5274e5a489d30d3928f65a488790dde274c45b485b8bee216a519c3cf074128b606c86c0877326f41dc40d7819a034414640bf817e035c5a24a2b89361dca50dca1b0d0a2d4a08ccb4702322e042ae4a299e22288e4b88f230a9d288604a8b4a943f29ec7c2412d825a1adc5a347f78fee2d2a50ecb4508522f7c2ea48958f0e225210bc2170525286e783838b1e112496010801f1a2e345409e812d168a24d45a348cd96aa3d7c7b28f7d0f221e4c15a88cd0a921cec492862e94332b8c351484390860ea23a1c7430749283e5a6872311121a82506cb59096e1cc424e456b8ad62c9c5a64a01969a11745f886a093f71b6c5fe86f68a5b14b45a449f188b205bc43249db8c9617cc3d3885a928f251c5a249d3981217a24e6c10f052127165a58dd50d0e260e6ef8df292f72d14675897a91532b5c45448d391522d4a449c59f09762d92448c8e913e103ae22280eb08991dfe3c186fb0efd10567e984151fa11f065a5861b0f8211d242dc90b0c3617b23ccc34505420b6435d46f396aa2b544994481835200341738037090119b601b830285ab049409382d507dd19a66fc866d1baa377a31fcb4915ae17f42f4463d84aa2e3425445338a662d1a2becaff0bb913fe5a882bb0a5d129606884e689030a342e884e688f7119c5b2445b91fa26f44d543e18e4a15f20f2c4a51699078e6f4894b1bd505765a7830717720c120acc43313b504ee5a784ad056104c63e389bd169e18f45a9408f83c607945b2407b816e02e414640778aca2d3459384ef09fe140c047813b11a627345a7807716aa12b403d83e10cd2197c0988b4708f618fc0ac815d169202b443384810ffe180c168823308b6109c15682a905220fbc001803d052603ec13987c70b1118fe27f84ef02762d3c03b8b55095a109422d447b8f622d22218c3b716c90f865a683e10f622d221f0cb4d0d26219c5a440ad95ae224203dc299169a26d442d4077921213fc2b28b4d164e2d3c03d807707c210c203bc5030a0a13e427f84ef0aca158c5a68b27011e04ec4698b4f00f618fc4e280770a0613bc2b28b4d164e023c4698b4f138a1ef45818acc80ef11ec379807700f2271432f8131168e27ac0518b5105ba0ecc26580ad0b8a2a2c24e447b80ee01e45a68b2716a20b7443280a508d20a443cc82af12721f1c4d783d508f51e6616e8b4d164e1e6231fcc23138a2d344848aff159a1ec45a4441792de3da2056c2dd083612b431f841680f7140c277808f11a62d3c4e282990aca2d3459385550ab613e428284ff015a26d432f86670cca2d1c3e6807b0f622d22056c565169a02b43d88b48815b2d34593869310ce2d2203dcb5105ba0a6456688930996274c581807b130627ac056886493a31f1c158485b85322d3442d89d093e3129c2eb899f076e0f2c15249cd8aca2d34593865114021a4c2b28b4d0f622d224e2cad31121234e2b28b4d164e234c3d88b4892ef2ee41bc496b8bf60a4a469cb4d168a19444698692925f13443ce48d390d22d22465c4cd088905a6266844c827715945a68b270276232c0b48b4e91972d345a28651157a2712384c6670cca0a3a24ac11317160452249c099129905265a68667029112065a4815d10ce1a720b4c13b0aca2d3459384ff02d20f8421841698aca05a409d8abd169a2c9c3338149169110c64ea8b4887c301e45a686670cca1f345aa8b5109961e720b4c13b0aca2d3459385550ab613bc27f84f90a0a05a403d849509261cc41f0866513aa2d221f0cabd08661f3422682c30bea2d1c5a683e1015a25da1f0c7bb169105a609d8565169a2c9c27784ff0a0a05a45a6866507c105a63e68b55095a05a4249843082d32d441fd87cd0f3a2d5209dc565169a283433382990cca0a3c28184f909fe13bc0478131136a14143288b450cbe2d4449781690dae2d3c4cb82f10a06141427c84ff09de15945a6808f168e0a641478b5102d22c9c2aa855b02761ef45818acd1122262c5a4413b969605cc4f580ad10ca2bfc4a68099042a09f44fd87bb169102b65a8810d015604ec1d983ef05221794028803d079602b4037416993e2234446588d302ee01dc03d816913a625ac265849f1696273424087bd021a1854384829100060a4c40a8b48925f140c27c808f0aca2d3414c8a0d136a199c332828f09fe13bc593813116a219445a28505141624bc50c89f111a2234c03d816913a625ac5a587bd159a2b4c5074a198a0613e42778565169a2c9c0478299141a26d432f8b470cce199414784ff026219445a28a0b125e2d4428286d709960bc45a782c315a6286457f898b169128664c18a138f7a28465818acc93072d3c5a5817312d627ac4328445091a02ac07583b313060a42497c299051e2d4403c807713e21b5c1788b4f099612743ce8b550de62b4c545892e93e327c426541318cce0a64332828f0ca22d141578a0b117a2d54098815916a2283e5a78b55095a0b741d9863f02210abe1578b4e941b15945a68b2713aa2d22505cb5306f62e0c1bb49fb8f622d22448cb5313f60ab44488b5493f72d4c1dd837a829305340a489fb1699153602d854c917322e45aa408f8aca2d34593808f13aa2d22504c051022d280e5aa8ad313be22e2500c869169111ee4e585e5168d0b4623d82d093fb22d4001829093c7)))) (q (q (ReplayFast.packedGroup 6 0x179c330827d04a906de5a9840f0bf62afa0c1c96b081d018e5a88583018602d400b801108220d145a9890d0a0607345a6806301962d440dc8183036e2b4c2b78b488b072d5428187a48aeb2d4c4ae8ace8adf0a6c5ac84fd0a061bbc27f88390a7b1c9425c84ad0de606ee3c381ba89ff1bbc3928b5910721e9426584b90fa209b422788b5112a06ee2d8874c836f1c94569829b16a22d6455b8ab11072132c19283d5135206042c386ef1691060e0658b5909fa142c1a28b53016a00040dd81b703061f320dbc1b703060a3c3908574837700045778b4883732d6425b81970b49060e0c181b910b62d220dccb470ade02ec52a8b44836f05dc45d87030e0e0a3c5a58183168e025413c82148307202c5a44063839a2d341a28b5315a62d445ac84fd0a16140c48680b50186032c000866300c62ae45568ab71332060c33186450c96193c147856f0e021c842ba418383762d643318b450c1e2d340a788af168e06dc5ac818302fe20e414d85870dde2d220dbc28f036e06e445b891b04a609f43e084cb0b0620c20ddc56f1692197445786590dc611cc39088cb15c9018e0e68b510a16140c1a28b530162030c065800109fe2af40dd80630f6a2d22031c663169a22bc1478b470306193c0bf8b450a7a1fec54585a50d521904118831700c514f65a2891b169628fc5a444ff8cc607345a6834516a62b4c5a88b5909fa140c48680b50186032c00089dd1072132c2c684ff09720bf417d84450e4e05dc29e8a410cc6192c0db8b45116e01a2520c28f0c9e05fc5a287fb00d1232e0bb88ba8dcb2d6441c4587897212b447087830e99053e0a5814f0e421b943808ae48aeb0a3c5208b488adf2d1c5a5809504f215bc038821a8a7b27a429e41cd868a2d4c5698b5116b213f448680b50196000459185750e12199433387c302b2132c0e684448aeb15d43d88b488aeb030c00b80110822140c1a28b5316462d445ac80b51072132c2c684ff15c20c9417e82fb07aa0ee42ba8661046e1b3a2bacb23169201a412389d4839b05dc2ba41c596b213f4281834516a602d406180cb038a2d445ac85030196030c0e680b5068a2d4c5a784ad16aa20142388b4d15fe277c52c8b48838b07145a58503121a161c28181cd16b2277c5aa84ad169d161e2c38ad71691161e58487f11699071646581c50b0d1fc659187f0961320145a84b0782ea232a582c29f07652bf604a811895eb2b5c5778acc858f2d441968b81058d2bbe3da87b7051d1c1637488150f061b12218c3c108611aae38286aa88e3135c2384a038a5a148c56447e5968a280c5ef87e495db2ba451e46f790321bda4b7ce170cc23852160c96f05822bac6c642c185823692575cd971b322eb46c24ae796922b5434e4ae58f9a212a361cc230b891af635e86c305252b8e54d857695c31cc42c644718a7e11c241cc3f5107100d60cc80348c032d343008aa28f6701ec187465b8f662d2232bc6570cb60a3a52bcb4915ae21d43da8a5695bf2d34064825f0ae72d342b9825095bb2d4c4df86c689d313a45a64adb9f0e3ddc7b28ad994462b463428f108b831e0c375874e80bb170402e8b46959f23043244abf881a0a4c46789569407280c5a2491992321712501c5fb0d5e1752491cb5515a61f6c4998a030dd6248a55dc3f707f2291a554c909139626a2420cb4d049e2e4412a475996b215b442047578eb21d5c6f48deb1bc6375c5da8dd4954f2d5456a85c4954707b448d4a9f9586304456548dd969a068446e48eb84d21b3a3bacb4719fe0d7c0844773969e175c47541d783ae2d4a24dc49b0ee90eb61d6877487230eb43b9435b86b60e421aac3551b4925be1608da68eeb25bc3ba462d92de3daa2a7c54f1e1a3c921cec3a5107e0b5c18a862c872f0e5c41f839d1d3d2a761cb8e9a92e30e5c74c454f8a9e25c21d4cf290751291e06c8a469537134c5ac4879961e151c5a54663817e198c5a3466190f22d22134c0bf0cc22d1a0d9cb4916aa1bbc54587ff0e9e180c0d9821304d1290e0b08a4295332d14091807b01f524ce4998b54925324a45aa480b91e217dc4054a5991fa296251fc8f5147d24be4978b58914f229c5a640ad8a5a02b23d5c53f0f55263625b898c949b1ec433f496996062d2c2a3896884cb097c13288830e9d00d605c8034920324045ac47fb84be09944418748841f083c5a547d1895a1fea17ac7af0bee0bd23cec79d16b11e6617387d08c8714fc32143df87be2d52187c00d061d0ba61748a4c87fb0ff43cc43e18b7e0f8254bc90b101511ee7c18f8508c211ea31ec63d169925964b28b58952b1eb437187290d551f9e3f38b4e8f4b1e945ac484983de1c9c42484a886a70abc1a947118e821c42549c9bd0c8a26ba548c98516b12a3e5638a8d8ae22d6253bc8bd127d216e3d3885a8df31be45a54a7584fa09e4335c66b169529ce13c8b4a94e32bfc5654a6f96aa2b4c1364a6d95ae2b1a535cb03158d29a61fb8a6787f20a3252ec7b11585296e06686c094b32c8c4c54a578dc61a7252acb490bfe21d43124a5395fe10d2527c4ad093129361fb86ba94933c9c1d44a4394862d520cfc19f09cf016427344bd968a00dc07d445396aa12f42298426948f036c1464a458b6e0c0a521c7db0dda1b52520c6e70d551be613c83dc8d472b9c35146e18df21b8244dc1ed1135) (q (ReplayFast.packedGroup 6 0x1e2420c405f96a2140c031834516a624342818ad700be2d144de85ff0d8e25841eb8b5101862d6441c858d097212dc393806080c72d543d24061912a1bbc176405f80c601745a88ea1038a2d642858dad09fa140c00b8011082224341a28edd16a602d406180cb0002017c45d88cb10721e94265858d02ee12e425b8b55089e2b4c3938061169236fc25086ef013602c45aa8b51058e02ec19c83b305fa0bec14d81b70f0e0bb4132806881632d1c457896f1b0a2d6441c84b70d220d546dc87531ae60b4c6c68da11b6e373c3ab8dc91bca19a43ad87a516aa1bbc2c6872715a6132c2278f5f097222ec0bb8f730d123e4c76684150d0a3bcc78e8b470eea272c04f86331c02164c706871306da0e5c3b185510ece28ac05889cb0f4a2d542c68b59107212dc39388bb02ee1284569817e816326bc74689bb136e25c40588ead112e221c44f8ec31bae3b5c38a8eeb1bea3bfc7048f1506b6292474a84171d523dec75f879102f906de5aa840d052622d446086090af505fe55c8aad156e202c43184ff051d05f676a8ee71df63c445118f651eee3e34317850f056a21842a4868d0c423e1c7c28a7b1502104a058c78103861e143c38789112a13640bd8694813f2c8c3d8898881372d34591870913a9020623489fc80c307141a28b5316aa13f42858503002e0044208890d0dd6170454287830bd61b143c08ab7157a09f45a486610f061bac4338815104e1f645a682530436198c05d8099168e17b44e587cd0e4a1d340bf81811351017e031805d16a207145ac8503068a2d4c06180cb00be05840b280610d520b3454d860a80c312e4256892280bf018c5a885030162030c065809f04aa017c0658503068a2d2457f806300ba2d445ac890d0162030c00087a900c202042568b5513be0954239817d062d017e5a580cb0a060d145a4805f00c601745a881c5002e004420880b1016a030c000809b0d520c6c320409f96b212dc354831b0c81026e239850316a6142c56b8aff16b212b45aa89df14b22d3404f8b5314b22d345ac84ad16aa140c2858ad716a224341ea89cb062e2d1c2b782790766026c31e409f813e140c5a9850b15ae2d642568b5513be1f4457f8a590dde2d44486853d0ade055c43183b309862d1c1638a2f090a06da04fc28f15de17dc40588b712362d1a04dc48506590206354831b0c8101860e2870715fe018c02e8b5116b2140c486834516a6030c065870301020d145a9890d15fe07145a88b590a06030c065800113be29645a681b904aa1bbc030408196aa12b435482cd15361e1c3be405f80c62d440e28b5909fa13d42858503121a0d145a980b10186032c000829f0dc6161c12a847703ae2d243778061019602c427a8b590dc6030c1a28b53121a140c2858b510b0e13f40318aff04aa000423b81d716921bbc2398b4d053e2d2c04f8b4b068a2d4c008890d0a06142c27e81c500c62bfc06580c3016213d45a8858704aa00045ac86e308ee075c5a489df15a6007c00d829f00ba0054437878707e209f427880810442089c11485a10c02017c04d44f195fe21bc0b184730d2e05dc42d409f968e246c28b86610132254c418828f15de17dc57340618dca12e425684f080bf017c030809e88ef277c57f8a591691075e02e8b4d13962d1c4e489df16a62b4c14f8aff169211cc377831708ee2d244e58b47053e2d4c04c89450a2e28fc3d4899903ad11de0be87a91696246c330883112a2233c29782930bfa20a431f86c71042104c54384768a5f1e1c297483192c2257420688950a5f16c44a0417d96a62b4c5668999132a075c0be85b10819145e5a582790436020410a41d796921bbc5a98ad3159a26044ca88e503ad0c5e5a9828f15de2bd42fb89811332172c4a285ec84ab2d4428180c301961c9c2bb825480c72d440e28b5909fa13d42858503121a0d1405880b50186032c0008063062e232c28b87270b19145e5ac86e316a62d442c3829f15fe145c5ac86e313be2d4c5698b510b0e0a7c3f88b4d16921bbc2978b5116b2132a297c965097212b441884f08a2f2d2c28b80810442089c1148b4908e61bbc3008b47139622bc43787870b7a0fc413e889f042a02642a9853312be06343a8874d10ee2a1c191451796962bfc5a9829f169211cc34b816e862f2d445ac80b501860c5c1ea832509950c5e5a8850301860c5c393858c862f2d445ac80b501862384065850316a20d145a98017002210445a289bd121a145c5a681b900c60a7c5ac80c30a5e0c5c4b284ad16aa2b4c2ba8183127a21d45a4452f96b202d4061852e91c30c9426548cb9176132c04e844e8c03277c57f8b53169229645a686ef15a62d6448d86010cc2098c577863f0a7a1aa426788e90c81216e57f8b5910c621bc44a85bd0dca0fc43be87d1127628bc04c844090632d441ea8325099513c638389df0bd62bfc569870302ae1e1c47081870b621df42788a2f15ca186c22047c18bfa103a381c40d157e18542214697843a27ac10c827d168e02644e588af0d2e21ba371cb55058612b42c1458796b212dc41c4583814a109a166c7270b49018e5a88b59016a030c03183b30a5d09565ac84ca836f2d3457f8b5304aa18f45a289bd036d0956305827d059a0fc45a5878704f221bc5a341cd964614344ee41b78c162d4c5698aff0aea145c0db8157127a) (ReplayFast.packedGroup 6 0x1dd45a646d18da22d32231c4631699274e3d889d2807f00fc5a7466d8cda2d3a372c6e516b123fe5a883d513962794193483990722d6204fc65f013d12162428b588dc32a8c5a6464d82ca290a30bc8ff0c2d02e605c864c832b1c84370417f82fe2d3201cc19500710e8e59483a28847108c5aa4a09968e048c50449c38b7a15fa09ecd171a2a2c6409e48258c3620924bac9c3143104b64ba83a2822b2d1c096811490871e8c42f4065842a019410e477591121e8c22e47139e02210a32dc7750cb518ae7798efa86b718ac1ad464b8c96193c14745938b261c4a2e5c9bf0776172a2a9c1650aa52cae5748586965336fc4ba4a9395de12e24e6cb4b1616187444b87070cd521fe76089cc90bb049c5aa83e5074a11e23bacb211be5078643f8a92831f1dd41af818f19d100162c9800510ba0782099cd170266345257acd171a2a2bd409e4b2596aa109c5cd84208073034401c4b218d0e375a38dc71b07452c6600286bc929737a46f587e38452252a3cac7e30bd519c66eb8df303ae1e540f1422d9bd237ac0f1822d045219c258bcde91bd608b411483b2962b18b47bd471b8d1a1c6a211c423179e1072589ce8d169e2d44750868914811e563ca859292df25bc33e42ff969a174417f4b119c1a0db219ccf8306723e12368c7a310d21b42587cda11331269619889a48c2f17dc30b4b0d9d7e2732584cad70f6e2b0a57ac29f0d792b8619187da959f37cc567439987aa0e642d346178f4e185a567cea91c120d6c74a4abf8b26372a346c5930e291526346854895733a5c7544aad9df62a6e75f8a93939a3b9a46bc8d7139929ee704835a94e7164c6e58dde94c718bc36c4a5d95de11b23ccc87f13991cce7c189891f09015602a80b90f31193601b803085eb186417a4463911e193460584628adf15bc1ab873314af1a247454a418e3a1cca51fc1870ef9154e0ab840d0c26154a24ac495168d284656b8a5c941f0fbc08b462396922ba431149fd9bd2256c6f5477b97fa1dea4e9cb4d03de1ea453984a893632d343de8a0e8bcf09e406a84a8867b0cf414985bd0bcd1d463c186e90ea125ee37789d28e971e1c2da874a921b3614486496f831a10a243fcea116a22d3c746868910fd2436337890c9297256c14840cb91ea032a486c6910b25235e7508b511d2e3aa446b46ed96aa05840b286ed12651a965aa88c10d49234e2ba8062907f151c29f8aca8cf737a46f94189831219ea39dc8bd11a518a639d8548874b146c28f8b64873b19144e589b0862b23c44e58a92817f243405f894b07390b5e48680bf129625bc1d2883f05ae0c543148f1e919b25ec4664907929602fc4834733921a1cca003c94b017e25bc003462b817e252c3154765921a1d922a8c90d0aa10b1605f82c4871f243405f894b12de0e3a2b7c0bf129615ba38bc0bf12961c5a313c0bf1296189a337c0bf0cdd25d605f894b12e90e5605f894b07290e3605f838c821302fc08445939296164a2c0c94b017e16023aac94b0ea9002e4a5800b1b76374a15ac97b056915264bd8548939b243476a49a9929636e24ccc94b1b6d20ce4868ed6902b20544194039807200c208ac09502290d5e4a5890d017e3a841ab46d992f61cfc36c498986720a6c45a49838672111a38cc71906b501ce56a8a5c808f01cc02389cc86032d3c2608300930323f4536497b9fa221e47e9490d9d962434766496b9bca19a22a6c54d16a1051e291852d028e309c563495b903608b45a5494b9b5a07bc6d749479696375c6f1895a8b1f3ddc788858e807f00fc19b815c928b105c7bd493b8b6e0c0a491c4130b1119b61dd866c8d4b2d5453186a490df0eec43748e596aa0ab416147e983321fa2470c71b0745233e5a78291007a04ea43bcb55055a21da454c9b1030219f243bc523084d21be01e830c90c337a41148dea90bb08b46df8deb1b92260a42dcb45011a0eec4a3485384f202ec476483183de304c5a6857104a9209e13985908fb32d342b682548f5f02fc5a38d0102520e323c4c951183a253a3c2c1830d7d0da605f8b4719fe24d41c6435f817e0da44bd40bf99a633541af80bf168d196e6e58ddf03ad07be0f7865b16991d6e4b88eac8ea71eb43d7828e86d30da408489351a011c7e5ac83e90aca203a378cb59095a0fa44b246e5832e1a5e25b86be8d2b06740d1841085572d5414882ab08f118065a687b10d2516861ad8df31c11163e5118f648a7b14f45604587937a161a1bdc8a916a501b61ba806d06f5161e2ff893e86b725bc1ad439d92de0e721d1c96f07450db64b7836c8af725bc3ad431992de0c622b7c96f0e3d0d5e4b783568a7b3034565450b969217fc52b44ff969a09dc25444fd968a00ec3cf44a18e02128227acb5907ea1272278c909142112e656b88f515891216175847789a215e2236c8fd08d9105659183fb92122b021a2cdf70cd21a1c42e433988d211ac148432d87f62d6218bc94b16910bee0c184ad0bd50b365ac84b7032e126212acb4d124e2e3441d421790a62d220ebcdf51b7e1c520e2c183095a1a6a040c46b010107060d582170e9d060e25c8b4e82ff1e8c5a688890f722fd42c7417d92c207044a940cb95a62772061cb5910722e942c6405f80be2d3a05ac6f1169102c65a485f70f6e1a7204dc7c70ff1018e0c18b5280bf017c5a440618f0a))) (q (q (ReplayFast.packedGroup 6 0x28445a44059839a01645a3805316462d3c47a84d103e62d243d88ad704c21eac38780af01662d5422c83ef01da2d1c02d84d10cc6159c04b8b5f0f3903b623e892e81672c8c50887b110ce293437789e911c61c2423e885f093a060c10f405996462d3c268805907c62eec5a4896516b5016602c89cb00a62c8c32f80df169e23d42688b551692219c3d882f514222d6c3eb87cd12ca06044c64059969e073402988f509a20164059805311ea05541968b4916462842059cb4701da016c14183cf05f2125404b8b2301662d24130870f04421272059c0b314cd05562688b2316922d6c4bc880681db2d1c141805b02ea134405e83cf092a03b41978097015e2d7c14681c907f202a40508169040e055206ec0dd088d09863d88a6c847323d42be41f3821a03740f94221815e2d7a0f9c175089507c613e8118839b014c5a58b030f7a26045a4405380a60b745a741bf86660c120adc6c30389045611088e881c7068459a87de80a7014c1fa40cb8f62032a029c72304c215942b18b4910ce0abc2688053169e0ab45dd82a3055204540ad81bf03de1e8c0718b49164e219c0f240e3968e01540f980e30dde2d2c5a382831692106c5748155051a01ec0ed80970bd2046416883ef0b5e05ac27b821481c72d2c5a3828305520a8c5dd80e303e106fe2b28b271692219c47588a7168609f40df81cd03e2076c3858a1501c506fe2b28b4902fe2d2a0adcb4904c2014c5a781bf02b61ec208ac8f1164e219c5a285ff137a19445a0831508521b3427d83b90cfa1e8c5a3895d04fa0f5447f85b51696016c08a827083e72d1c05b8b5f125d07c65af892e827f2a24543813e822b0454582415b85520a8c5dd8565164e2d2443388eb114e2d0c13e8b4700aa07340ad80b50dde038c0f8828c82b72d1c02a827d05520a8c38581db16be056c10f40e3968e2bf42aa855b012e07cc08c8125024e0fbc071816b051616ba10fc75f0e9d076e5a3809703e604641f78229043d07360bf8b48837f09842b28b4902fe2d2a0a0c70b0e9e06ac1cf405384c2158c4788565164e2d2443382af16aa2ba45a7805315122a1c11c8b55055e09845a7805309a22d24545849d0f622d242b28b550dde2a24543813f02822d1c5a5828315162ba42aa8b270ab6219c26888eb02921b3c385862315fa0b440df80010e12054c5aa80af08e207320dfcb5f012e07cc2d7811909ee1f4c10a821b07de0ecc0df822f021a076a11ccb450bfe161c4de86510852257c27d83b904721062071cb4b01ca038c3b982b1044e087a0edc2b3133d0506593886716861ec209fc8f11692219c3d182f7114e1c2c44687ef10321fb41b3841912a5014e5a48b550dde2ba447885550ab6219c268869b0b8a308c471874f16c206ac3a4840d0b6e2cac11d8b450f462d2c3218467116a26242fe8053066e076c03783c3027e05043b9426189a209845a78bbb0d510a2e10a821f09d602ac051842483e307c40aa42619692219c15784d116aa2dac57486ef0d3617146118723169e0a045b081ab081a2af411dc8f10e9e0a240d58b4915d21ffc30181c1116a0a2c11d82610c862d2c2c289c90832104c58e86a296bf068c5af4b6f8306127250fc867169109d65a3899f16ca09d408c45fb9f2618ba0b6c16d02d1102620483e70bf6287241bca1f1f05062e41b818b0e9916e62dc828e8c3318644a64b6d91c22c4a570ca5f14c22b8234bc1910d2d0a0625b8280941f1c443488b0e917f10cc45f40ed968e283c06e80ed065d2bf65a3812115f92dae54586a888b305b422c886496d31ef43e684f096c7037407682c696c32d540b2817b0dd6070434d4b5f833a0a32063c3c90bad016602c80c696bb0fa43544b5b8f62219c5a14b57958e309c5614b438d9e2fcc35048eb849623aa5a0c869167f1944367436d9be60db2302c8170c092cde1af8b368db7187436d498196462602269c4d316b11ebe5a28ceb0f5d2cf67bd87910a1d2cee7618764967323843438b488e2f2d2438b868711c12cde3888b0e9667183c0fa81f716652cd65fa86a096672d6420382cc938b37244e24b218c3a254a1b1c32d15890ad615a83628e332c8c57f8a59135627bc4f6870886b71c64590835a96633c441d44adf817a28ca51bcb4d032e2b7a3bcca370ef12cbe54e8eac90973c4c1d445af83e616ba40ec96110391cbe397884a819f033c519493f8bf6258449f4b2d8f4620543854b29917a22fa3f5c7a3102a1faa1cfc21308190e0e1c1839e8cf72d343d888690c6913c65918ad309e10016002867a8d7b345c35e8d1496330b6c5194aa3821218ca531cec31351290e7798734828b345c0a28d149433078c470450f9ece3ddc7c6862f0a1e0ad41b185490c423e1c7c485111ebe1e5a250c6650e121cbc250495580a201ba42ecf011e290a6614c87088ce30484092812310b9075e4b08954800b375c5a58671000a075a031c16502ae018a2c7c58f1f0d23367c180811f0920ce31688cd1ef614447c5879114c51ece06b85d1168e0c545a2457b802600543d9414f82a61efc0a744818022003c24043978af60e5a18cc319072d1d762bd875c87270c643ae42b5856a0e4a1c1c2b507051d96419876493cb20cc77649a990663baa1aac35513510b0616089a886db383c1b649999b462662448c4b31121073648481cc8eeb) (ReplayFast.packedGroup 6 0x139e5a48ae901621f32034cb45077601a20cdc19b09cd0dde5a9897706ed13b65a9807512ee13b21a2cdc9128e37941a24567969221d44bd451b968a17fc4de842889db01d4035837689d72d14428879e888b1594547442386be1d046c68b0f1b96160432d8b48884312dc5a744159f160a063178280874b0eac56f435b946a3dca193c62706b50c966eb812c86230cb41f48ac485132d1c68081290cdd0a0639f86d90c522c9c1c1427593962c8211dc0990d3e044a10fcaff082908060f784ff0f922d2a0edc9d9169d07465a68a4710ae13fa0e5cb010c2220420cecf731065064625b88c282d3006400d801d0b59045e5a58b0308ea25440bb82bf0889014e02982dd169d037e02982dd169d014e59180531692037c19688f51421037e0298b491646037c47a820681bf2d243d880df1646134408b847d0f3a2d3a09fc5d30572113a08bc1170ca22d1208bc2691692219c02980df1646134409f8b4b02ea23d413085470e1e11640758169057e0aec32f8b4700b60a0c1f78afd022e159c2e981cb07aa026404b800309922d7c2068b6f0e460cea09fc05316922b5c59188f501650276569809c8143068410f409d8f9a2b0a029c05316921ec2029c0df07d22c8c04e8b2303222d1c5a4886700a609a405d869280a7014c06f83e909a21e745a7409d968a06744978b4e80a7134406f8b4f095a0fa404e805309da1aa2029c13f013a06445a7805301be12b4320833706621c9c5a4886701c609f41f486e304022d7c02f409d9692219c06f83e9164613445a784ad13ae027447586a8813b2d3c02980df095a190419b833109a20fa44eb83351692219c0c8813f164602745a7805301be12b43208333066213441f489d7066a2d244338191168e016c09f80e304fa02840d08333066e0cc45a383e907a60c443648b5f04021b8c28d851f04ea025c0bf8b4a81430c7c09283ef0dc60e942ad86a8813b128c2ad85650d4209f40508333168e016c1d2823b076602740e881db084508ee57e817f169502865a3805b09a202841488afd02fe2d2a100cb4707de0a4404881188143027421080a103b701fc0e441b78b06107a04ec0a9013a07220dac4330d55064606f83e91646197c5a4847d125e2d3a070c32701c20c9209fc72301be0fa4268813f0f3a2d3a09fc1b50aca2d245918b41168a219c57486ef01be014c0c8848d027e27fc502874911e216dc32a8b4f06060eec0a08588827f06d4246819116462d24433856516862d045a288a704fa1b3c47586ef00a62d3c32083310e1606dc09f8b4b03b62d7c00087090eda2a520dbc8f1169e2ba4377886703561d243a785b70caa0c0c1dd81b7117a23043848a9504021f0414941b795d2289440e858912ba07020dacb4f09a2037c1f484ad0d5106ce4358b3e833b19442cc40df96aa2d2443386ef15d2037c0588221065a279c39e8b551692037c3d88b2309a206740c1849d08fa08844f389e90e1106765aa8b4901be1ec4433898f15d21bbc05881b3168e016c59184d1033a1f340db81b50ebe1d3a0dbc66710bd067648c8ac281bf1c8c1fa8b4916aa219c4c785ff168a1bbc3d8870b15d202c40d98b2300a6134406f818316d612743208b4f0d2a141447588a703460674198814904fa23f43e6898b0fde2d2c0ed8afd051a0ecc32980ab12d1037e5a487b101be2d545a48ae90dde219c26887ff169e06dc26888e2836f06ac109829311821a6c6118b4915d21ffc0e08273047506d613e8191093a06d40e4888902ea2d2a06fc8f116aa2d2457486ef10ce2c8c26885c50bd609b445e8b4f036e13ac3d687530e12238c5a487490e9e07040c08289105217f406f89ab0bd227244e389bb050113ae5aa8b4915d21bbc5a7826d0bd6219c26887ff11c60702140c82116cd06de5aa8b4915d21bbc2e28b4f117a09b42f581b3168e219c2688563050207043ff8753123e2d14275857683672d545a48ae90dde219c59180b10d8606cc39587290e7a241452641b38d862d2459188f514220cb45a48b230d862d54433898f16b623d41038a4d142227a432b86bf169605d4130887915d21bbc3d885fd09a225940c18b4f11c606ac10981b3036e1132361cb4910ce2d5457486ef0162134436687270e561ca436189288d9b2d245918b5b0aca20141fa46c38306261c5ea89d68d7f222c42146a383560a2a34ac565100919f65618acb03de25a2182cf8513ea0c12321c3d9042915f62a887668a4b2a244ba44fb930e24a219ac4a7066a190227bc3af08222b7a275c3af0d2a2b7a24ac29b076622aa0e5c19103960722236c0350519111e2fb8622884b219c377874e88372d543758a650bd510162fe87ea87872784594439f838e1e22197c2dd169d0c167c2873313f206aa17cc1830d510bd615c829084272d24374874f04261c2a145cb550fb61a9c352852484e3247c147405380a60b745a742218f622c8c236421f8ada1afa103c7b103e72b5c5ab41cd8afe070c57040538e46014a059c7bd14d501660ba816880a7014c47a8b2300b20cb45088b4880b32d3c0598b2300b22d140e687b1169107363288599125d05560d0856d094502ce5918b4f00a623d4059832d14222d22059c05316aa23d426880b31691037608680dc81db0a0c202405980a623d402c8aff164609845a4405980a623d45918059065a)) (q (ReplayFast.packedGroup 6 0x1ac5a2803b02222acc55083bb0a0613bc2b28b4d0ab62f542b58b4910ce180c4ad881b00ee2d2c2038229045e089403a80b101160df402380010d921cf4074807f0d9d011e5a283bb00f60a3404080470979022e5a282a1054e01ec14883ef13e502062038b45077601ec14684bd006e049c1f785d7054e0c3201dc4ef007623944848565169a15ac5a487b102cd01d65a283bb06ea0a8403a407f86ba0a42035c565169a01ac3d88b4880d715945a6886b0c6900ee2b28b4d16921ec4433803b0c6a2d1201dc565169a2d2443387b10c6a01ac03f856b17aa13e42778503014a2d242b28b4d0f62028c097803b05220fbc040807700f6219c5a783bb13e60394168808b0892101c4e7403b81fa282c074812b089e02bc213848b007501d62d7837906ea0a34085829100662a62035c4ef0a060294051813700ea01ac1bb8b4e826f15945a484f90a0a15ac081cb4d10ce26c45108102825f132c5a84103969a219c3d889b10f7609f410d40fd854e2d3a072cb49030612b45538b55055e1894168837481472d242b28b4d013e2d1a03fc4f900fe15945a485050ad6028c5a687b1126d032e5aa82ad0dc502de1c485d6814b15945a680a50f622d22052c0810aca2d345a880a510ce2d22052c56b17aa15940478b45169a1c8c2fa88eb114e09f44d88b4b15fa24242778b4f07760b7405b8b4f07762bf403b8b4709f214145ea8111051a00dc05c848d05622bfc03f80a4816f2b345698b55095a273a052c0a510c9023e5a6886b0c690206040850305d22d42040c2a1169d005600a8b4880df0a441d982b9058d00ee5b18a0b021e03a416340358dde2a9a00acb510aca2d343d880150a0614142b18bd50ad603940978b47006a2d4c01d817700de0054044808d020501be03780fd00ee0204047827d180e2bf443388ea811f2d343d887ba810305fc5a5403b8ad615945a687b10076198c4338692807713e45ea856b0ac6159400a855b0aaa141428180e5121204bc5a3803516a600ec07e8077024219ec42d8b4e80df15ec2d780991696222423a403b8cf62d343d88013052e02dc0408089022215ec2d78099169612444f1886509e22d542e9803b024613f454c8267076a20d201ac56b17aa158c2b28035025e2d1c0728b4d002a140c27784f90a0a15542ad8137099605cc03785630aca2d340b9856b0a0a005401a80e517aa04bc5a382af0f62140c277808f02ee2d34332866315ae242404080cb02de16bc16880890b8e2d3c197824481972d2c581858311122d5433584af0132168c2bd86c105a2171c3e38b4f008204ea047c0fd093e1eea037c0dd089a2d3c33182af0996199c332837b008212dc040806f01022b5c48487b109e22da408880cb13d60b4405589d10b8d01be5aa85a30ba6233c22a83ef076601441db808f00dd0dee3f484210f362d3a122c3b30f8905ce2b5856513a904de5a68aff14b227bc4f6870913a904be5a687b10cbe17d45548b4f05e22834265410380ee03f6069846c81cb159433d8b448137134416e88e280972d4c47e837a806b00d45a885650cf62d14197809a806b24242b1856b009626bc01a89cb168d00d602585630ad626bc2b2867b168a272c01a856b16a2012c3408015016e1fa45a784b716a2132c27a40358ac615ac5a8804b0d0200d44d78565169a1ec400a850317aa040c26580fd0eea11745a5827d15fa01dc14685af0d06046407287f8822f1e2415f88bb02ee05cc24f8474820712dc5a740fd8e621272040c0911089012e2b28b4d0ca22d1432f8b4716a203f401a801500960a3403b86630f6215ac3dd827d11122bf45a5404b81fa15945a6865f168e19445a286650cc6199c5a887b10a0613e4282856b00962b54278811107b2032c5a9884505a2171c45e8b4f0e1212dc37381030c821b7c41e83b315ca05dc3fa811680972f542778b55095e107c05a8565169a19445a286630f62140c282804b0102265c2b28b4d0cbe2d1c04c83d9012e25345a582450e121c04444847481031b04433808a80972d542578565169a158c5a8850309de13e428285550ab62f542b583990102012c2654081964a2d54257841f014a197c5a38651168a198c422808105aa191a08bc9eb04522d2a07ecb5105ba2d3a025c0990b4e197c5a38651168a199433186670f6202441ec8683009604bc5a5865f168e19445a286650cc6199c3d8871916d2107c2298081016a19c400180fd00a20c7c330827d165a257408b412f96a6282c1ba83b509e22c9420f812b026e0294148803b01fa0144047826716ca04bc1f7806e89e32b543e68acc88931ec4433862482230f642bd40cb87b21b02040cb55095e11e200bc06d022100562818bd50102005c00a8b5101a61aea057cad5015d02060408b5305422d3a057c90913b902065a485eb169e0a8c5aa85650ad602044f48b4d00021c244ea40818bd62d3c1518b550ad615945a680cb055e23f415087b115a602bc00084f90a0a2f5456684f115f62bc4040856510ce2d32040cb4b169a1ec45aa8ad311fa1804333865f0e12199432a8b470dce1cb439785c508921a840bb828704fa220410a8413012a020232bc3671245020642c80808cab2d5433387090cca1f3437386d48c23132c2274449889205dc39745eb8a060ba45a845ad899a238a2ccc2e1169d160e3de89e316d1) (ReplayFast.packedGroup 6 0x120e57f8a71181a2b0221fc3bb087d11d6511846d94863c4a22ecb4d10ae095222ac32d13be203c5aa4453821e2d52227c663109a11fa225cb5907f215da224c34107490a0e141805b0391099e29f8266888f17c430685ec88472b74157830288432d4c0ab8165081a23d4365441f969e0b7449d435586aa365c16082d31ae62eac6cc44098cae2d4a193c3271691100e16d84f6827704ec5a64395872a108a0cdc011033506d65a5816f13d602ac432414b829606d2036c39500d905460a888be8207235408140fd81fa2d521ffc5ad16b102860508b5887b32d6c5a6433585ba0cd20d9c1b316990ede34b8b58876b23dc412406382f2018a1ccca470f650e3e5648c1f15850b664fd8b4a82170d1c08540e985b203a2045c72d0115026e04d8b58847709f411d438b90fa14921c4cb2711d505ce0b98f0686fb010c07a437b969a215c41d437985061b7425a437796b215dc5d286a8808b12b40224375895a2592197c3a91e223c4c3428edf0e690c765ac8ac3065a162a17fc9df14e102de1c080b685af2d243778aef10ea2b9a165c1af05250aae14f8596853b10245a242678a8e1eac122cc25158108be4b3857684532bfc4ab42258cc221ac129421b889e2e842254177969a15b451b41739e12286c165416d8dd624ca0b3c117038104fe5a486ef0f52198430381ab102904ee13c8857095104de25b815c825f0fbc113899e825721ac391893c822f2d543778ad504d904463d8810f95aa2b12085c0890b5d040e168898e81fb1bbc56a86a681d30aec14e40e58d52259406fcb271699032e16e8b50815b3c043b78a2b0eee1e4c15a86290c5e3e2c7bd8417149202963158f168147111c5a4408f951612c203bcb5903061262035c4010806142417f405583de07b421a403b8f522c0421a40158aca15ac5a68015168e197c4ea8b48802b15945a680150f622d22019c38f0e860b5c00ec6851dbd005677985651bfe00546b980551b0a1a445a6856b0e46158c0d98ceb0bea34045a28129120e01b475082d3058236345878dcf1b9637943348b11153a3ab446d800b0eae0e5c3b087651212140c78e8b49029205fc4ea8dd70cca0e8c46b89e51dfe1dbc0198f071e2a29241d6803b16aa3d8420b8b4f162602b477481591df63dcc00e8f110a223dec76e8a230f1a1cd43a18f930a1d007601d8b550aca2d34391856b0bea2d440d98b451692219c475808104fa05fc5a58afd00ee242427c8bd513e2132c023801d0246282402880a307aa0afc03d8ab100d5011e09f82908077158c78e8ef30aca37fc00a8d7300aa36143488b4d0ad61c8c0d98ceb0bea34045a28129120e01b475082d3058236345878dcf1b9637943348b11153a3ab446d8b4902fe375c1d188d713ca3bfc0198f071e2a29244ea866502921f34377803b1dba3b9c77d8f11144618b40058757072e1d843b2876f075a02bc7b98f7b0f222c4c39a87431f26143a019c5651bfe00546b980551b0a1a445a6856b0e46158c0d98ceb0bea34045a28129120e01b475082d3058236345878dcf1b9637943348b11153a3ab446d8b4902fe375c1d188d713ca002c3ab83970ec21d947798eff0ede275433281491e3a029401986ef0f9a02bc01d8f7316a63b743428ee71e2a3bec5248b1315a20eb439a8a230e8618b47c98b3c80670afc2b58bd509f213bc0478565169a1c8c2fa8b5103662d1443388eb010209f40bf8b4b15fa01dc5aa80330aca2d342b589d50cca0524484843302b22b5c5a98047169d00ce4f882bb05220fbc504811907aa0c7404c809709920a344b1803303b62d4a052c56b17aa13e42778b49011e15945a687230bea2d440d98b4510ce23ac040827d02fe2d2c57e807713aa19940a48909014610cc0ac8ad716a6011c5a740a396a22bf446584cb07de046404b80d3058e0ecc5a7408f96a203a4085812b021e023c21380af0c21023e2458483058d022e3e183fe81032d343d887ba80eb2d1401e812301ed01b62118a7a80ab15945a6805516a6037c5a84055969e011c55e8aa50a0613bc2b28b4d011e0eec03a80a300da01dc5a7808f0776015428184ef0aca2d340408297051a0a841ba80df16a102060368077169e023c1dd804709de13e45ea808101162d3c0238abd0aca15ac0a48b4881171f345aa80cb055a12b404582ab0b3200f454c40a386f2037c5a8407585a2235403a80b5131e2392036cb4f011e0eec0238abd0a0613bc2b2856b014601b42b28b4d01be2d42036c06d055a2d543e681491691028e047808d169e0eec02a8565169a028c06f8b5081470a5c0238ab1157a140c27784f90a0a15945a68bd500da0ddc27682ad0542019c1c587f716aa0a3430d89df022e2d42047cb4f008e2af42b28b4d168a21ac31a408b969e12b44e7830b008a277c087807e810315940238abd011d01fe14885d302d901ee249855c80d72d3c023c03b016a13bc47286ef169100ee01d8b470aca2d342b58723143e079201dcb4f09f214142b28b4d0ad600ec5508ab300ea011c5a481030aca2d34035803b15422acc03a8505008e13e403b8b03169627ac03d808b02dd01ee2b28b4d00d62d1401d8aa1156601d428284ef008e2d2427c856b02222c0c4f58177152a101c43381490776140c1ba80b1051e00041468b5101721234336407585a2235434e40478a0a))))) (q (q (q (ReplayFast.packedGroup 6 0x1ec45a441af809a2d220c7c6551b9e1d5c3ae8dbf0689062600587571b7e37320b8c1590e820b040058e0107261d5c6df8dcc82b305c45ac81590212340404f8b4882b305641aa818f1b0a042467f80bb1ae6097c12b81ef0ada15c42f0835f19d634044e58315121219a42ae87f916a626bc15686750c4a2d520acce010726002c0ac875682e335cc0cb8b5882b336fc6e6415187c618320a5c6270649046e5a48b55022e04fa045cbcd0cda05c203cc187031100de01b8651168900de591803716aa01e40578b4880f31ec45a440378cbe10fc5ac8b51006e01e45ac8b51099600542928b4e80f3199c17880d302a20a6201bc6650cce10cc4848b23055e2d1c5ac83e916a2005421f8aff04d22d3c25682dd0c820cdc198814b07aa06c40ac852d006e285c16186e3016a0fbc0458b47000223444a880990236015c18d828d00f2128a045c08b0e11052e5a88b4f055e2d6416e84ad0c820cc419b87231212199c3328b23087e2bfc0a580370f622d220a5caff121206bc5a786650cce10cc59182af07d208a422188d10e1214340ac852d142e0d4c16186e3119202d414884db02960a6c1a841b18f622d2201bcb4f095a10cc15783e902b214b44908a1716a60eec5a98b4f0dc621dc01b81b106e501ee18f83d500f514b62968a030b8a2d4a192cb39064919b65a782ad0cd910fe21f8b5311ea2c8c57f82970cce10cc4c58b48887f0a5c33384331212197c5a3810b16961fc4044800d00260f145a4843f169d1b4639c8ad0840f00545938206810f021c049834303d628b21b8c54506e113965a380bb04f22bf20a9cb47017628220a8c15309ca0542345c04300821d222d7cb5515d216ba2b1c61d1396253210bc6a117ea1a2a096c8e1025a085c2b1446d9dbe1ce423646cd865a125a331c6630ca212a2117cb590aca08ba28cc01507ea1462364c87f1d421c72361c3af15bd0f4e1e984d506e11b065ac81a90b191afe0f6867b16911aee14986ef15aa1f3413646ab96a623d43b843299696225c380832888e30aec23846a7968e272c167411195fe04420c7c2c106aa0b4c3a08d85031e35ca34fc171101908861108c2713011a7651787788bab22b42ea46998cc2219c1294697879e03541a083a08d2b0e0c2b882b48b4f2d6417185a688f32d5415684ad07c606dc23c83b310dd1a060c184ad096e2d5443a87468cf305ec18b4671865a0f8c36a404984f2132c1e98545009119be47a826081872d6416e80c28cd710f410a44159d422d44101876314ae25c208fc417082901460918051023d19a65a6835f031e33a433c892c8cb72c0c36d464390f22c0c3214657832e15ca32acd850d2217aa324c3451621191e047834e8c6706040c2874c8c372d641db8bd50135111e48b84468c33243438a42ab8f0a2d620b9c2ab02e518462d989408c1b0ae422b821a8413375c6ef42038ec23a84756411384060824089460796b2134427e460386be18ca2fac2a112e517c632886d08bdb2d6425b849c800b001453d44f7969a380427b8a7a8bd7363458745e182120d7c680864519d50b8617086c88a2b221c28a43f391120fca173cb4f05ce19b224ccb530b1226fc24c45c981121b022e3cad50f5507e60e381f90a65171657f88f5159915065a285d90a8116be5aa89e10e8916b626986e48b4f2d642b68900808b01145a745a396a623c42c4459b8f0e176a2cccde31bed162e53c8a7f16cd160e443889f16cd15ee37d8704859f2d1c44b82ce8abb0eec5a987c711fa26ba1dbcb5909a20b741db41cd839a2d1a232cb470fb62b844e1424b968e184c34c81fb129d091e1578308809f2d3c125804f16b2091c24b84cb16a10fae5ac84cb07d511365ac82eb0b190fb630e89cb04b50fae175857687331a1442a413192161862027c04f1691036e198844c81b30fdc06b40d1935a30744d5404f8f622d64026cb2312121f5a012c465065a09a401280c1009e036402680cd168a2d1c591890913960c544d78b53026217242ae402588ca009406d817116b1009623280d112122c8c232826913962aa44d782f10f8e00945ac40d1968e03440b88b58804b0fac1f68171073200944d98b528ac7218409e4465969e11945a882dd16b115762968523071d156e5a783bb008217821c3cb530a520e1c1b943bd86160ef418385b70c821b4a232c24b048e2d3c22fca4f16b10b5616a845f08ca267a2aac7270aed00fe5a784b705ba00fa245c5d10ae500de5aa89b3169e12b401b808d091511de16e84768a1f27f42874547969a1c8c2fa44159ef61e3420a444d854e0c221fdc32d0b35008e226887907f50086010802316a20b741d982b909960b1a242cb5903421212292cb59095a2d720adc08f02b5143e34381e31696000c4308290891b0f441d3848c8a131e1c2dd877c8a0b16f43c383f089fb2d6406985768337031401b819a89f3242424144f783da2d246df89c4856f098c15b44f18b2e000c0b944ef8f9a01ca276c4e51425087e219821e897b025c52d44b58f9a2b541c74091810e024436040b38a5a148c05944b190f21f720aac2e302a9027647e809c895f28c47b9449f96b20bac06144998d96192416880f481f32d1407c80fb00861fea249c27d112e08721f2c53f07ca27c2248c8e7052105b60b68292891b0354519448b82e2273a01ac03516a9) (q (ReplayFast.packedGroup 6 0x2bdc37b413796b22d3c2668471026e2d3c30d8b5088e31ec456a8b23121201341c7867f08fa27a4384870d07fe12740c187f30e4614aa09bc137169611c4334856502fd19a60cc8b4e8957023c24e4471826e2d2c0d0817e826f11b41fa8b4f095613340ba8b5105ba014c238872316a6042c5af82830f16109404781368a571d7c21244ab968e027a0b3c1670fa10efe255852b077e0ada0aac4ad02a9072e40a81ca8c0320dc36f83230c0104f67c18f8510e611ac09e463796aa2ba435287db0f29045608a83b28c431b4c2c045298b6e057218fcdeb063e37a223ecb5915aa1ec4591847d158619fc4f487088223277c088423b958e1f5c43c80ea820314a411d81008c033e0c7c28837123a2a0435c455b881a230424c412d99d6180c5a2868d02590c065a7804107760ab42ad8bc106010f6659183d880f7267c03d45e388d613c22cacaff0971164e3648ee68a933634334452996962c2c37f441d8a521072011cdd7004514ee1f4845e89eb2d5457488bd117111b63d88b23015d118e586858088b309a402786ce888f116402343a9965e009a184c6910d2d06ce74a81b280472afc0114281957e164a104c6310d9107962db830883b719cc4c641b38aba1b620d1cb5914d20ffa0cccb5907ea18da09bc4cd09e9047e2a48f930c4103861578034815b07b428b40a5826e2d3a04ec90315a629da016cb491b7e1ea46e48208805718045a640298cda3d92013ca6311b21652011cddf0d2d004629d853516c9003e0cc8d7305a6068c32a84db0d2206a46ff8b4d1b0a00ac0148027005a00440078295001a1c9c591846303ca26c45a38d011696251c0d88b11075206cc35086cf168a33ac375827d025201b41018e970aba1b6c5a88ea111ae2bf47548581088e242426580a5133a0f3c36185e30476038414882bf129a21e405681a9169a2c8c0d1872708c607945a383a90d4200ac0148b51052a00b401381991b0a37fc4d88b4b1bae06cc36786eb1ae60b4c32a84db128e2c440d88d010d2233ac5a2812900da080c74b855d0db6235c7508ea90b02111c05283cf099609f457e80e10d860a444308ef31dfe1dbc7b986651f7a1f3404e84b50672008c76f8dc11ebe3b9c2b78f93023d02b65aa83e313e1029678e8ef31dfe1dbc7b98b451ae634043488ceb168e04a403688d70cca2c8c7de80ad16463ef404e8b531dbe076c7738f93014902b65aa8f610a2228ac3bb82811dbe3b9c7c980ac8503144478e8f730d0a3c5452484171ef63e2c7c98280861b0ab418643a983522d343d88b48823f1ce42368f1707520e4408f415189960542231c1a9169a219c5a44447969a2c8c10f86650d9d064e5a6865f08c503b60768b4a80272d64009800f0326111a01bc03716ad1c0674a85248dd72d145a3812919d634046ff86911ae62d241d1817f1bad1b565aa89e10da91ba634883a28dcf3a5c31846e583422d32368c10b12cd11b6368846c82fb055c0be840e81b7036c5a746e3865a125c2668b5888ff2d3423f8ba904a51b7e7c18a811f09039617584cb01c91b765a7868916a11b6e36985688ceb2d3c14883b3075e19d2056cf7301591b662ca86d39d423aa2361cb47079e282234fc09f168d05c65a7833102e1134e2698964860f2d3c4748306849f1984433824e8c8f09f444784a886eb0f8c26582dd06e902d605a86ef16aa148c47243e58c8e2d3a011c3e302a2174c148816f07ca008c3d88b48890b28d44c1435f96b215b4242419d86be2c3c4cc8aeb0c0502967af8eff0ede28ac5aa8f731df602940568a491f063e14439819d08d619b234bcdbf1692168428686871bae1a3233cc7a30f71180601b86008ceb00f43f3466d944613c47884669961e073c084465787ee0aec45d46518996086a0ebc61303ad19265a98ae90d9508ae11588e88c4f136c4a345e396a2034c2f1828c8be3180c346410d821a22aa2f0cb490bfe2ba42b3443780ee10dc15545d58f62005459384b482130424587899915d62a8a2e2c1590ca916666b98691166d06263aa81888363128c26d8757128e06c2162c1590589165676289a88b033b144f245699d8a1d92101ca9d0405157654e8eae8a5b25c4101452592e23aba286cdf514f50d561aa8dce80170d5400542c18582373226dc2c11b9d128e160800a8923241c38a4479920e372a1afc35f0e2111de1af874082130424388444f85ba11e20adc15b16a906962488b5081c7069407144478d3e2d621cac5690d2d0c9e1ca832685b70b6c361443f8be22d32219c659088d0f564d28b4e87870ebc2ae43b588ee2d6216fc1ef089d066e16f819a81e703cc5a243538baa2d12098c9cb02610cd619a8b4e86a323cc1e143258f4e0ed218fc1610cf10c6e5a38d010252160204dce8d01350c6619688228587277c01d42999b1a1a4458742579d1a026a0c4c757031108a612f865683632c4418c41898c920c620acc1090e81026e04d8dff07260624160874102120d7c6808ceb0b29026e0ac809b05a60b040058b491b7e37343ab875d068a283c0848d01013d06be5a58dd50d0e1662090c121011a03fa0c7c8670f460fcc23989b516461ef45808709006e27b45604171855219020acc09b05a60b040058e0107261d5c6df8dcc81372d4404d82dd16b1026e0ac87410582002c0c78b5102e22d646b9809b035e) (ReplayFast.packedGroup 6 0x274c372438796061ea4174426b96922d3c5a685a70d223b7c674847719fe2d145a38935042e136c6b9847912d6128c7008b11072e10542a8836916a20dd47af8b551de62d642b68f930d123a847b9826b0b3636147468dd70d260e8c52083a90f323ba439c87350992183442583910e3a0e1c7c18f8510e6178c2a7459b9606132c5a78b450a4e1bbc3d4861f096a0cb421983e5123d0a862de859a85330a8414c41e183c200a2135cb5905c62d342b6815510460c645aa8ad5071e07bc3d4826b16951c162d98808842f085c22b46ff8dde15545b5891f1251064616e81908dcb259c265831d089601f2252c2dd096e065c48083fb130901f65ac807d12ce0a340c18057094a1b6e2db84dc80730b7426580390db329a42f646c38fae17b22a0cb451f063e14439891d15061502349c691004519ae75083a8854f2d3c5a28b17129608b415386b1077915062da85408cc707bc311465b9646111a317cad50f9a10d2315c9df14a515de6748b45168e33fc49a849085d30ba4560424592122c0c06f82450591147e2658964856f1d9c15b44ff91c236fc2b043879eca1b6c27f84b90b561a947b9838687333b7c77983991f063e14439846b0a3d03665a6844b095203642bb42e9984a2b1a14cc33f05d100a677d84c90c1a28ac52489450f1e00a414c459b8d621e842cd46218422083432b451f8dba13c45868ee7108e3bec52483ad0a3d185643a86ef0fc114d632288a30cc50b0e56a82c288eb3e0c19c842b00c909ae5a68abb10750076514801d08e9072e0bc87a90395096613582590b210b665a58615102e0b6228ec51d0a6a14620e5c707112e072a30dc5ab16a918663068a48887f2d34444843e8c2714447af44758e7211d2306c62b0d9d132677986cc81af2d3406b84e884e3132413885908a4b149436c45f187a20e9c1d045d38cb62d2a2dccb5907c624ba13ac909160609d2194c329169501be0378b50876b037c59183b50dca2d621ccc61b0731037e54680de8af32d6426881a10af10cc604b837885532d3c25682dd05520cc4185457981a615e223ec6130a650e6631086cd0e2211f41cc88468b1f0bac1a58349045d0ca63df83288ac336142b0458b99d22d145a38cff126a18622b0cd730d2217c2225c1a70895147e514851f162a3d7c28887048a8b3d9c36d451f9eca1b6c25c86ff00533e2c2d5802889ff18b438a44d78a26184225cc4170f1e16ac7b9447d9de61b3477d86cf0e21115e23b8654888f245433f42c992122c0c54741df902e077c16443bf96060efa213cb0309710f361aa8946877f23d456343879eee0ad47c6862e86f310e43354371879a15841b843738c521a52134cf071e120e144b6869104d10cd65a681e909fd0b164578aa8856f3bec42e8b3107221c2a14cc6a50e5109c643c881284d3143c38d421b8a3e0ada0e7c1cf03390456113811483330a64313407f804a2d3403f856516b104de2c5840c80ff00945a6807f169d047639981730b1d02de78380b71e11038e45785b8817b0afc2b140b390ea33aa03fcb590342066203dc78b04c9019e4ed827080a72d4c15683bb070d00a67b98f8b1f1a3e0c7c288731eee11ac014402596b200940298b5080b72c8c23e402f968e02f43614025813e1ec44848b2310ce2d4c09b8b55004a051c5a88b5916aa0f8c5aa8b4f05ba12b40b884d1168e016c5a982ad077606dc4e789d707de023422c811c804b04dc5aa8b53169e0ab41dd8b471212019c012827f16b20f8c0d083bf00fe00bc5a8833500f500be0178b4e80ff04dc5aa8b4f16b212b41f18b4700ce09fc0128b53055a0eec4848b23169602cc21381b708ae0fbc5a8844f02320234162407b95fa135c5a3805b088e174c43c85390a8a01ec10d4067826e2d545a98b4f055a0eec3d889091646219c5ac83e3099a019c1bc8b5105ba1834349804504d2113c258807e80cf2d64266813716aa2d3c3d883e310ce019c13e80e30f3a2d42033cb47026e2d545a98b4f055a1ec45ac83e3095a24245918b4b0166109c22b81b707de13341dd886716a20b7422789d7011a11641b98067023101ee15f807a8e2b1a9438a47298c5e0ad238ec6cd0e6a0e44425870a839f073c2f5402f807a00bc45542c580ce0dca08ec11d06e5085e08481cf058904760338119023a09f410b47058f1e1c1237fc6a50dfd1c6631483828da73d943694715856a3e2c317471194562924385c777128a1c163528f8b0dff0e0c317c62f0c51153e788854e8def1e5c7c4462d8c5a1e3236dc62d1ef9105e20b878c8da7105c7be46cf9e023c5a366ceff0ed51ae677f8f168947128c3ab400b80161d5a352cfbd0f251a867de873e8c533ef4314423b96ae08ea242c879090905f60b2817c880b055c202415b895a056a295c52b16a90f661ec8b4c815b02b45a545e78bce2d32072c0e516b10efe2ac83be842f085c5a6467991f22d621bac37516b119be33c8b4c88671c9c366419b8f6e10ca006c00d03350ea61d48b5088f3067423c466d86862262334c69100d905561f184cd02a9111e26b844682032d2c5858100858b0b14587465f8aa21da2260c2af0d350c36260830c8c371b74586426792122c8c133452b91822a0c34d421383561ffc109829288fb2c0c337440582f21012134c65f04d22bf21c3c3b311d202341c344719696))) (q (q (ReplayFast.packedGroup 6 0x2d6400a409d80522d4c5a285ff013a2d3c5ac8839131a060c2db833b16a6103401483f515d22d142ff8b4b0a7e2d3c0da88f50d9615d456e82af092a0a4a04ec1ef0c45023e0148b4f018600a400a8b5880532d245a88029013a1ec45a288690c6a092406f8b59169e1c34026837509962d542f6849d0cb6023c39186ef123e17ca058cb471696025408c807107b902765a2867b00522d645a78b450e1a1ec402682cd0e4602745aa87a516a102763d88b230cb61bbc2f9891f07ca2d42014cb51169a2d3c014837516a9018e5a985ff06761d2c207402980c62d2c01480df169a2d3c5a28b5906ea0b742658901013a09e44848b4915aa1bbc43a80d514aa142c2ff80b103de1bfc2f480d907ee1c9c4b385c3012e1be418b895d1182161a06acb45169a018c5a58b59013a2d3c01480df05ba24045a48e8d10ea1bbc56a8dbf1212132c1ba8dd71c022c6c03e85c301aa33a46b9819d1b92377c5ac85a10a1a078c2b0831903420aac08b40d59d2a035448e85f90ffe17a4555882103fe071c487895281ab2d3c5ac82dd0052037c5a6890100c62d2c04e8b5316922d14377887500fa0284265844b15aa24242cd8f1d1c0233a423b8d73033a06c43138b111d1a14b476f855106ea3d7c7c98f730a4a13243888ef3108d01f65a68b5904f2037c265844b0e4e155406c81eb07ee01f2050cb4510ea1bbc2e18b4f02e6165c19b85c10ea2023c294409d969e00a45a68375168a2d1c050890916362c7c4e5864501aa26f45a48a550bfe21d428d8ab5155625bc45486b30d6a2a4c27a8137013903560508f1d168a2d1c49a8ce9169e00a406f8b4d16b20b744808d73033a33fc1b48e0100c611dc3138b1103620dd47af8f931bae3dcc76f86910d2619ac10185511d1a3a542ae81951c02018c6748477169e00a406f8b4d16b20b744808d73033a189c5888b4506d21a4c5a48e8d1d2a15746eb8dbf0aee21d43778edf0362080c2a880a10cd63c741ba8f5f09963e4c7b9831903420aac08b84dd01aa16d450c41959b0a0e8c06a413395de0652050c02913222d3c5a68b47168a191405087e515a6268c1f089cb12120dd45a48a550bfe1bbc43a8ab515562bbc4b785e909ea08cc49540a19c02018c6748477169e00a406f8b4d16b20b744808d73033a189c58881b1168a2d1c49a8cff06d22d2c34982030d2219144c884cb08960dd47af8f931bae3dcc5a98edf053215447798a47169236fc37788751d1a1ff474a81b30a8204cc5ac8b4d01420dec0c186db033d04ce6c283a304123b9c3068efb056e1c747838f0906ae25b41c2850e80c72d345a7806306ea2d52031c02901be2d345a78b5905ba132c48080631691035626486310731018e5ac89091606037c5a78b450dde01e406a832d00c5035658187a913b618ba03cc7a9021d018e21982f9123d00c62df82ce80532d445a2802900622d345a7837516aa018c4f389e90c96116c5a48b45137a17cc0c0880880c72d240148b4f169a0dd45aa8b4507162b4c47a8acb15f600c44de85ff08de2c2443a86ef0bd2018c327864b125222f404e84f5150e24fc4ae823306ce2254149823f0b6a01e40d685da80c72d142ff8ad311ea2b2c4de83b91012250c2d9809d14b900c65a48b4f169a00c45aa837516a100fe56b87a9077d00e621186ca80632d345a7803106ea2d42018cb51005223d41c38b4b169a00c45a380d5168a26f456b85ff00722d3c5a685a6807321d4377866316b215b412685e70b361c9c02583d700c622f444a86110be500c65a289bd0bfe23d4322852707161bbc50e88090d661ad42d982fd0f9a13d429e88c7050e1362014cb4d169e00a41ba8b5080532d245a78b510d123b7c5aa8b4d16a600c413581e100723a347508e0112120e1c67484770b32189c588875b14c606c43b185511ae62d640108f931bae3d7c78e8f730d2200fc6808dbf1b92377c0148ee70f32008c2d0838d0266252a01fcb4f16a21a2476f8b4516aa2d345a9803104d6078401c8e8d1d423804484838719d211dc2cc862716221d6c53181b10ec615445ac80490042132c16e8f931bae09e47af8f1d1ee619144e58527135e26e44e08dbf1b92377c01f81ef00523b9c3cc85a10a1a2c5c4a585610a9a05d40d08283079603640ec8559112500fe43a82e90cfe178c57d8af1105e135a014cef3005100e65a88b590092132c5a782dd12120e1c56a8279120212dc0cb84a50ab20fec4b2803903de14f441f80970c8600fc28b86f9087601bc111822b058d07865a48f931dbe3a845a78b510d1238045a28031168e3a34674847719fe24d410b84db09460e4c3b185511ebe2d544848f1d1ee60e1c3138b110eb6298c30f8b4f16a21a2476f8b4500622d1c7468ea11c0233a467f8935042e11dc4848b55070e189c588875b14c621d456a8f9316b2136c25183930ec615443228aa905e23d7c1358f1d16a62d347b984b7007e1294153802d1de616840f0461f9ae60da434987991dce3bcc01445f395de178a195c1eb11b90bf65778527096909ae5a68b4f04d60dd45a8426b969624245aa8387169100c65ac8b4d04d603545a98b4f074e15b41718b51079e2c6426582990686112c4b3828d0cf2015c01882fd0655178e43a84b50be618922cdcb4f0b4e2d1443a82e30ada03541d383cf16320a642f883430352) (ReplayFast.packedGroup 6 0x2bfc5a48b4516aa2b544ef81cf00aa13e458f8b1b00fa068426883b70a6a0aac1de80fd022e1bbc1f3823f02da16d426e407d82d63b7c5aa8b49168a0d64746811119d211dc6df82c108ae0d145888dd7105a158428681b30312080c3778875026e00a456a8b59071a2d440e789df09f22d2c57f805508da09e47af8b4f05ba1a24265809100fa036405081a90cbe0e7c5a78b5905ba0e9c14c83d1019d0e7e78e8e8d00523a8443d8a9b0c1a0e44524836714523bcc77d423f969200a45a285f9085208fc2f4435996b22d445a782dd1201085e1248358839f2d5401489df16922b545a58b4f16b22d4416e8aff168a2d1c4e5846d00aa19140e781a109a20edc49382ab0cc2045c3778b5500522d1406584dd0b6a05b20e7cea119d211dc6df82c119fe2d145a38935042e0d145aa81111622375c416858b0a1a2cbc0b58edf075219144e580cb1b0a04dc0148b49169e2d4434481890ec62bfc4ef8ad505de3d7c5ac82dd071a24046b986ef039e1ba474686f316261b9c06184370e72092430687270722028459883670a9e3bcc39a4111826e2d240148e01121204421acca2b1536186416642ef8f6e2444562413796b22d3c09b84ad16a20b7441c413796b204dc1fa41ff94ca15ea09bc02915fe2d3c5ac8b5105ba2d542658b6b00522d544ef8b49169e2d6409b80fd14720e3405a8b4510ea2b5426e85b50de617e42f481ff073d0a760f1871a82d72d245ac8029053a15942b888fd09062bfc56b89ed151e05ac577429d853a2d3c5a88374853b2d241778ad711e22d144de85ff00522d5417f89df163e2c6c43a816b05ae13d41a889a105390bbe5a28b59071a2d245a7887507ae0fa425682ef16b20ee41c681a9034e0f141eb83e90a46226a177cb4b0bc21ea41ac82ee87732d641eb8b4f07720b745a843d796b22d3c5a882dd169e0e345a88b4916b202d41fa8b55168a2d242ff816b00522d641eb81830b5e0b5a1ebcb590d52132a1dec66110d221021dccb590a762d3a1d8ca2906cd0eb61ed89d30b290e661f4845e871b2d3c5a8838d16aa0dd21c6cb53168a2d240b5812a87170b741c2c4cb0db104ae5a985ff02560b5a1c1c32d12c90df61c882cd928a105c1664373945209c21b3c6d306cd05ae5a289bd02d50b3615b82cd06e50d9e1b385110c350da651483ad04e32c543c7827106d20ad21b8ca491df628a41d6836a80132be400443678c5a0d9a1b5cb150f1e09c41c183698c520adc16786130bdd0d9e13882b70e310d4e7c386130ded073e5a28b470c8a2d3c5ac82dd10ea00a40b081630b6a1e1c15086b10b7a0d4c34083bd138226e4157803511722a1c53085830bbe0fc434e897d12fe1b5c417400b839e002a1b2c3550015073e0e7835485d30ba41aa435796da0792140c2810d2d0cbe77982ca8637211c306868506350b2e0f2860d1df60cba0cac1d3059503365a681f7019a12a20b5c64f032900c60188b46822b2d2c1d9816b022a0872019c50f006508fe4108542845f08fc0d986910045032e5a386af08f9030e373859280c71a141174029968a00a45ac80c300c6152c5a340c39692030c031809f168d030e5a48b4d169e0d9c0318b47168a2d64061802907ea149c4e58645169e2b541ab80b510ea2d4426582dd0f4a0f942aa891f01960d921b3cb5506ea2d421b2c7cd02cd0d5e5a68b5900522d3c09b8b5082cf2d54354855516d6059a05fce01169a1cd42a785ef059e09ac34a811f1f0e1bdc46686dd13fa02fa065cb490bf207e42f440c396922d4c5ac802907ea018c5a38b4511ea2b5c2ff89bd07ae191406188750a3617645a780cb002a2d4426583e50aaa0cea061c02916b200545a780c316a10d1e37385931df50c9e7798efa86373b7c54d42fd902a0a4c37d881084933bcc124422b88ee085c26d84a304561d74588852d047e19a40d94007864e052c74b80068397055c0e542a18b6a0a8213dc4d504f60dc20e7c477039e115a174c5c502b21522167cf8d0bf50b367c586a0856f3e2c2fd42a99ece3dda153ce970ab909c67c986a484d73e4c1d842498ad21b3211fc5510d9908ce59d8766845f15a43b4422b88f225aa112cabf12d5088e364858084131b2477441e5961a3ba20f0c37d1689077e2b78b5081b303645ac41d98b0a09c20d6c58f16b105f60be8b52833f0aa446741378aca04da0c8c1df169102462258b58811f0c6c5a38d01025211e2031c029169e2d14031808f03222d2c29f8b5907ea2d441fe82dd09961afc0da834f0aaa067c13c822f068e03340488519097a08941d98b4906d60d940f2898c833f2d1433d8b488323023c5a78b51033e2d3c0148063011e2d440c88b59026e132c16e83f5168a2dac5a487a910ea02d44ed8ad509ba1e942aa86050b6a16cc19d86ba833f1e945aa4191968a2d343de8b230e462224500408f805200545ac406396a22d3c5ac82dd099600a41fa808f16a62d145a489bd11e2018c5ac81911689018e3d280c3069e15545aa818315d221d403141958e0a2d120c8c56b0aca10fa09bc3f5032104ae5a98ae911f61cea047cb490052023c5a68b53169e2d145a88b5907ea159416e84cb11ea2b5c0c8834f0aaa060c06ac875137a018a04ec5ff0c4622f43088aee811f2d4406a808f0e462d144358b4f16b21e9416e8b55025602745a440d58052)) (q (ReplayFast.packedGroup 6 0x345518308833b02ec19c88cd0bfa258457685cb00e90626091818481af159436880d6830b00f419b895482ef21d40ed856682eb38044708dbf0d1905b66df856081ab2d4c47880d482bb2d4c57480031ae60b4c32a8b4b0d22361401185a11546180c6f48deb063e33fc675882b017609e42ff857510ea18541498849127905566eb8dbf1059054e2de84e2828b1594599404793e2011a099cd010b8a3614144869114e504be2df83f0822b037c0f7884f0c1d02f647080bc82232d2c5a386a7065222ba067c5c51c02033a084c7870a1216ec3bd40eb82f605940b0889705f902f637380c3049202f2073c133051d023e58183ec8017380400583930a5a15f43018b471a02023c09483091b7e06cc0a5884701860dc2069c1f703ea090c27e40cf8b4213dc307800c817b186405340a38f522b5c37a407f8a0a0a4a03ec279042208345a380bd117500362e28d851ae61a445518a7280072d445ac800d0ada01f45a580250342032419a87d903d60bcc13b82510cc205dc100800316a62b5c268835f0eb20aac5aa832d006a045c44180a3117a20bc109400d96a22d3c03e8b4b16b2009400682dd00fe097c0e781a280ff35cc16980d316b2039c2af8b4f05ba1a2400684d11d1a3d7c03f825700062d4c47e8f1d00fa2d2c56b8edd03420094700817501d63dcc7798685019e000c5a9807f16b201f45a780e70ae203ac3428ef31ee60b4c3448e8d01a63d7c5aa82571e3a375c76e80251c020c54675819d09b6251c588852d0afa28ac750875b14c6211c52480a704e23e0c7c28a2908d22a0c77d850f153621ec08885a0819f2d1c68084e501760a0c08480cf09b6251c24e8b110a5a15f4750875b14c6211c52480a71f063e1419c846702a607541e585d6822336fc41640eb80fa2d2c069811116a9039e5a78b59001a134403e8b4b0342009424b845d07ed034e0698b5081c329241b940d3969e0dd205cca630466211c055ca49014f2d6451582cc81432d6435c80a080fb029c03f8b59034201f45a740a796b206845aa8b4f07c624bc5a840598e720ec2001c02500062d640d0856d099a2d3c24b863907ee01645ac80030ada06845a782e300fe055418c8025019208045aa8ad5160610d202ccb4b03a200345a8400383e6062413b80b9168e2d640d0807f004a2424001825f039e01640128b590312000c12f81cf034215c412a816d03d20fdc3038b5080b301645548b4f05e2068c1ff80c511be1f5a02cc65d0cb20b7c25a400396a22d3c1dd81f30dde02e45a389cb00fe242456a80d3031205d413b8b59099a068401282dd001a08fc2b8855f0ab2000c19683f714d2121c565867d107e215c0e783d500ca04540ae830b007a039c15782910ce202ac0538227090a0acc0e48851057e0c84152838103b1000e5ac8025034204bc0c48b4f001a08fc2ac855f0ae21a2416e8e0101a602e467f81591ae6042426d8947162206c4746852d046a3d7c1dd8b47139624240f98dd702ea09dc2668f7312ca12ac7798ea10eb6000c0f7805900fe1edc3da8ea116b2129c7468d7302121bbc56a8f1d004a380429c883f028a279c3e682c5030206144c6891f0f9633ac6df802d1bd612442d088e110f62c4c111831b04920824165839104fd016602c8b0701d6087410a8065057e02ac04c8291129a24e455780e080072d640d08b4f05ba04bc26681f309560624012800d047e15c411a83bb0dde02e45a389cb00fe242456a80d302ea09dc3ea84450f5608ec22389e90e1e195c02c88af057e215c0ec896900ca252405582910a66000c49c81fb116a130213fcefb003a09c211fcb59099a125c1fb845c846b2d640d085b916a107ce5aa8b5903422d3c2dc8b5082db09dc45280c508b9034e0f9818916a201fc3d48b59004a09140b680d304a907ce5aa8b4f16b206842dc8b50839f0304195418996b2068403f8b4b169e01f45a78b5903422d542dc8b5082db1ea448480ed048a0cb4411413792120e1a097c12f026e04445aa416b969e07a442b84070be904de5a88b4f16b212b403f84d105ba0ed41c184f881a707a40f580d2825f02e44e68b46822301fc56a890916b2036441882fe81fb23f40f940b981722d4206ccad50c5502e65ac80fd00fe242405c8aff0342036427c832d13be2d544978b4e81b309fc5ac81a1004a15c406c81eb0c79036605d8b59034201fc012857110620cd406c8579065a114a07ecb51017201fc5a582c316aa2d640d080fd09f20cb44978b4e81fb02e403f8b4b05862d541da8b4e81732d445ac84cd017609fc0d0807f004a24245a780b90b722d5456a807d169605d406784970ae203f45ac82dd099a009405d81a1017216e45aa8ad51696033c4b284a7092e15642b8817505061e2c25585ed00921bbc1dd827f0cc208d413284dd0e4a010c06d81110f6e1f3441f803500ca04541234111846a2d642ac857100fe2b5405d827f151e178c45b896905a204bc07d40fd91be11fc2e3865710ad03b6581807881b302ec13f8b59034218f419a81eb0c0d033e0ba832d07ee29a442b837b01da15c441f407d8f522c0c48482450dc601e2014cb5900fa15940148b490ae213e45a789df16aa2d441ba407d805204dc03e8b4916a22d3c1618b5506e90286598837c80fb2d4403e8b4f06e901f65a58b4f16b22d4416e8029026e) (ReplayFast.packedGroup 6 0x19e404883f7087210f40d489670ba2215c14b81b913be2b5c37783df02c21bf43268a650d8a22f418b80e7092604ba0dcc2930a0a09f41bc869901321a0c0dc88d10881076e035820f0402277c3778b5315ae2d645a7872503ee12dc0c182fb03ce16bc1ad81da83ef1c9c5a78b5916a20b7433c41e796a62b5c10089df00d600ec1078e8d1ebe16ac5a78b510d12095c750876300061a4476e8e011e3a36146b982d30caa0f34588875b14c607dc095c0230c0604ac675406b96a6083c746820113be2b5c37783df1ebe16ac0018473169e2d4434482571d421d8c348800b11fa3b745ac8e011e3a3614108806b1ae60b4c32a821b03060bec20d8a6114be08740ab80a30bfa066c0f185a91bae0f340aa89290b422c442df891f075221ec675865f1536180c515885d02ea292458984170e7228a436982b704d61a5408f8f870bde12bc00481e70826103a10ec5af15ae0f7c239889505161d342d8892915de17dc54b421b969e2d445ac82dd107105b64708ceb02d901b67508e8d1c02000c6b982d30caa36141e68b110eb6375c5a9866100da1b843bb8cff1456068443d806280db3a3400186911dba2d4c5ac8e011b0a198443a86e119d633fc03683a301862c4c39c86cf1492251415b826b0d2a2b6c08f41b995ae14bc1478aef0bee1f8203fc89703fe01fa035cb59032e01ac0dc42118e4e2d3c5ac8b5105ba1632107cb4f16a20dd2106cedd16a61ce43678a4909362b641b54201969e2d445aa837483ef21ec0fac0631536029c342871280f312b416e82a300f20c4c32041f3865a0d3a0f4c3470141077e45c84f5055e22bc14788ef083e22ca0edcaef086906ee2fe86c681e327a4237407980be0a8c170405980162d4c56b8b59169e000c5a587a900b22d4403c8015059101e65a5814f0dde225c30b87a911fa2d6407881bb03b20dd403c8b4b0f52083a03cc0791696185c47e85bf0f9a03b203cc1df0f0e07a43c080790dde185c3d4814d13ce13d422388c70c5e0a1c58d8b1f132a26840ed4079915e0a3c3198a8715120f9419687d700f22c7c4ca81da83d3053c30b88fd01c6279c07641df96961ea40e88b03103d076e579880106461ab20e8c6ef0f5223f456b8293139618745818427081a0cb44ac83e50c1106ee56b8b4b0f52185c37780f116b20b740a7889711fa0dd42528839030624a408e81bb16961ea440a85d2823b23f413686091562158a078cb591696053c1ba84cb019f1c9c39284fa813b038c1494059969e2d545a8837480172d4c3428b4f16b22d4416e80031b0a340417485c5168e02ec47e8ad71dba380412b8f1d03b6033c27282791b7e0d1458880f1023a3d7c02c8f730016037c01f81450342080c74681b30cbe071c0538a491de6211a005cb5916a201642658f7301e22d1c06781db0dde2d4c3428b4f00ae0b7405d88fd15ae3b7478e8229022a3a340058ceb009621d40d187830139002e5a38b591b7e000c3488d010b8a38046c280bb045235cc174834516223bcc00541c796a62b5c46683390bfa2584210803d066e172c123414596b20744252411596b21c9c2aa83f70275016608e8f5f01e238040018d851a020ba42e28b4716b2033c6df8345162209e40ed869116a61a145a78b5105ba1a2405d812915ae3b7412b8f1d058618ac11c81ef1d42105406f81151d1a246c4248d73034206cc43d80ef0cbe2a6c6758a2b10ba052c5248b1300b104765a78b5106e903c670080031b0a340417485c5168e2d640678dbf068a2c4413c8b5109ca076c377869116a61a145a782dd017604a456b8edd04ae3c742b2814509d207b43708d730e4e1a6455182810406077c7af80f103be2d3c5a38b59019e02ec2b2814504f207b434c81db0dde2d4c5a882dd11fa2b5c4ef8aff099620e41fa816705f6258431f8a39038e2542078cf731072060c06a8265035633ac3c5814b03123a3415386e701860ce40d9806310ba28ac5248777128a0adc1358695023e04747798efa81df2d4c56b89bd0d56035407780f103060c0a0efcb4f16a20dd20d1cb53137a170c46940cf83b61bbc001869116a61a145a78b5916a20b743448d851a020ba45a3812911fa2b5c76e8e0104ae2d2c6ea81af0d0e1ea45818b11088a068c5a58b0300061ea45a988fd15ae2d642228e011b0a340417481af16221a1c6ea81db0d221a145a78b5105ba1a245a380bb02523b7412b8f1d028a033c6b9820303be2d6416e81e90de2132a0f4cb4b0e0e07fc5a98ad70f52277c58182d911fa2d6422286ef07be22541498b5905ba132c2c6883907ea0be439382fb0e9a28c451f41df9ee60dd42c688391ebe1c9c0c180d519d61c5c1538a630cbe28ac7798847149236fc6b98b4b0d0e37543488b530d0a3b740038a9b1df628a40ea87430e6a3a840ef41a380f2076401f832d1ae6003458d8b1f06ea132c2aa8b6b0b423d7c06a820319d61c5c1538a630cbe2d4c44e8f730d0a3b7478e8dbf05ee001c54d885d1492029c7c286df106e068a0edcb4f16a22d541ba41d991fa2b5c5ac87a9094907565ac854505521e3c167826b0d2a0d4c08f414596b2065c035814483a307bc476405780ae12020e7c04f0dde219c3918b5315d206e41f2842503561a2c2ad889483930f0425f85570435068e4fb8408830b21844a583ef030906866eb8d851ae6)))) (q (q (ReplayFast.packedGroup 6 0x38045a78257000636145a8800901be0054036802d02ae0a6c0bc81e31d1a012c7af80391ae60b4c32a80590006361401c8d7305a619541aa804b1ebe2d4c56b806d005a3a340b281570b5205e40f1800b03361bbc5ac80091752005406f8b4f16a20b7434486911dba380412b8f1d13be279c1fd87cd1ee620bc0c18ea1123e1d8c6758603044a2c443ad8a630cbe28ac0318ad70f521bd2031cdd7004605d4061885d021a038202cca9f079a055458885a10a5a1c0411c8f7300b23a8443d4059969e2d6416e868916a623f478e81c7025d00e65a988fd15ae00b42fe8b59169e2d4416e8041096e258401c404b969e2d441ba402d80da2d640048ba9002a037c5a78b510d12000c348800b16a623f456b8e0104ae3c746c2802d1ae60b4c32a835500b23d7c74680931ee6018c0b188c1123a012c6758603044a2c44296808516a6230426586ef05ba23f456b832d13d2279c1fd84ab038a182453e82730b1219244db89bb0bee16443e682c515f6144c319408595222a7c45c8dd7004609cc3808649025e1f3c3738deb09fd018e5ac8b5101263dcc001806d00b200b46b982d30caa002400a80df16a623f456b8e0100c62d645a884cb001601b401680091752037c5a782dd16a60cb425580850f6e202a042c9e713d2225437787cd0c660b12031ca9f02aa3a840018e8d169e095c6b982d30caa361406f8b5311fa2d6400a8ad7153e0f34588852d1ebe1a2478e875b010a0a4c0318d7305a619543488d85004604ac3018725016614ba031c87b16b22d3c3448edd14c6005406f8b531e3a018c54d812f1456233450d885d149209c45148ef31df5021618f88730b420212049c06d16b2002400a80df04722d4a02ccb4f16a20dd2016c06d16b200242ac855f1752005406f8b4f16a20b7402c8b5311fa2b5c700825f008212dc1fd8a91005a2d4c5ac8009002a037c11c806c805b0dd426585ed07ee0fe42e88145005a230408e88b8805b2d3c5ac82dd008212dc5a988fd04de01c4746825703b2000c6c2827919fe17141e68b110a5a0dd47af84cb1ee614f443c86891e3a00b46f4859f0a1e07f406e8306805b00b47508092823b09cc24c40938e02021643d812e80e33e0c7c2846108f6119c21881be805b171401685a080db2d3c5a88b5506e900265a78b5916a20b743448b5311fa380412b8f1d00063a843b1820100123dcc1ba89011ebe35cc169865500da3a34038829b010a2d4c0388ad70f521bd2042c155038e0582038c003001608045a78b5100120dd4746806d16b20b744808d7305a619547af8f730d12095c750876316a623f47008f1d00e205ec0b1891d03a205540b04071800608045a78b5100120dd4746806d16a601645ac82dd120235cc1698655099602447af8f730d12095c750876311fa380478e811d03060f9415581f307ee06a42e8828d10ae03b40aa81611f063e14466842d0856281c049808500ca0864025823100e20d8208ec003112a002c1008b4f16a200241ba8e8d00da2d4c02c8b5905ba00ec6c289011ae60b4c32a83551ebe3dcc377868904ae3a843b1869111fa3b747008f1d05da1d346758603044a2c443ad8a63023a375c0aa802302c221ec4668063153627f4106814d82ea2c4a08ec6ef0c2e225c0a789290b7e16c4450829280db2d4c02c8b51169e2d6416e820100120dd401d8003120235cc16986551ebe3dcc34482571d421d8c00588fd15ae3b747008f1d1b0a0fd41f28e8d013a01b40b281570536078c2d480cf1bae0f340aa8b110b420ea443d865f153628ac42e8a49128a1e3c0868a290bde0b3c1358695023e071c7c3410d9dba380439c8b1301aa05b2067cad70f521bd204ec6ef15ae230408b86090d362ac4413406d969e2d443448edd1d420164100800906ea3a34700800316b20b744808d7305a619546c28b53001600ec1fa83e500d60f34588875b14c6375c41c8f5f1ee61bbc12b87630d223c7444a874f05da099467586e10c0633fc011887b00c62a6c515809d04021bbc5a9805916a22d3c5ac82dd06ea00ec48083f507ca000c44a874d00861d3c005806b157a033c10089e90016279c4578ab7169e2d443448edd1d42016400483751d1a38040018b5905ba24046b982d30caa36141e68b110eb6298c1fa8f5f09963dcc12b87631e3a0a7c439806d124a2bd41d982b90b9a19441e1810c819f0a4c2d8880b0f99027617d809d16b20fd47b98873150a01b432882b915e9027635e806d07460c9c4668b130d9e286c5248a2903aa1d0c779873480d71bbc56b8617112e053c08e8929112a05342df86331142027201dcb59099602443778ad70e4e1c8406785550f6e17dc1fb88b70915002610086ef169e2d4434482571d421d8c0058b5311fa2b5c5ac8e011e3a000c2d589df041e3d7c1ef8e8d00d600ec0ed81b9096e0bec6b98a6114be0b4c32a815502c20d6c2578a3b0bba00242ce85151636104c44a868f037506e60ed8b5315ae08044ef806b0076083c5a88059001623f40dc81db16a62b5c10089df00d6083c37783df169e2d445ac82dd0006002c47e8041032e16b40f3827d067a17f44b0803883cf18f40f785948373154c0734161800636146b982d30caa0f34588875b025e057443d412f9dba298c0fa8b5281cf277c56b86ef07be000c44a8473169e2d6416e84cb069e) (q (ReplayFast.packedGroup 6 0xf345888cff0342080c5a38b5916a2132c16e802106ea2d543778f5f1ee61a2478e8e8d0e0201a443a8645003e0aac39385c31396032c48e80391d4221ea00fc00b00d221d470080031b0a35cc16986910bd60f345888cff03423a343808b4f04ae080c5518b5916a2132c16e80210122012c1fb85d1065a375c5a5837516aa1bbc7af8f7300120eec78e8117006a137415785b50b6624e452281e30e6612242b9801f1b7e3b7c346866b017900f67c18071085a00f423a406d90c227f4205894a80d338040018d85001635cc16986910bd60f345888cff03423a343808b4f04ae080c5a38b510042375c1ba8b551ebe3dcc3448f1d19d63bcc0318463063600e41248a491f063e14439813d14560dac23584f1074628a477d8b1303c9018e750887a8097008470080031b0a002c6b986911bae2d3c5a88b5909960b74004834f07ca15540348dbf00c636fc5a7837500b23a3402540639a022a8c0d0868d169e095c0018d851ae60b4c34885eb079a2c441018b4b06ea2d543778f5f1ee62d6416e868907763c74746804b0e0221d42e182ed0d161e2c06d818503122384399806280d32d3c5ac8b510996008416e855506ea2d5400583e51c02000c6c28d7305a61a442f583cd1622375c7af8f730d12095c67f81a104063a845978ea1168e272c67f8ef30dde000c3488d731e3a3614746887b08c60c6c01c824914923e0c7c28873027a28ac1b58a8308d613c45148efb03ca2c4c1d18ceb10ea191406581c080c71b9c01c405992122d543778ad510ea149c17684dd0ce619dc1ce891f16aa1f3439b824105ad012e0018d851ae60b4c34885eb079a2c445a782570a5a02ec6eb8b4b06ea2d541dd8ceb0c06158401187010096014e0c4807b00e9012e5ac804901762d3c25384b306ea2d543778f5f1ee61a241dd8f1d005a00e437388e10b3e12ec449894b06fe2242020cb470c0211f448e40399de6118c18d8249015500b619c8733011a1e1c3a6826503c100865ac80df16962d3c5a8837516aa2b5426582dd121200e405d805704f20084272802d065a0fdc534883f10ae025c08c8517024601ba016cb4f04ae38040018d85001635cc16986910bd60f3458880211a0206841018b4b00722d440048ea1165e3a3443d8b4f16b23bcc26582dd12ca129c27280bb121215642af80df06ea3d7c5aa8f730d120eec78e8463063609245248a2b014e00b47c18f85119a0ce476f82d508ce258401e8a0912720f2c1578b2b09d500865a5803904f22d3c5a88b5900ae242406f8003001636146b982d30d2217ac0aa837516aa2b5426582dd00120eec7008021065a121c1fb8a691596215c3218ef308763a341ea8ea1058e010458b8ace80432d2c5ac80390ab2157c06f8003001636146b982d30d2217ac0aa8b4f16a2132c16e8e0112ca129c7798e8d1d420084020887b0b4221844fe889307961792020ce01000636140058d7305a61a442f583cd16223a34750875b169e095c2968dd716a20dd47af8b551ee61a2478e8463063609245248a2b014e09c40168f831f0a21cc76f846b150613c418a850f145233ac77d8603029a079201cce0100162d447798b4f04ae000c6c28d7305a61a442f583cd162233fc0d08203168e037c6eb837516aa3d7c7b986891e3a3a343808038805b2d6418d8a9b005a085a01ccea110f6118c18d8249149228ac05382711f063e14439813d08d613c45148efb03ca2a6c5898edf07460c54675402d9f063e144398efb149211ac2788372803f19845aa86ef09ce007a013c9df14761f4200fc03516aa2b54463893115de22da005cb4f16b2065c5a8800b018203141c58b5880172d645a88197169e12dc16e800904be002c016855f0ab2007c1fd806d0d12005406f8edf0082380412b8f1d0006361401c8cff02b2014c0cc8b11014a0cdc01383c705423bcc39984f902e63dcc74683011d4210543ad8f5f0171009e5a78b5916a2065c16e838516a22d3c004825f00822d6425b802d01be005403681970016157c2ac82dd003e0fec01c80531696029458b83371c02000c6c28cff02b206645888dd70b8a1a2476f82571e3a3a8420a802705421ccc1ba8f5f00963dcc746875b14c6085c43d85a11b7e20b2013cb4f04ae2d6402082dd096e029420a8ea1066e000c2e2868904be3c7403483391b7e20b42d08b2f004e0dd47af804b1ee6085c746887a80970a543778ad508e6012c24782e70f6e2bbc21782af146a1b52029cad5169e2d6416e83bb0f52225c0a78a9f088e123c45782950b7e018c04483c701fe0f8435b89930afd00e65ac8b51032e2d3c25b82dd0012097c005802d0abe156400f806d002a037c09b80391695007e02083bb16aa0164186801f011a014c09c80fe80db2d3c5ac8b5105ba00b42ac855f002a037c0cb84b70082097c00483bb168e048402c8ad507f604dc5a5885303de0e3a031cb5914d2147a02ccb55055a0c341d9815f037a0774054841d11d1012e239848f16ad00e65ac8b4f0082097c00483bb10a607bc01c81070f3e03fc16884e0807307ac5a7848102d500b65ac8b4f16a20b74480400b96b2065c5a784b7008200241dd8ad711fa2d4416e83fb03b22d2c00580df152207bc4b9836f005a03040628384805b214c5a3825f062a03d2005cb4f16a22d6416e890080132d4c47e8ad716b2) (ReplayFast.packedGroup 6 0x15941fa8b5106ea0b74265858d01a62d545b5823d15aa109400e83f30012053c33389e709d900765a78001013e2d1c3c5818909960b741fa80bb169602c429f81b500dd00365ac8001013e2d1c43387230f622c8c5a7800d15ae23f413087d710f22d441ba82dd09962d544b2865b0dde060c004842516961e2c2728189003a14ac109400d96b2000404f8b470176219c39187b116462d3c5a983bb001a0bc45a8837509962d54081865b00122d2c27289090092171c3eb8965030612cc4c6842503021e2c2f98189001603e2006cb4f16a60eec5ac8001013e2d1c43387230f622c8c5a8837505ba132c5aa81030cb61bbc0048b4b09ca24242e380490fae01cc4b289e9030612cc4c68709084a1a2c068878b0cee0624079800b85aa0072004c8670f622c8c25083f2800f12c40234001969e00240038b5107fa00045a587a9001a2d3c004800b16a2001c4e68b4715fe0b641ba8b55015e2c6c0ff89df15aa2d6402b80bb0e0e242405a856505ba0b940088297061e0264283847114ea2214066847f0d321c9c51e811b150e106429084510a5e2b92008c2e50aca000c2e7896700ee18f41278ae309ba1bcc13e818709c500065a7800916b2001c2b28b51000202ec08584e912ce0ff2000c01116aa2b54003800d15fe002c2398909169e00245ac80b516a20b745a389cb005a060c0ad86ed000200440068b5513be2d640048b51000e2d1c0168b4f15aa1f444e581ed15fe2424060830f0132253451c400180022d645a88007169e159416e89670b19000615780010802017c15e8131032a20bc14787870c66038a016cb4f16b20b742b2883880232d3c5a88374801b24240058b4f00122d6400380b50aca2d4416e83bb06ea132c41c858d07fa0fd43608b550122060c25984a70e4e259c1728ad5078a1744044830f0a3a026400687a9029e2c0c008830f01320fd403e868304b604fc23f401185b2007c00880f910ea019c4f38166801b00245ac8b4f000e2d441fe82dd0aca1634265809106ea000c39388390306002c6c28d7305a61a442f58e0104ae2d2c6eb83cd01ae2c446df8b4719fe01640d08ceb025a080c1538b4f1b7e3bcc1ba8b551ebe3dcc34486911e3a3a34373846304920c6c5158a491d420032008c127024a04144cf801107a5007e3d48b0305b22d1c44b89cb031613ca00ec8650ca205bc17a400d928a12e45ac80031b0a29041048efb003a17bc0ea82cf04d61a5408f8f871f063e1409e8a8308d200ca003cb4f16a2001c00682c316aa0dd2006cb4f16a200345aa8374801b2d2c006800713be002c5a880d909f207bc06f891b169e2d2c13c80d90176277c27c80df109207bc34c8b1b15fe24243778ad516b2007c0c1815b0fa209942e081ab14c2018451c8194803f2d2c13c8b4f16b2015c00dcb4b16b20d3c1988a68801b2d440038003168e00345a78b5905ba132c048801f07ee17441ba89df0dde2b5448480d915fe272c0f7801b0306056c01384890fa21bb43238a311472054c0ca401b96b200240058b4f16a2001c70080031b0a35cc16986910bd60f345888cff034200344ef84f901b23bcc1ba8b1f1d1a1c0458d8f5f04ae080c34483bb1e3a00b42318249063628ac52483670072006400d840a8073000c7008b59001611cc56a86ef00122d445a58b47003e2bfc5a78e8d07760b741ea86790e4e132c04883f70ba224240f7802d139610f421c804b00062d3c5ac82dd0cf21c9c77989cb15fe24241ba8b4b0d123c74468845103a6026407383791dbe09f454d85051df600e2025caef115e16fc025827d0926019410a86990fc60a4404c852f0bd20a7c290404b968e07340e183f10ce2096444a403982e628a2016ccff0342018a00fcb5909962d3c1ba89df15aa0b74001834f07ca155401387d10dda28c451a8a390b3a24244e58787098500364ef80df09f1001e5a8800b0012380400f804b00d2001c0348b4f16a22d640258057017604a4001837516aa002c00f814f0dde2b547af84cb1ee60b743448d851ae60b4c34885eb06aa00241dd8e0104ae3c74484811501da36fc19689e703e60d141f28177162233ac3018281040601c468084e502960a9c029833900723a8455c4007800636146b982d30d2217ac1aa81af1622375405d8129169e0dd45aa814f0d0e1bbc7af8b5909963dcc34483bb04ae3c7448480ed065a279c21983e5000e2d3c1ba8b5507ca24240a786ef15aa01c2003cd01001a1684101806719d6014c38b802d054e00e46df800680a702ec029407196061ea444b88af0c3a272c13a808f03220bf444a85bd0e9a06343564069969e2d4400f87a906ea09145aa404b969e2d441ba8b550016007c3d48ad500961ea4122404b80960cb4581843480972d1c44b8b4f06ea2d540a787a90dde2d6426582dd07ca1554484861d01da2c0c4e580eb0316279c45784de80633e0c7c2833908d6102a010cb470f522c0c4e5862f0cba00c200fcb4f16a22d6426582dd000636140058d7305a61a442f580091c022d2c0aa80210122012c1fb85d1003e015c09d88570912200c48d826316962d645a7805707ee215c13c8049000636146b982d30d2217ac1e68b1106ea3d7c7b982dd0d120eec12b8f1d1d1a0f54296806d0b421c0401e80391d4221ea00fcb4f04ae38040018d85001635cc16986910bd6))) (q (q (ReplayFast.packedGroup 6 0x15b457f89df15aa01545a389cb05d62424064858d0cf2191c17f87d1134e2c6c58f8a390496119200cc9cb0002177417789a306a2038c31b87db0306077a006c0c916b206a4393856d05d6132c0488aff13be01545a389cb121200dc1e8829905fe259c4d38b1b0b920264221894d0a66292c528828503f614042ce4009801a2d445a5800116b215b40648b4f00ae00c41fb813b00121a1470080031b0a2d2c0008b590ada03241148d7305a61a442f583cd162206c4746852d11fa2d4400683cf05d6132c0488b4f00ae17c40aa87a516aa057476e81b30cbe0b6c779841100763d7c1d78dbf04f209ec7b98dd707ee12245348857012e200c48d869900a2098c077803d19d602842b08efb0032030c3c388e1128221844fe801c806300243428e01000636145a5800116b215b406482291ae60b4c34885eb079a2c440d88e8d0a5a23f45a8800d079e0bac2658091169e015c2f881550f4a2d540ae8edd0366197c16d8ef3082200ec7af812915ae3dcc6eb83e5006200243428e01000636145a5800116b215b406482291ae60b4c34885eb079a2c440d88e8d0a5a23f45a8800d079e0bac2658091169e015c2f881550f4a2d540ae8edd0366197c16d8ef30dde104401d8f5f075e36fc13c827b15ae3dcc6eb834f07ca12cc06a8ceb00a6158400c878703561d341328699008616c41a681ef10ae03dc54b862f05aa194a018c0d51a02139467583a3038e07a2016c3d10749007602182b0803308b439988e103d100365a78b4713962d440048b4b00022d642b687a5006638040018d85169600045ac856d019208a46b982d30d2217ac1e68b1119fe0684746870116a21e945aa800905d600ec7af8689075e06c41018b4713961a14265809104f623f456b8f731bae06a477982331d4221ec2318847072200340f683f50a7e20e401b863b0822200c1f284b31dba0e8404e80d515360f246758efb08f6175c5988777026a25146df8651025a0afc15c8b1303ae2bd405f400d80022d642b68b510f4a3d7c34480090d0a38040018d85169603241148d7305a61a442f583cd162233fc0d08e8d0e0206c41018ef304663a8443d8463108e0e445aa82eb00762d1c47e8f731bae00340008b590ada2d443d28f5f0d1200243428e01000636145a580c9045235cc16986910bd60f345888cff03423a3438081b104063bcc1198ea110f6118c423839103522a8c6eb829910ae200c00c8dbf0d1900660008b590532259c04380c90ada0bac2658091035217c41e483af1de61e947af86891ee6006424483d500da238458982cb00620b3200cc68904f62d64175856d069e007401684b311260d5c77d400d9dba2a6c77d8b3101420dac7c18f85027a071c2a780190e6a26240068b12806700045ac856d019208a45aa86ef05d600ec5a384cb15ae15cc1f589870cc209941968a6f0426225446387b50c7e22bc0fc400d87460034675401d96b2129c26286a880132d3c0008b590ada2d4417584cb01222d4c5a580370012015c246400996a63b7c5a88cff0066000c7008b4b00022d642b680c9045206846c28d7305a61a442f583cd16223a340d98ef30362080c551822f168e272c3d28b550dde3d7c34484cb04f60bac7b9801d134e2c6c58f8ea110f62a6c18d8efb0722002458980350ae6261c33c866104ba06ac05b8041014100760018e01169600045ac856d019208a467f81a11dbe36146b982d30d2217ac1e68b111d1a06cc5a98b511de606c41018aa3045e1e945aa8ad51ebe0a64344890904f60bac750887b15360c6c77d839100122c4c00e80031c022d2c0008b590ada03241148cff03423b7c6c28d7305a61a442f583cd16223a340d98b5316a23bcc0d88203154608bc3d28b550dde132c13d8dd703de200c016832d007200040648b5316a22d2c13d8b591de6000c6c2856d045235cc16986910bd63b7c70081b1079a2c4467f81a104062a8c746822f036607bc401802d05d60eac6eb848907aa01b44708dbf0d1900e64c3824f022e06ac6df829c803b1f5c18e801d005900de13d8b5905d615b406481ed068220e4401851d018e22c201ac0031b0a2d2c0008b590ada03241148d7319fe2a8c5a387a51ebe2d5414c82eb099602447798f731c02375c0d4896707a2020c04c85330c0202846df82688067000c7008b4b00022d642b680c9045206846c28d7305a61a442f583cd16223a340d98ef30362080c551822f0f4a2d543778f5f099609ec17583ab1ee6375c39384330ae6261c33c866104c6097401a80b709ba36fc15780430d1a24e445580db12960ccc470847b03d1002676f8a9b1df63dcc5ac832f0e6a0022016cb590ada1e947af82eb099602447b983eb069e06a425980b70be202841e4847a803b06a442b8802801b21d449e400986d60b342a78f831f0a21cc23584f0800300240008b23031e0024000801d169e2d645a88001013e2d1c3d8800d15ae002459188fd006e1fcc13e8b4b01fa081c16e804f095a0fa40e486f10b4a131c267817100f2259c04b811907de267c29b80ac803b11b45aa400d96960004004800d169e2d64256800116461ec40048b51015e2d4c15683e31212051c0db83bb013e13940cf400d88da2d52004c009169e2d640cb80010f622c8c5a88b591212132c16e86c28013000443387230f622c8c5a78b59001a) (ReplayFast.packedGroup 6 0x5433f80f10e122752007c1291ebe2d540008b4d004a361433d8ceb08ae11dc59187b111e21a145a782dd1dba3a346ff8d7302fe1a44391886707b202040cc87af0046116468086eb04fa2c440d98afd04561b9c2c98847038e0e4477d8b130eee2cc44a282b704d60ad408f8f870bde153c7798734801b2d64006800900022d34433800b969a2c8c005400d96a22d3c003800280172d343d8802b01f900265ac8001169a2d3c5a983bb16a20b740048b53169e1ec4591846d12122d5415684ad07c6051c00b400996a22d4c0038b5116a6000c5a7400780022d343d88b2312121f5c2658b4f05ba0eec39188670102275404f8149071209f43328afd0baa2d5422782ad008a001a001c001169a2c8c3d889090fae151c5a387230cf60eec3d2834f16aa060c25985c70dde219c04089d502061164345827d06ba03ec57e83d3001500060088b4700022d645a8856d002606a40d3800308062d3a001c0090f522d440008011168e0f3c00680030af6003c5ac82eb0ada032439381a9034e00b45a98ad70b2a050c513877f0c1609f4444805d08fe044c0804013801e00245a88001001a07fc5aa8b5905d615b42984011801a002400d400d801e00045ac8b5105d600242b687a9003a0034462845500221c7c0098427004100460048b59000215b45a8800f08aa24245aa80ed093d00365a88001003a2d642b682eb0022007c0068019169d00365ac8b51000215b4175801f00121ea4007800d0b2a0f6c5a7400d80022d642b68b51003a007c1758b53074a00441a1800c804300b45a9401f803a2d440008b590ada06a40d38b4f0806003c0008b590ada2d44175801d034e06a40168b5300121ea42ca89ed007e00444848b0b15ae0c44001872708e612b44cd89a709a61c0c1928109051d00460008b590ada03245a889090012003c38382eb16aa277c37780ed08922d3c16d805706960d242368031002100765a38003001e00240008b590ada2d44484801d0f4a2d3a00ec1cb16b20bac2b68b5513be03b441c858d03061c9c08b807e801f00045ac856d16a2003c3d28b4e801f0024581800116b215b45a889090f522d5456a801d16a20004004800f00362d1c5ac856d05d6132c0488727032e06a4016857b169e2d5453c8b5315aa2c0c3d48403086a04dc4fb89f5163e264458d8b6110da168a00ec44d06c60faa00dcb030f521874075400f801e00045ac856d16a20bac2658091003a006c3608403169d006e0008b590ada2d44175800f09960244484800916aa03b419683eb035200b45a9868500060ddc6b982d30caa3b743488555070e0be456a8f5f1de63dcc3438d85169e3a34344825700b6006c58d8b1f1c02009c750816919d62c443ad87630c06298c119801f1de62d4434482570ec61a140018d851ae61a44004805b004e3804588875b0466298c675860305a61954377890901da279c4f48ad51b7e01c414084e510f60674017401f9baa29cc2d0887b15363bec0508f85106e1b7c18289f710e2102200ecb5100022d642b687a5169d003e0008b590ada2d4400787a5169d003e5a8800900022d642b68b55001e11341f5832d0f522424581810e801f0074001872716b2065c5aa86ef001e2d4400082eb0ada20e40c18009168e033c035401d96aa00740108b530d0a3b7477980031b0a33fc17485c516b2065c3488d73154608941b280090d0e3754539836d072e00042b686ef16a224245a3872705d603b419684150afa3a843d48ad509960be401c8b0305b21b744f38f5f1ee62d3c74681cf0eb6380453185a110f62a6c77d80a1123a16f4088400f96b22d4400082eb0ada20e40c18009168e18745a9800f003e00dc5a7402180122d640008b51006a2d3a00ecb5100022d64484800916aa03b4196838701ca2b540cb8b4f006a2d4c0108033003900860048b470e4e2d640cb8b550dde1ea4000856d01922d444848ad501da0cb426582eb05f22d3c01a8b530072008431082bb04a6082c10288ba8043259c14b802080732c0c5aa8661027e05043048590806b0a644b38297004100ce3778867080900c60518b52804f0b4c2f583551b7e0d12007c00107560e5434f4009801e2d641fa800900022d4426581ad169e00042b682db0d3d003e00780090f6208845a5802716a20004007800916b20bac2b68b53074a19b4236833f16aa259c006402f955a0282013c009013e2d1a007cb5916a200042b6800f0f4a2d3a007cb55169e2d2c0138b5100020f3c5ac82eb0ada003c47a8ad7099600243d88b23009a027c133831d005e13940d282430369009e004809f168d007611b88670e4600045ac856d0306122419d81ce801f2d440048b53003a00045ac856d05d6132c04887b1005a013400783ea803b027c5a3401b96a623c457486ef10ea068a00cc39916b100365a78b590116117a004cb4f16a2000400683cf16b22d2c064824d05d600242b682db00ae17c42088b53075a1c9c5a88375000200345ac8b5100ae2d2c064824d0ada0b6c1e782eb0be22d4c1148ad7082209e40048aff12122d544ef86ef047201544c8899b0d3205f43518183003500365a78b51001a2d541ba400d80122d2c5a8801d00022d642b687a50dde277c56a8b4713960bac57f8909000611cc393800d16a60f7c4318895003220e401387d11462167200ec00116b2)) (q (ReplayFast.packedGroup 4 0xfc5a58a11065a098443c89f11bae3dcc01287230d0a1a24779809b1d1a36146ff867b0736064c6758f1d0512115c09983cd162214b4002800300162d3c004891316a200343d280df007e2d2c5ac8001169a081c00340059dba15f400b80050366211c524849b04e228a477d8a9b1d4221ea006c0090006244c000800d16a9002e5a88b530002003c06f866f1696000c5ac800b000d003e5a8800f169e1e92005cb4d0f622c8c0a4800b043d003e0018b550012244c000800d969a1ec4591814909de002e33289d4800700040bf80090a062d3c5a8800316aa1e92001cb4b16a200245a785030f4a00045a6872300060f645a340038012140c7798b5116b22d3c0008b4d08da000c0078b5280130004004817f16950026004800d00022d34433800a801b2d6400488f10d0a2d442658b4f05ba3dcc0068edd00022d343d88b2315ae1eac3eb8013168e00640a880e913e21e943ce8ef307de00541df80170fd2025c008401980122d440068ef3001d005e7468001169a2d3c04d8dff004a19ec67584571b0a0f34588852d0afa2d1c1f78d0116460684375801103661b9c2c98095108e3bec33a8b311e3a0da2009c09f169900465a68b230f621c8c43383d9010211640f8400f96aa00045a688f116461ec43eb84cb169e0b747b9800f06ee) (ReplayFast.packedGroup 1 0xb49000200a433d8b4480032d445a78b59001a12b416e81710016000c004891300022d343d2820701be))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80400088050000000a0000000000000000080004000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80400088050000000a0000000000000000080004000000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleBLeaf.s0 := TripleBLeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80400088050000000a0000000000000000080004000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 86, 103, 173, 175, 204, 206, 215, 219, 234, 243] 0x80400088050000000a0000000000000000080004000000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
