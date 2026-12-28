import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f63dc798d3)) (.fork (leaf 0x20220438841) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xdcdb2362)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xee1cc2b853)) (.fork (leaf 0x1ce2dc53827) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x1348b8)) (leaf 0x1be35c4b857)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2023fc78881)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xf7de825a)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xc05792f0)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x13b846)) (leaf 0x1d239c638a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x12223c46889) (leaf 0x14c691520))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xe7dc838e)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1d239c728e3)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x13783e)) (leaf 0x2023846f8d9)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1322240c809)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x131832)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xcf597242)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x13666527e)) (leaf 0x1f23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 20 4 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 4 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 38 3 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x13623c45883) (leaf 0x146685508))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xe35bf24e)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1da394568a5)) (.fork (leaf 0x1762b4558a3) (leaf 0x2bb))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x114621440)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x6a054)) (.fork (leaf 0x17626c4581b) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xff5f725e)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xc758730c)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x12f65727a)) (leaf 0x1ce31c53867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12b8a6)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x11b806)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xda1ac2582b) (leaf 0x12163b272)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x7e0ec1782b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xe619431843) (leaf 0x10a60d264)) (leaf 0x1ba3646a895))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0xd65a5348)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x13b66f280)) (leaf 0x1fe3bc738cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 14 5 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 22 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 6 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(inc h 36 3 (by decide))⟩,(up h 115 [99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 53 [54, 37, 21] (by decide)),(inc h 32 3 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 25 6 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 10 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 39 6 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e638c69873)) (.fork (leaf 0x15224444809) (leaf 0x144681286))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xe05b924c)) (leaf 0x1161bf))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x2023fc4087f)) (.fork (leaf 0x1d22a453889) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x111e1c268)) (leaf 0x1c23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x87)) (.fork (leaf 0x1422644a889) (leaf 0x160eba296))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xfbdf025c)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xc3d802fe)) (leaf 0x17e2e45b897)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x13c8c8)) (leaf 0x1ce38c53867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1a22c448889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x12a824)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xb355f2bc)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x1388c0)) (leaf 0x1e6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x4207c0e81b)) (.fork (leaf 0x14227c4c821) (leaf 0x1508f0))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x10760740c)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0xd2d9e33a)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x1386694d0)) (leaf 0x1e23b4668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 13 6 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 21 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(prev h 5 5 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 24 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(prev h 38 7 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x19a2b44680d) (leaf 0x14968b288))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xe5dc4250)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f63cc5d8b3)) (leaf 0x17a2b45588d)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11762726c)) (leaf 0x10f1dd)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x640a813024043084)) (.fork (leaf 0x13e26c4781f) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x1025fd260)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xcb58f240)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x13365f4bc)) (leaf 0x1e23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x2023f47a8dd)) (.fork (leaf 0x13e2644b893) (leaf 0x1498e2))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xf3de0258)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xbc5712e0)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x125643274)) (leaf 0x1d239c718c7)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xba16c2684b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x10ce12422)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0x12581a)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0x102a03) (leaf 0x13de744e6)) (leaf 0x2023c4748b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 29 4 (by decide))⟩,(bitC h 45 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(prev h 37 4 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 33 4 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 26 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(prev h 40 4 (by decide))⟩,(up h 120 [116, 128, 88] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ee3cc59873)) (.fork (leaf 0x14624c41803) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xae15429843) (leaf 0xdedb624c)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xee1cc33863)) (.fork (leaf 0x1171a7) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x110e1a268)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x2023e460881)) (.fork (leaf 0x13225c4a889) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x12e82c)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x11e88c)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x12964b276)) (leaf 0x1de39c71867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16224446889) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xe9dcc252)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xb155b2b4)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x11b62f26e)) (leaf 0x1ce394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xba1540e815)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x105e04406)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0xd159b244)) (leaf 0x17a2ec4d83b)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x1376674cc)) (leaf 0x1e23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 34 5 (by decide))⟩,(up h 115 [113, 119, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 16 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 30 5 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(prev h 38 5 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x15a2444688b) (leaf 0x148689288))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xe45c124e)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1722dc5a8b3)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x115623444)) (leaf 0x1fa3746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x79072)) (.fork (leaf 0x14227c4d88f) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1005f93f0)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x120890)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x13165b27a)) (leaf 0x3b8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x10f1fb)) (.fork (leaf 0x1aa2d44c895) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xf1ddc256)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xb956b236)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x12363f272)) (leaf 0x3d0760e81ca38852064)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x133836)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0xd85a9248)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x1ee1dc2b837) (leaf 0x141852)) (leaf 0x1101ef))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(prev h 28 7 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 22 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(inc h 36 7 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 18 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 32 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 11 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 40 0 (by decide))⟩,(bitC h 54 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1922a444809) (leaf 0x145683504))) (.fork (.fork (leaf 0xe615429813) (leaf 0x12789e)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1722c454889) (leaf 0x2b3))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11361f26a)) (leaf 0x1c23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x5702e)) (.fork (leaf 0x1b22e44c889) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12f8ae)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x11f88e)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1021c436831) (leaf 0x12d653278)) (leaf 0x1de39c53867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1a625449883) (leaf 0x1478de))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xeddd4254)) (leaf 0x1101c7))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0xb5563234)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x11f637270)) (leaf 0x1d2394718c5)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1c22844f821) (leaf 0x151872))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x10960b264)) (leaf 0x1ba35469855))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xd4da2246)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x13a66d280)) (leaf 0x1da3945686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(inc h 35 6 (by decide))⟩,(up h 115 [119, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 17 5 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 31 6 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 25 4 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(inc h 39 4 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x19e27c4780f) (leaf 0x1458da))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe6dc638a)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1de39c678c7)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x11862926c)) (leaf 0x1be35c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x12620c09803)) (.fork (leaf 0x1be2fc4f897) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x1035ff260)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0xcd593242)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1346614c0)) (leaf 0x1d239c72869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xf5de4258)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x11d80a)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x126645274)) (leaf 0x1de3a473867)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xb215c2a853)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x10de14426)) (leaf 0x1be3646b857))) (.fork (.fork (.fork (leaf 0xd616c2580b) (leaf 0xdbdb035e)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0x1021f42e83d) (leaf 0x142854)) (leaf 0x1f63d479873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 15 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 29 6 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 37 6 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 19 7 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 33 6 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 26 6 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩,⟨⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ee3cc71873)) (.fork (leaf 0x14622c41803) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x107151) (leaf 0xdd5b3364)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xda1ac32863)) (.fork (leaf 0x10d1a7) (leaf 0x185703604))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x110619268)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x2023fc60881)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xf8dea25a)) (leaf 0x1da3746688d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xc157b2f4)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x128649276)) (leaf 0x1d239c53867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1a224447889) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x1298a2)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ee3cc738e3)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x11a62d26e)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x19222424809)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14f86e))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x105603262)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x122894)) (leaf 0x1f22e45a839)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x136e664ca)) (leaf 0x1d239c54869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 27 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(inc h 20 6 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 4 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 34 3 (by decide))⟩,(up h 115 [116, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 30 3 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(prev h 38 4 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x15626c45883) (leaf 0x1448d8))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xe3dc024e)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1762b45582b) (leaf 0x2bf))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x114e22442)) (leaf 0x1101d9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x73066)) (.fork (leaf 0x10f19b) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xffdf825e)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xc8589310)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x13065927a)) (leaf 0x3d8770e81ce31853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3f43f87e0fb1e43a86d07a)) (.fork (leaf 0x1aa2644a893) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xf0dda256)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xb8569236)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x12263d272)) (leaf 0x3d0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x152874))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x10ae0e264)) (leaf 0x1b235462895))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x124898)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x13be70280)) (leaf 0x3dc3f8780ef1d43985706e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 14 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(prev h 28 6 (by decide))⟩,(bitC h 43 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(filled h 50 (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 22 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(inc h 36 5 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 18 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 32 5 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 25 7 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(inc h 39 7 (by decide))⟩,(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e634c59873)) (.fork (leaf 0x15226444809) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xe0dba24c)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1722a452889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x13583a)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x4f01e)) (.fork (leaf 0x1b22644a889) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xfc5f13e0)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0x10213d) (leaf 0xc4d82302)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0x108a0f) (leaf 0x12c651278)) (leaf 0x1ee3bc73867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ee39c5b877)) (.fork (leaf 0x12e25449883) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xecdd2254)) (leaf 0x38c3986b0c818e30843046))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xb4561234)) (leaf 0x10e1b1)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x11e635270)) (leaf 0x1e639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xba16c0e81b)) (.fork (leaf 0x1c22844f891) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1328b4)) (leaf 0x1b235469895))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0x123896)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x1408d0)) (leaf 0x1da394668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 13 7 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 21 6 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 0 (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 35 4 (by decide))⟩,(up h 115 [119, 123, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(inc h 17 3 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 1 2 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 31 4 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x19e27c4888f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe65c5388)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1da394668c5)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x117e2826c)) (leaf 0x1c237c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17e27c4b88f) (leaf 0x168eca592))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x102dfe260)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x10413f) (leaf 0x121812)) (leaf 0x1f22e45b839)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x133e604be)) (leaf 0x1d239c728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x16e27c4c897) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xf4de2258)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xbd5732e4)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x125e44274)) (leaf 0x1ee3bc748e7)))) (.fork (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0xbe16c2784b)) (.fork (leaf 0x16a2b452825) (leaf 0x154878))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x10d613424)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0xdb5af24a)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0x1021f43a86d) (leaf 0x13ee76282)) (leaf 0x1ee3d479873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 15 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 29 5 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 1 (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 37 5 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 19 5 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 33 5 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(prev h 26 5 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 62 [64, 58, 54] (by decide)),(inc h 40 6 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f63cc71873)) (.fork (leaf 0x18628c41803) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xae15429813) (leaf 0xdf5b736c)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x2023e440879)) (.fork (leaf 0x1622a453889) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x11161b268)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x85)) (.fork (leaf 0x1722644b889) (leaf 0x14b866))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xfb5ef25c)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xc357f23c)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x12a64d276)) (leaf 0x1ce38c638a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16228448889) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xeadce252)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xb255d2b8)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x11c63126e)) (leaf 0x1ce39471863)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x13e25c0f817)) (.fork (leaf 0x1822844f899) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x106e06262)) (leaf 0x1e635469853))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0xd1d9c336)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x137e684ce)) (leaf 0x1d239464869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 21 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 5 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 34 7 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 16 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 30 7 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(prev h 38 6 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x19a2b44688b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x128820)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x17e2ec5b8b3)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x1368bc)) (leaf 0x3b83f0700dd1b43504e05c)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x610a212422843084)) (.fork (leaf 0x17e2844f897) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1308b0)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xca58d240)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x132e5e27c)) (leaf 0x3d8770e81ce38863066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x2023f47d8ed)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x12c828)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xba56d236)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x13a8c4)) (leaf 0x3d0760e81ca388620a4)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0xea1942a845)) (.fork (leaf 0x16a2b4548a5) (leaf 0x153876))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x10c611266)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0xd95ab248)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x13d673282)) (leaf 0x2023c4778e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 37 3 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 26 3 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 11 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 40 3 (by decide))⟩,(up h 120 [119, 116, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13623445883) (leaf 0x145e84506))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xe2dbe24e)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1d22e454889) (leaf 0x2b7))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x113e2043e)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x5b036)) (.fork (leaf 0x17627c4d893) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xfedf625e)) (leaf 0x1de33c6388f))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xc6d8623e)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xee1d439833) (leaf 0x13d84a)) (leaf 0x1ee39c63867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1a625c49883) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xeedd63aa)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xb6565234)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x139842)) (leaf 0x1ea3b472865)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x7e0dc17827)) (.fork (leaf 0x15629c51883) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xd619431823) (leaf 0x109e0c264)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0xd5da4246)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x13ae6e280)) (leaf 0x1da3345686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 14 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 22 4 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 6 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 57 [58, 59, 25] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 115 [123, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(prev h 17 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 25 5 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 39 5 (by decide))⟩,(up h 118 [102, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1ea3545a875)) (.fork (leaf 0x11018f) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe75c738c)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ea3cc6a8d3)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x118e2a26c)) (leaf 0x1be33c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x18620c21803)) (.fork (leaf 0x17e27c4781f) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x103e00260)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x1021041e831) (leaf 0xce595242)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x134e624c2)) (leaf 0x1e23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12d8aa)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xbf57723a)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x126e46274)) (leaf 0x1ee3a4738a7)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15587a))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x10e615428)) (leaf 0x1ae34c63857))) (.fork (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xdc5b1360)) (leaf 0x17a2d45683d)) (.fork (.fork (leaf 0x1021fc3783f) (leaf 0x140e7a284)) (leaf 0x1ea3cc69873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 29 7 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 64] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 37 7 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 4 3 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 33 7 (by decide))⟩,(up h 115 [116, 123, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 26 7 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩,⟨⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨⟨(up h 63 [64, 55, 31] (by decide)),(inc h 41 3 (by decide))⟩,(up h 121 [122, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f63dc79873)) (.fork (leaf 0x12622c41803) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x2a03403005109c13024010) (leaf 0xdd5b324a)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x20238440861)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x10fe18268)) (leaf 0x1ee35c63897)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2023fc70881)) (.fork (leaf 0x16e27c4b817) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x108159) (leaf 0xf85e925a)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xc0d7a2f2)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x13b8c6)) (leaf 0x1d239c63867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1f23dc798b7)) (.fork (leaf 0x16224447889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x129822)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ea3cc728e3)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x1378be)) (leaf 0x2023846e8d9)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x15222414809)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x1318b2)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0x122814)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x136e6627e)) (leaf 0x1d239c64869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 8, 104] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 27 3 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 3 (by decide)),(inc h 20 5 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 4 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 38 4 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15623c45883) (leaf 0x144858))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xe35bf37c)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1762b45588b) (leaf 0x2bd))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x114e2226a)) (leaf 0x3b03e0700d91ac3504c058)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x72064)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xff5f73ec)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xc7d8830e)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x12fe5827a)) (leaf 0x3d8770e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3f43f87e0fb1d43685d07a)) (.fork (leaf 0x16a2644a893) (leaf 0x148860))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xf05d9256)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xb7d68236)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x121e3c272)) (leaf 0x3d0760e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xde1ac1782b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xe619431823) (leaf 0x10a60d418)) (leaf 0x1ba3646a855))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x124818)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x13b66f4dc)) (leaf 0x1de39c6786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 14 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 28 6 (by decide))⟩,(low h 108 [107, 106, 112, 124, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 22 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 6 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 36 4 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 125 [126, 127, 117, 109, 93, 61] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 18 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 32 4 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 25 6 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(prev h 39 6 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e638c59873)) (.fork (leaf 0x19224444809) (leaf 0x144e82286))) (.fork (.fork (leaf 0xb615429813) (leaf 0xe05b9370)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1da3345688d)) (.fork (leaf 0x1622a452889) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xda19422825) (leaf 0x111e1c436)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x4e01c)) (.fork (leaf 0x1722644a889) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xfbdf03de)) (leaf 0x1de344678c7))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0xc4581300)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x12be50278)) (leaf 0x1ee3bc738a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x340580a012223846010) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x12a8a4)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x11a804)) (leaf 0x3603c0600b115c2a048030)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x11de34270)) (leaf 0x1e639471863)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1822844f891) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x132834)) (leaf 0x1ba3646a8d3))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x123816)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x140850)) (leaf 0x1fa3b4728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 13 6 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 21 5 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩,⟨⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 35 3 (by decide))⟩,(up h 115 [119, 123, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 31 3 (by decide))⟩,(up h 113 [114, 121, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x19e2444788b) (leaf 0x14968b514))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe65c5250)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ba354668c5)) (leaf 0x1da2f4568ab)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11762744c)) (leaf 0x1c237c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1be27c4d81f) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1025fd3f8)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xcbd9031e)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x133e6027c)) (leaf 0x1f23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16e2644b893) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xf45e1258)) (leaf 0x1da334658c5))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xbcd722e2)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x125643484)) (leaf 0x1d239c71867)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x10d613266)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0xb613c2580b) (leaf 0x12589a)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x104a07) (leaf 0x13e675282)) (leaf 0x3c4770ec1d034058070))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 86 [85, 94, 118] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 29 4 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 37 5 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 19 4 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 33 4 (by decide))⟩,(up h 115 [116, 113, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 26 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(inc h 40 5 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f63cc718d3)) (.fork (leaf 0x18624c41803) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xdf5b724c)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2023c440871)) (.fork (leaf 0x15229c52889) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x110e1a432)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x5)) (.fork (leaf 0x1422644b889) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xfadee25c)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xc2d7e23c)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x129e4c276)) (leaf 0x1ee39c71867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1a224446889) (leaf 0x14685c))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xea5cd252)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xb1d5c2b6)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x11be3026e)) (leaf 0x1ce394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xbe15c0f817)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x106605262)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0xd1d9c244)) (leaf 0x1f62f45d83b)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x137e6827e)) (leaf 0x1f23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(prev h 27 5 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(inc h 21 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 5 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 34 6 (by decide))⟩,(up h 115 [113, 123, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 30 6 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 38 6 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x19a2444688b) (leaf 0x148689510))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xe45c1380)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1ea3cc5a8b3)) (leaf 0x1da2c4568ab)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x13683c)) (leaf 0x1ba3546685d)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x2102202402803004)) (.fork (leaf 0x14227c4b88f) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x130830)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xc9d8c240)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x13e84c)) (leaf 0x3d8770e81ce38853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x110a1f)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xf25dd256)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xb9d6c236)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x13a844)) (leaf 0x3d0760e81ca38862064)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x20230440841)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x1338b6)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0xd8daa248)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x1418d2)) (leaf 0x1181ef))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 37 0 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 18 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 11 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 40 1 (by decide))⟩,(bitC h 54 1 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x11e23445883) (leaf 0x145e84286))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xe25bd24e)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1d22c454889) (leaf 0x2b5))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x113e2026a)) (leaf 0x1f23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x5a034)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xfe5f525e)) (leaf 0x1de33c6588f))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0xc658523e)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12de54278)) (leaf 0x1ee39c638a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x2023e47a8b9)) (.fork (leaf 0x16625c49883) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xee5d53a8)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0xb5d64234)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x11fe38270)) (leaf 0x1da3a4728a5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x14227c1081f)) (.fork (leaf 0x14e29451883) (leaf 0x1518f2))) (.fork (.fork (leaf 0xd619431843) (leaf 0x10960b414)) (leaf 0x1ea354698c5))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0xd55a3246)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x13a66d4d8)) (leaf 0x1fa3b4668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 14 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 22 3 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 6 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 35 7 (by decide))⟩,(up h 115 [123, 99, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(prev h 17 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 31 7 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 25 4 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(prev h 39 4 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ea3945a875)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe75c7250)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1a233c668cb)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x118629450)) (leaf 0x1fe37c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x14620c11803)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14e86c))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1035ff3fc)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0xcdd94242)) (leaf 0x1822e45a839)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x134e6227c)) (leaf 0x1e23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x2023fc778df)) (.fork (leaf 0x16e27c4b893) (leaf 0x14a864))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x12d82a)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x11d88a)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x126645488)) (leaf 0x1ee3a4738c7)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xba16c2a853)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x10e615266)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0x19a1b426845) (leaf 0xdc5b124a)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1428d4)) (leaf 0x1ea3cc718d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 15 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 29 6 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 37 7 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(prev h 33 6 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 26 7 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 121 [122, 113, 105] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ee3cc69873)) (.fork (leaf 0x18622c41803) (leaf 0x14267d284))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x12689c)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xea1cc32863)) (.fork (leaf 0x1101a7) (leaf 0x15687c))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x110619430)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x2023f478881)) (.fork (leaf 0x110197) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xf95eb25a)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x11e80c)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x128e4a276)) (leaf 0x1de39c718a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x14224446889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xe95cb252)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xb0d5a2b2)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x11ae2e26e)) (leaf 0x1e639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x105e04262)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xd0d9a244)) (leaf 0x1f62f45d89b)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x13766727e)) (leaf 0x1e23a4728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(prev h 27 4 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(inc h 20 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 34 4 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 16 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 30 4 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 9 3 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(inc h 38 5 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x147e88288))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xe3dc037e)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1622b4558a5) (leaf 0x63e))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x11562326a)) (leaf 0x1c23746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x7506a)) (.fork (leaf 0x14227c4d897) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xffdf83ee)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x120810)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x130e5a27a)) (leaf 0x3d8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x10ea1b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xf15db256)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xb8d6a236)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x122e3e272)) (leaf 0x3b0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xee1cc1b833)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1528f4))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x10ae0e41a)) (leaf 0x1ba3544a855))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0xd7da8248)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x13be704de)) (leaf 0x10d1ef))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 14 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(finish h)⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(inc h 28 7 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 22 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 36 6 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 18 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 32 6 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 25 7 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 11 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(prev h 39 7 (by decide))⟩,(bitC h 54 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19226444809) (leaf 0x145683286))) (.fork (.fork (leaf 0xe615429843) (leaf 0x12781e)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ea3545a895)) (.fork (leaf 0x1d22a452889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x1358ba)) (leaf 0x1c23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x5602c)) (.fork (leaf 0x1722844c889) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xfcdf225c)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x11f80e)) (leaf 0x1ee2e45b837)) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x12ce52278)) (leaf 0x1de39c638a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ee35c5b877)) (.fork (leaf 0x13625449883) (leaf 0x14785e))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xed5d3254)) (leaf 0x10d1c7))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xb4d62234)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x11ee36270)) (leaf 0x1e639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xbe16c0f81b)) (.fork (leaf 0x14227c48821) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xce19431823) (leaf 0x108e0a264)) (leaf 0x1ba35469895))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0xd45a1246)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x139e6c280)) (leaf 0x1da3946686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 21 7 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(inc h 35 5 (by decide))⟩,(up h 115 [119, 99, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 17 4 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 31 5 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 25 3 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(inc h 39 3 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x19e27c4788b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe6dc6250)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1be35c678c7)) (leaf 0x1da2c4568a5)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x117e2844e)) (leaf 0x1fe37c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x11620c05803)) (.fork (leaf 0x13e25c4781f) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x102dfe3fa)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0x121892)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13466127c)) (leaf 0x1d239c728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1ae27c4c897) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xf55e3258)) (leaf 0x19a32c6284d))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xbdd742e6)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x125e44486)) (leaf 0x1de3a4738a7)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ca2d452825) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x10de14266)) (leaf 0x1b235c69857))) (.fork (.fork (.fork (leaf 0xd616c25843) (leaf 0xdbdb024a)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0x1021f43685d) (leaf 0x13f677282)) (leaf 0x1f63d4798d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 29 5 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 37 6 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 19 6 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 33 5 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 26 6 (by decide))⟩,(up h 107 [108, 105, 43] (by decide))⟩⟩,⟨⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(up h 62 [64, 54, 46] (by decide)),(inc h 40 7 (by decide))⟩,(up h 121 [122, 125, 105] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f63cc69873)) (.fork (leaf 0x13224444809) (leaf 0x1438d6))) (.fork (.fork (leaf 0xb615429843) (leaf 0xdfdb824c)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x2023f44087d)) (.fork (leaf 0x1722a453889) (leaf 0x15787e))) (.fork (.fork (leaf 0xea1b432825) (leaf 0x11161b434)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x7)) (.fork (leaf 0x1b22644b889) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xfb5ef3dc)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xc357f2fc)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x13c848)) (leaf 0x1ce38c63867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1a228448889) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0xeb5cf252)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xb2d5e2ba)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x138840)) (leaf 0x1e6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xee15c1b817)) (.fork (leaf 0x1c22844f899) (leaf 0x150870))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x107607262)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0xd259d338)) (leaf 0x17e2ec5583b)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x13866927e)) (leaf 0x1d239454869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 13 5 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 21 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 5 4 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(inc h 16 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(inc h 38 7 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x19a2b44888d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1288a0)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ee3cc5b8b3)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x116e2626c)) (leaf 0x10e1dd)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x2402803004003004)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x101dfc260)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xcad8e240)) (leaf 0x1822e45b839)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x13365f27c)) (leaf 0x3d8770e81ce388630a6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x2023f47d8dd)) (.fork (leaf 0x10e195) (leaf 0x149862))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x12c8a8)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xbbd702de)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x124e42274)) (leaf 0x1de3a4738e3)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0xee19c2b847)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1538f6))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x10ce12266)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0xd9dac248)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13de74282)) (leaf 0x2023c4778b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 29 3 (by decide))⟩,(bitC h 45 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 37 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 33 3 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 26 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 40 4 (by decide))⟩,(up h 120 [119, 128, 88] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15623445883) (leaf 0x146685286))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xe2dbe37a)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x2b9))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11462126a)) (leaf 0x1f23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x5d03a)) (.fork (leaf 0x17627c4d88b) (leaf 0x14c868))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xfedf63ea)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xc758723e)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x13d8ca)) (leaf 0x1ee39c53867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1a626c49883) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x12b826)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xb6d66234)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x1398c2)) (leaf 0x1ea39462865)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0xde19c17827)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x109e0c416)) (leaf 0x1ea3746c8d5))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0xd5da4346)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0xfe1dc33857) (leaf 0x13ae6e4da)) (leaf 0x1e23bc738cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 14 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 22 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 6 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 115 [123, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 25 5 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 59 [63, 51, 43] (by decide)),(prev h 39 5 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x11518f) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe7dc8250)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ee3cc6b8d3)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x118e2a452)) (leaf 0x116a2b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x12222408809)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x103e003fe)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0xced96242)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x13f84e)) (leaf 0x1f23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x2023fc7e881)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xf75e725a)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xbfd782ee)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x126e4648a)) (leaf 0x1ee3a473867)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xbe16c2b853)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1558fa))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x134838)) (leaf 0x1ae34c4b857))) (.fork (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xdcdb224a)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14167b284)) (leaf 0x1f63dc798e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 15 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 29 7 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 20 3 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(prev h 4 4 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(prev h 33 7 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 41 4 (by decide))⟩,(up h 121 [123, 125, 113] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf2c45041818302227a20cc33711de0ce21f7c27d07dd105e336862d0d111056168836c882709641fd86450d4d104623588a0881f226408283870259103644e884f0b31102e135856909ce137a204c1050661101e27f824e82af09ac0a58157113a13fc26f44058b6e0fea201c89b09ce160c2fc85fb1169100635189390d4d0ff63aa8757049d0fee35886ab04b10fe644f8153024606021fbc42f0d621a321fac2d307790fc617283ed87b60eca1e4c70907910fae152829107c3089c114824687970e9437783c98e1a096202cc0590b050f1e06a80d704a90f0e44e83dd00da058a1d7c3dd07650eb636086c5049d0eae1128223048d0e9e16f875311450e9645086eb041a1bba1d0cd171a4d0aae1558b68873f0aac5b3439d85562d921ccc2ab16c50e5e1558b60818b031453c4385818a29da1c1c0c514e90d960628a7286c703145384109821229aa1b0c10914d10d560848a6686a70424532434d8212298a146c28d149d0cce1468a4c865b0a345254329851a2922193c28d148d0c9616689ec86470b344f5431f859a27a218dc2cd13cd0c5e15189ca855f0abc4dd4315855e26e215ec2bd13590b5615e89aa853f267416a829f131d0c4e16a898a8053222c01443098d9a0be615d828e85ef087c12342e389a6135445a42e1914618d43da8766859f18d43da866a857f032c44a42ad9702194c5c142ab96ba00045af42a194a213d4529429b85520a52096c12d1131009644a80c7004a0332039c48300e62272146ca4304d62912084ca5f14c2041e44c81070212227428088a4851729ec53e8289823a2262062ca6d04de29ba060ca1701822862005c00b1452285c50c828900160b2c1668a29018a27744f689ff001628ac5038a10851327c446c89f2818b286450b89d3119a2752005c2e1018a0b344f782cb13c20afc4e882af13820a34145829b05420aac144800b1a4a348c4a8400b8016257a144c28912d90aae155897685430a844c2429b85362652145c28b13490a3615689b2818b0b3416582a3055e0af45018a0513e227cc4f689dd13be274c4ea89cd137626b4062829f051a26344c7898912fa04344bd40c5933a265c4cc80c5059d0b865038a1485ab0b544bc826112f50b56146897c859f12bc44a42cd93c609b44f242cb85460afc4e742a385960b34151829f051a267c4d08999131a263c4c4897d021625ea166c2bd135d0b2e15789bc857f0afc15e82ad13610afe15789be857b269c00189a8855f26d413189b6855b0a2c15189a285170a6c145899285370a8414d898285430aac150897485570aac1568d231a42253a156c00b12b90aae144896a85470a2c14f899085170a6c145898085370a8414d897285430a841518d211a3e2532151c00b12b50a861448968853f0a2c146897e85170a6c145897085370a6c14f8d1f1a3a252a14fc00b12b10a6e1448966851b0a2c4b7828d0536346c68c89468537002c4aa428d8512258a145c28b051a347468d8948851b002c4ab428b92ca0a2644789608017222c4a9400980122444005427f8012243c005427d8012243400542738012242c00542718012240c0054007801223ac0054005800a2314003426f800a230c003426d800a23040034003800a22fc0034001800222f4001426b800222ec0014263800222e40014261800222dc0014259912222344584255911e222c457424f911a224445642479116223c455424580162224004424380162214004423f8016220c004423d80162204004423b801621fc004423990f6002a11bc879001508d643b800a846721d4005423190de002a117c86d001508b63f8800a84571fbc00542198fda002a10bc7410015085633480068427199c00342118cca001a107c663000d083633080068417197c00342098cba001a103c65b000d07ee312800283eb186400541ef8c2e002a0f3c51d000d078e28d800683c3146400341df8a2e001a0eec515000d076e289800683a7144400341d18a1e001a0e6c50d000d072e28580068393137400141c789b6000a0e2c499000d070e24b8006837f125400341bd8926001a0ddc491000d06e62478006836f123400341ad8916001a0cac489000d064e22f800282fb116c001417b88aa000a0aec451000d050e2268006827f112c003413b8892001a09bc447000d04c62228006825f110c00341178882001a089c425000504462108002821f107c001410d883a000a085c41b000503e60038419000903de0038417000903ce0038411000903be003840f000903b6001840d000103ae001840b0001038e00184090001030e0018407000102f60018405000102ee0018403000102ce00484010015029e1fe8008813f0fe4004408387ee0022040c3ed001101fe1f5800880fb0e64004407b872e002203cc2cb001101de0f1800480eb077c002405d83ba001202dc1bf0001015e0dd800880ab06e4004404f836e0022026c1130009012e0888004809303bc000404781da0002022c0810009010e03c8004808301dc002403f809e000201ec04d000100ce0258000805f0114002402b80860012012c041000900860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x14ec44b46658ed6228a331c27f10e5198640d88a88cbf207c45445e98bd2227a2c1c583113519763b088a28c47207445445eb903222a2064c0c91129031e0638894876b0ed445444c7830e227a0c4c189113d06160c2889e8987098c23044bf897e2252260c4c7112910fe2608894886317ac44f43ff898622521a7c5e1113d0d2600483fe865b0d241a788b2863f22742d3843e857b10c444b408d865a023451b8a39145e28b4503889301ba285c50e8a0b057a27c404c89f2811b0c7c50b86231126281c50582bd13e202344f9465b833e062a32cc8a9109a15c428c40d1914a0f94452810501a1195e050809d048d195615482928ca722540d48035018d107620e88a28ca30b74123463780120ffa066c0cd112918a61b788a68bab17544cd431f863e28821e2c3c519d518961e28ce88c470c7c51145258a4a271a2d9c5b313ad188644e806f0352058a30fc8a10c761cac375461d913611a430cc89b0b52161a30bc8a1055218ec379420197a608045ea461595fe16b4580461398461c3c6124611800a0952307cb4303422d02306cb0d161e2bfc5808af311d22baa305cbd30d662f52304c7191169181e038806d0b33166444e4601851e235414b43898fc60e2445245e5820a0ce221cc3e1077900ee01d84391129129e45382e9084f0e1c166440d88d21cac1f6c3fb0b4609621c8c0a3031504d609a889886cf06843018899112a0e4401c812c866b040444c43239052209445a4317852a23c414742cd86de23cc1b342cb8e161c1c45a42a38d861b1c0d8c3ed1151069e44e8481081906860d081a7036222620d3c6091129068644f81a1034e22743068894851b05540a9824683af120425f4109866a2292068c39103ad03161308426818318042d2859e817f227427e85a70b3902ae44a82bf11960342005c5e50c0e031408482af14ba0a34191831700160a8c16582cd147e28b452089f1140e02fc4f88a2d138602ac44940bf9396277c06089f313e228bc51689d313aa02fc2538894818327b44ed89eb140228440608a24862f0c5c4fd8a07141d0c8e50383231422289c0058a408c0f0a2c54345e595122a5a199c28b15090abe19985e5063e289c15783231425179651e831f1442285c50c8a3b145e236c516431f855e281c50742bd853e27da157c29f062e27f214fc31f0bca181c15782bd0baa0a7a303c525139117962d989d88bab175444a8997087226622eac997007626622e7cb4f000e2d422e2cb8f000a2e422e0cb9d0ce22e7a2dec5bd112a31641648c568b7b315c39e8c5889bb13744518cbd0fae32ea26eccbb06f632f21e2c4dd19ce0f1467244dd89ba22a22dccd0704fe3422192cd0f00123442191c31714020c942d982cb13b90c5e19185b90a4a0c5a2dcc5b313b514964e1889b138a1042145c89714f60a2c44f852514f90ab65c182ad114a07645c0416382c622722dbc89b105a16d627985828b67274c03889d48b632f345f08be317a62f545e388f7177d16be451820b040e1d822d1c6330d21165639487271169163e2d485a707f5160610982588aff1aa4351820b086a09622bec89b09e6226c41685fd0b1115ee2c4889a86b3327c1ac8ca08a7b228444d84690b0614f440a81c50dd915de44e889508ea13040e1859e8ae714ac2dc843a8a8b1ba4450453d8b02226a295c5bd0b820fea28fcaff1602171444d451d9846309438f88a08a3322a440b893d103d0bde10d82f682d705ac44e43c5878a146445143b7876e22a202ec25f00ba09920ebc1d70661146e29e889685130a24292889e8a3320ec44d45178206058a28ac08b112900ee01d889885e70d0c1a282548127023c049824685e30bcc17882468a271cf444a45118d7a1afc12c450f8dd62282286c7631145142e64f87b91941142638e872104b10dee1bd88a68a0f22940e783430a0b0cec46f83348a072bfc0bb8b008a0315342a488b489df152c2a888b489cb33b41f48cee89bb339467388311141136e67683e719dd136644f86030ae2179a26ac7bb0f7e22d2269cab1158d133e23a859e899b229427f84b6819f033c44a44c98de62282262c8a705ca12f61c384988307060c44f435b86b622ca25bc8a5109a0ff43d389390f5511561bf88b28883115444b41c983921102255c521094b13a426f44a3914e0d9c482836a89330d9c4534497999e09cc668449591ca060a221c89f033a110a249cc9f19421f0c3e28258892322540d480d0891f096431986f2891b212421d443d903624c44104073887a229a038c07100e62252245cbf718151226631827118c911ae678846a819722540d180ca89070874147446f85ca0eca236c5a3113911362268cfa88d7113467c445f908e20fc45a445d8b4e168a22dc69b0d2e1a2a22cc861108e181c43e41db912e14f40ed853a88af22943d289450f5111560f081dd0a71114612c83fb0cda18a4346437d84e60df21cdcc9f068e32821bec375067e0df41cd444f8d1224ec343444d99ea09f467b444b89fe2292224c5e5126217aa223c6af0fa21a2a222c8ff0521110e44f814b030111060e3853a887f22742d1892f0b3510f63ea87dd11460b641b4443b8d5a1abc45a44258ca62292211caff02e22c02210c6a112761a7a20ac7d50fba1054451441f912e14e434581e107f5107631d882b0ec5106e0c2889e8797) (ReplayFast.packedGroup 6 0xbb617782ed048d141628288a4804f009c08f80228ed3127426147678e5622823b2c1f703f2091a3b1c74f0ea2093a3b0c55d11351d7e3a7875d8c96189a3adcc330eb3305c5fc8c0286cb22941a083d306750ca62ea86f716161abc1558b1f065217043818af706ca2ed435a8715161a173c5ef86cd09162c8c5f98c0506a61af45db8bcb17c22fd4603872d183a1cf4618873f18861d0c1cf86eb18ee11346428333192e0c94653846b0b7a1bb2374cc7f19291b9e63f8c90873b31cc627839c8dc730a461d46d997fe3062368cbff18251b365ec8bee855b0ab45e146b5975e2f0a2e7cbaf17910d962e783648b83173c2e046af960a2c6a34ecb0516411a6e2558aee8bab2b6457745b995b22bd21b1c363158d16ce5468aa285170a2c54e4397951a2a721aac31b0dd230aa18dc31b0dce305218dc31b0dc6300218dc31b0db22fc218dc31b0da22f6a18dc2ad0d9a2f12156c2ad06360d541cb8b72855b0ab45d8431b8aaa0c6c35a8b328aab13743578b1c89bb133434e8b06899b12ac34d8af0895712ac2ea8ada89570d8c2dc8ac886c70d341b18ab2869b0a2c1a68a9e85170c9c1458a8e882b1054453449781c602f4266448784d61d442ba84aa84ff17ec13f87290fb620dc43943f390d61fa21cac86b090d0c4e4338554840b0e5410241b587e606d214fc29f143a0c4c2d98a34864f0a7c19384dd143d0f1624b83c48ddf125c37746eb8dd61bba3a9cc9d19591d3664d8cac8e8b32746554743993632aa3a0cc7919151cfe63c8c888e7b311c27b4731984230da397cc1f186d1cb66108c348e4b307c61a472397ee303238acbcf17c91c4e5e88be48e1f2f445f3470387322eea35fc6bf17750aae59382aa8dff2ca415546b796521ada37ecafd16211bde57d8b108deb2bf458946f3959e2b92005c00b157d0e160058abc853f0e1414f89f8870b27d4506432599fe0c921b0ccfd06490cce67f8d02862b33f4681408d811a2a9a005c08d00162aa2157c315152102363798333070a0d8404682af14b51bce18a8a948de30c5454943259a020c92226ccf308990f1667183c48ddf33841e2462599be1892376ccdd0c49125e65c84968dd732dc24b45a3996a168a2deccb30b451496658852489ef315427b439f98a60e7a244cc51091216f462e4489891231a2374cc110dcf2ff4371cbed0db32f5c368cbc10d9b0ab45d6439996fa0e6235fcb7f07310e0e5bd83828d7b2de41c1436596ee0d922e2cb7506c917065b88354855b0e5c2e085c516de0ab45c245c58b8a2e4a2e0c5c117410aae59e82aa8d6f2cfc155435396720d4a194cb370651183e59a83288b9f2cc418d43978d6a0e5c2e78b2f0c1e2d122e7c5cf16a51ad658c86af96061a76576869b95ae175656285b9955e0d8e54d834d85162a2a193ca3306250a2e2d9828b06c60d3452a8a31064d0a2e1458a7e8b67286c26ec9f514110b564c482d48743261c16a432587420c942dc8d0c864b0c9468a43a1874213742dc8d0a89bb0c946894497892e333426e8cc2892f125c66b45a38b46332c26e8cc08b47125c66a45258a4a332426e8cbe8a4b125c66944f789ee16f463044f7891231b21cfc39f0b7a317a1cfc48918d50e761ce85bd18b50e762448c6687330e641ce82ad17190e762e28b9a873317045d4438387060e641568b8a873317145cc43838b822e9a1b2c36507060ab45c443838b8a2e5a1b2c5c117490d561aa8365055a2e1a1b2c5c517290d562e08ba285570aac1aa860f16990d562e78b5a86a70e7c1a9860f16950d4e2e78b5886530e74194860f16910ca62e78b5686370e6418d860f168d0c6e2e78b54862b0c541c1808d14b20d5218ac28b15050c4e189836506a60ca452b431385162a0216ac31b0b66149418a82d506261752175c4f711350b7e17588a505be1d344514581998a0e2466342c98e7a0b2444a457f8b4a16a42d585a704b216542d144a18ede1dc42bf869f0262160217cc2610942127c123889503ee0be2078c26b023203fc07846099846309428e860888cb2284415861688c3098c23284608a27088415d831685870a54161851280a3098c042806900a1162e0518147033e048c0c544a584d6129222cc26300da0142004c00908b106ce0d081b2859f001416743f187e222a2166c2cd114d099e13288ef04cd061e44f818311c2061a2c4c89b0b16245c2c443b9877222a20e4c1c9112d1126224889e8c370ee445443b3876622a21ddc3bb11510cc619888a48b43168444e459d8b3a22722c3c587113516162c2889a8b3f167c44e459b8b362272003c0070c35150e2a188968c4f0004313427384e61fca34cc76511451a5e3d288a48d2b09f442e466b800a19aa349c7a311491a163d588a4817302e444945e78bce227a2f1c5e3113d126e136849a8d071bc4450467d8dda22820e0c001038112160388891090919ee37788a088a7000c229427184e21d1218cc319114519de13580f08cd3098c02840b5816a224a05bc0b71125008e1308022826704cc44c43218642228a18ec31d11450cee19d88a486730ce44524337866e229208ac26f02290dbe1b788a686d30da4453436d86da229a1b5c36b114d137e13584de82cf059c44e416582ca22720b4c16911390dc61b888a68ccf1da4451453f8a7e225a29cc539112d15062a088968a77))) (q (ReplayFast.packedGroup 6 0x179a3c0c8a1054a229c46d8780917322e434848db8d62236a30fc8a111461f54279863b0c3e10743448467085a1d8a0ddc3db077906de0dd81b711f521fe1ba88b28387227c0ce887e836f06dc0e1843e923f32643a9887511fb329c654839b191a324a443cc850a0a31dc129839f181e221a351c3fb0d461aa421a87cb11fa2292488c9091141042608383e90f3622940ec8108837706ec0ca843e921f2aac0a28aac921b229407e83450831242e54c83969213226c2d4846911f5240e44d85f90b4a162247ec1d910e6141247dc89b0b0a247c2c344cf913a0fec2c784ce91f311ec2cc429f940e0a7a185c30b067123d621a8392816b0af405a48ed9136000c12c85a911da16121d0c8b111350b561d082bd05a900be44d88ad0b4e13b40178585082202e2479cbb3178d151e555854715590cfe45284db1812306c19f48ad9136169c27688ad0b0923c664f87cf194123b620880b9005e02d2475cc2304f6309246cc89b112e064407284ed03c21502462cc81192504264398108916f0c541b0488395aa2b720dec1bd116d21f623387629053068c20d45099846142461241bd838a06f433d433f8e621d6c39e833e904b167c0e885988e23226c27685f90af5095e0ea8330834f18b431340c1913a07b444f8097109e229c06088a71106226a060c29505220b2415d825704a607dc0fc8895051a069c3db84811136041c2cf85a904b221f432283890e0a0cc438887e10fbe1e1c3308825113a20a406088b49107228444f8097105e231444c811b11b10cfe39f8c43119a220c642416f914a059419c834105e60cfc0b788b291c7051c0a482468f031e0444c48e181ba114a46fc8db112d237635189370d49236e21787dd10d5236644e889f0f6e22540d1841b119f226c2d380e4919b2294647839b0e86325c65388749197312c3b38c4c91932dac31e8b6c90e70d0443948c58ece0f2a461c63b0ed9230657f85bf160122fe0c7818d1165138627084de8f6f213c24081a703a2167a0f6c89f012e22a43db88bf1152227c04b88c1056e07b2460c89f115205540a987b701de03cc1fd88a70eca180444888a510ba226245fc3b3117e0adc14781f1114d22fe1ec88a507ae0f3c44f809708aa0a9414881e9114d115607780f3113e025c1fd8891052a0a741538767112e10bc34587dd1132229c44f81870236063422a836e91230b2415d8401086a225243cc7310eb61cf4621873f073e21e2445c5a51115216e44888a48f6f227c04b87b7056e0a3c0f888a68f6f227c04b87b7054a0a440f488a68f6f226c45487b707660f7444e83d9114a21541eb83cf076a227c04b881f0bce229c44b885b0bce22644508767054e0a7444f8097114e225c0c3811b032206343d688b307da0dfc3ee862890b70a5416482bb056222543d482590f960e2444c81870236063c0c6862911660dd43ee88a30c6a1ed442d48bd8c661a4410884c8917709641f686331173244c34747b78f6e226245bc8b70b3d1ede454889f02aa054c04b87b705920a3c3b288a6916f228423481b90cf51ede44f88a91136052c0aa8153012e229c08d8765106612641b48601052221741c4838b06fe020c15d82b1114a22cc44a88a1079e1ea41dd87cb103e0efc45187d70c7613c43db865c8bcf22742d385e6916313cc44b48af882202d2456c4110169039644d81910af613b444b40e1945e28b407080e504a922ae26f824e9123075428241df83be15ea1c7c38f0691223e12c83c90c8a1c12446c289112d222e2d588b49113306c618405380a619a2443cc1b110b30c46214831914e07c44184883873e31da440c89f034621fe08d8180826f04dc08b843e90fb0fec12c86450d5121ee31a868c827714ec09d854090f31d0c63b8875190a21de64b8ca690eb1bac2de844d0dda0c54235836090e70cfc45948718b5209621c0c381114907ce0d288b283db0a3c0f981ed051921be56e8af290db1e04453486b8d1624cc346486788ce130a42ec8a7070e20ea42dc4f30cb921662d4859e90af072c2c44381867e0e0419c48418b5211e42cf483d8a1a077c332448f8c7604fe344813f0d210f2e45083cb079211a424748319062229a41dc8a702361262419c89f031a065c0c2483182360e3424c4821913a0f940828620903f20f4450481d8b0606f42bd47c991461e943e4439388020e4a3d4c7a91139206e45088390c3d20660488095048d17b62f987ef0bd9205e1c4836a90030e241c6869e8ffb050c29c47fb82a2053c3b247f989e21f3c32e47f7913a21343d4858f07f6179e27e85a081d318e432e40e781d2039c459434f869e249c2f3462b8c56190431347f38576022c14c47f1898a22623f7c5230a42093a3f6c42d01891fae08086768727229408283e501a21a9c35181d907260cc23f4c52109491f4e1c4838d0f95117644e84fd08b91f2e12c83fb0c8e1aa23e4c8a30cca199c31a84f104b1083e333820f0a191eee2c783fb0f7313c42c247b38e921d2c12747af8c5e189a3d6c8a108d2161c0e2867a8863046c44b85f3051210c23d5c3790f011ea623a85a90f4f11b4492859e8f4b1ed43db82588f4711c4230479785be0b4417288a3105a17aa0b5c89d02d2233c0b5479383d20254013478186d2238c1b8465185b619423bfc199035622ca3b8c1d503811dae0a8814f048d) (q (ReplayFast.packedGroup 6 0xa8454482af011a002c37986f70556030403d81e90c162eac5df82d503da27c415d8a17053e16cc55d8acd15c22bdc5868b2306a61afc38a88a1119e064445380c103d2182c5d58bbf17d6232430e85090d7a09645db8bcb17c22fd43918899114e07a406088cf032218741fd81790c521f74435842d01ca0ac415c8375117e0f4c087818f031a21cc15d88950592232c61c86a3008e14141298c0f0e4a1cf45fc8c07119e229c06081910c3a0fec15d889505720ac40c6818f119616046578c6f187218a43ee886b085a03944398375117e0f4c0178c7d0e7e043c44c8cd910e60b2426d8c6f0d46011c44388cc809b2254452804d109a1ea433087cb071218a43ee87c906ea22fc0dac3cf021d06ce4678191012e0a5445087670c3a22ea0bcc3871131043e1df83bc81cb226c0c888a3074216dc43e841c80f707b4450807b105e226a03dc89f0fa607b2014c8a701822efc0f6889f012e30e4014814b11ca051c0a48cd90eca180414882bb05620ae41528a17112e05e403d811b113101ee5698ac31136229c44b82a115120abc04682d513e20a7c2d98abb159a2b8400586f30ece2284417861f1192182c4658bf9175613942c08caf18de2fac58b889f09320da420d838900f60dec0c880b1117e2cb43d68a07145a140c1f6834d0dfa233c07288d909da226455b82ab15d611040e881e7021e160c42e8acb0e062bdc650845708ce22946468add0e2a2c3432781b307fa0e9c25e88a483672bcc2458b23181e2c241a98b1f0d7a183c5db85c517962ecc5f08bc717ea2f745f981b310f100a60f68029113620bc45041b3918631f20bcc0970f020a42060c1f101730adc3004029913a229c0f6889f012e24ac0f881f703f207a4146889b112e00a4358842f0172225c453892b03d200a444f88a111b600b4314811b113102e64528891109a0a54330862311421d9c43588db088e1f6c05b80ef114e227c04b836f071202e401d843500ae02ac058841a8173228444e840111ba1a9411a878d10c616842cc88690b5616941ca88b5042e1cd433d8467090902de08d889880af10d444c81a3112900b61c388988053225c44f88a7125607dc0fc889b03d20a340f8889d03da025c02b88a7113e00a408d88988053229c1c2889f00520644596889d119e06340c781ed114e24ac0f881e903f207dc1468897050a025c14a8a8905720ac416480c1181e160465789f1162e0dbc3ee802d06ea22fc48883d305720ac443982bb142e225444d82a1113a18545698bab18720fec12c8005005e31f450388990592232c66c860b177e2ba444e8ac317d61a8c02382d5053e1bc404685b315762b345708af7161a002c37986f716461adc1a986bf0e2a31bc450890d1192038435e834d176e2adc5e58acb17c22b745fa8af30e460cfc5848bf3163e2f743078bc70b8a2eca016c8cf02f2226c0f481f1114615f41d0858f0b52096418f85af041e10b435387630076098c0164057914a21344918661009a0a6c45081bd117501364528923113a213416482bb112a1ea43fb87cb094210dc3c388f9096d011e4268328805f226c2be83110b5a0fbc120827906ca191c167402d825a011c3b24029913e07b4453892b03e207a40fc81f7051a225c1428097052a0aec15c82b10182303c66c8bbf18722fac58b841b009a182c5d5889d113618545748ad315860a8416a89f1142e0a7c378808d151216cc55d8acd15c22bdc586800b0de61bdc59186b716560d4c35f87151196136c4538581195e31bc2a384ed0b4e248c01788ad156a1c4447d857b191e0af40148acb082217ec0168add017206d45798057161206cc58f83870c1e0dbc1c187dd176e2f2c5f08bf50e4602dc1bb8375116621cc13e83d306722284083886b091a168205bc8a318f623c443c8bf317ba2f1c5d985c516d618fc5b6404d870a0aec15c82b10592229c44e809706de1f74026837706ea02dc48488a0816f07a40fc81f7051a07c404b83fb036e0af405a80b70066015c3b288b310e6011c1e98339109a0ca43e541b790d62282026c8951136227445184f308ca09b407b85a908ea1ea40db88ed0b3e11b41f381070099119645181e907f6096431a820f0cba1a343a387cd016a00cc3b2804708310e161c3889886531e24330431f87f621ec12c404d86620ce40e7804d04a906de44a889b113a06dc2d48475007611b40838132850b229c49581f10182225c44f81f703f22b4c44d828d19b207a45df889d03da0a143b388a10c3e242445d88cf09da169c481857b11f62a24233831f114e0e1c44c431f863e046c44c431f9656227c04b841b114e160465781ed06de1f741ba88991586151c15082af011a2ae45668ae1140e17ec1c286f31246323c44e85a704de0e6c45088c917f21d9c153829d0c2a232c3058bab09b62ba416a889f012e27c46378c3917d62c5c0d281a3032e285c4598873053e09f41e983390b66141c0838ab501c20c7c2d08a9915960d8c038884915ba099c21d8af304f21a443458c2508ca18b4216853118fa093c19487ff081522ee1fd88ba8fef1fdc200493197e621e66048c1b10f124be1fd82590c6a1a42491c923113924ae0f687d3113d24963a3866089b733bc26d884d11491f4e44d889d012e180414882c91142225c484878111322274453885d107622943e98923909a) (ReplayFast.packedGroup 6 0x1bd637e86f515fe2c0457b8aeb11d22ba23ddc8a3105a1432345c89b105a2072342c0970132178a0b7c16f113906de44b82610046093c15e81b681cb10d407246778f76226a27bc4f70ced183e27b86848b8b183c2e2408d811a2aea33bc6770d151af633b8c8687331af419f83991779224635e8bb88e231af45db439f988a0e7a2fec8970bfa226a075c0eb0e211eb63d6889a8ff30dd446847f18d861fe22f0c66d0bc1160608c85808adf15bc45445778aee22a23dbc7b711391da615b88908ebf0a243f846cf8d9e1d7a0f5c56308ce1da2013c1eb004d1eae45381e90f55179645283db0bc91ebe1af87ae8313062444f47eb85d21faa2dbc5b711411116222889c8c6f0e2c0d28636869f0d3c44f491f8ac2139c29084de9223158c23884630ed112162428aac8b671bbc2d949018342180c0c24063912a018c066445788ae227247cc82f0c4523de17382e9048d23be2b285ea91db0bc40e048e589ce160a46cc8a90d86212c2b748d19146225c27987d908392336621839e919713ac26f48c989e6226a3fcc82f0aba1fe204cc0991125231e44a80cd118e033a378c6f10d0922f628588a48cf730b4244c67b187e1222277caab09de2ab2456c1e304b112de4518c7b190232643a986a3089a0ca423586ed096e16f2443cc1b110b22141cf487f97a623dc5ea46e38dc60e7240fc8a9076a240430d4503903e226a0cfc895033e0332211c89d15d218541b3caf316110cde4528387066e23bc42c40a5814a1d92193c893140e0c9a19cc503084622ca198c33100ea0ce219ac33506cd0cb606c80db065a0f1a43ec37710fd1836587860d15d22bca0c4c18911a6060228bc2e70ee10d6e44e83e50a2d026e04d87c286b3327c650835906b521ee57f85bf160113d627a88968f8701ac33447af868e0d7445282550f861eba43ccc31194e310c64b839f10eb19dc6424863914a0e1c1984859914a0e1c19c40c9818e234406447eb82321faa07ac89b01ea225c420c5f30b050bae45182eb0cb91fe642788228fef030c05d87dd113d1f8e30185988fbb17cc3f785e28faf15c442688228fa7000c13b82548f9f03d444b889b0be615943dcc82f0b051ebe00182588f1b20b44114787913204cc463813486db0a241b6478183421682012c741004a017412a43ef8c162f7209fc691027e084412c414d87de053444e4741912a035403280cc8e7f036406d88b280ef01dc12a4327853e0c9c10b8a168e7b127c29184370fd909be13782588e231d8c3d743658e220d9448f471191460d9464c8753096e21d21bdc36511960dec5f18bf517ba24c2381c36511991bce1b288748de3232c39e439d86f6232c1ce452586ca1492244c8cb09111bbe15086f08b830cfc2e045c5867e171226ec2a105aa137459046bd867e1af2375c33f0e050abe15082ae811b0a8404642ad85aa0a8419f82ac8d370a8416a869a899b0a8416a84cc86370b5419f82a106350a2e16a82a10515155615082d50aa91afe16a82a109ba2c6a1b1c2a105aa0d8a1a6c2a105aa0d32193c2a105aa0c9a14fc2a105aa0a7a255c2a105aa12ac57a46b780161bca351c3650dd50f161b283c48d270d9437745a386ca168a2dec3650b791a2e1bd87408d0b0dec39f439f91960e7a27bc8cb189213da33dc37b18e919de1bd8c768c7b18f44504103820619da321c24705ee18fe0ea825e82d304140b441259142093c2d7862d0a1d048e0918125048d187e3068ad315b916fe2e185bf04b110963f1849883b3076421245e18c9a069a2dbc67d126619ea2d7c6c90d96093a2c0c387020204b22bbc84d0adf20ac492455f912a022c066454b912e150c490851a89e3229c1c6811f09311046208889a82cb22741f2810502c9136644f8571113e136430189270bc1136e44f811b033a062225bcca71952142c6478c928943327c1428ca0891b0b541508a9906c508061008bc717562eca242caab0a96225a23ac365193223f43a986ef0b7a119622686ed08d60ca222bc59b1252166222ac2c905860a5c0488764888b180c2b788f8888319b4337824e87df157c44d43a783d20e561528385888a0a4a1c1c5f311350b3e318850c80170a8454482cf00150dee4538c6f05be31c2150c8970542226a1b2c581114d0cfe46488a08653341419242cf855e02320c8c1910742160a142c7cf0f9a096213ec895113a11d42bb8599086e101a120c7f9114508d63218626842f28bc06e8a2c808f011c34241ed914618d434882130cb9077645e88a0837b210444e41b789ce14ea0d9c89d08ea21620bcc2b705920fec44887ca816f226c2d387b8814f226c2d384f10af501ee3eb802f86f6228a016c58303ba161a014c89f012e229c014802d03862262016c1ed005a226c41788a0805b229c03d81e9113e00a401780a7114e227c44b81e91142236c016811b113100b6453802d0c51029e45280b7014d00be453889f005e046c44c40a7914e227c04b8897085e03043588891114221ac3ed82950ece111c46d81810c52015c053840108aa09f4072889511022262072c73b05c61cd4030c50108a5014e1798418809b0184029404784161a4a017c8a700f607a444e889f012e00a444b80c103da060c467889b03660b2415d82b10572013458b889f0052025c0c18191165a2ba444e889b0c2a2b4c56188a7112e)))) (q (q (ReplayFast.packedGroup 6 0x308c61288eb04dd0c5e15d80a3062d22de45b8525138b1894235426f8e4209ba4e1c5d50d5d27065ee89a5180515ae415856a910b306c44282d4937f303c57b8883164625fc3888af316121c4c5e58b1f17c20d4c4cf8bb30e460dee5e3837a937b21e437942699806320460b867a80ef2c7c1a9404384d2010c03b44658b7a11922aac5550b81027604e806b018d21de43b86f293770d741af82549373022c1d342238446145a4dbcc05182e23445fc408789fe232a032c065118d009e01a8087004d26d64a1824f086e03124d9c19b057d14ae27685f303b6150421681e10ac61622202c52b080926c62768588935f01bc06449ad8be6226a4d5c837106a22d24cec7ed049d1b36127847d88fa07aa35ac6b50d99265610e802892f31c342db49258c721db23f9c2b1124916d644d88390b6905d657f81751601013e0c0804f03051eb63d6825885430a8418d8c0f0c261b8a190c21d054a1fca18ec321063a140c4ce496d81460c621d7c21d075d16ee2dd88b492c706840c4475d851a0eca318c6310eb9235e0ba82548e070f14312870284ef308c13b8c248fa7308c61288eb0fa614222b5c63b0a1d082e105895e84db09b412c456985760bdc14743d191ae0962092c5690ad60492087c3d1021d0ab615686cc8f83308c13a8c248f7b1ef43e088b492c30fec4b6495f8d4a2454354495d832e106a4a6c8a9077e0f341dd494b85422fe226ac4d50cd51c0e226846b116d1bb64528c8d19262572272c6ed08d50e761df83c111650d9610e80c0864f258c193432989ca0ca21aac4e512f10cfe27286bd06ca1c0c4b042d589ca252c4af42a19296258c4ca894d073a0cfc16a82a106aa30ea155c94b09ca0aaa25bc4e5096d26a6272836488eb139423a437b929613941bd448d932a258c24649a789ca1c0a379c4e50de51b364a586cc89bb258c4ca84dc8e47252c391448b9296122a156c963132a0ab234dc963132a1a6a266c963132a133218dc94b132a258c4a6831a8517258c145455592c626542aa46bf92c6265435f436392c626541b1429f92c60a7a269c99509a512ae4ca896309551ade4ca86b6801726540058acf15cd1136272844c88d7139423549a592962fca4d1c995159926864ca8aca933f252c5fa48d78c8e1f2c48a86a48ae722a41df83cf077510162b9840508750ed645483bb11ce0ed214bc29111ae0a5a438c5a710e1267627a858286330aec24140818632020418e407f914622a41df83bb00fe0c82232c4e50d2611924a9c3e512a5266e27587ba933326544b18a8906c5265e2ea869d8d3a0d4a477c8a9105a23ba332c503062218ec332487f90fe2efa272c4e5132e2294676885519dd1396272889c932f33b41f38cee8c1b2be430641df83ce077a0bac5ad02ea22724cacac1029a2b0a30fc89d15d62bdc30f4993812e0a941484991915208741ee83b791520edc1d9498f90ea325a357c6af0b81263657f817316010d364b188951432085c1a6436b80f60daa4c5c8a705b21eaa4c4c3dd0c41261e193896393e202644f9456795be2bcc4b1414d829a159c44f49858e222f2a4c1c08b0529241e036825e876f241c1db45638ac2158c12749818232047c1f04925853a0a4a137c2770e3a09ba30cc35316122c7a025c04b04a9171630c892486a725342e242ab929a1bd457c82ab161a1bac591871506a6122c388872517961bc45f0874317ea24ac37945c1929a17024bfc94d06a51bfe4a686fe92fb253415542ad929a0ab24bdc8a1105e143a137c26f04a925e664688a50d7a325c1b2875319021bcc63e850b194d25de44f819d030125d605080350045067e037819e92e7041419e497189fe041c4318898808709a4021825e808f229442684ff008d25be0e1889c92db100402b87ca92d722a441786c30cc125a60f8838d09450ca66018c1d0e621bc43a186a3089a0ca423586ed0b7a329c64b8875119a30c43ad89678c26303a441cb0d0c1a185444149659136163c2c4444b87ba0f64225889c8f03106c24a878091a723ac284800305e52126454857110c2212431141bf87f60fb4217886a827f06fc37286e1027d0b7e16f88a68b7f16fc44d44db913e136c46981c28a9f2aac2a78aac9183230444d496396162b4c2ea496198f63202456c13b115a15024afc94d191a22942dc8b09163e17145d98bc717ba2fcc6018c17185a122435e8c970ea6175435785c10d6a1b3436886e31906324c65485bd078a113445b846b0c4a14944aecca3194a142c63e86e68f5f327c65087c50f5d256e2a189130a8113d627a889a92b3226c233856b0b0517c62f885f71169255e002825892ab041c2434953914a0414431411d913e047422149518ad215ac127451197a614445ea44df89fe137a207c899033a046c207494f80de0aec12f494d965a17f4595408d811a2a64550494b97d608845f447af993e1ebc6504949913620b42c148ab8ec622aa4a3c8a309e6250631d84d78cba250428640e9914620e42d485a70f4a03a412c44d189a2135c12c429985320a9c14e88b2881322941ed84088d33228c34c89350ccd159e2b3889a9287127424f824e927f19c414849318236062a495cc07194e306c64b89299862233443a4495913e125420d4925805a0962490c1a1033a167a474c48911a330b46178613181e1b4237ec097074d) (q (ReplayFast.packedGroup 6 0x47c17b41e5930e0e7a02dc8a9114620ac0f2889a806f02e41c6805b03e2229416882e9114618ec01b438d817207c41c684f10932046417b40b9912607c405c470b905e0f2a2cdc70b0b3514ae295889a946301ec1b84a2b90720792514c21d0182224a0c5c8bf0315251e44d84ed0a8207842c4491d89da21c2099c4ff123d015602a8132882b1f54279841c83cb228c3ea8946806f0e3440c80b903ca0e1410f82f70552057401b8023082a0af422748f99152159441786228983130448e843e89d3228c3ea84e90ea21072394c8a5020a21621b9c11b06e51c1e09e82548cc71ca4331459b8e0e0f24217859a904f22a42b288f88cc7217c413866286c316242a0813b06c11a5634a88b491cb0a2425145618ac2239225bc3cb079212da366c3ad0d99057608f815c858b2a241cf4039912a00e40d482c4944f17fc2f449bb995e16f2496c0fd10b1166e280851a8273166c2ce892d1139045609c811492170f5c4594163913a0f6c082816282d322741ed816889c317cc2b185e286cf2b741b38076873f16cc48583e883af180c0eb432589f61382162c895058a235a165cc0f13661d6c244839f064909c644a811f0232091c32b89ba82bb046412341438a9a14040a1815d059609c2512c5650be628823b4c6b10ed116e65698add0b72226a511c7550bc1188e31189450bd5018e44a80d500c528862f1891d0bd1287e45487470cb12876584885493bf227442989de93c71c444f14a159796285250dc8950346027250acc0f1409284e03887a78f4e2272508c29d05620a52507cadd137d0e261c488a6869b224c503834c941b2f843914a0b8d5e185444d4a0991361a6c30a86ae940b2eac3058bb317c21c8c10949bf977e2ba444e8bab137d280e31d868894032efc30586b4910b2efc305871517962f8439187250de2221214bc2a5052d0c860f4832085670a74159829493ff1d944b6442395ba108a494cc7d11461cb460e892893fb15c433049298de224a24fdc2bb01160a524cfcae9133e22724fcc06b04cd269e42f85f50bd124a649489a68de71d0c60186f3183a21e2199c875182e325c616833293ef050c13943b3829a15941d949f58ce20da2442c94f1109009e01383ea93e71d9440c8458897f11ec25f49f1907225e24d7c69d135e0d4a4f7c89510361a5a137c26f04cd25e623489788f8707dc3e1876493db0fec3e584350801246e4488bca80a30544028446d923611b2438c55710e216222dcc5b90acd27ae0a783f0819f05441f84085912a021406749e98aae21c42c6436183c20f2218ac31506c1211644588450b3d279e211807693cb0a7c1cb49e39796270e5f0894e936f1c2438249a1843a26824d1c3e103611b9e6418c93195216f41e283150dce0d821c8c28d0721039e51780e7145926861ec83b2933f226c569861513851b9e4e28525194632941cd8c7b0dcd23a636c88e8819f01ac0674989983a30c24bfc03105e5245e15d86828dff0764282468380de231a138c59504e1194e32b86528b9f173c3058394896f245c34144658d7a12dc64b839b194e1d4c23242b7856e120a1ccc6ff073125f64be83988dd71bfc375444d92fa1baa18ac44d06291c8e4cf872292d3267c604494f933e301a046c08d13452156592897e87d32adc4d043e787ce229442a83e911391c864a7889c8d831c84450456b8ad6228204ec09d112918c6360863092a7262444e47e992a62292332c07b0cc91d2e4b488a681d7030c07540878e96021a20cc41911491cf6337873c8b03160444c456d8ada1d2c27f87e8936726dc45046bb912a1cfc4d988b28d731aec35c888a93c3225439f855e93bf13fc3f144d1945e28b426880e090af074442b47bd8f7a32823f1c89d09021f8a4eecbf9055526ee03480c68d7f11fc43345c18d7e1702495c9bb193d1eb658a80768d2f08744c1463996121a722b3c7ad0acd16ee1e487a50c72096226ec74317c21bcc4cf892a86a713741a94559913a13fc2ac859c8a3f2bfc580851f0b75078e0f1869690ef1d0c43b470389a616e2324c5bd0a4a1c0a192c8751902325c6498ca7194616f419246398c9218e433549db878e231a4a7c3d9043a22544a781d5057601bc4c4814f02a2195c3298642916f21d44d347ad935e2c22092c89b074a049401687ac8c4b01c4133446b919a122427b833e866712246538c810b7a324c1e28ca3089a22da192c3c50a4a1134312833308d60c92390c4690e4216da4ecc47b03d5275e31986ab0d1d27563d485e704b1274e48c80be937f182c4df43b7915208741db47818f0217f42c349af8c2a2baa268c00509a1016602c845891af26bc44a417395fe2c040b988d6939f22a40a583b6819301bc0d480c888eb233443a847493070aec4c149a58d7a325a043c559010d0fbe1f789a491e32f1c1ca463f8576273a1bdc97d0dd626fa13acc23184a09d413c88b284272efc305837a8417084c105427b964625fa137c27b04dd0eae1ec8247075618fa1abcab513410ca663d8c0f18361cc437888a318061d6c60b88cd18f60ca443a8c9f194223c425b83570fa619ea4e8c225139d241e1128906872b2f744d241e583ca0e52239c47308c1273e035825e937726ec65047c38cae1f0a4decbe10e4a267c3788c070e86306c4de49cd936a22524e5c4d315bd272626985d4938f) (ReplayFast.packedGroup 6 0x25c1918948824700cc3ea8747105a13cc31d876d0f6a1b2436587ef150222b205bc033044207a414888991126024404a8a2b012719443d540339016227c01986fd112500ce4058893006605342ae889d09b62262019c63b0faa202c44f8097006600540fb83850552113c21688991016227c08d80928067202c44f863b0faa13cc01981231132024c130842d0cde295c227886b113a1b5c2c782be812722941c385af04d613a43b284a28067202c31d87d5105a00cc216866f089e21ac36b8899001a295c0e98677113900ce00982211016227c04b863b0faa2294365882d0b5e1d8c27482d1016e079c39586d70522064433883f71132061c0e985b50066024c18f41e7914a16bc27482d11016227c0f3885d1131079e41688a5101616bc365876309d20b4405b87d50ce206fc44c81d3801a295c484889c816f18ec3ea84f30eda003444f81d303ce22642528a5710ba22742bd80b70ce214c436b8a0290170884279882d0aca17cc4058893149a1b2c36487ef0aca202c45284f3105a1f5431d873d083a1db445582d1068e041c19b8898949b22540458983149a0c2415486710faa18ec1fb88b90eda1aac0ef480b8d961b243f785f30aca08843a887631016224c34283a7088210b439e8a03112a1cac4c14a83885a280a540c4f30be620b42b2881c94ff08b42ca4a7d8c2a21ec44e8003131a09524b1c0b512c6115a382c4790e1a1c1253dc7a90bce133c1e8426d8a8e09b434a4a79851a0ef253bc14b0847226c569842294eb05342b281b08097012c07e825494e701ec1c4836e94e307dc10d856691df1d8c4774a6f837a0fea4cbc89b15a622745748615132d29b645282d1070e243444a850705e60f1c535c0310155264e0f4899294bf297c18c4a698ce21312533c7d50f75299652f88a8926b24d43474a6386fe0e2c4594a618d62100215bc1f1056d297e17281f703f20a344d04a5d844215dc4504053914a0b440294429885210cc06241a78882069a3ddc7bb1145295e44f88e309b51fb629187ec8b33041c0828598935f225c3f7853a9217229c1c382e506dd1dee01b889685d3229c17484988eeb260426240098fc20022261ca111125002639d800888e30ae41a443cf879e242a231c46308e2130a359c77b0eea1082303c66908b2227427f86030c0d186e16c82e5114a225c515889a83fb0b240fe84208b37023454482ae84071acc10145498b36225a295c61b1151050e2a4814289bf26bc44d44b78a56225a1b1c4b711410d4e1a9835786c60d5a05ec0bd09bd25d60ae897494830d8c52b4947928e225a438c87111352896338828e8ec31d8445249f1844229024f5ca25113d075e0eb88948d7f1b1435f40cf819e22a24d3c9eb115125e64bc88a09343268445447e5934e227a2d0c9f1114110f61c487e485df0bbc0a78102844b10f4454408f844a0554047804c88db227423685a08977068425d45f78fb617da260c4c111292886510889e94471b24511447d8d8a11f2161c2a90585006600e80190d290086010801f0d29296e452890f0bc922de2d6816c8f731abc5004683914631f445b465b8d0622520e1c89f11c6070a311c8a507ca141a2f5c4e70f7112f645488a70c4617ac45282df097913860ae84c4826b138444f404b826a00ac02545158c4622a2269c2c90e72145414a413d940e224c50b889509a612345558aad0a8e04f4268420991c6196a103c20704121a32096c101048d00ae09a802b025929662b2882d0cc127f644d8565113613cc2f9868a91db23b412349cf915221344fe47d9915208744e747a7913a222c2ab87a68a83150444d402f8fb200ba15ac07b06d1036e44a80db056a0332165cc0f0eb6233464788a518fa21d464b88a30ea60e6c1654a5786ae01da52ac89b0f7317cc3dc492d8e860b2a179c8a504aa0bcc4964a53985e12223c6c5650f191ee63dc889a8f7713cc3dd40b5913a180c22b4025912a227403781a901f60092049c5fd0be602d4049889e83bf20740ef82588d73226c41c89590ec5171644d85870d721712528cadd0c3e2be4441413d827a22622b3c6011125015601d805486af261c3778aa106ae2b7c255856711350b9e17482e71031293e45281d505ce1fa2526c22101160a945204a438b7a290a3dbc89d0c061eda0dcc4110b6d06560ca81b90b6d292e2208630942b2efc4488a14850f225415d8765050e01ac46349af899a26ba032c89501aa0192524caeb0b811ef63de8c9e88ef1ce423b8704948f0b7c16c86608427303c1094975848e1d944ba4461914e0b441c3836e835b06b42304a4597562802521c69309ca0c52487c2e5114d0aa615488928ec30b94431469595562ab444c890f0e0d12ee03884bb018d03ee44e80fb0c410c8e0a689770ec222720a2c1450a350afe44d882d0b09066e191869481bf225417988730062066c06f82be94830aec14a4465991e11944524a3f8132025c2244a3d8a5e14b43444a2b9456228a501c7d5140528ee3f78a248c3722942f283db05fa186a26fc3fd09bd28e627689e88723068c1c8405580aa04b251bc06d02c528d62458724946713144524663835e0d222fbc5f70cc528a640c82908a83119c2da44f18a8e153c12c438d8be613cc2a041f3832e07ca05cc7ef0275016e23489e8806f224c01b80b9071a28a402d874b05ba))) (q (ReplayFast.packedGroup 6 0xef2052c2a908aa224a04ec84b14b1015e33881f103d222641fd840100761de43c1879500ae0b4404e80131142029404e82630ce207c41fd87830802042c07a889511420274131867103e207a41fd87830ef210043cc8939046a10cc44b827d0552224c10f89fa84fb22e4316824f123e226a085c7cb0d5210cc32687a1049e225c48f889a814b227c052811b081e227413e87990fc21f7c49c86ff14e621ac44b810b022e22ec12c8933113619ac170857f0dbe1b843c0427d91320fec200803b13da05e450d423584b218cc33583c90e3a087c15d89f881eb228404e82630ce207c41fd87830ef2100421a89ed086e09643f087df127218cc335889704b21c6c38b81e90ce222ec2f886d30dbe1b842f08561049d027602b82d10ce207c40f483fb113210040fb815d013a10cc08587cb14e621ac450409d8ce207c40f4889903ee057402b82d107f61e0c3bc809d12721bfc539889701ea226c17088a081eb015c04e867103e207a444c81f702ba225c1688a7312721e641fd840100761d942c081a104d61e543c1877904fa1a441fb88930552096433588a1027e1b4c36f82350cc2093c10e86970052225407a82ef08890b860a683fb11b606fc12c89330cd61b4c11a8951134109f602b809d0ce207c40f4889903ee057416883fb080229cc13e8681022e0fb4450427d80ae0b4433881e9113207dc0ae809d07f629cc43588a0813b19c40f881e907f6100444c81f702ba015c3e58117013a01ec230409d90d6228202bc67103e20fec44c8783080200ec0fb81f91146232402b867103e207a41fd87830ef2232434c88a308020274219810b04b21f2c22d86350c8e19ac36f88a0813b19c40f883fb08021e0c464809c80af1d9447b815d0b0209f401d858114e60b8412c8117025e015c44f8897070614e213ec7cb12c2045c097889f112e1f5413e853e8f2b1e543ce86a888b724d422d409d84c607a44518899007619c44de84350ed2225404e8a1b0352227c44e88970faa0fdc2b689a2937b228c12c82e10faa225a464c8a31192225a4d1c62f049d1e0e3c787890d511de63c187790d51266e0ec864d0fd1030e44b80c301761f5421689ae80eb226444e88a5070e01d2263c5fd0be6131a066c895057603322dfc0f90b7d25fe61187191849254e45486c3104d22c601880d288ef0aec10d828e868b2b4c52841ff8e1a11da0eac03b03fe10820d8c89506860d141e382bb01561d044bf41678ed606c2033c38711ee075419e4041913a019c02081668087010c19d478d9336228a167c8a3146222c41674075913222942f2840900ea012a389c7470f191c3e387871310fe2f2a4a4cad314a124a6164821d0f71249e4c383968997120439c84ca91e307dc0fc87ac83a30f1c0e881cf0a09223638887151796122c4de4367913a2bac0a58ad3162a0d9a43dc89f162e29dc03b47b98eca18023d6c28d0f5a1dac21144bf912a250c25f824e8d3b09ec42a8a771629135e1c48676859f135c451419f91461d24167415f912a0aec0cf40d181a222620accc970dcd03460458a17053e1bbc046800b012e2c5404888a507ca0b441c38a4f020a03441c0885902ba20645df8ad315c21bd444b8caf0c520de41bb830306022a245d587eb05de0e7c305844d19b2294456e871504f62a640ac8a990b36002c5698ae10dea022c50b829f058a294404b8b1504f60e6445282d1113203445df8a4f103204641c3889f0132226c31483790c161c5408283e510b20c041778cd915120e5c3f5830318fa2eac6578add02ea23ac1cd8c8f18721ee4575815f0d3a074c60789dc82b30e5c029802b02be06640d5815915d609d457f8c390f73182c5df8bab0e222f2c5f0872315e62c2403b8bb3178e0e544b48929027a30142ea87b8875f22a43b583ae90b72bdc5864045977e182c478404180820114132426d8a9e09b2321c7ef11550d6e1ad86428387070c4544169875e22a20b1c43514c1012e44e8105005605a40b180410095209609886a890172274301848110491f8e44d85650af51ed64d188a889bf2b4c26f47b1931a1342308c98d0c2221ea37fc38906dd1a7601d85808b7322742b887e286a7025c4494005891a2b4c2ea8987073e16e444d869d06a605d443d80050d2915862b0889a88cb1dc417f885a86a31f5432e434b913617cc2a0432d919a122427b846483a30cb41a583510e7d072e0e581d08cef223424c41d183a215ea2fdc6a708021bfa2fcca371139095e12b88a48a8b041c19b453189e626ba252c89d01fe254a237c10701fe091c13187ef049e0ff420543f580ee2c240ba8a7c861328ec44f42bf85a218a213ec9270a71079e338838483af0b2414a41d3912a1ce40eb41c587b20fd20e1c3d908dd0646453811b0e9500ce01988a68247040420c40b781460c22019c8930faa00cc3a3882d09e618ec3b680b705521b2415281910a8a113c216842f12a21e940e282be816f00cc3a3822109e620b405b87d50c761db43d881230bfa17cc2fd85f9113e224c04b8983070a0a5433881f903ee0b241fb87a503a6227c04b86c90d961c9c22f88990236070c191841b034209f20e9c44f085a14c42d780871132070c44e4123806602dc3ea8747105a13cc31d876d0322048c44c41918c761f5423486d70f4a10bc2274123824613cc449889f0236) (q (ReplayFast.packedGroup 6 0x1b24220842d018a224c00b8898818b227c3f789b5112a224c04582bb0642043450188a3113e1fbc453889b033217cc45285e907b206843a08a6d113102a62668402802f088445385af0d96110406280a91422186c0888897085a09844038811102a1b2408d8017031a063c44d80331146032c0fb828d036a298c1b787f910fa07cc1e784708197229c08d8a110dfa1804039886d10760e1415c887d071207f415481b503b21a240aa81530691005e453811b0dfa044408980a9085a110413080cb002a005c53881f713fe0be416484c500e621b441d8895092a061440088a511b6226c0d0820713a9032e1468391139a061a062c897085a229c1308807102a24f436586c90442226408d88930dfa025c0628097114e046c3f7811d113a226c48480cb0bfa14cc0c3841b10d605540a981a107f61d942f38a328197032c36b86dd09c5032e44d85870b06163c297886a818b031401d8437112a0aec4c1896d019607dc058839089c722e451e896481ff224c07f88a68333227c0cc87dc87df2efc5e383ee898f31f439686f1110e1a0a252c95b112d124616488c683771fec0dd4483935a13d43e787e3113615e42c4440d884a057444c4403941629221f5c89b112e17cc276858903c2150a193c1e907d5088e2ff87a6804b224c01280ff114d06664498025114e03fe10e80c0804b229c07f8895004a250c51188a0804b00942908896804b03fc44a8099043a130c50b829f058a2a6444c849d093e0ff40128327033205ac44d419981fe22544a18a23114105ae449826b09fe22744508575043a22540cc826b09fe2274450861b142e0a7c377808d15c6187c575844b09f6071c2ba8107043a22540b582b91126228441783a70c362fe45d58a17053e1bbc046800b15c61bd4375857501da30e444a815102ae1fec34e8b1515a60e143888add05520a9c2018caf10da01ec3fc841d112e2a2419c8a5513d617cc1cb8469101e26bc09d813d04b20f2c33a8509181e132410a876d18fa2214534811f02ba088c17f806682d70ef40b587650c0e1044132889682d70ae4450861b0aea05ac43641998c021ee43fd86070822099444b416b905e227403d87f9083a225c1ce85f3033215ec0b8816a8807228430d85750ed221b403d8897081a29521a4c63d11d90c9e07f8895064e250c51188a0864f03fc44d8895093a127c1fe840b112d03fe07f88a6846b06bc1eb834883730aa414a419387f622e207fc0ff114105b6531887d06dd043e1c58348821b1cac34b889281ff225c08682bb0132224c5fc82b7063207a43058bbf175603fc087857103260c9c1628423093a286410b8899140e2a644cc899717662f1c1ca8c031136119c41786970552206c63e88a300ca098c0fc82f1043a0acc0fb86711872185448487af037208d42018c81140223a2086c10f1136185441780ff0ae2026461c82b70632087415d81f9177e19c40f481f7052a2eac154860b02da224c24f810d1132085c159861b143201945038bf9053e0b142118897140628ac4848c7d0f5e06e454c8999046a265c6408bb309122f1c1ca8c0308062804237c6d911a1100e5698ae91512155211accaf0c162efc569829f0dde02345708217058a294421188550e222f2c5f0894f15d21adc37b86eb0e2a122c15d821d1332265c5d98bc7072a300c60e87310de22a242aa8a010db230cc46688750e8a326465385bd078a0c544e285251946324c3748c8d05420f6458a811b14f218dc1c88129077e0dd445f41b98a8e153c45d416d821e226c51183fd049e04cc44b40ff913606e444d810f01fe1d5c27f891f112d03fe16c809906321fec511821d05760a541ee889b105e01bc0878943112622640d4865b015a1f0c07f84c7112d03fe44d80ff01e205b427a85ad0fc506e65158896821f226444e83dd00de229c04c83190ff6087425287c30c420aec14a81f703f206a44508a231136224c05680cd093e11bc44b40fb8062124202cca23049d0096449884b109a0f9c04c805901f60874012889881f7229c02c8895109a22741d8814f02a20aec3dc405983720164290889680b306e440487f5128a03ec453809900f60874426889d10121fd41358899112e1f5445182d910da226c3fd87650be6139c02c40fb880606e444c826b01da229c04c821d14221274426889d100620241f382d9113608d407d810f077a228415c83c109060dd43bf8897061222fc498448390da1d9422c841104ca225a201c89b1146232c275877d0ccd09962f5889a846b213444e889b1006052c18488968373250c51188a081f7026407d82b7114d03ee04c884b043a120c33888a1100e20243fa8847107e0f9c511894304d6229c3dc806d120e1164132889b03b210440dc86c10e3203ec44d83fb09c608d207dc95f0fbe100c44b4041913a01bc0d480fb00820f1c4588254804b225415d80248a7f046c44c4075913206740a5811b00e9126e45486c3109e08920cfc8a31072067a0e2c21d0389116e3ae88a8888b10444bd889a881f1abc2e088c10f6107ee3a4863103f617821d7c8250d3d0e0e23485a90e1a126a170c48112c50afe44e85570c061ea213ec8a9043a0eea095c3e707b21982094c387057d031e0958129018d08d644d85850b0617d420241f19152157401985768217005c007801311520bc41d740f585ca) (ReplayFast.packedGroup 6 0x227430189228a871a544e5453f900620245104533944622820c0c1a10c060602237c46f114114c601b88968a27227c044882889ff0e1c4b944fb8c5e1b3a271c121113105e62208178852f07a414b44df981e26ca266c9c30846130e43f8bc6891b064444c447b91520f743ec446b8db230cc468846a88f321f41b84465914e1d9426243e9912a035c53542d585aa0fa454c892685270b24149407795a601dc44d4457953227921dcc1d90d4d01de30c80770c2a2bac4e443ab928e20741c6c2590f4a249219aca8903250cae35782e995120be212fc1a900de022c0694211913a226c5698615141d06163ea88c282f720ac00b87d68147228441c867c814321b442e807b030a227a038c8a70e8e01c40508a65113d02863a4889b04221d1c454821d01460b7c4d0814d07b205ec050889684231ecc0bec8970faa11e2038c0710f66084444f8335113501c63a388a900e222741ed8211113e028c16f817d02f6087444b80a18776226c28184f3108101c63a388a9014601c416f838d0f66098c23f847b112a0f6418c82bb1342087405083ab04be012419582e8871b084444f889b066b225c27985f30185084616f885d1131083610682110d190b3e1c68896816b0d2430f40a388ca1d1c16f83351142028c44a8465114e1d1c45487910f160b7c44d8839016a0b3c3a380a3112a1e443c5889b016a229c16f84c2859f0dc424c8899023e26041da816706220b3a19ac89f114e299429f8498859f0b3c31e877081471d1c45480a30632022c44940a3914e1d1c454846505be07dc0fc848d06de01ec05183db0ed60ee43da40a38e8e22a416f8465091a0dbc03d80a3113e1e3c3c8878b0f12228431d889b0272227445381e903f207dc33884570b52169c2c7833500ae1a441f086570585123645080a3113e229c3c8878b0e8e0b7c44d84c3113a04e444c85a90b4e123402b44c383f207dc454876b02d1123645381e903ee19c43a388a902ba04644c0889704c6029454187b28147229c3a380a28773040c1dc88a109ea0c3c28189408147028c52f88a8865f040419789d1048d11e62168184866b068444c88a70b02046419a803b0b1e1a92232c8a7070e226222fc29d0d7508fe1f383db03f908f6525824e8477218411f823d0476090c22f87128327064c1f48a9913c9112e54482ec82db0c5c1a486f501c605b2221c31706921bd430f816c88472f8c4a7440b97c625a2201cbe30e450fbe5f08968879f224438743c391222f321cfc7110e1d0e5e585885480ef2c2c03b43838b362b821abc59b15c5002e2cd800a811b02345704349811a2b8a18bc08d00150be624685d485db123456f42d5930e16ca14fc9870ddd064e14f85b280cf1f540c94015802a019a025c04b1131069e1ab84de818b0054062416782ce22a2076c0ed034d08d6163823484cb15d4132407580ea2272094c129114d0b1610e8a5c84a3299c45142078132130a0feca591151075623c8382838f0e240ea4199871207f20acc55b0d7d055e07985be827b2c544c386ef011a0b140ab897d04f604f40ac419389e61e9431d88390ed9009e0f48026830f1d1c4e74185912e17cc298413d9532225450c8217133104ce58a859b113a2ba4099898712fa0b1409e40c9857603220c1c5af139d05b613d897c827b04f413d416b853e1bba0accae315be1832071c89d15d2185442d401982ea00642a78610817b155c071852109ce02f20abc00b15c61bd209ecae315ee220a099cae9113a002c37b86f50c2a2b545704113806e225a07fc4af0b3103161768770813f1af40ac404f93a629ea00bc0c5002e025c44940179132031411080ff051e225c45381f903ee0a3400b84e905b20a54089811b030e013c0c0809f034a047411080ff052a0a74449411d914e06d40b640ff8226005c44b811d11320a24221889d15121b0c15d8a17053e0e7c157808d15c62ba457b888300161bd458b827b07322a641cb8caf114e0ae415880c504d603fc5df8c39181e088444d8ad3084600cc30a8add112604f403b88a318fa1bf4419899f11220b645d58a45176a0fbc387860b180a16c44b48c17183a1c8c6198731119a183c09981550eca0a4433b885d17f20a9c1bf827505a904ce45382d91066060c0da818f02d9047615c82b10226031400b889710220884453813302aa226c019840b1126228c083844b023a0b640b541339022225c00b81930442204444b8017018a044c453826b0eca0a4415c82b1020e112c0e3889b0066224c451861b054e06140ab8132830b229444c811b030a21620c9c40b11350616419887282d706d444c8187070222fa099c4ff12de226208ec10709fe226444e819d0785044e06282211126044c4c988a68227044c44b8815002e0884062889304ca1b5c04b83170576289408e41139512225c00b8221102a204440380ff018a1b2c36487ef1126261c1cf889b081600cc45182650dae104404b811d114e186c3388a251422044c0b58133019622620b5c185153205ac44c418580ea2272089c44b02aa1164334889d04a225c2062c017112e203c36586c9113e044c44a80c5063227c428986710552047636586c9112e1fbc40888151136099420585f308d21b7442b819282270c2444d40cb914a0f64453886d098a11940ae40c58116224a00bc8a70b5e225c40a880f0d96))))) (q (q (q (ReplayFast.packedGroup 6 0x10dc21a889d033e27f444b419f907201ec00b89d90ec6067c0008303112e093c4aa8336833f1e3441e819f049d14f654482d4894f255c34a40279126009c01d80c8804f224c07a8895113a009c04588970be613cc3ea88a1113a18ec02440e980e215b411e4049829a087415d810d144a259434840278116229c0138049094e228407488a489bb1c5c33544bb99b6303c19f8489185a1d62207c445097602fa1dec34912921a721d9c48b07861cb437886f285e30d1c19b419f8c560962074c89709e617cc45381e900761e4c4c582a51072155c2b680e9054a1a5a074c895086a10dc30183850132024421882f1056a067c074824f08ce1632098ca07124e224c4e4840e822f04bc08b854a81eb229c01d813101ea10d4064889281eb04c4450863b107203d445288970be613cc51589910e8e14f40334131914218ec07a88a5112622742ab83bd0262045c21a8895021a0b14045832105760eca1dec89d0aae228441c80f5114a225c2f984f301860d2c484838c87672894347438d8f66019a120c0170a661374127417b8b460f140bd8314841f17cc3ea84f3041d001e2f785ff0b4a001a07ac8a7070e0b9445088970be61f5427983cd0186090444b84f30be6030c3ea83cd114e228401b863b10720b941c388930aae0f6410e89a101ea005c26e87630a1a000418380a71212093c1c68581123d090644e83db020a0ecc1ed87d5114e0b941c38241054616841de858314b50ece390821d13420ecc2c283bd14b627f435c80668b0b005c27987d50c7620e4515865d0a1a13a42f2874f0ec60a144a187a28b0701c403343bd914e0b941838303077a26044854581820e10621cbc63b014e259443883c9072d09061ed883905ca0e1c15185a1048201c43e442418c7620e4204872903b20a1412083c904b215e61fd866a8ae31ae420e456188ce155438489e88aab119c36285b689bb228423389d913dd083e34c820f03bd133607980f9147111d64538475040205342ab856513020fc444e4475914e10c4100446f9152212c4b541138226229a1a8c3a306a10326064889488db18d43b640778e0601da228cc8d114a14443d784dc888b227442985e683c7222c23641cd839a078a112c8a9105e1594361884b11b2089445182df0f55109e54482ec884702d4221827b1119072e0e5881d04b10b86170861514390b864e582e087ab2bcc21143978c8a19aa03ac8a10d8601d2170caeb15e60b841cb42c187aa0b0433140ff923603fa211c619003201da165caeb059622721e1cbb307850f3609781170a710f0e1e184cc85972b4c43782ca877f22a42d788f887471b2c47c435187fa1962179caeb15e6227450e839700320b8656989c8859701dc00c86188403229c172842683a31efc12c41c591520f6417283ba82f72714657852481f718142ff89aa803b007400d8895078e022c07d413f8e8e05ec50f41038a32005c41140ff9386080421140eb983621e452140cb87aa0f34459409f912a0aec46b409b98fa228c23786d9091230cc6408474811f184c6078c1680eb1c2c4504055804a1452029c8ef11510136452838700a500fe45282d30a0d00f61a888a2802717cc39e8561049d00360e888a48003003444988a111360e8c2818533114a0b941ec88990a0e0874000889700260764320899b10c6141444e810105fa157448483011032242c026811b05e6227c001810304b1004e0068bf90ae2182c5df8a9900162b4c1c186f51756281c44c8533114a0e1c1728a8905aa2944375871509162b744938caf121a0f64283889301c22284316801711360e8c10e866d0736323c000862701d62014409880d18fa004c03a811b0c2a118417e830f0bca0cdc3f58ae9020e0c04579808f143a1a544c289c9138618e45d98bc7072a300c60e8731007a026c0868444807b182c5df8bab05aa2b745748af30c2a249c4e4863917662f1c1ca8895142e0b842aa8c0f148a1d6c3078c391259004e452838705ca225c450889b077e0e8c281889f0206004c44f8387112e226c10e890907f622e4086889513d6180c26c84e3040e02640dc846105860ae443e86a701fe0152009c89d1042179444a82fd13d6138c485400d9532002c29988a505ca22641c3890d07b2141c10e85710cda182c5d5839b191e2efc00081c5029a228400b862d1126281c07080cb001a004c0aa803d02a200fc44f8b1511362b4c270889d15d220bc30a83830dee216c61c844d04f61c544c28a0d195e040c44b8a890fa6242416a83fb0f5a22e45d9810d014a2f1c50b839505f20fbc357872d148a301460e8c31119a13dc3a1813f177e192c3208c0f09be09b4244894b013d04fe31380eb0d4e2014406843509b20b2c12c84af136d032e2bc810d112a00040ae862d002e22940e2814d070e0f6410e866d05ca032c18084611136225c0dd8153020201ec46d882f113a227c20c87611212040c2f9834703b209641fd84510c4e19ac406813f144214b452a45798002057445281c5029a087433682e501960c04230889b112e06ec0a9807b11b620bc44e889f1212040c1f644e1912a0aec4ed43018eca1382081c8a505ca0e1c44b889b09da17cc3f185a703c2227425283db0e52138c3af836f03f21fec17e8301020610e22bac07b08c115c64c58898801f003c3b580f08ab70534146876b113e) (q (ReplayFast.packedGroup 6 0x31f427b83550faa20e431d848900ce0fdc6168467099a1422051c8a70aae180c2b680c1014612fa033c7d50f660fdc033421391422c545d5889d0c2a2ba454482af062e1bdc2268a1903260d24071827b073e22542ab8c8d114a225c66d88a91126229c01b8a2b021a2efc3058985141a30e410e808b05760d745128ad315ba279c5d9835f18fa32bc109435f8faa123c54180e886bb225415d808b00ca227464f8ca112561ebc1ae835f07d216a40fe81a114250e565d98044871b22a43fd8990867b2a64504433b858e198a193c3fb12bd0c4645286f104de182c1ca428b8a7a0a2c21383d4821f0f8c087427384e6222a185c5470a9e129a17dcc0f05f50bd618882f507750bee3ad82e718350bc6607872f18362fe41e142e787de130c20542d7912a0f64169832f01be0cf2166ca2b11410ab65758bbf0c162eac18b808d0dea113438a8c0f14a22b74211827b15e6308c6128a150e3a0fd214bc89500de0aec329426f991a303c601875b182e233443a835510ee122464f8ca1185a095e3e2835f0fa503e62f980f301f22472123ca99124d08b65df860b0559061e5df891b030d083e10e822111f107f644a808b09c1069e17d830a8247229416b812282af1b2c4ec412d80d6278208bc5ef144d001600281a6813b2c040ab8afe800b153c0024085804e22a4042889700662282042c0a3004e22a444988a7010a027408b812c83c31f544528185083a0d1c1688728822f229427188970be6045c01d80c9086e0782096c027010a028c4538897023e046445485651126227442781fd0e9e1d44060889505ee022c15d82970f720a3c14d88a104c619c454187628183180c4a18430810b009c05188a709c6225c2f98117115220b4449803b041e224c01388a70146046408f82f709c6225c2f98117115220b401d8085086e03040f0874703fa091c45040c19126009c45380a30232047c17b80c1007622a441684e3112e17cc08b8085153210dc5df8c0f1872281c14f8a8905aa0d24279811b162a32bc2b28cd9113a2ba40b680e30c0604b413d8431147e127425484b1074e1d8c5178a1717560bb43ea860b073e26144f38a0d17662f1c1ca840b18361cc43ad88cd09ee0cfc24488a109be10740c28a4505a20d1c504822d066d083e4528747025a07f444e80c9086e091c45041e187ca225c27985f309c620b42b28a4f02ba098c3b1820f13fa15ec3ea84a505a207843948259068e11b2116c1271555021644a82bb13061ee404288a10c2e01ac06b826e813b22a43a3809c8147224c01388970076028c06488a9086a10dc1168033114108b644980c9114222a44538565045a15bc123c74709e620b42b28a2300ce0614488877d0c8508b6279882d0aca22941f287d50c76067c3dd865d09d20b7c3a7876312861ca42318284833f229423082d106061ca20c3c60b1385028e0138897113a061c01388a9112e028c21b819f006622820cfc89d115220b4096817f1141061e45281f1114105fe453882d0aca276431d876304a204ac168846106060cdc282810703b2121c076824e829f0b3417383a6825b061c45440f58ec6126a051c89d004e22a444b88a709e617cc449882d007622840f880330c761f5406188a5079a0e1c02980a3114a0e1c44a82bb07ce1ffc12882d1121a1184251850706060f1c0fb81f901ea0cda051c1fd05be1d8c051849881eb02140964053914207c445283870c7622a401984f30be620b42b284bd0f2e014c051c1f703f218a41318467048e028c4f48101042a0cdc181803c804f03d4013814d086a10dc03888a5112e2284074c8390be613cc1a5881d071901c607a80e902a2239c453810505ca0e1c0a784e302ba225c2f9825700e21f540bf88a0829f03a407a814f02a211920bfc89709e620e409d814d075503a6453889306ca009c07480f51142229415f8435086e053444b806706961eca074c89d004e03d421b84350c06229c0a6889302fe067c08c84e3023e10c44c0889701321274193822d01d22282116c89709e617cc252814d1142227441c87d509e617cc240838705ca180c1ec896510e216241cb87cd045a0cdc19d859904a62144512857e833f009c44e817f0902245430188a701ea0534262819f057e117402b419f914203d40a68027113a10d445384c505e205fc30982010c76323c14f86150a7a0ef41a48949062e2ba437b839911e20f3c485867105ca30e465783d9033e336c13e84af062231ea257cbbf17562ecc5e3860b072a0ecc5fc42f19072152c44e417f913a1854503829f004e14f41a480f512920c5c57486f7077a0e6421a8bbf0c0632bc453814d112614fc0bf84e308622c5444b8099093a12bc25484b1074e28bc50b84271756279c305839f130a2ecc50682f1057e01c403388a085e330e444b85f3086e10d4301814d11422efc5e3860b072a102c6078c1b0e621d6c46684f7112e1f54279883905e2251c28484ba8a7f0f6445382e5004e03d448a8435098a242c0fc81f70a7e0afc03887a500ae156c13e8665114114fe10088a7053e009c29e80f5098a227430a83bd0692252418b8ae90dee0e6461c81f703f20a3458a8671121632bc0a688a1191e0f641728435113a20e431d819f19b609f41888c7b0a960842178c7d505ca1d8c29f841d030a1664178454b8942242444b419f85ca) (ReplayFast.packedGroup 6 0x300c0228bb313ce281c17640bb8f22288c44e884d105e17cc2b283fd0fde10b40ed886b0b1e0fec0ca859c814b28640b581930692227430a8ae9062e1bdc5d5844d114e00dc1a68042809301c445382d1112a224c008808b057601944dc8897006e20bc1c3889d0aca0f6410e823500020c6434b810d142228940fb81f9054e037c00680bd004a0cbc16b81cf009204840ae826301f2242412784291175012601b80010be60e1c09485750f0e236c0248017105e02ec2338124801b0a9c44a890d024600341434049849e1fbc21681450e0e146a001c895114e224c4dc8897114e00dc5df8b15143205ac44e8a99066a0d24071827b17562614099839f0c1628344498895042e0044038861515d21594607808b05760194024813f0066323c3cb8caf140e109c4f38bb305e2011417d82e7014a225c02487d509e6225415d88930116004441785f3113a08740868a2500062a0c247841d03da1d8c23389e8814b336441383e718720cb45fc89b30652291428386af15121a5434d4049912a0aec449808b00ca225c4538037177e2c5450c816b113a2a6419a834901c609ec5d5898502660e7c3058a0d002217dc2f980710c2a1594451839b0006336461c8bf9138632bc54489e50086213405e83510cb20e8c10784410a461fdc21681110f121e443c787730372045c2f484470d4a1814356858f087604e40cd871f0c49010e63e8c0f191e131c4df82770a85000e03888a705a2225415d88930116019444b8011105e17cc1c3889d0aca0f6410e810d144a01244868a6d0086068400185e9051215d407c890907d9028e5558aad090a09b429485510b2a275a021c255039e010a038c011113a229403888971142016605e81570e7a0162038c893114e22544dc88a500e2225c51588a080e32eac44e861515d228640b583170dee224c44a8217002222946468565162a30e4657835d1142044c5df860b00e20b1410e8c7d19b2028a038c8a5113a224c44a80111142225c03881f118fa3364089860b177e15941ae8caf18722eac30a8ae9143205ac18b86f7042e323458a80a3940e14f41a4842706f501c6449889500220aec300867101160a6c44e88a5112e02f45fc8b150c2a2ba450c816b062e1bdc5d5844d1142044c3058bbf0e2a122c2b2835d1872085c6468c0f066a0d24071827b130a270c60d872f140e109c4f38bb3008a0bec46684f70e8601c44d98a450d5e2b4c08a407189121af464b8ca702f6328c6498c8118fa2a0c12040498aca213441781030eaa17cc0128017069e1fdc09a83fd08ce219c23984cd0b2206fc297858c8023228444b88a7009222a4051821d134e033c03888a71152028c024821d019e269c0e2810507b20e341808011002a0c1428b40719456293c1804049914e22a4449804900e2012444e80a31152224c4538603074e026423a407186422252024c8a9043a228458a8bab113a185457488a901460f6445382e515a61adc37b844d038a140c0e18557112e17cc66d8893006e03e430e8049112e229c01b8bbf162a2eac44e861515d222a405183d905ca2b4c35b86f7089a03e40e285030be6155c30e85110e2a0fec1c38cdb1126303c5fc848b02c2180c61c8175142e05ac04680e304f626144e18c1b0e5e32bc544819315ba279c5d9804505f6300c4668c17040631f417a830702b601c41b8836f0ce2046405285fa84072ba460786f110ea26a46408489136630b452288eb04ee1abc34a8457139101264518c7b145613cc3ea863b00e2323c2bd8903007a16ac14f808d040632bc61c820501160122102ca17040a19c43af813b151212840c98210840b18ec3ea83fb037e0fdc12c828504161f1c2fd82390b29080e5df8bab053e0234071827b130a18ec3ea889d0c2a2ba435b86f7089a144438a8c0f112a043429e844f15ba10bc6578c3913ce12845024175914e00dc1fd83d9021a0aec0458601144a07dc0df88bb0aea10d40ae84310c7e12cc1dc4161914e028c0e288a907820b944a68897006e140c2f983d9113a155c30e80f907f60e1c4498895067604340ad89fb01160aec14e8319144a019406f81f7037e22ec45c807b0aea000c31e811902ba0c74143806b0dca1cfc133805d018e0a041be8283040a080a0adc2f50faa0dc433881be8147228444b80a314562292051c0a3114e22a416c87aa822b225410b8a1905d1028e4528897014628ac45040a39152028c1ee8bab191a225c66d8893162a229c60782d915a622845fc86b7006e2efc3058c39043a26441c6827d0ae618041e082bb05720ac450b816b011a1bd42268715195e21b41ba82f505fa0c3c43e8a89067231f464f8193077a285456e8367055603e40b0815b022a1f4a060c1750b861f4c22840a391422a2416a8b151756227430a8ae915120abc18b86f7089a225c45380370c162efc38a8bf90916224c4528213115228ac16c821d195e15cc61c873d19b6303c1a480e304f626144e18c1b0e5e0304338866d10da18041ba837705920aec15c80e7142e028c63e86f104de01145d989e7140e0bb2060cb1515120abc1a480e304f62fe444b88a50426229c44e8037195e30e439e82bf1756185457483170dee113466d80c113ce2b4c56e40c1981e182c5df871509162eac4c289c318361cbc4528a2b0be62ecc0228bc705f6300c18888cd182e))) (q (ReplayFast.packedGroup 6 0x1c60d872f0de22b4c54489e505962ecc02282fb119a21d464b8753140e029452281310042151c00c84d10655029664688a5181e26cc36884891902324c47e85bd078a0c544e2852519461bb464f8ca104ae1b8a051c263013b116420880128083010454481e48083028c45388930006004400e88a5112e016401b804119b22fe45df860b162a2eac005844d0e2a122c61c8aeb145632bc60783570c3e09ec4c2800718361cbc378809c8147229c449800300220074452889700b200dc0208cd9162a2fe461c8a2b195e028c54481e4813b2b4c56e8af30c32263404e400b80161bd456983828147002c5d583570c3e1bd413d86eb00c1010615d808b00de0f7410e8041063101765118a2b105e17cc2b289eb041e0c2424e86cb03d6119c3d1834f097212d42568a55005a0fec200852d0a4e19c422988e50c0209643238198808301743fd8040813b303c57f8b01013a0302038c2af05aa02d2030cbbf17562ecc5e3860b0e2a122c607800705e2306c1884051808a09a2021c06f01ae00c404582bb01a5007644988a7112a26e400888951126022c45388a117f2000c03781a9019a037406d80c90076007461c8897143205ac18b8039177e085c4528b15181e2eac30585f7145632bc01f8cd9066a0d2437a844d0e2a122c0218c7d006607c411d8a0715d602d4024827b0e4a001c60d8c31119a13dc1aa8489185a305c601804517662a6414540439432224c00888a5112e2254001806f0352022c06680dd114e0aec4508039066a036c515803f19b20074032892b195e17dc3058bab17f2032401d8c39177e05ac6468b15181e010c02880031126225c44a806f003a032401d81a90116033406e88a7114200442fb804310c2012406d88a5145600fc66c860b17562fe461c8c8d162a303c30a889500de007404582bb00ca24ac6578a1902d60c5c01c8bbf066a0d241558ad315b901464308423009314744bf89c7085e1ac40304043914e224c001889500de06a404580cd01b6229401c889705762284515803f19b20074032892b195e182c61c8bbf143205ac10b8c8d162a281c09e8715066a012450c816b1126000c44a806f0352022c06688a705762284452820f13f6281c19a834917f200e43058bbf027a1c5424580110aca225c2f98a2301b628ac01f83a30fde17a43b38cd9003a01944958caf0bee30e410b8c8d162a303c1a881170c0a10b433784470c12109c021404995d602d413d8a1515320a2a021c7250c1a1bc413d8743000e03aa01fc08b0576228406c81a90d2e087418c861b021e0a9c05687fb03ee01440ae811c8007000c450400797562efc30589e28007225c2f988a700e20e1c44e80111126000c3018007074e053c0908a3e800f004444e800302ae225c453882f00e2159402c873d000e13cc01987d50ec605fc0c2841d025604841a382d1066e141408381d901da22aa003c0430006225c45380370e7a004444e8059000e055c41780710aca20341728017007e13cc3ea817f030a1074090834700021514455403f80221594001889d0c06001c40181b3112e17cc10e88a700e20b941ec880d00b2323c01b873d0c162eac42f8861187232bc0ab8bbf070e18545748893162a303c4518c7d07360004486803f1512093c07082af09ce247c54c8317140e041c27c89710dee14f420c84cf0fa605d40ec844d06920d1c50b871501c60bb413d89e7130a2b4c2c48bb3141a0ba42d580450e4a1abc17d86f1148a23343a189b310ea122464b86e7129613bc024826c808733644538011113a000c44b8059006e01c4451839b187232bc58a8bf90c162efc5d5889d0c2a2ba454482af062e1bdc22687150916303c16a834901c609ec4c289c3098e23ac1238042809318cc26e40078022227444b8003187232bc0ab88a7006e2efc41780710c2a2ba42b28893162a13644f583091532026424f82890d92002c14f83a70f2e015437b8bab191e14f4305866d02fe0d244518c7d073600045448cd91092209c493837b07ce210c4e585070145000e4538893112a004400189b9112e001c58a8a19042e218442f8c3917f2281c19a804919b222740f88c0f113a1854574816b062e1bdc5d5844d114e00dc5df860b0e2a122c1a480e304f626144e18c1b0e5e32bc54482ed13ce2ecc02282fb1806233460b846b09ee0cfc5228489185a14744bf84ef067901260088003000e18ec44b880d00920942003c893112a00440018bf9162a227430a8ae9143205ac18b86f7114e26e45d5844d112e00dc5df860b0e2a122c04582bb00ca32bc61c885f10c201c460788a318fa0e6c54481930692038c13d89851386306c39786f10092336405280bd144602ec08c811f05ee1ee4147829b1306098c0358671050e093c06380d701ba10b4555834d088e272c4f38bb3008a0bec60188cd182e21d44d48c81091230b428e897f138e182428080068177225c453803700e20e1c45180110006128c3388893112a26e409488db0aea012463e808b057632bc61c885f10c2085c50c882f0be622742b28b15181e02f405d82210b5e0a6c216868910d61b742e240bb913a213466c8bf90c2a2ba40b583170dee2eac2268bbf0c161c542458a8903260d24071827b130a270c60d872f0de220bc2f985650cc202ec23384cd0a1230c44668875135232042448c2d182e) (q (ReplayFast.packedGroup 6 0x24241fd81bf10d60aa4393842d13e2093c424866108ce25643c4877311f614d4139404b913a225c44988a7000600544518353074e016444a8bf9006e2ba430a8a1902d60c5c37b8bab1512064c1a483450dd631f461c8001042e32bc66c8a0705da2bcc50e80610c722b4c17c4049914a0e1c4868caf15122ba444e8615055e0c5c37b88a7006e000c1a983a70c162eac5df8c39181e2fe456980f9011a1f4c16a80e315ba1bac5798715143a122c00384c68033228c08d88a5070e0d4c44a81a3057606c4032812314da0f4c1ef812910ba0ddc1ba812d0ec900064538003002a20bc2b288a306a6046c15b821d0002225c44983a714220064453800311460d4c00a889711260e9c10e8a11105e159408d8059112a25b44fd810d0ce207dc0fc80f912120a9c45d828d0722236c0da818d14c60dba00cc8a507b229a42ba80f9121206fc1fd82a9021a21ac1c28295112a0af40fb81f90572055c1468a7900260f04457818d02390056451801d1142228c44988a700060d4c454821d142215cc08d80190006229c451889d1126225c07c8011112a22a41a983a7043a155c08d815302aa1d941c280730ece0054452804915d2000c45388a315a622744498011142e2a240c98add15e61854454816b077a0d4c0a981550eca0e14153821d0f720ae42b9837501ce0e9c5fc83650d6e1bdc5d5808d01c61bac61c8cdb18fa32bc0308639140e0be2024c2bf13ea06fa00cc3b7103e0f5c1e080190166047200ec47b000500660f9818a802b22a453481c5037e140c4844011914e000c1a988a9043a284408d896d13f607dc0fc82a70722116c146818d07ae0472001c8a1112e000c453801500320f94008882f003a0b7c16888a309e6078200ec011112e007427980150006229c00c83e5105e17cc06186b903c1007600a800300320414453838707ca0cc43948a89112e00dc5278b15114632bc3d58c390096046408f8051114e000c00a8a4f009605744518893023e046417b889700320f9439480d1003a00dc3d58c39195e04141c3833115122c5402482631126005400188a701a2225c01b8011105e1fec000809c80933364024405190da0bf40248cd90ed610e2024c2af17f20b54024404b912e229c01b8003003200541f2872911461eac61c8caf020a0e1c1988a89055e2c5409484a305fa0b540258cd900922fe2025c21d03750126569808d14a209ec003860b177e2eac18b86f5089a1c5424588a3073631f46478c0f055a131c07c88d2808706ac238401d912a06a40d84015802a225c27985f300221d1c41680190aca030c4508a23030a1e142438541049d0056450801100aa006445388a310be218444b85f318fa0e1c2b2882f006e288c021873d002a12742ec894307fa139c48f87990f42007400880490aca20bc44b88a700aa006445182d118fa218442f8a2300861cf400a849d07fa250c48f879f0cc21e843c284e70bb217cc1c3804b146204ec0e580130c661aac36a866a803b128c2ba86710276257c35581ca802b225c453801100aa006445182d10f5631f4430885f1446010c39e882f0be60e1c2b28015034210c42248129094615d429087ef0ce216bc23387a311b6295401685b704b214b410640158022015461c8c7d181e2fe400c88a711460b443d58897006e182c5df8b1510c2217c511804300b22a2415781e508861c5424583490c3e09ec0038c1b0e5e1bc42f9804919b22bac39e882f000604141f28387112611c400e8119023e0bdc02583710c020ac400a815d04c601b4127816509ce1f8c0b8817708f1007616887ab175632bc00e8105070e04a4251802b0ce205cc46d89c715a630c456e88cd15e621d430c89a91766014200ac01505fe145a025c8a70242046444b80370022015400c88a318fa218442f8a2300861cf441785650ce21d9413183fd049e004c48f832508d21e643d083268093229c00880550032228c168889718fa218442f8a23008601642f9838700061594012821d0092068421884490252128c3f781bb04c60c3c177846480930074168810507ca0e1c0248119023e012c3fd85f90ec9012e1b8804b002a0bfc062404b82ba1dac2fc404989461fec02540438032229c16887ab006e182c5df8a89055e0c5c5d58caf1872000c00e8893162a303c44a8a19019206a4037808b0576010c0c9803b03fa157c06d8bf90692008406e803f0dea012466c844d15a61c545288add091609ec39280070de2306c61888cd10ea26a46408489185a305c601804517660d3403b40559142225c00c88a711460b441c38011112601741bc882f0be6159415281e906da27ac34285e3112a27c402a405d912e229c01b860b177e2c545d588930022000c02e8a1902d60c5c00c88a31512064c1a486f5089a1c5444a806f0352085c657801d18fa303c0fe808b0576157c01080db15a6294456e827b130a283461c803f17f23364503834d000e01dc60d8bb305e201143788c030136291454c80a8803b0b441f281cf068613fa00cc8a1114e224c00c8897074e229404a8091012628aa00cc8a1112e006463e87d509e60044452801d0e7a288c2f985650083150405c80e88033229c44980110006229400e8897006e30e4305805915d62efc5158caf1756323458a8c0f15322fe4005844d0e2a122c0208a17066a0d5c30f827b130a) (ReplayFast.packedGroup 6 0x28ac44b40038016000445388931142000c30d8097105e159445282df0236241416d82dd003a288c44b85f3006a016444e8051102e00842ef85db1286197c10785150ace099448f84e7064a0b2423486d50dba1df43cd84a507f61084335812f0395008600188a711261bf400e811b001622944508897006a016444e8ad30e7a0a7c0468aeb012e20bc00082db05ba288c02887f3070a0a9c251837f07160ce442d861b19b230e42b282df00a608841078a470bba015450b802d08ce093c48f84e7064a1df40c28c7d15120082016c8a71126000416d82dd00162294450889700061bf401a8059113a025c417801d1446046c028838515d6128c1bf838b00a6015450b8ad3053e02343f982a70672216c2f9861b19b230e42b2802d0b6a31f4544802080ab0bdc47f821f0121014e04b88a1105e1bf416d82dd114a288c0288385054e1d9c482881715a61cf414f808d0c36336461c856505be284430082bb0672285c42d805300661b2c2d78c7d0fde0c94544802080a72b4c39e829f011a216c15d8a17114a002445085f70be6288c30d8cd9105e159416f8a4711f217742e9805308ce093c48f84e7064a1df40c28c7d15120082029c83f05760b24092850f086a1ac43b483ff0d6619cc4fb82e280a307e44718092806b229c00082dd05b6000c44980970236225402888950576225c0058001114e2284001861b114a0b7c01a865904c219bc2ef86510fda00ec50d4051913a0a5c0af82f700a100d641780bd0305007600188a702361d2a005c8a50002229c45482d9112e0b32000c01d0002225c27985f300161f5406185711141007600188a7003a299442e401d912e002c4528a2b114100560fb84768023064c50382ec8017000445380030236002c452801107ca067a008c89d0022155c00588a51142224c00183530002229c08d863b002a17742e583a708c2217444b834b00f60c0c33884f300660fdc19b80c310e2041c3b1862b11550056453800311420044000863b0aae20e408d88970be613cc01987d5002a000400888a1010a1f5427985f3114e000c3bd863b0aae002c452889306a6046c1ec8a69074e08741fb89fd01f225941f6846105860c0c2fd4015897a07a433883f70186014a008c8a70006000400588a511520f641c38a65043a0bd41b9400b8002228441c8003002a17742eb85cb001600743a3889709e61f5401a400b800600542ee80011142224c1a988a7113a021c00583a7112e01640f88895048204343378a82801722744508003002a175c2e580011072229c30e88930bba021c1a9863b074e004444b88950696002a01ac13b0755005600a8001114220e400e85650e8e040c44b85f309e60614061877d090e012a00ac003114e0004450889d027e155c41c889306a618ec1d38011112e22542b6834b1212002e39e844100cd00161ba837f06dd000645380030016229400081f910b900064538003114600040028893001622941f28387008604141c08729068222841a987e9149e225c2ef819d002a238c49888bf0562081c110821f043a0bdc125882706b603c42cb84828017229c00188a306a6224c000811b033a001444b85c90bb6177c00a8565004a002c24e849f07fa22844178a2300ba083c47c851900da0efc0098093014624c450887b909ce247c19284690dba1b5415a818d031e0ae409d81cb02121df42bc400b914e000c08d889502be032401a88a1041e0142002c8a700060014452800b03f22172005c8a70006228c0008005114a293c449889707ca1ca41a0810507020e1c02187e9033a00541a988e3126222fc1588a11043e0bdc12588a106b603c445b8482800b229c0018c39114600042468bbf033a00541a98c7d0236303c44983a717562b4c30586b711422fe44178a2300aa225c2f9873d00b232bc5758a89055e023437a80710dd61c54245809511260004453800311460d4c1d3848d002a228402a88971512016408d8071000a17745758a23187231f40a58149028e33643b283850fe621b415a885d09460a9c1ba84b707160ce40108a17057611dc04888e2800b229c00188a306a60004449848d074e00544508bf900aa225c544805915d632bc39e85f3144620bc08d819d15a62eac61c8c7d041e2a64508800b00e21bac02e8931031a063c03680a30f721d9415d82b9070a217450b811d0162064c4f28cd9140e28b456e82f3000a018204ac93100da06340c780930fe621b442e84a306ea32341c5833904ea0d6416a872515ba1bc45798a1d000e306c61888cd10ea21dc66c821d0239024e0fc876505ee028a048c975006a02bc12f402195a61adc157808d0dea2eac3758caf11422fe40c98add15e628740308639140e0be454c84d113ca00844e4406d84d603c427a804a80bb1cf42f98a23105e15940a58149028e23e41d183bf0eca004c3f783fd09ce247c19282b508d21b7436a85190f361df41fd813b0cd6072a02ac0151142229c00183531126000408d889502be032401d8035112e17cc028821b05ee238c13580f10b1613d4058804b03ce1fb2028c2bb051e27ec0fb80b10411012e4178a2312b2093a024ca1d0c2a0bca000c8a1113a228c453800119b2225c4498049002a225c453800311460d4c44e8893074e17dc2f98001105e159408d884d017a01645118895009615d442e867101f2)))) (q (q (ReplayFast.packedGroup 6 0x9ec003872d0de21d0c503844b13ce2ecc0228c03131223344c78ca70b7a0f1418a80910d2e0a7400640ab912e251c48983ea814f1af43a240a590ea1d12051c8751931028660e8c32813b306c397409b862e1bda04cc3170de9025666c86a281273364349409199b21392043ccdb09c9021615482948107235422f404b8096226a009c0131135002e121800a80fb0894000404387c6010a03cc555114101c63ba88a680df0184255406d81f2226a033c0ff030d018616a82ec80bb11f439c86c30aca225c2f9889d0f6e213c3018481099e16e40d9859f0b56223c21a842f0286114c17187d110d607242204003962a000445188a7114a0b443d58a89055e32bc16a8bbf0c162eac18b889d0c2a2ba437b844d0e2a0d245d580e304f6000a02dc909117500c644a80d7006202aa029c89500de188c0fe400d912a229416082d301160aec34b806506320f6415380df001900d644e8853081d000e4528c390006279c5698adc801f003c453402d89161cb200ecbab0729003e000800f1142007416c82d1115222942b288d8803b003c450802d000222a42b288d905be007401a8896805b003c17288a5114228ac44b40278e721082007c027112a007400088970be613cc06188a1107211f401b8739001e1ecc3278185047a247c04287770841003e000847d112e17cc27980c300b622941c3800108fa20e444b85f309e6030c52d800f060e0d1c18181850ec601541da400f914a0e1c20481d90002225c01b87390c7611f441c85f309e6030c3ea850d0ec60214210802d13021dd4100800e805b2294016805307e1016e4548763006901564c0846080a71fec26b40418e721a9a013c8a1004e22a444b84f30be6030c00e80010aca236435c8035914a000436184f3107208fc0f04027912e1f54450863b09e620e401382df05b21432013c8a10002009c0fd8034804f009c44b84f30be6030c450801d00022294007875f0eea00b201ac89709e617cc06185630faa0102016c8970faa17cc279813b114a0e1c20481d91072296c31d800114ea20744a3836100420a142bc400f907222941c38a5b07b604143ea863b0ce21fec0fc81f707ee0a8c01683e10b42003c14281a705d500b62798839114a0f6c1f886b903c1009e4508897004e262c5154027914a243c04588a1112e00dc15281e905261f5427985f3003a22941c3875f081214ec04281d90cfe19e43534021827620744a38258803b228400e8037112d0076000889d004222840288557005a225400e802713be00d200ec8a50002227401088a100a200b444a87390c06120441c8557112e17cc2798085087e1f5400e805300aa227441c855700c10156209867114d21d7c08d85e880a322a44278952805b022c0168671063100b644e88a1064200040428021112e09fc3ea863b09e617cc41c855707ee014c01681bf08260fec1e482590e4e24dc39b88dd0cd608644458588805b227445080f9112d008644e8557000200b4010889513be228446c8027006b22540e981fb128500864508531005a22742ab8001114223640458319000200b4450889d0aae2364013805503f618ec32788530ce2016c22281bd00a216ec20086a50e6e1ccc3ef80350462008201ac89d0d221a3c117842b0f4e00d423f840680b7227400081fb0b9a1744043815902fa093a02ac0010aae0c8446c4051913a214c2228a6e805b00b44508037112d00b6452889d0aae000402888950902180c450883908fa015404c85d90b8e127c042802d054a07a4000889508fa20e404c849f0522016c0f4877480b703d4454402d805a213c3b1859912d608f417284eb112e13a40c28347066d00b6450863b0002225439c889d0902130423e88390c0622941c3855711520b9402d86710cda24ec2208a69146221b43ba80a109d60b3c5128291026e014c03081f500f2020c1e482590c8a19ac21082850f8e08cc01687e70626154c03e81270282032c42c405b9152228444a8839113a000439c855700c2017202ac001010a074a028c8a5070e22742ab800100a20154454884f105a22844b582df0ea2016c0008671088228c433b8159112e171c279813b0ac1016e3a8874f000220b444e863b112e17cc27987d507ee030c127856080ab022c452805b05920154338877514490156028805b0592228431d8839112e17cc27980c30faa2294172808b113a00041fb856100a60154407880d09f610740c2823d123e1fbc1a388ad020e077442c83a90535015644e88970be613cc02d88a1107201443ea863b07ee014c00080850e6e24dc02a83c9117609641fd82310cd6237443287c710d20fcc21e405b8116228402d86710631016e000805100b6168444b87d50c7602141fb80550825017631d8839112e1f5427985f307ee014c02e4061814e227202ec8970faa13cc2f98001004e180c209813b003a1764265405b8002227444b87d5010a20e42f984f30186022c1d685210276014c02a84130ce20c6202ac897107222742f98557014d014e07b805a80a3022c1d34035913a155c0f1402d845610f2010c557112e1f5427985f307ee10bc3178539135e1534280847f1089007644b842f0ff9002e111889c8007323c451839b18fa336c5d980451142184c1d98bf88003229c0008003112e0b4445182e511520b7c128863b1141000e45288a10006) (q (ReplayFast.packedGroup 6 0x229c017889501160b0c0f48001004a22a4361882f0aca000c425896b12f206fc1e583fb0be61d5c16f864f008a002c000802f0e6600944548003109622844a9885f0e6e229c0f48671112a022c16186c3105e07dc164856512d625e40df87d10a3e0f2c1fd81a900c60c2c5fc8a1902d62a240c98349013217cc00788a3006224ac309860b17562efc10b8caf187231f408d84e304e22c54252803b089a140454c801115a6162446e87150b5627943068a070f12122c5758703009201dc05482a1045a323418d80071766173c60286d914a61cb44c48c810de2233405188fd0dda1d0c324404594e61a94219804a807f046417b40358156148c025402f8002000c01288a91096159400588a112d6254c361882f05be218442f88970be625e433880c900760e4c20289b107f5009610e800f1146229c44a808b00160acc15d803f0cb5006621a80268017002c08988a08017225c0018001113a214c2ab800b1016277c24082bf001e228c01288a108fa00bc39c88a705b2262c436844111b61cf400c402f80b222a2012c00100161ce4001889d057e214c2ab880b13be1204338873d02c6228400cc3ad111d002e44e8001112a022c00588a100a20c6444b8671001e228c005889d00022284028898b0006193c2ab85f304fe006441787f10a6600940ac85ed07fa1fbc2ff8605085201b430e83c907f622ec12c89330e4e135200cc5f3114e003c451800b113a0004450805105b2044c30988950116155c0018caf17f2006401a82c9041e01b4017861d03aa140c06e827d04ba231a01ac00f114e32bc00088a10c26228c0898bf90032002c44e8051131609fc2f986710006193c16c889510a6155c086806d00ba18740de8705106a1b6c2ff860500bd002e44a808b0006000444e88530aae229c00788a3008a193c450800b09460e241c3806b0d8620bc430885f148e1eac43682b5006a288c44b80550be602f42a4838512f201e439583fb0882237c03a406b801622540458319115100d644b85f3113a155c27685e7039a1734252400b912e229c33888a1001e228c022874b112a022c0018001113a214c2ab85f300d620bc430885f144602f402a82bb001603cc27685e7006a15842e8803b1339002e0f486c3105e25e444e855710a6291c05e8a230be619c41fd80710e661be43808079049e10b443587d114e6222c00588dd116a066c21981d080e307a41fd86710c9e01743548933021a29cc1fb846f0a9209643b7866a80d717cc45381e90ce222840078045112a000c000889d10a6155c45480710e6601fc0078045000201c439b88a70be607a433888a1112a022c001889d10a6155c36386fb058602fc017861d037a1b6c41b883500d501fe10e810d0e0201b401780ef0b5218740de81d506c615642e880fb035a18b4127842d088d00be45381e911461d2c1fd82c911520b640028671112a022c26982c3054e06fc45c802f14e618f41b788dd00fe020e1c5803b010501c6453800f114622a416c85f303d219c44508003000201143a5864f112a22744298557021a01b402e861d037a1c1436d8837106a08dc035c5ff00bf10ec45c405d837e22ec53983ae80ab17640ac87ee808b225404588a7023e04642b488a702362c5450c816b1512064c1a480e304f605b444b88a1006e02b45fc848b00060004327861309c6046408f8895042e022c44e855715d232bc61c800f18fa228c33881e90eca2eac00382630e5a1bc400c86c3105e02f45118979049e00444f38bb3008a300c02a8989119a029403582bb05ee031c0428aab140e017444b85f3004a10a4055807480bb025418a80910b7a329c0518c810cf61b645008a991411015644a84930f5e1ac4219805f01aa1244353402b81220c5200ccc3918fa046c58a8a1902d62a240c9834901c609ec0b680ad091607a4003872d0de22eac44a8217113a18545748ad315ba279c5d98045180626244668019190219ec36c8a010d5e281c17c401998fa228c05188fd0b7a021c18a83c50e9a02941cd8c8c801b32040514003801e228c45388a505a21eac00088a1001a000c00c882f0d8625e40828897070e015409484a30aea00141bb86710fd203441f28043066e094c126825b14220d04042877f037e01b4015816e80ab003c451800d0006229c45282d10002047c08c8055001e228c45388a5001a000c1688019112e0a2408c811f0002228441786c312f2159401b87390be619c40fb88190fd20bdc12980ab010a0fec47a83ca80ab1fa417b82530c01014e1e48259126619aa00cc8a7114a0e1c16880191152229c45282d103ee07e4038805502cd006602983708007000444e84810aae229c45188a5112e228439c838705a21eac00c8129094619c446d80030d8620bc3db884f12f2223a001c8a71146229444b803700320e1c2518a650005006645188a7114a0b443d5889d0c06155c44b80370be6000408d8289000628843f2886100b90036453800f114622941c382d100320032056cbbf0c161c52038c8a5070e0b4445487fb0a55014e45388a5070e0b4445485e500e20bf41da4019921a014a006c00f1146229445382d1001a006458a400d97f2229c00788a3114a225c4508037177e2a241578a1903260d24071809905a21eac5d586eb0c161c542458895042e0004309839b070e323c6578c3918fa) (ReplayFast.packedGroup 6 0x23464688a50c2a2fe40048ae901c609ec003802d0de2005c46689891112270460788f300a2003632780190099002e4518191177e182c5d58001162e0abc011844d0e2a023464688a5012e31f430a8bf91142002457480e304f6001c4c2800b143200540c987af10de1864479804113821bc400b88cd1312023c050400b991a22945fc88a1001222a401a83fb001a193c005804c801b303c02186f1001a10bc0b1886b0e761cd43e887db01ca091428e87bd0055003664688a5092614240154003914e046c4518005187206443058bbf012e2eac63e8ad3001222a42ae8615114220bc5fc8001162e0e6c230885d004e225c544837711b607dc0fc8909055e295c046802315d2038c13d801f000e014c5fc8001162e2b4c157808d114e21740fb81f914ae038c13d80070046007c57480091142009c3058bbf012e2eac30a811b000622a4426882f0aba242401a83fb00b6015c1e882a903ae1e2401c4003912a286410b85130006064c0c6827510de00b430c8a070de223cc17c89c10d5e262435a88cd0019014e647801b009e00b43788017119a22244c48c0f138201344798051943218640c9886e809f308c61287d30f8209e4467804e809b0024454855d114220bc453811b0002213c36187390902223c2d388cf0099003636c800c8093001c024404b912e025c08d8323083617f42be88cf0d16012a027c1f308350136490841a8097225c3ea841f085e24ba024ca3500631bc4015c8890055003633d800c802f263c052801680571d0c018400d801a00aa018c049119a014418a40178096013400b402b804200ac646839b006100ae053802a804326943a68049062a0244025804f00422312028c051012100ae024804b005501464c7804a8043008463e404595a6008a020c04112ce0112001c1af07be000a027cca91375013665380928097329c4dd4049995e0252022c4030139010e245809c8083100c396403f80c2183201dc9171129001600288a6803f0e64056401b803e006c45280fd009900e61108660806f2c5c5448a40806b22742ae884d13a6248a018c50b114500860108c7a805f0e2c02140278ce22172012c671051d008e046809880430e6c45e401d9152213c4b5401781220c5200ac89505760192009c18d12b9004644f814712ed002644b88a706ca0022007c02311990026000889f114e046c00988a114560b640048189034a065c00789f500220ddc10e811c801f000444f88a7023600240c481a10026228451582d9001e227400a855d002e265200ac001113e229c08d80090312065c0d28013114228ac16c8005103e0e74008c097043a2842004c8a70026009c4508a2b05b2000444f811b000a182c00a800f15d2227430a809b162e2eac2268bbf0e2a32bc004814d02a605544948ad3011a038c13d8985141a008442683b1105e24243b284c500e6128c1b48425191a0e2c5448377004a24ec61c896d0c02025c50b8bf905620e144198193000e0d64395827510f61cb400e8c031312233427b8743002210bc21a86870d4218ec3278c7d181e0cca008c89d002e00444178633005e0e92008c84d13aa19bc4178017113a213448c8901002217f412c81250c6600ba010c001114e227c0aa81530026228451582d902361d94251836907160082017c4670992110410a8496804b058c01289ec80430b6444f811b012e087441985730041009e00088a70dfa227a012c04f1139008e4e0898880430dd443e82b10531005654482ae802722940048001113e025c10e88a70236003c17284c5113a19c453281f903ee157414681810052005c4504011913a13f405f814d12c5003e44f814b09b5002e21a80408013000444f88950112068c45383f9110205544ff4003858e0e3a000c89700220004450847d0006229c00788a30c9e002400985650e7a0ff4511846f1302002a009c009043a22a2005c73d044e08a445387390be611f436687ef04d60f843b28819094601cc0e381b68013000c00088a71142193c2f9801108fa002c00788a3002a159442586c3105e00240ff8a470e7a0ff451185f708de1b343f7826b09ce0c941fd80130fc61044012886d00f612942a4813b004207bc03a86330cd61efc53f40158006000445388a1006e193c2f9801108fa002c00788a311520b644c583b502d2042c1c681510c0221b4129807b061a07044768a29081a20640ae872b004e00ec00a8022804b07dc3fd89f2802b0af420b87ef036d00460058039004a000400188a910962284008807d112a022c01886550d8620bc4bc802f114e15944b588970be60b7c436807b0eae1d54327800b0192087c00a803b081a108437c80790fde110405581be80630004124802f8022225404582bb051d004644b85f30016000c00080251152212c45086c30aca25ac3ab882f12f2004401784ed006900be44a81a90c9e229c0f481f90ce20fec01f802f07f60b7c32786ff14e61dbc46d8053037d00be352803b013d00462f98003004a22a40008565109622844b58757002213b401a4011914e00bc00084d3054e225404582c303d2009445488a10d8620bc33881f705921594001884b12d625e416f864f0016003c45183fb079606fc45c842f11b618f400884f50a6e020401888950352022c0ae827100d200ec47088c680630014539836f01061a92008c8a10ce2))) (q (q (ReplayFast.packedGroup 4 0x2c5c168819108c2128c5df830306ee225c54481f703f2236c30581f109e600cc1578a57011a008c57480e305aa21bc13d801f0c32001c4c288f30082270464788971212229c08d84a303f2001461c80971152006c091804f05ee262401488cd034213dc010841b009619ec2be88cf0552115460b85930b22223c6074003914e000c04b83a68007225c45380971146002445480030aba228441782d1114a2134523822114221b2c16f8191003a303c64682dd120a000408d80131872182c5df8bab18fa2b4c5fc8b171212002c26d8495005e0524544818f119e1d943dc82af06b20e142518817016e05e4046802301620dfc50b8047153211345038a2d04ea064c27889e500de1c5401f8037146a0b84033803080172a2400088a70236025c00988a3032231f40058671127e00942518817054e0ae41bf827506b20052001c8970006323445288a70236228c0028001012e004c61c81910c162efc5d58c7d15a60024454855d114220bc5fc8b171212006433889f5070a1fcc251842506ee0e2c544827506b20abc0468023089a1c5400a8495016200ec16a800d14a2303c13d804880332a2461c8097114e0024454855d114220bc08d80010016136c24a80110292233c3b28385056a1d9c0df4015977e182c5d58001162e0abc011844d0e2a) (ReplayFast.packedGroup 3 0x30e43058bab177e0abc046818f0fe609d41ac833910b60b5413d886f000e186401688f3001e0012005c897001222a445081911062228c16f8414800b1bc400b4003914e1bf400180091142002c45080030c76025c45380091152046c1c380050ce2128c41d836b05be1e341c2866f08821d9c2d784670ad500164508003001222a40028033112d001644b88a7001222a42ae88a1000615dc002863b012e20bc08d800109e6242420a803d0faa0b7c1fb885d050a07e419b81010eca0bdc13180290ec60684216841b119e0c7a005c8a503e2225a002c8a7070e2eac0018ad3001222a42ae8615114220bc5fc811b0002)) (q (ReplayFast.packedGroup 2 0x4426d81490eca067420d85fd112e00244548323114220bc002803307420e143ea863b0a821d9c30b844f085e10b43b18185042a077a002c0090016229c001889d0002046c04b801109b605243b288a309460e1c646837f071631f45df8a89055e011458b8bab089a182c38a8ad3033a106c0098aeb17f2) (ReplayFast.packedGroup 1 0x1136226444980030002227a001c899114e025c1d388a700062274000811b012e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000400a000000040001000000004000000089000000010100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000400a000000040001000000004000000089000000010100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000400a000000040001000000004000000089000000010100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 52, 84, 87, 91, 122, 156, 174, 205, 207, 218, 234] 0x4000400a000000040001000000004000000089000000010100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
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
    exact (j2.mp hpred)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j7.mp hpred)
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
    exact (j8.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j4.mp hpred)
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
