import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1021842e851) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x13a2340e80d)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x2023846e8a1)) (.fork (leaf 0x106a0b) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xc658523e)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ee3646b857)) (.fork (leaf 0xfa1b43582d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xca12422843) (leaf 0x14227c4e89b)) (.fork (leaf 0x15229c52889) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1de39c6786f)) (.fork (leaf 0x1a22c448889) (leaf 0x145683504))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xe0dba372)) (leaf 0x17e2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e234467891)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1722dc1c837)) (.fork (leaf 0x1c22844f891) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ce31c53867)) (.fork (leaf 0x19623445883) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xd55a3246)) (leaf 0x1ee2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1f637c6d85b)) (.fork (leaf 0xea1cc29833) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb5d64234)) (leaf 0x15e2ac5382f))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x5)) (.fork (leaf 0x1422644b889) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xecdd2254)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(prev h 13 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 10 5 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 1 5 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 17 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b633c6584b)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x2022043c841) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xcdd94242)) (leaf 0x3d05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b235c4c859)) (.fork (leaf 0xde1ac2782f) (leaf 0x11762726c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1de39c678c7)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1458da))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xe65c5388)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1aa34c62855)) (.fork (leaf 0xde1ac2582b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xee1cc2b853)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1d239c64869)) (.fork (leaf 0x19e2bc4888f) (leaf 0x142854))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xdc5b124a)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1ea1d432855) (leaf 0x126645274))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x11d88a)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x2102202402803004)) (.fork (leaf 0x1762744d88b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xf45e1258)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 8 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 15 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 19 4 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a232462889)) (.fork (leaf 0x1ca1a432845) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xbe15c0f817)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1021f43a83d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xc9d8c240)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ee35c4b857)) (.fork (leaf 0xe21bc3584f) (leaf 0x114621440))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ee39c5b8a7)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f23d4728b5)) (.fork (leaf 0x13a2644a893) (leaf 0x148689510))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xe3dc024e)) (leaf 0x1f62ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ae35469853)) (.fork (leaf 0x1d21e434867) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xba16c2684b)) (.fork (leaf 0x1822844e821) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1e23a4738e5)) (.fork (leaf 0x13a2444688b) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xd8daa248)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf21d439865) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xd613425843) (leaf 0xb9d6c236)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x5d03a)) (.fork (leaf 0x1b22e44c889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xf05d9256)) (leaf 0x2023045c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 14 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 2 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 18 3 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1ce1a433827) (leaf 0x131832))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x620bc1682b)) (.fork (leaf 0x14227c4e891) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1de39c71867)) (.fork (leaf 0x15224444809) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xd1d9c244)) (leaf 0x17e2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1be3746d89b)) (.fork (leaf 0x108a0f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x101147) (leaf 0xb1d5c2b6)) (leaf 0x1da2c45682d))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14685c))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1298a2)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xe21b435865) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1da3945686d)) (.fork (leaf 0x14224447889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xdedb624c)) (leaf 0x1f62fc5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xee1cc33837) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xc2d7e23c)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x14620c11803)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14b866))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xf85e925a)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 9 5 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(prev h 0 4 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 13 3 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 20 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x19231c62889)) (.fork (leaf 0xea1b434865) (leaf 0x12f82e))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x420740c815)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ce394718a3)) (.fork (leaf 0x1021e43a839) (leaf 0x13065927a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xc7d8830e)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ae34c4b857)) (.fork (leaf 0xda1942682d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1da394568a5)) (.fork (leaf 0x1622a452889) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x2023c4768d1)) (.fork (leaf 0x1a625c49883) (leaf 0x146685508))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xe2dbe24e)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1151d1)) (.fork (leaf 0xd219c32849) (leaf 0x10960b264))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xea1942a845)) (.fork (leaf 0x1422744c821) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x15626c45883) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x124818)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b634c4d85b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1398c2))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xb7d68236)) (leaf 0x17e2bc5388f))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x4e01c)) (.fork (leaf 0x1722644a889) (leaf 0x148860))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xee5d53a8)) (leaf 0x1fe2fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 14 4 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(bitC h 39 1 4 (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 2 2 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 17 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1de37c6788f)) (.fork (leaf 0xee1bc34867) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xda19416825)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x14624c41803) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x122814)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f23646a899)) (.fork (leaf 0x1de1bc3382f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ba36c6a8d3)) (leaf 0x15a2ac4682d))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee39c6b877)) (.fork (leaf 0x13e2644b893) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xe75c738c)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ea3746a855)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x10de14426))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x2023f44087d)) (.fork (leaf 0x1ca2d452825) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d239464869)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xea15422815) (leaf 0xdd5b324a)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fa3746a89d)) (.fork (leaf 0xf21dc2b837) (leaf 0x128649276))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xc0d7a2f2)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1b62744d81b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x12d82a)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 15 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d234464889)) (.fork (leaf 0x1ca1d432825) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1be2844f81f) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d239462865)) (.fork (leaf 0x1021fc3783f) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xcbd9031e)) (leaf 0x1722d452895)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f23646b8d5)) (.fork (leaf 0xde1ac3382f) (leaf 0x115623444))) (.fork (.fork (leaf 0x107145) (leaf 0x17a2ec5a8b3)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1aa2744a893) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x128820)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b635c698c3)) (.fork (leaf 0x1d21a432849) (leaf 0x133836))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xb215c2a853)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1d239c72869)) (.fork (leaf 0x15a2744680d) (leaf 0x13e675282))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x12589a)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xea1cc32855) (leaf 0x124e42274))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xbcd722e2)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x72064)) (.fork (leaf 0x1b627c4e89b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xf25dd256)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 7 7 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 3 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 18 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1e2344678c9)) (.fork (leaf 0x1ce19c23827) (leaf 0x105e04406))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1622b41882d)) (.fork (leaf 0x1822844f899) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ce38c63867)) (.fork (leaf 0x1922a444809) (leaf 0x140850))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x123816)) (leaf 0x1ee2fc5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1021c437851) (leaf 0x138840))) (.fork (.fork (leaf 0xb212423809) (leaf 0x11a804)) (leaf 0x1de2c4578ab))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xeadce252)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xda1ac3284d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ea3545a895)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e23bc678af)) (.fork (leaf 0x16224446889) (leaf 0x144681286))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xdfdb836e)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12c651278))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xc4581300)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x15222414809)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xfadee25c)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 13 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 21 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ce35c678c7)) (.fork (leaf 0x10218428821) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x202384688a1)) (.fork (leaf 0x1021e43a869) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xc758723e)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1be35c698c7)) (.fork (leaf 0x1da1b43584d) (leaf 0x13583a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1722a453889) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1fe3bc678af)) (.fork (leaf 0x13625c49883) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x12789e)) (leaf 0x1f62ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a233c48851)) (.fork (leaf 0xe21a433865) (leaf 0x1328b4))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xba15426845)) (.fork (leaf 0x1822844e899) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x15623c45883) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xd5da4346)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1f636c6989b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb6d66234)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x7)) (.fork (leaf 0x1b22644b889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xeddd4254)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 10 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 17 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x19e32c6388f)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1422741081d)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x14622c41803) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xced96242)) (leaf 0x3d05e0b816a2c852034)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1c23646a859)) (.fork (leaf 0xde19c2782f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1be36c678cb)) (leaf 0x15a2ac5282d))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16a2744a815) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xe6dc638a)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ba3646a895)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x10d613424))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023c440871)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e23a472869)) (.fork (leaf 0x19e27c4788b) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xdcdb224a)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xf21dc39857) (leaf 0x13b846))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xbfd782ee)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2402803004003004)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xf55e3258)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 8 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 15 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 19 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d232462889)) (.fork (leaf 0xea19422825) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xee15c1b817)) (.fork (leaf 0x14227c4d897) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ca38c52865)) (.fork (leaf 0x1021fc3b86f) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xcad8e240)) (leaf 0x17a2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1bc35867) (leaf 0x114e22442))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x17e2ec578ab)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1aa2644a893) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xe45c124e)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b635469893)) (.fork (leaf 0x1d21a433829) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xde1ac2784b)) (.fork (leaf 0x1c629451883) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1d239c728c9)) (.fork (leaf 0x15a2744688b) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xd9dac248)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfa1d439865) (leaf 0x13a844))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xbbd702de)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x6a054)) (.fork (leaf 0x13e2744d893) (leaf 0x149862))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xf15db256)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 7 5 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 14 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 3 3 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 18 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1ce1bc33847) (leaf 0x105603262))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xda1ac1682b)) (.fork (leaf 0x1c22844f89d) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ee39c71867)) (.fork (leaf 0x15226444809) (leaf 0x13866927e))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xd259d338)) (leaf 0x1ee2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1021c43786d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xb2d5e2ba)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x16e27c4b893) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x109159) (leaf 0xe9dcc252)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe21b43582d) (leaf 0x110619268))) (.fork (.fork (leaf 0x9611421803) (leaf 0x17a2d44e895)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1161ed)) (.fork (leaf 0x1a224447889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xdf5b736c)) (leaf 0x17a2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xee1cc2b837) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xc357f2fc)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x12222408809)) (.fork (leaf 0x17627c4d81b) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xf95eb25a)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 9 6 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 0 6 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 13 4 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 20 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b232463889)) (.fork (leaf 0xea1a432825) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x13a2540e815)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1da394718a5)) (.fork (leaf 0x102a03) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x120810)) (leaf 0x1762d459833)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ee35c63857)) (.fork (leaf 0x1da1b42682d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x17e2dc578a7)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2023c4688b1)) (.fork (leaf 0x1a62cc49883) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xe35bf24e)) (leaf 0x1762ac4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d21a433865) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xee19c2b847)) (.fork (leaf 0x1c22844e891) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1962ac45883) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xd7da8248)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1b632c4d85b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xb8d6a236)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x5a034)) (.fork (leaf 0x1722844c889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x12b826)) (leaf 0x2023045e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 14 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 11 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 2 4 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xde1a433827) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x7e0dc17827)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1d239c63867)) (.fork (leaf 0x18628c41803) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xd0d9a244)) (leaf 0x17e2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b23544c859)) (.fork (leaf 0x10416f) (leaf 0x1378be))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xb0d5a2b2)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ae2644b893) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xe7dc838e)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x10e615428))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e23b4728ad)) (.fork (leaf 0x19e2bc4780f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x12681c)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfe1dc39837) (leaf 0x12964b276))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x11e80c)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x11620c05803)) (.fork (leaf 0x1b627c4d893) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xf75e725a)) (leaf 0x1ca31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 9 3 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 0 2 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 15 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 20 3 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b633c658c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1da39452865)) (.fork (leaf 0x2022043f841) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x121892)) (leaf 0x3d05e0b816a2904a034)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1368bc))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3946a8c5)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ea3545a875)) (.fork (leaf 0x16a2744c895) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xe5dc4250)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x10c611266))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xea1cc2a853)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f23a4738a9)) (.fork (leaf 0x15e27c4888f) (leaf 0x13f677282))) (.fork (.fork (leaf 0xb215422815) (leaf 0xdbdb024a)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1ea1d439855) (leaf 0x125643484))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xbdd742e6)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x7506a)) (.fork (leaf 0x1762744d893) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x12c8a8)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 15 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 3 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1c234467891)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x106e06262))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x7e0ec1b833)) (.fork (leaf 0x14227c4c821) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ee3bc73867)) (.fork (leaf 0x13623445883) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xe615429813) (leaf 0xd45a1246)) (leaf 0x17e2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1be36c6989b)) (.fork (leaf 0xee1d439853) (leaf 0x11de34270))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb4d62234)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16e27c4b817) (leaf 0x14785e))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x12a824)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1b235c63857)) (.fork (leaf 0x1da1b435865) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1be35c4f897)) (.fork (leaf 0x16e2bc53827) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1fe3bc738af)) (.fork (leaf 0x16228448889) (leaf 0x144e82502))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xe05b9370)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1ee1dc33857) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x11f80e)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x10aa13) (leaf 0xfb5ef3dc)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 10 3 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 21 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1021842c851) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xda1341680d)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x2023846c8a1)) (.fork (leaf 0x1021e43b869) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xc6d8623e)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1b235c4b857)) (.fork (leaf 0xda1ac2682d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1622a453889) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1de39c5786f)) (.fork (leaf 0x12e25449883) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x12781e)) (leaf 0x1f62fc5d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e234467851)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x132834))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x20230440841)) (.fork (leaf 0x14227c48821) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x13623c45883) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xd5da4246)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1f636c698cb)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11f637270))) (.fork (.fork (leaf 0xd214424809) (leaf 0xb6565234)) (leaf 0x17e2bc5582f))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x85)) (.fork (leaf 0x1722644b889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xed5d3254)) (leaf 0x17e2ec5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 10 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 17 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a233c6588f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x12622c41803) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xce595242)) (leaf 0x3d05e0b816a2c84a034)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1c23646a899)) (.fork (leaf 0x1de1bc3584f) (leaf 0x11762744c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ee39c6b8c7)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xe6dc6250)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1aa34c4a855)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x10d613266))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x20238440861)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1d239c54869)) (.fork (leaf 0x15e27c4788b) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xdc5b1360)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xf21dc39867) (leaf 0x126e46274))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xbf57723a)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x610a212422843084)) (.fork (leaf 0x1b62744d88b) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xf4de2258)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 8 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 15 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 19 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b232462889)) (.fork (leaf 0xda19422825) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x13e25c0f817)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ca38c62865)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xca58d240)) (leaf 0x17a2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe21bc3582f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1622bc568ab)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x16a2644a893) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xe3dc037e)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b6354698c3)) (.fork (leaf 0x1d21a433849) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xda1ac2684b)) (.fork (leaf 0x1c22844e821) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f23a4738e5)) (.fork (leaf 0x15a2444688b) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xd95ab248)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf21d439855) (leaf 0x12363f272))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xba56d236)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x6704e)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xf0dda256)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 7 4 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 14 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 2 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 18 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1ce1dc37867) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1822844f89d) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ee39c718c7)) (.fork (leaf 0x19224444809) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xae15429843) (leaf 0xd1d9c336)) (leaf 0x1722dc53897)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1f63746d8cb)) (.fork (leaf 0x10a16f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x107147) (leaf 0xb255d2b8)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1468dc))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xe95cb252)) (leaf 0x17a2d44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xe21b43584d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1de33c5788f)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0x16224447889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xdf5b724c)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ee1dc39867) (leaf 0x13c848))) (.fork (.fork (leaf 0xba13425845) (leaf 0xc357f23c)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x18620c21803)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xf8dea25a)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 9 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(prev h 0 5 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 16 3 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 13 4 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 20 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1a232463889)) (.fork (leaf 0xea1a432845) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xba1540e815)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1da394718c5)) (.fork (leaf 0x1021e434859) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xde14427847) (leaf 0xc8589310)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1be35c63897)) (.fork (leaf 0xfa1b42682d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1722a452889) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023c4748b1)) (.fork (leaf 0x16626c49883) (leaf 0x144858))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xe2dbe37a)) (leaf 0x1f62ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xd219c32829) (leaf 0x10960b414))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xbe15c27847)) (.fork (leaf 0x1822844e891) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19626c45883) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x124898)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1f636c6585b)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12163b272))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xb8569236)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x4f01e)) (.fork (leaf 0x1b22644a889) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xeedd63aa)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 14 4 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 2 3 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 17 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xde1a433847) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x15a29416825)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x18624c41803) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xe214426811) (leaf 0x122894)) (leaf 0x17e2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1f23646a859)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x13783e))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1d239c728e3)) (leaf 0x1622b45282d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee39c5b877)) (.fork (leaf 0x16e2644b893) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xe7dc8250)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba3544a855)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x10e615266))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023fc4087f)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d239454869)) (.fork (leaf 0x15e27c4780f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xdd5b3364)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ba3544e85d)) (.fork (leaf 0xfe1dc39857) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xa213425845) (leaf 0xc157b2f4)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17627c4d893) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x12d8aa)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 15 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 12 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ca19422825) (leaf 0x130830))) (.fork (.fork (leaf 0x1721041c837) (leaf 0xba16c0e81b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1d239452865)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13466127c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x121812)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b235c6a899)) (.fork (leaf 0x1de1bc35867) (leaf 0x13683c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x17e2ec5b8b3)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1ea3945a875)) (.fork (leaf 0x1aa2d44a893) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1288a0)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b635c69893)) (.fork (leaf 0x1d21a432829) (leaf 0x1338b6))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xba16c2a853)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e23a473869)) (.fork (leaf 0x19e2444788b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xdb5af24a)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1ea1d439865) (leaf 0x125643274))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xbd5732e4)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x73066)) (.fork (leaf 0x13e2744d81b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x12c828)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 3 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1a233c64851)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x106605262))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1622bc1882f)) (.fork (leaf 0x1c22844f899) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ce38c53867)) (.fork (leaf 0x11e23445883) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe615429843) (leaf 0x123896)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1021c437831) (leaf 0x1388c0))) (.fork (.fork (leaf 0xa212422809) (leaf 0xb4561234)) (leaf 0x1622bc5582f))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xeb5cf252)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1be3646b857)) (.fork (leaf 0xda1ac3282d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1a224446889) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0xe05b924c)) (leaf 0x17a2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1be35c6789f)) (.fork (leaf 0xee19c2b837) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xda17426845) (leaf 0xc4d82302)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0x19222424809)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xfb5ef25c)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [88, 85, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(inc h 13 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 21 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ce33c63847)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021e43a859) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xc758730c)) (leaf 0x16e2d459833)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1be35c69857)) (.fork (leaf 0xfa1b43282d) (leaf 0x1358ba))) (.fork (.fork (leaf 0xca15422843) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1d22a453889) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1de33c5786f)) (.fork (leaf 0x16625c49883) (leaf 0x146685286))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0xe25bd24e)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0xf21a433865) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xda19426845)) (.fork (leaf 0x1c22844e899) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19623c45883) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xd65a5348)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1f636c6985b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x139842))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x11b806)) (leaf 0x1de2bc5582f))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x87)) (.fork (leaf 0x1422644a889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xee5d5254)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(inc h 14 3 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 10 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 17 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1be33c6388f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x14227c1081f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x18622c41803) (leaf 0x13666527e))) (.fork (.fork (leaf 0xc214426811) (leaf 0xcf597242)) (leaf 0x2f05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1b235464859)) (.fork (leaf 0x1de1bc3384f) (leaf 0x11862926c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1b235c6a8d3)) (leaf 0x1da2f4568ab))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xe75c7250)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ba35462895)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x10de14266))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x2023e440879)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23a472869)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xdcdb2362)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fa3746d89d)) (.fork (leaf 0xf21dc39837) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xc05792f0)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x640a813024043084)) (.fork (leaf 0x1762744d81b) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xf5de4258)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 8 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 86 [85, 94, 118] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 15 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 19 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b234464889)) (.fork (leaf 0x1ca1d432845) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x4207c0e81b)) (.fork (leaf 0x14227c4b88f) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d2394628a5)) (.fork (leaf 0x1021fc3785f) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xcb58f240)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xde1ac3384f) (leaf 0x11562326a))) (.fork (.fork (leaf 0x102145) (leaf 0x1722dc5a8b3)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16a2744a893) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xe45c1380)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b635469853)) (.fork (leaf 0xf21a432849) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1662ac51883) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1d239c728a9)) (.fork (leaf 0x15a2744888d) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x12581a)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfa1d439855) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xbc5712e0)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x6d05a)) (.fork (leaf 0x17627c4e89b) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xf1ddc256)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 7 6 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 14 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 3 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 18 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1c2344678c9)) (.fork (leaf 0x1ce1bc33827) (leaf 0x105e04262))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xde1ac1782b)) (.fork (leaf 0x14227c4e821) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ce38c638a7)) (.fork (leaf 0x19226444809) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xd2d9e33a)) (leaf 0x1722dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1f63746d85b)) (.fork (leaf 0x1021c437869) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb355f2bc)) (leaf 0x17e2c4578ab))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xea5cd252)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1b435865) (leaf 0x110619430))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ba3544e895)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e23bc738af)) (.fork (leaf 0x14224446889) (leaf 0x1438d6))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xdfdb824c)) (leaf 0x1f62f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ee1dc39837) (leaf 0x12be50278))) (.fork (.fork (leaf 0xba14426845) (leaf 0xc3d802fe)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1322240c809)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x12e8ac)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 9 7 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 13 5 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d232463889)) (.fork (leaf 0x1ca1d434865) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ea394718c5)) (.fork (leaf 0x104a07) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x120890)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ae31c4b857)) (.fork (leaf 0xe21bc35867) (leaf 0x11462126a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1de39c578a7)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x148689288))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xe35bf37c)) (leaf 0x1f62ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1ae35469893)) (.fork (leaf 0x1d21c434867) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xa213c2684b)) (.fork (leaf 0x14227448821) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x141852))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xd85a9248)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12263d272))) (.fork (.fork (leaf 0xb613425843) (leaf 0xb956b236)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x5b036)) (.fork (leaf 0x1b22844c889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12b8a6)) (leaf 0x2023045c8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 14 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 11 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 2 5 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ce1bc34867) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0xee19c1b827)) (.fork (leaf 0x14227c4e899) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1de39c718c7)) (.fork (leaf 0x13224444809) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xd159b244)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1f637c6e8db)) (.fork (leaf 0x10616f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xb155b2b4)) (leaf 0x1622b44682d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2023e46c8b9)) (.fork (leaf 0x16e27c4c897) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x129822)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x134838))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x12223c46889) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x12689c)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xee1cc33857) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x11e88c)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x12620c09803)) (.fork (leaf 0x17627c4d88b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xf7de825a)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 9 4 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(prev h 0 3 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 20 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b633c6588b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x13e25c4781f) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ca31452865)) (.fork (leaf 0x2022043e841) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xcd593242)) (leaf 0x3d05e0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1bc3582f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1be35c678c7)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1aa2744c895) (leaf 0x14585a))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xe65c5250)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1aa34c62895)) (.fork (leaf 0x10a169) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xbe16c2b853)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23a473869)) (.fork (leaf 0x19e27c4888f) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xdbdb035e)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1c23746d89d)) (.fork (leaf 0xfa1d432855) (leaf 0x125e44274))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x11d80a)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x79072)) (.fork (leaf 0x1b62744d893) (leaf 0x14a864))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xf3de0258)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 8 3 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 15 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 19 3 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1c234467851)) (.fork (leaf 0x398370680ce18823026) (leaf 0x107607262))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xee1cc1b833)) (.fork (leaf 0x1822844f891) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ee39c63867)) (.fork (leaf 0x15623445883) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xd4da2246)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f637c6d89b)) (.fork (leaf 0xee1d439833) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd212422809) (leaf 0xb5563234)) (leaf 0x1de2bc558a7))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x2023e478881)) (.fork (leaf 0x13225c4a889) (leaf 0x1478de))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x12a8a4)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ee3646b897)) (.fork (leaf 0xfa1b43584d) (leaf 0x11161b434))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ce2bc53827) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1de39c678af)) (.fork (leaf 0x1a228448889) (leaf 0x145683286))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xe0dba24c)) (leaf 0x1f62fc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x116a2b)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x11f88e)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0xba1340e80d)) (.fork (leaf 0x1422744d895) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xfbdf025c)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 10 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [85, 83, 119] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 13 7 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 21 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b62137c34303d109b633886d884cf274c133c49704cf0aa418b4265842609962cd826590aa163a131c10d1395095e672825799ce092e403824b8556274a121ccc704870004664423f965208fe595823b8b4a2732044c5bd011302244e74233975e08ce10a8bb0845b2f34116cbcf02c719f40b1c67f02c7273c0b1c16313b508ae5de822b94562efa114cbdb045308645ee40c38bce030e06189d082032e6c080cb9902032db4080ca2516dd03d65c180f581ea2e12005c00b02032e54080cb8302032e14080c13f0203002c080c25302030954080cb9502030404114cb4304532d4c114cb650453002c114c255045308f4114cb9504530404114cb9704532dec114cb7d04532db4114cb6f04532d84114cb510453098c5a0413f96ae04fe5118b5882032e14080cb8302032ce4080ca131675002e132800b8202002e12a800b96aa002e129800b968e002e125800b966e002e122800b964e002e09f800b8456002e116800b8466002e11d800b8452002e005823f9d1208fe7438ab68017002c562422984522b4a11dc23f15b908ce11d8aea845b08cc57d422b84562c2a09fc2431631040612a810184a6040611e8101848a0406124810196d204065b5810196ae04065ac810196a604065a18101968a040659c8101967604065998101964204065898101820204fe11c813f845a04fe579813f95ea04fe577813f95c604fe09f8ae082032c0c080cafd02032bfc080c10104ad099612a826584a6099611e826596fe09965c0826596da09965b7826584be09965b2826596a609965a282639662098e5948263941a2caa12fcb6f04bf2db412fcb5704bf28745ac425b84b6097e56f825f841e2b8212dc22d15c5095e30d89ca84ab2d2412ac2171695094e11e825384962cd211ec253047b095411ec23d04af08e412bc22d04af2c1412bcb0704af2bfc12bcaf304af2bd412bcaef04af2b8c12bc13d15c109561248b1484a70914591424b8496094e124825384862c5a125c24516490926586824980062c3a122cb1b048b084c58e42438456090e11e8b08845708cc115c22b15f108ce11d823384662ba211dc23f047708ec56d423f847e090e12182459d0e09167428ab48487002c561423f84522b4211ec22b047b08e457b422b846608ae1158ae6846708ec119c23315b108ee11d823d847a08fe742823f9d062aca11ec00b158108ee1148ace847308ac11cc22d15c908ae119822b84562b5a119c233047308e411dce8304773a04558423980162afa119c229159908b6115822d95aa08b61168233846608e673f82399cfa2ab2119c00b157508b61148ac8845708ac116c22d04673a04119ce7f155d08b60058abc84572b2c114c9c5158d002e4e08ab880130024005ca6b0015089e004822794d2002a112c009044b299c00542238012088e532800a843f002410fca630015001e00480079486002a002c005000f27ec0034219800a08664fc8006842f001410bc9f7000d000e002800393ea001a000c001000727cc0014215800208564f8800284270004109c9ef0005083e000820f93da000a104c9c70413270c4f34205938a08164e089e483d7270c0f5c9c713c507a64e081e9938a27820edc9af001507564c6800a83a7241400541d19206002a0e7c817000d073640a80068397204c00341c99022001a0e3c80d000d0716405800683871f8400141bd8fba000a0ddc7db000506e63eb8002836f1f4400541b58d22001a0d9c68f000d06c63468006835f1a2c00341a58d12001a0cac685000d063e3418006831b1a04003418b8ba2001a0c2c5cf000d06062e6800682fb172c00341798b92001a0bac5c5000d05ce2e0800682e316fc003416f8b12000a0b6c587000505ae2c2800282d3160c00141678b02001a0b2c57f000d05762be800682b315ec00341578aee001a0aac575000d054e2b9800682a315c4003414f8ade001a0a4c54d000505162a580028287151c00141418a82000a09fc53d000504f629d80028277001c09dc539000904e600381398a6e001209bc007026f14d40024125800e049629980048243001c090c531000903fe00380ff8a5e001207ec00301fb14b400040fb800603ee295800081f3000c07cc527000103de00180f78a4a0002077c00301df148c00040e180120386290800a81bb002406ec51f0015035e00480d78a3a002a069c5190011033e28b8008819b144400440cb8a160022063c509001103162838008817b140c00440b98972002205ac401001102ce1ff8008815f0b0400240ab857e001204ec2bd0009026e15d800481330ae40024097856a001204ac2770001024e1398000812309bc004408f82e60012046c1710009022e0b7800480f305b4002407782d6001203ac169000901a609f800080cf04e40004065813a0012031c09b0009018604c800480bf025c002405b812a001202cc0930009015e048800480ab023c0024053811a0012028c08b0009010e0328000807f018c000403d80be0002016c05b000900a602c8004804b0154002402380a20012010c0050043008c003401f800a007e0108006803b001400ec01f000d006e002801b803a001a00cc0050033006c0034017800a005e00c8006802b000400ac0170005004e0008013802a000a008c00100230044001400f8002003e0078002801b0004006c00d0005) (ReplayFast.packedGroup 6 0x3c659d80f181e20ac630a89ca81eb2d4c07acb4101eb2d4407acb6701eb2dec07ac0f517210a5614a82b196c20ac6158851582022dda155c2b105570404155c2ab0a2b2dec28acb930a2b002c5d6451183122fd2115cc0704573014115c511045708ac5fb4511848a14465e385118586144616582bb83122fca122c2bb048b1444122c299048b2e4c122c2450a2b0aac5be45119752144614c8511971a14465c18511970a14465d38511973614465138b988533091414ccb7905332ddc14cc25f049308e45ae42458472091614a8b6284730a6411cc5110473145411cc2450473092411cc50f0471145611f8b2e8a23140c59f450f8a1e14464e5851195fe14462b58afc8a1f2bf4287c04915fd143665c850d800e32ea285ccf30a17001467a45098a12142e4e5850b9b7e142e1fc8dbc8a1336f4284c3b71b7d123670f848d891a388225ac9df096b392c25ac4b51c91141e7358507844e39b2157ce73055f002473a42ab852a0aae5b382ab855e0aae28182ab84a62d0a14ac2ab052b141c14ac23f0529141e2818b40847f2ca411fc9cd047f2cac11fc23f0a0f01cc4e4418997d206265f581898312277212bcce704af095c283c9db0a0f0ab4672420b8416273a282c6670e3d140e59c8503810e2cea27ccb9909f32e6c27cc64f09f3192410444f79a6613de6a384f79a9213de69c84f79a7613de69684f794ae348a279c5550c1113a610484e7842e081226fc2a304f9137633886d689b712d426644cf8002133e142827c89931c944e644c7907a0822227ce03089f113c70241678daa059e0c7816782ce0822260c86d13a912fe38e89cc831f1b440c7c18f0da912f619784bd864a081225dc7c7097719d436844b99b1612e66c684b9874612e645589d484df0cfc13744b793ba12de24b846c896b136c25ac49f13b112b626489de89531efc3104099871a026604c8392862f011418b445d93b21176002845d92d21172252c857094b0d3c4eb449f93362732249c9cb09271894249c477090f18c410444858f4a12163d484859392121601b80e688ff277423fc48308ff05fc232447588ea11fe24089e888fb275423ec87308fb2a7443a4477939611de312847782e61882238c2d7060111be43789d488c3248c4ec44578c96115e32689ea8893255c224c95308932544224c95508930824224c6450893191c4f544319c0610c64ac8e04885b229c216c8ad0411109e4eb842791ae109e54288d88847229c211c8a5084722b4211c20908471bbc4f5435b82960d6a20cc9d90833112c20cc14b084110564ee846488232764208c44b0823052c211440f939e103e0ad840f843a0832024c049081f15b44e9440d8ca2103632989ea88173944205c4ff1ca5102633d89da880f2284203c89f041110166108c36822304444e5440393a2100e34b879c88032774200c49707b50ffe43b89d487eb27741efc49907b7118c4ee43d79c660f5e1118e348747362c1d1c3a31b190f1e70183c79c0a0f1e4b083c792c60822086c9cb021b283c086408993ae02261e3808994b60f0a043c087011302244e543d39aba35ca1e2cdc9078b087c6e543bb9caa0eea1e0c9d707830d041e143bf94ba132a1dec74d139d0ace25882b2844b089472f43bb844a39721dcc953077325444f543b791fa0ede1fa89d2875b25244ed43a78c4e0e9e537862887171d4c3a64387878a275a1c2c7090cb10dfe4d3837e8707380c1c1c44d1c090e0641a838194e620ca112ce59044b089472d437d86fa272a1bfc67b0e850df6310837d9502188a1bdca5f07890dde2ef8608846f274411bc1ed046d0dd64eb83758bb20dd647b88d286e706041b9c1af04110dbe368836f95261b4a1b4c3c313ad092e12589da86c30f1c4eb435d8ffe20aa1adc42106b7292421143098612275211bc23713a101ce039835b8b4e27521acc9d906b310741acc42506b3022c1acc44904090d5e24c835789361b421aac6770da10d361d0834d873a08121a1c60d13910cb627884c2865713dc195c9ad139d0bd644b82f486532384194c8dd13d50c9e4eb832787aa0c9e1e2831586960c561a681e88613072c184c87305eb226c10442f38c222722178c6db05e32a3c36a42ef89e20bbe279874885db169c176c5a305db2724176c0ed05d70454175c11704090ba64ce84ca85cf13d426142e5909a0b9642781ea85c7130c170c34705c30d140f442df9062274a0e5c9d5039721bc0e5c1cb10e50b764e482dd85b60b761f082dd83d20b7614182fe85b7272416dc3e105b701bc07242d9867a0b6619d81e885af0c6c16bc32104090b5673d8e8a8487090c66942d384863342168c243199d0b3e1218ccc859b090c665422984522f9a165c22917c90b261148be2858f08a45f042c584522f7a116c22d17b10b0e1168bd6858308b45ea42bf845a2f4a15ec22d17a108ce1198bba857708cc5dc42b984662eda15bc23317690ad61198bb28563002c5d542af84aa2d4a155c25516a10a6612a8b4e852f09545a64295847a2cc2122c24516410a4e1228b1e84930924589425b84922c4211ccb030473096c11cc23915e90a3612d8af0850f2714157404b938a012a140c3d7050323944eb427b852609ee3f889d884f3275c13cc8d104f32a9446a4277939609de042827787e6042213ac3d1078909ce36d827394e6)) (q (ReplayFast.packedGroup 6 0xb066808d08857f0afc160c2c1058f095c67542c18a1633e215fcd011a0d090e12182bf857e0b0628b8cb6857f143466242b785a60ade15b82bf8a2e32d215bc50d19850a5e1688297852e0ade28b8cb2852f14346604293859e0a4e14982978a2e32c2149c50d197d0a36146829385920a4e09f8293978a0b02146c18917e1096e12d828d858e0a3615f828d856e2f0a12dc18917dd08fe14b823f8a0608fe11f825b8526096e12d828d851a143a302c669139916567148595873638aa1fccdb307f336c41fcc3f90b2b36c42cac3e31b650fe614089d4876f0edc1fcc3f91395108e455842285c7277c171c4ef05c5163e4ef858f89ea0b8a288cd8b0a233634288c4b90a21137e00084df903a137e40087e487d30f841f4c9d507d30f541f4c3e909bf275c26fc84b10e5137610984dd8b2a163a266c6df09b9115e4e884578f7e0e7a03fc00109bd01ae109806b814201ae03f806a8897277c225c4d909990d6e4ec835b88960d6a224c9510893254c224c457089109f6000827d850a09f21a4c9df06930d24173432d865a277a301c6ed0c070774301cb9b0c072e64301c63d0c0718dc301c51d0c0704bc4e4446388c62772300c3930c0329341ca45ff8bf217fe38582648bef017c2fbc051072117c602985f180c60e422f4c3970bd328441c845d99392176630585d994ee0bca2eac9cd0bab1c9c2eaca790e490436086811087030e044e9409f842e027a265c4cb13bd174e26189de8ba313344ef443b8876276a2e7c74b139d173639189cc8b971c844e645c98e92273a2e3c745139d0dc61b889d48b8b00043f242238446263a2e1c92513b117064a289da8b7f25344ed45bd800a206a2d3c94313b516964a589da8a2720ac4e94227844e144a074c0e913910f361e689d687970f2c4eb43c98792275a2ccc609139116463cc89d08b1b1e544e8458b842e174a2c4c87513a9161e43889d48b0b000413e458390e627522c0c83513a515fe41989d28afb20b44e9457b905e274a2bcc8d913ad15de46989d6883b10744ec437986f227522bac2190d25038e07189c881db03b44e440e581ca2722073c0e7139103ae07589c88ae7083c013446b91ae275a212c42513b1108621089d8883f107c4ec44438886276a220c44113b510fe21f89da80bb000c02e446988d62772232c46513b9119e23489dc84e3119c4ee42118422273a106c20d139d001e00382708ae3233c4eb456f88da27722b6c92b13b10c6618c89d2801300244de455f8f3627422acc71f1399153e49089d88217042c4e541098212272a2a6c4c513bd152e31389ca8a93084c2c745478c56272a2a2c6211395150e31489ca8a831e744e8452b8c4a272a28dc79713a10ae63c989d08493002428d413f857204fe09f8249974609265d28249973609265cc8249820209262958249827e09265d18249820209265cc8249973609265d282498c6e09264e58249970a09265c4824996e60926124854196ae15060618b588a572724295c11d0a57272c295cb830a572e24295cb730a57092414ccb5705332d6405bc5f7016f02dc4eb413f8a5604fe14c813f970a04fe5c1813f827e150614c8541970615062a185418a5615062a08545849215165ba854596b6151614b85458a06151611f85458526151612d85458a1e1516146854595da15165008aee8a870a642a1cb830a8714ac2a1c9c90a872dbc2a1cb730a871504124413f96da04fe5b9813f827e09222a0cb570a8302a45ac453f9b1614fe2038d8c8a7b274429ec7950a7b2a543cc453b93ae14ee471853b8bca09e205dc0bf017702ec0f44539939214e63d285398b460d0a29bcc1b0a6f1b9c60e410f821e272a29ac6df04d914ce1788533831e14ce37182088a63228c298c8a913d514be01482048a1f143c580429985322e3225ac4b51c9d14b625a8e4c8a570a645c7423f847e2cb2281c503167914a60bf8529830e09ba293c0350a4f00b41804525939a14962d08525939a14963aa87228a4734e4291c3231a75148663785218eb231c228fcd8b0a3f22746c641b993ae06e646881b9837211ba04dc2ff0137026c180451d8dea14760f2851d8412146600282048a2f32b428bc2551955145663e851598fe1456637851598e2145663185159482316a288c8a513d5128e3a189ce8937275c24dc3c30937286c1e6443d939210f6072843d942e038a1d8c7bf0f250e7e2f987928737128c1cdc9d3073726041cdc49b13b50ac618382b193fe0c0a155c15f05571eec4e7429591320a5644a89ea84d32144131c32d13bd09862d182618b4e097e4e4825f81da097e4ff80e884ab1f0c12ac9d104ab098412ac26904ab273c12ac7cb139507d60fb81f583ea07a2129c67b0da108f61d8823d913a2752119c43d13b508b6107854e84572734115c72704572a2c39142298cc21c7a089c8550227214c0f540f5939603d613180f59422044a078c39f01e30e6c4f440c993ae032646980c99552233a005c22b00171444005c229001708b4005c24500172f2c005c23300170aac005c2950017002c064c23d0193094c064c25501932eac064cb9901932eb4064cb570193097c064c0f101932d64064cb5701932e6c064cb9901932ca4064cb2b0193032407ac5ff139103c659880f1968a03c607a80f196b203c65ab80f1973603c65cc80f19672) (ReplayFast.packedGroup 6 0x1d062cd81ea826301cc098c5a301c904be5cd812f973204be09781318262081239fc75713d51cf66c18d968e770fc44e5473999aa1ce61488cd68e6b125c2b747338ff21602398c66d0e63376c398c7270e5f37a4396cdfb1c151cae1f8849a847b08f410247278d021c9e2818727844a1c9e30c872785761c9e1dd82ca888b11144f447258eaa0822391cc4d18c51a5634a89dc8b931d542e4472193961c8647d872193961c862dd87218ad2151238ec9cf0e3b19bc38ec7530b9d1c0e2a3870394fa14aa37dc9dd0df7060c37cc9dd0df311ec20a454b9396152e317854b8b62152a373c9c90dcf168c373c7af0b311b962cd85ca8dc72754371c2090dc70bd4371c5a10b11127e4ce849f893e2752370c5590dc305e426446dd90861b7641f89ea8d531aa44e746db8f46100a367c5d30d9f13d44e740b1815a02c605881e8852309ec148c29113a9131e26386cf8ed21b3e3b686ce898f1d94263c76d098f1dbc263c769098f131c4f546cf90820822366c4170ba11b2e24186cb806e0bfa339c6730b9d1b1e1cd827087bf05ec1ef4135873604d624b8512826704d4099c13313d11b1635086c58d3e07aa361c6a308c91b060bf81e88d7f1fa435fc7f30b891a761f7869d814e0f3a0e2c513038b15ec0e2c1c502cd1a6e34e869b8d3607aa35dc3010d77291c182468781761a1a1c5c9cf071719cc1c546b98cca172a35bc9070d6f24240f546ad93aa1ab62d086ad8b9a1ab60c585828d5711e434a46a98b5e1aa63aa86a7877a1a9e54885c889bf241c26f46a592aa1a964ab8208847708ec4e444df8fd6137a34ac4650d2b28dc2b7469385061612348c2a70b091a3e3d4868f8f4a1a3e4e4868f815a0b6a346c9df0d1b13d4346c5d30d1707cc345c1f103d11a26123868984a21642343c3ef079d138614784e189120bfa24fc49f09c313844ec46858bd61522341c8e50d070f8c4ea467791ca19de4718677939219de2418677806e0c020e1c1bd0387070c2d346239b2e188e6cc86238746188e6bf86239ac235aa30bc9d10c2f1a5c30bc7a30abd18564e886158d4218562fd82b8896f11e425b443b939210ee076843b9416039a0afc9db02bf13ec0afc15f08750b361668d808c23359c6c0460f9ace35ea306cd3f1aa9182e6898d288a1b344c697450b8a1a142a304cc751915181e63a8c908a3b123462f45179892317a287cc4918c90b161628c3683130624609450797f6304a280c189181913a65fd8c0c859b0b34274c6171ad10b3615f82cd8c2a355a15fc293057f18446a0429384ae0a4e28b8d2a84af095c149c293057f0afc166c2cd19b9095e12b8d14852713a4149c2930a03183c65144e9896a13a63068c8c896b12c425ac60b18ed12c624684b18c123182246c48d0963181c625448d858a12362878c38858b0af4162c2c518450af60c482bd857a303a0c4c2b5031306245fe4027841e009e022802687fb0cbc1fec83b07fb21141fec32509d10e16376838583ba147210ac69f042b242410ac215070b19dc1c2c66107090ed61fe83b4809f0ff4027404d896201320fdc50103f508e611c862284b708e412dcb8904b7096c246c50717410ad611c82b5856a12362468b8a87af0f5c25a45098a1212d230dc3d70c351a06284861a8cff3804708467d9bfe384233cce011c1d19b66ff8e0e8cd737746f746699bba37b232fcdad05a1196e6c48d9c8cb3361c6ce46579b12366a32acd871b35194e6ae8d748ca3357c6b946419a6a352a31fcd371a9518ee69a8d4c8c7334dc6a646358592347a121cc97048518ce64c82428c6331b4640462b98d63202314cc6d1905189e61f8c548017002c6174625801630b2311cb89056908e6311823984722d7a311cb5b16e90abe73182ae8597398415742c39cc6399a15dce611ccd04fe09f8c16851b04fc60a400b827e002e0058c18848b0a345ff413f8c4604fe15d813f859604fe161813f827e09161228bc88c470a346014621851a3002157ce65055d089672b8224896b391c25a461b9c8a12d2296ce430a591866720852c87af38741eb45099c360f5a281ce170a050b4e70a82d285a336ec16842cf9b720b3a1e2cdb7078b0f14284c5091b850f161e28dce8c2f354c30acd3d0c23349c28bc2571a210b2667182c8858f338416342c199be0b02285ccdb057d095e16682578a2e095e285825799b2095e12b8ce88a17142c67b45179a023412121cca904850ade65382b6852f329414b450d99420a4a166c60f059b0b34286c50d0a2f327c28bc517195d14362868cbc8c1f3224306cc730c173174304cc470c0f30d4287cc1f058b302c15ec18917f10ad65cf825a8313141c0c4c189056b0b1415ac2bd056b2f0415acb9d056906260c48bec8a0f2e1c246cb5b16e108fe577823e85ab2bb411f42af85aa0abe157848d8a0e39c2157c2af1cf10b5616a848d891a143e2838e6e891b0abc73b43d787ae1236718848d891a389a1ebc3d71c75140e281850f9c5e143e2468e248a070f5c71c42d385a6140e7168503891a388a169c3d71c6d0b4616882d38a12371a168c3c51ba50b3e16782d18a123712167c3c51ba10b2616482cf859e0b4612b8cf0859f142c67f42c99a023432163c2c705930b24167c25719dd0b262858cfc858f340468542c185820b1e16382c984ae33b2163c50b19f5))) (q (q (ReplayFast.packedGroup 6 0xe4c418ca4b07210ace40e82b2843f087c4f5469b81f21a6e077869b8d3627422b6c56d13b120be042839289bb02144e5417193aa05c60b884dc84771e9411dc5a30b3101ce039823a904f120c413482d8be220b600182048c2b18544e8469b8f461a6e34d858c8adb170c2b6ca890ad920ae456882b8d4a20a6001882987520812413c03703512086453820890371c9c08848198006082240bc08b046520560ca86d690070274401c0af05611ea640185c483c70f8436541df83be078e0f180f08bfb09542fec7bb0bfb17f44e746058c0a27422fec085041503b62f280ed8bfa03b63b180ec80631e94018c5fd00631d8c01846158f7618523b1c5e50ec717cc3b1c763139118163dd861680632724018c7a9006300c407341ad816e06b20a6c7a3029b1ea40d540b7829a02de30289d8815302a405bc0b713951c1e69187079a8a1c1e687860a83df1c1c0f7c1ef139d0166072805980b2039a409c9df102707b417348119836204660e881183ba07960f282048fc702141c644878c5e121a03cc1a900f301e40d5479393961e4e295879394f6150a398c5690a551c9e08c8727823627a22f3c3330bcf0a9c34944c593be131626c84c48b2b04042cac2b50b2b15cc5c142b391ee0ace2f98570850f08641044235846a0a1e2a082878bce0a1e05489c8809b0134143c2b3050f012c143c011050d14064ea85018f72161a16ac50105ab0b543c9450193b2140616a85019bfa140633f85018fc61c9a162c5d70a8100e62ca8039981200e64e4803980720b165b782c58a020b1620282c58f960b121fcc2d507f30fe4398cdd50e633524398cd5b0e63350c398474785aa1d1a32fc2d50e4d142616a85088c430fe432f42d385aa0b4a1e2c3f90789142e2ca862084af1ce4285423f8b2a08fe39c823f847e095e12b8d2e85831ce416044b58b2a12d611f84b5896a3242163c739058d18d639c8634851b165414642458b2a09120c4c23f031316540c4413f8b2a04fa149c59505271ce4149c23f052514762ca851d847e1472258c595096308fc25842bf847e0afe2ca82bf8e720afe15f8d54901f08fc407c5950a01203611f880d8b2a203625a8c8a90171654405c23f05890af62ca82bd847e0af215ac595056b08fc15a41018b2a040611f8100891b1654246c23f091b123463246278016189a166c595059b1ce4166c23f05991a0616a868087af0b541eb461b85aa186a281c2d50a0519ae6ea866a8cd3375433442cf87f20b3a168c3f905a336bc16848099baa37622f0cdd51bb517762ee85e18bc207aa403c2a707190ec61d889d08fe7060c4ee47f183221fc60c981e88fdb14543f6cc431899124e4e58493824a124e2ae84928ed31db43b4c76904110ab64e682ad8e02092e3aa822a81d70ab412540e981d603a64fe80e88fcf34e43f3c3fd1a751f0e47187c28757274c1d5c569075725fc28943a5874a0eae1d589e880e701cc4e643c38786275a31bcb9b0c6f18dc5cc429996ae0a665ac829985321f9e2ed89c88fcb27543f2cd630fcb0e8c3c647e39c161f8e70687e388621f8e6f98df68fc30ffc3efc7ef04111f7670187dd8be238123edc4830fb7060c23247d98d061f661ea846a8faf0c743ebc31f13d11f564ee87d589061f560bd84668fa7274c3e9c5231a8d1f462e387d1952e128a11cc7bd04731c4411c47078e0e27321bdc95906f711544ed436193ae0d861ea836186f60d82312c7eb08c1002e2ca800b8c4a002e00587d183ae3022005c28d001516565de85958b2a1f465de87d1829a2efa2cac9d90b2b18145df42d58b2a277211fc2d5047f00ec11f47cf87c627223e6c5ed0f9b16d42a447cb8a6e2fda3e4c9d50f9316842fbc8ad098117c64b585f192d208222e4c5f70b9317c407642a1854217261ce85e88ae72e6c2b9c11d173100ae022802b805615ca2d7c9cf0b5f16bc2e4427b93aa09ee13d87c38b4611ba3dcca7707fd1ec60e787b18392161a3d6c79d0f5b29d435cc9cd0d731d4c35c479d939a1e763a9879d8cca13220d7c559035f06bc2e643e387c61e7647589d48f3700bc2b9437d93960df62dd837c8f3327743ccc1830f2f11ec232479587da126a398cd590e6335c4398cd830e611e4e6fe87938cfe1e4e39387939c161e4e706879387061e4e6f88df68f231f9c2e242fd865e0bf23aecc6f0ebb1d74638478d9ad61e266bf8d9284b7273412dc5cb04b72a1c2e642398b6a128a080c2390203040412d403985aa00e601c823e8f0f345c69646fd98361bf637e8c1c8f0b380c3c2c96b1c09075e60d81d783ae30723c1cd8b0f070ebc6c647818ac208223becde51bed054e12981538cf6054a3bdcc1b0ef71bd460e4779988a31323bbc9cf0eef19bc3bbc6d90eef06cc1de4773939e1dce33787738b9e1dae0d986d88ec7045c4e5475f8ace07aa3adc171077910b6637842d8ebe31c20c5cd8b031710b46c6417182ea05c60b8858282f3062c0bcc1790b0505f61ff817d82fa11ba3abc9110ab11d364e9874d8af61d3654f82de8e9719740f5474998361d263768c1c8e8f276c3a3cdf30e8f0e0c3a3c66d0e8f37ec3a3ce0b0e4d111e00081e8888b111c222474585d6039a0a9c1530db11cc632d87318c461cc632f87319b521cc63348731859e1cc239fc7510e7d1d0e2b489ca8ce7273c339c7530ce5) (ReplayFast.packedGroup 6 0x90a149c66b05250afe33582be8e8b27243a2c0790e890a1e143820492570a6c2c2467f9be219fe4ed867f859219fe6fd867f85aa19fe33f892b9bca24ae32f892b9bc224ae2188e0a9253274c494c8f70389249e26b8226924b2774492c47b08cd1cbe1cb872f80ae0e32328cd170ca334cc328c85b0ca318e4328cd5b0ca31944397cd6f0e5f1954397cd830e5f1884397cd970e5f19b4397c8a30e5f1cbc32f485b9a66216a491c51f1aed1de663e87798a2a1de62908778907b20f4491c37b04090cae195892389e21702490c7691399247e4ee891f8906247e0c184648ee7273c3b9c7770ee729fc3b9489f903e227a37fcc1b0dff1bfc60e491d8ad224763df818e923734e448dc8451a75245e63d89179886145a48acddf1bc924464ee891189061b0a416c37b10591c8639089118f8e272a486c81f121b159c28945a793b6169e2d3890d9556170236dc7010db7274436dc7bb0db7181436dca850db51cd62b08735908a15f2217cdf1085f10bc6f9444d9c061136702844d92c61132200c9dd08031cd4200ca350801241605b841c92071a0c365483f907e2752416c83d105924062d083088117022c21248ff8fe61052469c5b70a8920fe41f8308912f275444bc89711a523f64ee88fd890623f60c1841491eb0974105481793b6205e0ad881690930f9c424464b810a192e1f7838c8c8b1914325c64b078d19ae64e866b84a2326a09fc66b027f04fc47ac54f182104fe09f8c288a9f306c2a7cc1d0a9f28ec60443379aa20cde6a78337866e153e4ef854f894a2752226ce03089b113470244618a9e118655584608fe71fcc47ac6c313a1190e2d186438b32190e3d286438306274231ec63d0c87190c10448ed93a223b63dd88ed8d460ae214ec29d0b0923ae23c88eb850a0bfa152c0eb054b0a9428948bf8abe22fe45f85408057061c01548e9939223a61f088e9806e10f2386c70d139917ae2f588e98bde07aa473c3b711cf23bc1e648e593ae239619888e587da234246fcbf711bf141c46fcc2511bf309c46fc1d711bf302427448db93aa236e140858291a3275c46848d99346002246bc9ab11af13bc2d348d58ad21ce22b5cd930ad736542b5c51f0ad735dc30740498ad6012602489ca91a71fbc28048d187a20f3239cc7c704a50df64e5837d91f60df2334cd430cd3148c38346318f7a0ae2314c6310c5318a4334cc6f0cd331c4334cc670cd3316c334ca4118b117861db85e191ee17861c685e18546274a168c2d10bc10b061688668852f0a5c160428d851a30a2335c13f185517862f0866a859317846f542c7858e0b2639c82c985923482467c2c71a391ece1638d1a859f36ac16746ef87461bbe4ea86ef83161bbe37986ef8dde14422edc0a90bb7176c4e544a7894e1ece4c389d284a32734128c7b304a309444e445f5815217d62fa89ca9123048444846ad8d5a2732432c34110c90b164e882c58f7e0b12249c121092500ae051802a918b261c2b747db8fb627723d6c7ad13990f7e1ef89dc917b1b6c4e846cf93be1b3e38686cf8e021b3a342c70b0d0b166c34246ab93ba1aaa236c39b08d9114641d8451897a11464228286889f380c227ce05089f113c228444d88b611323dcc7050f73164c3dcc5ab0a9108e611c89ce839307243dcc9d50f73073c3dcc7b90f610cfe19f88bd854e133a2d4c70b0b5316a445ec5930d09137e42984de896f12dc4ee45078a16141a06dc70501b51f463e889ce916302e44f4465d8cba1562455c9dd115311e423248a39b520b3a450c5690da1224644889d88917122c113489f8ace0712448c6a5112319942e14867939a219e433855881b7166c06d40c387e20f3a054c0a90187030c4e446218c4219a2447c43113b5223615e888d90162236202888d83ae3022404cd93078b20241e2cda507890ace15989d691132594702470f8e221c3e38781ea8247007c091c01d02472e6c091cb99024704bc091c12311132724444c6371395221628d88859536163243dc38310f70f1c4ed48779a7221de52b8d3a90eb215c43ac33513a921c64ee8871890621c2439c9d110e7146c439c58d10e70954439ca9b042121c635184668997277c265c54d09972984265486f93a621be47b886f8ad215ea399c9d30e6723bc399486d939621b647b854490d7238c46d4869823a21a632489c8893f127c4e645df8bbe21a62cb88698e0a036a074c0e91391219e54b84be90cb275c432c33510cb2754432c8570a7502be057820490c7273c431cc5910c71484430cc6318f116564e4859596de165242fc5030e5f1784397485b89ee1f4a3e1c7c313a92166338885992fe21663698859952a1b5a1bfc37f139d1d7642c875d90b607aa06dc85b01b716e42a440d981b2036e06d875d81360baa28acc7f0a2b14543aecc5918c50e9e1d389ca8d33159c34cc6990ebb1554116442d8eba10b6216820888a311444f4485d98de21763b48c7090a30c0c428ca45060120660508819814607a2226c44d1033116440cc9db1033081440cc961103121261ee89e88a4f026c293c5270409211e6cb88479c16210e6d488439bf6210e16788418bc237a241fc59f041111064ed84418932110241ec453107b25644ed410b8bf6042e2fc81ea82130424085ca1702151a6e4e8869b8bf61a6a41ac7a30ab120ce07585e89063)) (q (ReplayFast.packedGroup 6 0x1ff450e40098f8200223c8c7f70f211a761a0869d87aa1a720e4c7f9039307242be49c1884a270621089c1893e270250ec9610b81286e3fd8a1b907615f2173c34105cd28664e88a19929a250a1b3c35106cf0d9c2a64a1783de285e0f6858c940b30245024a1582ae0d0a509c5a3045326641144a1187c628464718386941f07d42e94a0d91c61662502c80f1409279e2eb89e78bca279a505c567045928263ac8204940f1e0c503c2050753362c1d4c3a91b1928162028a058f9602a2414cd8b10533634414c783105320a40c545c58fd6171640085c48ddb1bb442c483f912e20fa2fbc59f0bed28063f5846e93ff1bb44ffc6f5041120560d988148927121c249c49313ff15744ffca7d0a8d27f66378c7893f71fac4a6415d82a205760ae86d48bb3085c104402f8bb200be01d802f805e0d0a4cac01d08a1257e4ca83cc92b7256c4afc95f13d527e63f587c2938720ec10444e393ae138e42584e391de11aa268c9df09a31344271c4e30ba126961d18d608e7f1d5439fc7530e7f1cfc4d2c839041125ae170807e81ab035436549158d66156230cc619077522c617f88b1860622c605a88b0911b1344446c4d513d11d1e24f874793321072328c9c313ad012e024804a881726944b54337866e102e20586508cff102c33f42d588160b5616482d585aa1d1e3a3891481532694054c0a9111919ae20582d487f30cdc1fcc40b07f100e60548039934a00e232fc40b0cbd183619b860c847f269411fc0a9047f19ac11f44b5815212d64d284b48ca70cdc32943d3866e0f4a0c4c0a903111476054851d934a1472258c0a90963269425842bf81520afe19b82bf934a0afa407c0a9101d2036054880d934a2032405c0a91017269440542bd81520af2080c0a9020110164d28404891b2694246c0a90919189e4d2862680172694005c00b13f330fc62b42cd866e0b364d282cd81520b3633582cc844b102c11243bb88160eea4fbc3371ab127d64d28c3c93e7269461d49f1866e356a3ebc7d7060d27be2d189ef8f4a27be4e389ef82ae16624e3c7a5138f14e44e3c9c70bb115962b28512920b08ac48249ed93be27b626889ed89ca1742214c425085310a42e8454d93be15362e8854d947e15324f3c9cb13cf0fc41b449e5835e0c224f1c1cb135927861c389e194420f323ebc3e30fad0dce0e583728b4b276c2d2c6710b4b255c2d2453d83de14f60f6853c8e4b1d4c39249c7807600be1f182fe804f00bc013c0bf004d24162e689058baa241624f8904938302dc2ac41b193b606c633881b1938206c61d681b1836212fa4e2c0bb06d1270e1f783c0938306544e0c1b5075926fe1ea86ca817b276405ec9df017b134405ec5d1017b02f42124293934a0a4e19b829381520a4e14989bf8c1a26fe4d782be8be320f42f8c2170be126f64a688bc85570aac2fe49bb8a2e181e30382969373051c4dcc4890351018e4e5806391ee1cc2014c063005300a405749b78b6a26124d8c477125126be69189af90ee3492205c40b135f26bc4d8c9db136339444d8c9ab1ca5102e20589ce935f39444d7c4fd1ca51cee63485148113275c044c5f50113175c044c73b01111d663ac89af8442273a1b9c71906e714e41b9c59906e7055c1b9474b8aaa1d2a4d6c559135b0dcc2e649a993aa26a642589a991c6160a4d2cc31134b07bc619499d93ba267624186948fdb273c3f6cc5b0fdb319c3f6499b93be266e1a0899b89ea174a4a9c9d512a7126c4a9c3cd12a727244a9c28112a523d64e888f58a3623d647a898e932b0c34183498f8f7e272a4c6c03508e1262e1f789ca9313230c4c4c8b307fd261e4208dfa930b20744c2c81f03d525b609c896d824a25b6352896d92c225b64ec896d88f225b24c0c03b05fd23d62fe88f591ea146a360c1870d8125ee30589798c12095a4b9c9d912e70a3c4b9497588d625d60a0859892e7136421247d78076166218cc7d7063327a418cc49106311a662f18699903e1a624b8c56705bd25be1ca896f942a0e5a4b6c4d912db0a3c212496b815225ae408896b824622324b2cc6f12cb0874638495984422566621895998e22566626886084832724120c07104830f8407440a584ba02960c180a5848e029605282408b8702dc2e143cb814e0f2a2cac0a90b2b272c2cacb850b2b15cc15e42b583d60ad63ae85c4853302a414cc2b50b2902a65ab80a996b202a614c80a98152272a386cc4f0e1b318c48b41ef83de1c3638689d091eb021447a49558f6634c24a9c5a30981131626c84c5898a254e51f85d08793029c1e4478b990e1e2e3c58c848107020c1c6494d8e12253638581ea929727544a5c4c112972aa42c349499292277215ac2b5129704044a5c637170925260c18947890609c24a2c9d3128b0ff41c045a5875a169655185a4804b061c012c17f0629008e012802380460c0a143c3a9050f229c14347e389f61f8a4a1c9d112871e9429e44bd9a7212f625e8d3a871f02141c744f79a8e13de27b89439a72250e69d89439236250e68b89439076250e42e8937852e24de63c8c8e926734e4497c4511a750e3e1c6838f94b20e3a496c311060521e647188788cd31434334431380920c4e189851286f30f44270437186e20de602f837890f3168c43c42978cd60a5a12bc66b04ad0ade33582b68c6719ac31942438cd6) (ReplayFast.packedGroup 6 0x1c0415c47d78fae0c0a496c9c9125b0c44496c7d712592a1e63c86068e1b2a1c38645bd891216f64e485bd939a16f64e385bd8f4a16f62d185bd93de16f61a085bd933616f60f785bd9502153225ac2f5096b1a9425ac5bd0411124e4e58493824a124a13ac33904e90a5e25a8296847708ec4e44aa389b22a8e16c854c925f228c497cd7f125f0b444974aa1880a143a54fc517153b28ec2024a9b91de243243cc99910f12a5e621880c91a30ce44684a938ac61b422dec7fd0b7b1fbc2de4a91939e2a464d38a918b762a463e38a8f8cf61f423c4c789059d237e46f89f293ef35144fb4a8d85020bfa4acc9c912b300dc4acc48512b3039c4acc2470abd03061a080c0888b11144ac4a8b98862a2e4e68a8b8c1a2a2e1498a8b9a722a2e69d8a8b92362a2e41d885c9513046c544c9d9151322341ac4a878c0631e24acc88d083d151e2ae85468f1b10143c6c0050f1b256440841279736049e0938b9889cf1014273c4e7183919a660d8669983a19a63a4866983ba1f9a15fcd2d057f343c15fcbf7057f19a415fc9f7057f35ac15fc623057f35fc15fc8a3057f0b4415fc2d5057f0f1415fc109057f364c15fc78d057d28c61f98a54883f107c4ec4a299aee28a64148a298fce28a66cb8a299a8628a64518a2993ee28a64208a299ad628a6518866a90cf1bcc2114425835610960d68866883f109420fca29083d28de4d2868c8cff190433fc3d30cff316433fcc670cff273c33fc5210cff31f433fcde10cff276433fcdf10cff276c33fcd770cff313433fc8630cff325433fc2b70cff1ecc33fcd310cff351c33fc9f10cff35bc33fcd830cff196c33fc6210cff28dc33fcc8f0cff380c33fce050cff0a5c33fc9630cff116c33fcd170cff20a433fcd2d0cff365c33fcd430cff228c33f46318bd618c2541c25715072174541c77b101904ae1e3812b9bc21cb2094cb99025304a40954a81893e2a0626c89e28c07148462d44e797ee180a22cce0308b3381422cc3c708b3116c22cc45909cd29f64cc89d8944f001431e4a09944e272a1bcc9c906f3168c1bcc7a506f316641bcc37906e5131e63784c7898e31c210ec21d14111e361d48a3a860f0c2c18343cb87de0f2a1bcc03b06f119fe33f878d93ee1e363c683c494d7316c535cc7914d7245c535ca6b10b9182612b86098c120886637822198e2088642e8221844229f610e851894f731bc53dcc7114f7088453dc21d05ad29e601e80e487930fbc1e4439f8f7a0e7a53bc2c91bf5262e2fa898b8bae262e4c583c294eb0bfc53ac03b0b31030606089d694e720ec539c32514e7095c539ca3b14e7292c30446699a8619a669c866997ee19a63348a739a8629ce12b8a739a7629ce3048a73907629ce1928a5c90cf09444334a5d947612c2205cb6d08172fdc205ca5d08171014205c005081529c63a487e694db34e4536cd3b14db246c4e14a6b8ef61012334cd0f0cd128563f3825a90ef28542cc470793ee1c1e43b870694d334b452b4603880a180e05486038c06306a533c9d714cf02ec3284a659b2e29966b58a65914629966bf8a6585a2299640482d494c7324c15b483d9c0620f641e8e0494c31c04530c7a50b210a1e1d78286900f00dc51040af89de02be0f480af85c2201a016c02d015d297e61289f294bb2db452ec9c914bb2fdc52ec40514bb02a452ec74909f1296e22a8a5b9052202252ac34714a929661c28c1c81070d1c04147058b361c1252bcd4313ed1f3618882b08f2b1e544eb47058e0a1f3252ac0810719294e1e28a538cb6294e3118a538c42294e451867e949f0fbc527c0bb078524be6c98a4e866f34c419bc639066f0f4c19bcd0f066f35dc19bcd17066f0cdc497cd2d125f362c497cd8d125f0fe4497c8ad125f34e4497cd31125f18e4497c3d3125f343c497cd77125f345c497c337125f34b4497c783125f24bc1fc4a339aee28ce3f38a33905228ce6a38a338caa28ce4f88a338c4228ce6b78a338cda28ce6c18a3294a310146274a4f878a19fa296c52d13ad29363df88a09497101428b4a4987da29261f78a4993a6292646a89ca948f362c523cd8d148f1e0c143452d91aa14b64e580c187de030606083c2877714b41dd497b92f618321dac60b076b24cc30643b3876a0eca522c3f90b3f34646964287915a0a1a23ec59f08fb22b423e4a438a2e25e2520cd7f147b350c51ec9f71ad528ee60d8a3b983a28ee4088a3b842e27fa51bcd77146f319c51bc779146f324c51bc2b7146f1ecc51bcc63146f31e451bc63f146f34c451bcc8f146f351c51bc297146f27c451bcd17146f194c51bcd2d07f128ce423865e94633794516cd7f101128ae647829694071014501cc4f18c504ae09589e8934b0a8c2c24307860e269650183048e5b19b4396c8410e5b1cb432f45f19c0617c62f88e0492d725ac4e94997868a1a424b5c83b0e6504266b681099afe04262b58109934a364a07ac9cb01eb021407ac10901eb03d44b5c0cf0e4d04364b581e88213272c084c10d0213265c0844a27810a04224cbc0d30e4d264e4cb8993932627aa512c1eb0d0b16dc3424a238f7e288e1d88a239532146a3adc7550eb5096e305860c844f0f9c1134179939a05e62d0817982f2096a510c3d505fd287e08489ca8a0b2734282c9990a0928766378a1d8eb231c23fbc9db0fef)))) (q (q (q (ReplayFast.packedGroup 6 0x82213ac5f504eb177413ac27506c32844500432993a60ca61708a36857f274415fc701057f1eec2a041bd890606f60f181bd86ce29d20a1c2e102871a44346403f93ba00fe241803f923e00fe4e8803f8d8600fe4ce803f981200fe232803f830e00fe23f803f939a00fe709803f873600fe4e7803f8e0200fe3dd803f86fa00fe6bb803f807e050e170814393a2050e4e781438e02050e71f8143990a050e24b814385c6050e348814393a6050e0f481438426050e0218143828606f668781bd939e06f629081bd98b206f65fb81bd848a06f609f81bd988606f662881bd98ce06f663e81bd94c606f63d981bd801606f631581bd858606f624b81bd9a4606f669881bd8c7206f64e981bd8f7606f660881bd842a06f633a81bd942606f61ab81bd939206f65b781bd8ac206f62b481bd904606f64df81bd83c606f62ca81bd939606f65c281bd9a7606f66cf81bd9ac206f627f81bd8ae606f66a381bd87a606f662681bd935606f643181bd9b0606f651581bd8cb606f668b81bd94ca06f615f81bd8276062a0a1c9850287299c0a1c3610287272c0a1cab1139100fe4ed803f82a600fe129803f828600fe3ad803f939e00fe4ed803f8cf600fe4e8803f842a00fe3dd803f8e0200fe4cc803f8f7200fe4ed803f85c200fe4e7803f8e0200fe4cc803f821a00fe109803f83d600fe35b803f8fd600fe0de803f838600fe1d6803f91ae00fe4d1803f933e00fe4a8803f8d4a00fe2e9803f8b4200fe354803f855a00fe01f8329807a0ca64e5832984a20ca63d283298f420ca6418832991d20ca619487c88f73274c3dcc9850f7329643dcc7b90fc3166c3f0ca610fc315043f0c6b90fc322cc3f0c7a50fc308243f0c9c90fc3078c0e5475b93ae1d6e4df875b93921d6e3d2875b931615021bec91f06fb27441bec99d06fb273c1bec7bb06fb1c041bec48306fb1b0c1bec39b06fb1dcc1becab906fb247c1bec9d106fb273c1bec70106fb26741bec7bb06fb120c1bec6c306fb0e6c1bec77306fb11941bec99906fb125c1bec9d306fb0df43adc4970eb7274c3adc9cf0eb71eec3adc7010eb726643adc0db0eb719d43adca130eb70d5c3adc9c90eb715843adc1e30eb7240c3adc2f50eb71d6c3f0437d93ae0df64df837d804a0df64e4837d8b460df63d2837d94260df61be8abb8a822aee3f28abb95162aee2ee8abb8502280255cc9db1573268455cc153157319ec55cc9a7157316cc55cc20914e71ff42d340db903a036e06d89849467343c519ca57146727dc519cd39146734ec519ca730c1527f669889fd8c7227f61e989fd866e27f630389fd8a2e27f620289fd983627f660e89fd8e9227f60ee8a32936f272c4dbc9b710d900d601a89fd865e0c0a3c6c78d13f92ade0ae82088dd70ef4375ca7f0e3918f65cd863d8c7a2e62374c6e90dd71bac4f545479396151e0ae8546956b10cc2e94a13939a284e3848a138f4a284a559c10115670a64559cb8515672dbc558c7a505890c964e9832594ae0c961928ab1907634ea16acd2305ab34b416ac9d305ab0b54558ca6515630f14558cd39156334ec558cd93156320ec558cd7f15630c946b54aaf820213a2556cd4713552a76140837295170ce4544c3d10fc92a0e1a08a888cd3310c334c9cd0cd3348c334c9d30cd3343c334cbf70cd31834334c60b0cd32a0c4bc43259a460c964e983259a1e0c9652b832594d60c9669c83259a760c9628b8325864a2a72306cd0f0c1b2fdc306c60d0cd319a45454a659a6229966a38a658ca6299632a8a6482672e6c099c133173108a64e682298e1208a2544c4ef0ba529ae52b8a6b93ee29ae48d8a6b8c1629ae42e897886fb272c1bec56906fb1f1c1be4a659a5a29964d58a6594ae29966c18a6494872734521cc43148714845214a59842a2962088c081022101764ed805d934e017640285a68083010402e4445888a276252cc4df021527fe6c28d9693eb306c4fac1e11839270621589c0922f045448bc119122f045c54440db8216036a3c6cc5b0f1b273c3c6ca6b0f1b1e3448b49f194b2306a416ce03105b20b4702471398361c4e4ff8c1c8783275c1e0c3ed078118ce332857486e727541b9c71306e50136024804d81d60132163c633058d090e12182c68c6b18cc31a42c3848618d2112c22505850aee11282ba8ca727c432949f393e235c24d5c9f11add0a3614689f4827f04fc4fa42b7992a0ada27fcc2713e513f627e84ff93b613fe4d584ff89fe273a47ac8f5139d1d6e3ad89ce86330c644e9402f805e272244fc89f13a5262e2f2898b8682262a555caa313bd293e52789d6952f17944c546318c6227424f3c5f513cd05e60bc89d48c87190c4e44a619556274213ac27513ad288e53089d0873f0e7c4e849e1944627422e2c9070b8902262f28088814b07b405244c5898a277a39ac73513a5243648689d2912304dc44845e191e617820fcc1ef03f1030606089d68e0b215438247e593c2275a36dc6db13a1042608487e484af2a5c12b4711939e1c463888aad8b722ab63dd837e944f0c3424d412f973604be5cc812f944e04ba4adc95b1c0904ae6f8812b93b604ae352812a845308a44e642fd806a0bf2406c80d04ad1f5e3eb89c8951f321451549a1939e26864d389a18f762a3a004c9a100110f264eb83c986820f22555c7bb1557) (ReplayFast.packedGroup 6 0x4a45cd46ad93a61ab640286ad91f60eaa301c6070c07180c14b466f8ad211da30ec7bf0c3b1a7c30ec6c50c3b17ac46946018d8211922e5c3ef03f517160ec82048b2b1bcc36a44938242124a167cd93059d12ce4e984b3939612ce3df84b391ee26c2061c0a7018512be3df8a928957233c698406b83e601aa0d7c5a3035f1e940d7440d849e249a1d6c9cf075b19bc1d6c7530dd50c3e3dd830f8d420c3e2b18252857726d415dc8f911b10a6e53f83bc817702ec0614275830e09d60bf858e848f19ec123c153048f1b64123c6e9041107f65cd81fd881a2e620fdc4f5105d01364e9804d900a0136477804d842a01320fcc50f0e19043e3ce810f8d72043e128810f80e610f206fc6c501bf0eb40f540d584a2035612382be81a7274c069c56101a721143a6404f83e20cb2026c90d03d5012e0f9832c807f2fdc01fc9dd007f09d401fc9bf007f0aec01fc03f0097275c025c9030097109c025c30f009723dc025cb8500970404025c5070097272c025c573009723bc025cd770097120c025c7cd0097348c025c3b70097078c025cd6100971b2c025c3e700970f74025c2b100972734025cd9f0097384c025cd0f00970e6c025c245009704fc025c00b0097247c025c465009711fc025c99d00971b0c025cc850097061c025cc090097310c025c2e1009713a4025cc5100971b3c025c4ff009718a4025cc4d00970b0c025cc6900971454025ca6300971ecc025cd31009718e4025c3d30097012c026c9bf009b275c026c903009b109c026c8ef009b11fc026c483009b1194026c187009b0b84026c6c3009b247c026c8f7009b272c026c3b7009b0ac4026c0b9009b1b2c026c3e7009b0f74026c495009b0b2c026c4ef009b0204026c601009b0ca41be404b93b6012e6f8804b8862012e52c804b8b8a012e10a804b9c7e012e025804d939601361db804d8d9601364df804d93ae01363d2804d81aa013606f804d857e013645f804d939e013612a804d810a043a025cb6f009700e4025c50f00971c34025c4f7009728ac025c9ab0097345c025c3370097360c025cd2d0097377c025c65b0097012c026c4eb009b034c026c5d3009b1654026c1e9009b1614026c0eb009b0a6c026c04f009b0124026c023009b01340fcc2df03f307f40fcc84503f320ec0fcc1f903f728ec0fdc08503f712c40fdc39303f729ac0fdc28703f735ac0fdc62303f73634497404f9412013e50f804f939e013e043804f8f76013e129804f8bfe1d7a025c9ed0097272c025c2b1009702e4025c4ab00971c9c025c9e9009712cc025c4af0097013c025c1fb0097012c2e5c1110b9707a42e5c5850b9703ac2e5c5cb0c3b096450445cb93b6172e4e785cb83f2172e33d85cb8ba6172e27e85a68b2b084c2cac1f30b2b07ac2cac9cf075b159c1d6c7bb04a504464e5811181420442025c02300950df6050837d85c60df62e8837d807a0df6062837d8e4e0df64f4837d849a097a194c5e506531e94194c2bf0653050c4e7430f93ba0c3e13a830f937e0c3e15d830f807e0c3e4eb830f92060c3e213830f89060c3e158830f81720c3e365830f87ce0c3e4e6830f87360c3e4e9830f892e0c3e250830f893a0c3e185830f861e0ca64ed8329875a0ca64ee832984ea0ca64df832993ae0ca64e6832993a60ca624b832985760ca601f832992060ca6213832987360ca61be832989060ca6232832988fe0ca60c38328875b08541d6c3b7075b120c1d6c465075b11fc1d6c6c3075b061c1d6c2e1075b04341d6c6cf075b26941d6c213075b0eb42cac7bf0b2b1a342cac9cf0b2b1aa42cac7390b2b054c2cac61d0b2b158c2cac7770b2b1adc2cac1eb0b2b1e4410443ad93960eb605083ad94aa0eb604083ad89ca206a1bec9db06fb273c1bec9a106fb269c1bec67b06fb222c2d343618fd61ea2165c48305971194165c47f0597061c165c2e105971a440f4427593ba09d615d8275859609d64e68275939209d63d282758b4609d64cc827593ae09d62418275923e09d6232827588fe09d63618275804a09d613a83618d860d864e483618f4a0d8636783618d220d86162836194ce272a13ac9db04eb085413ac27506c3271c1b0c6cf06c30b141b0c9cb06c32a2c1b0c7e506c30a041b0c9ef13c50b2e4e482cb91c60b2e15d82cb8bca0b2e4ee82cb89060b2e48f82cb88ca0b2e23f82cb8d860b2e0c382cb939a0b2e4cc82cb8b460b2e3d282cb938e0b2e4f782cb857e0b2e4e782cb837a0b2e17082cb8d9e278a15dc9d1123d06b615d82ca80bb276c02ec67b00b905c60d68558807f277401fc483007f247c01fc9d1007f1b0c01fc99d007f119401fc187007f11fc01fc9cd007f266401fc39b007f00fc0b8c2e102e3050c0b8c68d02e31b3c0b8c9db02e300040b8c07f02e316140b8c0eb02e30df40b8c9d302e308540b8c99902e3120c0b8c10b02e32a940b8c98502e3166c0b8c17106c3120c1b0c7a506c3238c1b0c5cd06c315641b0c1af06c306f41b0c6ad06c30dcc1b0c1cb06c30d841584171939205c64df817183c605c61588171920605c613c8171839605c639a817182e20eb610483ad8cca0eb633883ad835e0eb62e583ad8ee21daa1bec9d706fb26fc1bec9c906fb168c1bec7a506fb262c1bec5cd06fb15641bec2c506fb272c1bec7e506fb2a2c54e43618e6a)) (q (ReplayFast.packedGroup 6 0x26ac068c81d01a3036c068cd2d01a3195c068c6eb01a319d4068c32501a31884068c6d101a335ac068c56101a32094068cd8501a3365c068c8a301a30344070c9d901c311ec070c9cd01c31254070c42901c31a44070c44501c3245c070c30901c32064070c24d04c103464ed80d1934203464d380d19c7e03462d980d182561702067c9d3019f125c067c9db019f2684067c153019f269c067c67b019f16cc067c2f5019f0824067c7fd019f1fdc067c5c1019f107c067c421019f25cc067c1cd019f127c067c19d019f2a341ff4083807e020e4ec808388f6119201ac03f006b276401ac47b006b00d4041c34501070d1c041c6c108c900d601a808389ea020e01f808393b2020e23d808386f2020e4e680838652020e0c18083830e020e0bf808393a2020e3678083805e020e15880838106033e68780cf8652033e0c180cf990a033e5fb80cf848a033e09f80cf807e033e4ec80cf88f6033e62180cf98a2033e60480cf9822033e4e680cf8fe6033e4e880cf8d9e033e33480cf89d2033e00580cf8c52033e16180cf806a033e07080cf9be2033e4ed80cf9c26033e6f080cf937e033e36580cf83c6033e15880cf8f9a033e6cf80cf87ba033e1f380cf9ac2033e05c80cf9a46033e05e80cf9c7e0cda041c9d301070434041c30b01070c34041402f93a200be4e4802f91c600be2d1802f8f4a00be2f2802f805e033e4f780cf9502153205ec183017b274405ec9d9017b11ec05ec7f3017b0e6c05ec54d017b02f4067c275019f1eec067c8d5019f094c067c67b019f080c067c201019f081c067c273019f272c067c049019f287c067c0f5019f033c068c0f301a303440f0c1e1111919a655989d0866f316c19bcd77066f343c19bc4ff066f313419bcc69066f145419bca63066f1ecc19bcd31066f18e419bc3d3066f318c19bc78d066f13dc19bca2b066f26ac19bcd17066f0cdc334cd830cd334b4334ce030cd33814334c65b0cd3258c334c45b0cd3188451441e183c2001a194c03f06532764194c47b08c9038601a80e181c20ca60c3832982fe050a070c03f01c32764070c47b08c900d601f803593b200d64e7803586f200d6334803581c200d6687803597ee00d61228035827e00d60058035807e00d64ec8035988600d662880358c5200d64e68035939e00d6290803598b200d6633803598fa00d631a803586f200d67098035981200d66088035937e00d66cf8035865200d63a68035807e00d64ec803588f600d63e680359a4600d64df80359b3e00d607080359be200d64ed80359a1e00d65fb8035848a00d609f8035801600d6621803598a200d63148035939a00d64e780358a4200d662c803598ce00d663e80358c6a00d67098035981200d66088035873600d66f080358f7600d63ad8035830600d63f98035990a00d60f1803591aa00d60a9803594c600d66b08035970a00d63d98035820200d6274803589fe00d6626803590c600d671f80358cfe00d64fe80359a7600d601a84588eb711ec232474d93a61d36692874d8df61d36291874d8e9a1d6e0f1875b990a1d6e3d2875b9ac21d6e5b7875b85321d6e274875b9c7e1d6e27f867e8cd31064334c9d111f910664ec8419939a10664e484198f4a1d32194c9d1123d03863ad80e1892e03864e980e1807e03864ec80e1892a038624780e198b2038623d80e186f2038670980e19812038662180e1939a03861cd80e19bc203865fb80e18ebe03860c180e1830e03860bf80e18fe6038664280e1865203864e480e196de03864df80e18d9603860f180e18562038614c80e19b3e038605a80e187ce03866b080e189d2038622280e181c210664fa84198266106620284198a2e106620c8669923a19a65c286688833378420ccc850833125c20cc9d30833343c20cc9d9083311ec20cc9cd0833273c20cc52108332fdc20cc245083304fc20ccc430833314420ccc590833319c20ccc7d0833298c20cc7b30833348c20ccd310833304420cc299083313a420cc4ff0833313420ccc63083313dc20cc9ab0833002c20cc629083318d420cc63908330f4c20ccd770833360c20cc65b0833188420cc863083328ac20ccd17083325e420cc50d083310643b5ce3f14511d7e01f875f93b21d7e23d84648eb7274448f46699a1e19a64e68669939e19a6290866997ee19a61228669827e19a6621866998a219a662c866998ce19a663e8669982219a63a4866994be19a6626866990c619a615b86698f6619a600586698c5219a631a86699a4619a669886698c7219a614c866989d219a620286698a2e19a630386699a2e19a642d86698ca619a66968669827619a64e986699aee19a6535866993e619a66c186698cb619a631186698c4219a64518669908219a6334875b82121d6e1e2875b9bca1d6e71f866a86f327341bcc47b06f3275c1bcc9bf06f30d041bcc9c906f31e641bcc46506f3168c1bcc9d106f31fcc1bcc98b06f31b3c1bcc7a506f30b141bcc2bf06f324141bcc9cb06f3273c1bcc7e506f31ce41bcc28106f30de42ac475383de174a0d7c1af13991b4e37a86d28e9b1c043a6c7bb0e9b11ec3a6c6fb0e9b1b0c3a6c55f0e9b2a1415f4739893e15321d6c9cf075b1eec1d6c70107591bae4e586eb8ad21bae47d86eb8c3a1bae39086eb897617aa214c49f0851172e1a085ca8253) (ReplayFast.packedGroup 6 0x274c084c8d502132e14084c101021313a4084c4ff02133134084c86302130adc084c2c70213037c084c21502133784084c2250213348c084ce1302131eec084ce3f0213212c084cd770213042412fc9cd04bf276c12fc85304bf273c12fc85504bf274c12fc0df04bf085412fc9d90f310426642810984ea042601a8109945604266cf8109939204265b78109919e04262b9810990160426698810981c2042631c81099a32042642d81099a5a042632981099a1e042651981098c1604264f981098c1a04266c181098212294a036c06d04bd089e4e5822787e6089e08882278236089e08c82278e4e089e446822684eb232413ac8c7057106f64e8891e816b273c05ac1bd016b02d413ac701139902d605a8275892e2772100c8370e7d02d64e680b5805e02d605a8201909608060de82018402277a05ac02f016b277c05ac1bd016b273405ac201016b273c05ac02f016b06f405ac4a7016b214c05ac855016b1b1405ac225016b273c05ac1bd016b273405ac02f016b214c05ac855016b1b1405ac9df016b247c05ac521016b310c05acc59016b348c05acc85016b302405acbf7016b19a405ac4e9016b274c05acd0f016b091405acc11016b13fc05acc4d016b218c05aca2b016b345c05acd2d016b28cc05acd77016b04fc05acc51016b319c05acc7d016b298c05ac7b3016b34c405acc63016b13dc05ac9f3016b360c05ac623016b002c05ac62b016b18d405ac639016b194c05ac65b016b277405ac035016b272405ac9bf016b367c05ac8a3016b0b4405ac4a5016b120c05ac465016b277405ac9c9016b26fc05acd9f016b120c05ac495016b123c05ace13016b38fc05acc43016b273405ac4ef016b35dc05ac187016b05fc05ac2cb016b0ac405ac6cb016b078c05ac0b504eb0f9c13acd6104eb0df413acd8b04eb17a413ac43505a908062528201840209d6348827588fe09d652789ca844b274c112c7bb044b272c112c5f3044b15a4112c4bb044b26dc25940d5806a03564e480d58f76035612880d581aa0896542855e84070f543f2420193ae08064ee8201923e0806488820195620806165820188fe08064e48201801a0806056832683c315a40f0c4bb0c61073607f818a837b274448f419d917624320a1c8a7129504ae6268862821b274c086cd25021b148c53440f585ea03d6379829481e71584079c595052900be4ee802f805e277a070cc5901c3290c4e740d18e8621b2067c9cb019f2e0c27340bd844a0aba05cc03f0173276405cc47b017300bc34a40838436001a017c083005f061c017c17f005f0b84017403593a200d63d280358bca0afa017c03f005f2764017c47b005f020c017c183005f2744017c9cd005f033c017c0b9005f00d4017c6cf005d00d601f803593b200d623d8035817200d60418035830600d64e88035939200d601a80bd93a602f606780bd93ae02f64af80bd93ce02f614085bc817300fc05cc9d9017311ec05cc083017300d405cc9d30173033c05cc17f0173061c05cc2b101730c2c05cc58501731b0405cc1f30b1d00d601f803593b200d623d8035939a00d606780358e7200d60418035830600d64e88035806a02e61cd80b981a202e64ed80b9900a02e607a80b9806a02e606880b993b602e640280b99be202e601f80b993b202e623d80b9939a02e606780b98e7202e668780b997ee02e612280b9827e02e600580b9988602e662880b98c5202e604180b9830602e664280b9858602e64e880b98fe602e628f80b99c2602e660480b9982202e61cd80b99bc202e64df80b98d9602e60f180b9856202e63e680b993ae02e66cf80b9850202e61ee80b987ce02e66b080b9817202f669180bd91de02f621380bd921a02f639a80bd903a02f64a680bd8cd202f627480bd9c7e02f627f80bd989a02f663480bd8a2a02f653180bd8f6602f669880bd8c7202f61e980bd81c202f605e80f39a4603ce69880f3988603ce62680f39a1e03ce4e680f398b603ce63180f38f1a03ce27b80f3945603ce4d580f39a2e03ce32b80f39a5a03ce31080f3864a03ca07ac9c901eb168c07ac7a501eb03d4086c8ef021b238c086c02f021b1794086c1bd021b11bc086c9ef021b24b4086c309021b2434086c1b1021b06ec4a640f586f22762079c66d01e735ac079c65f01e7361442340e19c06038670280e190f603864b1890081a3020c068c18701a305fc068c143019f020c067c183019f2744067c03f019f2764067c47b019f1fcc067c035019f2734067c39b019f273c067c3ad019f1eec067c0cf01a3343c068c08301a3060c068cc8501a300fc068c9d901a311ec068c9cd01a3273c068c52101a32fdc068c24501a304fc068cc4301a33144068cc5901a3319c068cc7d01a3298c068c7b301a33024068cc1101a31fcc068c9d101a31c04068c66901a313a4068c4ff01a33134068c86301a328ac068cd1701a3216c068c00b01a318a4068c2c301a334cc068c63901a3194c068c03501a305fc068c9cf01a33214068c9d101a32764068c37901a31064068c9d901a311ec068c37901a323bc068c9cf01a31eec068c9cd01a30eb4068cc5901a3147c068ce1301a3310c068c39b01a33784068c9bf01a31b2c068c1e301a30ac4068c90301a31f34068cd9f01a30f74068c3e701a33584068c0b901a3109c068cd2301a3))) (q (q (ReplayFast.packedGroup 6 0x1c4c4ee429b939e0a6e14d85ce80ff0d1403f4845910a2742342c84f0d0908f611e8d8a864b0c9446f482f93ae2a2a412c01b104b005c408435b80420d6e00e8810837f058c0dfc1bf0dad05f610c817d86b605f6208817d841205f624f817c860f0a0c183c3070d25208e43b89e29037277440dc3db103728d42b744db89fa136a3dcc9cd0f7325343dcc7b90ab120364e4880d8f5621da3fbc9d10fef1e8c3fbc6cf0b191fce0f787f389fa174a3f0c97705290cde19b89d08bdf086429f447184fe24aa221c483088700dc221c3e1088711c4221c0790887078c21fc2830d81016e4ed805b8886016e517843e80a3016c028c0510419015e032805780ae083211ecd8d047b1e0c11e45439396150e24385438412150e2d885428953272c254c563095317bc25447d78906214208fc11f000d146e28d87d795320ae23eac2a704f91f4e2a287d3823a18b23e7c9dd0f9f11e434a41cf8b0a07a2035c06f00d5071e0e381cf839e15f21fdc3fb13991f3600a87cd80221f3617087cd89ea0e323e4c3230f9321144e947b9893e15322bbc3b70aef0fbc2bb47b593a21ed62eb89428f53060c3d4c6a313a11e763f984648f23123c3c8c4950e4d1de60758779900a0e423bbc9db0eef25fc2d3429d84fe0a721acc9d906b308141acc28b06b11dae4e4876b80661dae08b80e68ebf1234515475b876e1d6e47783928e9b0a444a5435d91de0d723a1cd9507891d0615887d68e7f120c39fc0170e7f00644c6470d93a21c3638684568e5701c4074471389421f52386c6a308cd1bae3db86eb8f820a5236cc4990fa91a9e12886a78f4a23a2343c05f0d0f01441c9467f989a19fe3f6867f98d21de2334c1630cd319ec1054661803a198600b866180f619861a6839280bb276c02ec97f00b9197e4e4865f8b46197e471834286d30da432fc49b0cbf176c4e444b38966275a246c299091b142c246cc11091b297c246cc4f091b123432fc70d1399197615387e28a931c2c2a4463b8cc21d02301c4b10c0518c662d880c8c57256c70143d993960f665c283d98ae6203a047c3d90f9d01de047807780ee0832306c3310d0d13b627689d68b7b0e4c2dec3b70a2515e613c85798af216f640e810a84cf0fcc13343e387c61f92045c08b08390b2e4eb82cb862a0b2a2cac3d30ca914561f6851586820f3a27bc02b03d113b6058838687f7166c282424989da09261fd824886c3241c1b044418b4614120b0c9db02c3058422044e7878a139e5208d92896723dc259c98501910f3e05883cf87aa0f3a253c7090cb90de61728a2484d7273c135c26b06f111163da855e885b384c28144298596275a20fc8891c0510664eb872a87f3266413d43c389d627a21cdc17b128d0df62c8837d82da21b21bcc9cf06f313c41bcc16104150cde3d18337929a1632194cc4d0653218451543258a0e0c9629b8a5e85ab272c16ac3f314110b2e1f889c483f3310c0fccc4d03f307e44e642af8f4a0abe2f2858c84bf348c12fc9d304bf190412fc63b04bf34e412fcd3b04bf246c12fcd3104bf20ec12fc7b304bf10b4113cc79056d077634881e8837b1a9c4e7402f805e2672084c39b13b903866a38652816b25e405ac521139901b64e6806d8a3a01b62908978805f00bc036c9cf00db01b405ac701139901b64ee806d93a201b60c1806d89061052017c06d005f275c017c0e1005f02d4017c9db005f273c017c983005f00bc084c1bd02131eec084ca490213277c084c4a502130f0c084c49b021317d4084c91f02132724084c54102131e944e640e1922206f2036c9dd00db02d4036c9db00db260c036c1bd00db00bc036c10900db1274036c49100db148c036c9cf00db2734036c52100db3164036cbf700db0914036c13f00db310c036cc5100db319c036cc7d00db002c036c62b00db384c036ce3f00db2154036c85300db1b14036c84b00db35dc036c7bb00db37c4036c9db00db3024036cc1100db247c036cc8500db09d4036c03500db0354036c66900db298c036cd9f00db2724036cb6f00db13a4036c2c700db13fc036cc4d00db218c036ca2b00db233c036c63f00db097c036c9cf00db2734036c52100db3164036cbf700db0914036c13f00db310c036cc5100db319c036cc7d00db002c036c62b00db298c036c2c700db148c036cc0900db3044036c4ff00db3134036c86300db28ac036c8cf00db18fc036cb6f00db2724036c48300db384c036c7bb00db2154036c85300db1b14036c25300db0124036c67b00db1b64036c15300db38fc036c9df00db212c036cd7700db215c036c6f900db27b4036c47f00db01fc036c6c100db089c036c8d500db12bc036c6a900db3494036c11300db0f1c036cd3100db0854036c7d300db3784036c65300db0fe4036cd2d00db3464036c0e100db1014036c0cf00db306c036c71300db2064036c1dd00db0e14036c00500db0bac036425f93b2097e6ef825f8862097e10a825f8226097e06f825f861e097e692825f9396097e5c2825f9a62097e2b9825f9016097e3e9825f81c2097e3298a44821302d4084c9db0213260c084c1bd021300bc084c9cf02132734084c52102133164084cbf702130914084c13f0213310c084cc510213319c084cc7d0213002c084c62b02133024084cc110213276c084c8550213214c084c6c50213) (ReplayFast.packedGroup 6 0x25e5b780978532025e46f809789d2025e0fc809783ea025e20280978026025e00080979836025e3bd8097832e025e0cc8097939a025e27580978652025e46a80978976025e0f080978bd6025e19380978156025e47b80979392025e0848097862a025e0538097812e036e13a80db9196036e45b80db8b76036e09a80db854a036e3e980db8ff2036e2c280db8876036e14886e2815702ac06dc9d301b723dc06dc56901b7042406dc4bb01b71efc06dc10301b7036c177c8db13a9040e08182ef90ea0bbe04a82ef9206109a081c5bb0207274c081c8f702070424081c8d5020715a4081c3570207058c081c135020724a4081c2a502071fe4081c75502071614081ca3b02070bbc46c40ab820602ae27780ab85c202ae15380ab932e02ae11980ab8b9202ae055881091b70a0c0f148d9815608ca468c74711a32774468c49711a328d42b7462d91f618b242bc9dd10af120c42b474793ba1d1e24184648e5f0a443a3432793ae0c9e0538326812f0d2c04bc4ef012f0a9c04bc691012f0fbc04bc72f012f025c40848a1801e228600a81f48c970d04325486b8bca288a431c5e51285119e4ee84678906119a42dc113007d0ca64e7832998b60ca60f6832998860ca664283288f1b1e3451542038406275a3e8c9d10fa3321c3e8c7d1145507d60fa885b90b62a3a430c84b10d5025e04b8861813a0e5a42dc68b02551fd66088a5e840f298c103c2b7040f1f4464241ff840e07fe0ff87f598b61fd6637886083ef07dc3fac1f30feb218c54741f9939a07e662181f983f21fd651587f591a21fd60f68c848ab727542adc3ff0ab70a042ad452f81ce14be04d852e8fd328344e4446188c22762312c9d90c4b241c31241618d46249202dc16100b7276c02dc05b0fd308cc3f4c1630fd1083612a820d8f7608323f4c1090fd3125c3f4c8a113a5100e4e884038f7e100a2e2c9df09c71a2c173439d93aa0e7642583fe8207040c1cec105015d0ad63fa82b58fd20ad2117c8e309c5064e6338c7c8323277c0c8c1ed11a501964ed806593ba01964e8806580ca06460c88193832608be11782e280cb2774032c48308c9015602a806580ca0e4a0efc39d03bf077c2e245d98dfe1762309c93314ad128647184a18b46184a1cdc9dd073712841cd44c38986277a356c9d50d5b2734356c9c90d5b216c422461d85461a4a2dbc9cb0b6f23cc2dbc7bf0b6f274c2dbc6ad0b6f03442dbc5690b6f207c2dbc81d0b6f16dc30ec61d11b30d540f5415582aa16023a7c2090e9f1c943a7c5b30e9d235e33884ae91a7277c469c4f1077d0c6e2d2820885130c6c14444938f7e124a381c7031395181e4b286078a322172192c3e1064b00dc270429793322112002c0a9000b310c002c517000b0a64002c325000b07e4002c9cd000b181c002c297000b2874002c85d000b001440844a7894e2732454c8a913b92226084881a87f727341fdc7a307f51db648e8ab68367021c0d9c0850367272c0d9c7bf036717cc0684195930a06564778512831b06340ca41a5834a06ce0d9872889d73074275cc1b09d731bc275cc7109d72874275c76d070906560ca84c889cb11dc272c52b09cb0594104447589d611d62728475878611d623a83e481cb2724072c25101cb00dc07247f3800625e222bca5708af222469d4003943a000a182c9d1060b244422b428985120c12395c01f0e5515c605385718bea15c23cdc81d06b91bf619a86fd869a0e6220cc9d708330d0420c42778f7e09de12a82778f7609de13b89ce8d770a144d244c389de130a2e3c1870f350ef61de85c78fe6171a2e0c9dd0b8311e42b740038a42000e42e8003939e000e00185c192ca0812030c9db00c3269c030c8050b81014e029806180c208322ecc6fd0bb31764408452f80b214be29786ba8fa307b4095c9cd0257310c095435d86ba274a3b9c1eb0ee71ffc15a424183de098a066c9c9019b045412040c78a7e031e001823c81230244063c0c7019b03344f44409939e102627e840989de102620487d08eaf243c3ab437f939e0dfe1bf87738b661dce4d387738cf61dce3b988d382a6234e10488d38d4a234e3fe894e91a3273c468cc5911a314844dd42a189de0a8619a82a09193127c2e842ad939a0ab62ce82ac917f120c45fc0370135156e2c3855b8a02156e03980e48aa7154c116c55b0459222e1ad87e69113295c444ca6b111320ec69c4885805e11a2436c6450c55216e50981128b4f13f42d3c4ef0b4d215e4ee8857893211a2422c9d5108b2724422c5e5108b238c411c7a51047168c411c8230a710d562b4835592fe0d52395c9c90e570bac395c72b0409202e01d82f2878713941e1415f93b6057e154815e84df275c137c26f149d1f1654d89d28e37236c38dc29105fd18f609c863d826e18f62b9863d8c7a272a146c28d0e37306c38dc13f0e37091438dcbf70e3728e460e43738e360dca3d6c84511e9180e30189cc81ab03544e841dd84de0772087c7ad021d0a5e14b848d901612323afc80b0ebd15e62bc89d68c3b18744e546d98db22772133c26713a50abe15789d0881b2ac44e8439b873627721f2c3e508190aee3e282ba8097012c4ef404f809e277a428ca8313bd213e54589d6908f286c4e9400992fa0022389c8d113ad0efe4ef83bf877e174a28dc51b13a101ae19e806a8b9f)) (q (ReplayFast.packedGroup 6 0xa444df443b93b210ee4cc8624884f157c213ca850a8110660848419892e1602205ca0f13bd101e4e584078ac6101e3df870282ab055428944058b4210163aa84059136162a1fdc9cf07f71c041fdc7bd0d510fde60d83f7983a0fde41283f78dea17c2086c10d07ef1c1c52b43a593be0e961a085d0872b21d44ef400f802a003e00785c4870b25341fd435794ae0d5e4fb8357935e182a061c3d501850d363d2834d82ae26b2193c1ef064f250c4e640d1939603462f680d18b6a0342177c93d05df24fc2c042e39bbe0b8e6f2866a845b154411642b993920ae62f2823a855b07bc156c40d13990a965cd82a597320a9609182a590d224ca14fc5f5053f23f415c42758276248211ecd8b047b22946c6401b803608f614f86fc84632754118c231017108d62b4862c84630a44237409b806e026e241809b87aa026a108c6c104e107fe60481ff8a6e1fd20fdc67f14c507e64ec81f980f207e60d481f99056170a0fbc9c903ef17943f441f58d16098a0f3c3b703cf23dc50f4199940a145a02ac9cf00ab01f402ac0550421058e00a816380220b8a095c9cd02571c2c37241038bde08f2035c3e100d701ac081c43f0d95033e4e980cf900a033e4bf890c813b18e404ec63f013b26bc69840978e62272a01cc9cd007300e404bcb83012f040404bc8df012f07e404bc7d1012f2fdc04bc99d012f302404bc4e9012f033c04bcb6f012f025c04ec6a30e8d025e0f780979396025e20687da807300e404bc9dd012f05ec3a3407b988619fa01cc12b0073027401ccb850073040401cc8df007307e401cc09700732fdc01ccc090073040c01cc4e90073101401cc40b0073306c01ccc1d0073209401cc35b00731d2401cc77b007327d401cc573007300e403dc1fb00f71f4403dc7bb00f7277403dc5e500f7273403dc7a500f71bdc03dc6f100f7276c03dc67b00f7228403dc1ef00f700ac03dc1f500f7004c03dc00100f7206c03dc88900f7058c03dc49d00f7276403dc19900f726cc03dc9b500f707fc03dc3f300f701fc03dc2e100f70a8c03dc29100f707dc03dc9d500f7168c03dc99900f7252c03dc28700f714c403dc39500f701ec1c241998f7606664ee81998bca06663d2819983ce06664ed819983de06663cf81998a7a06663628199855a06663888199870a06661f9819883f7274c0fdc09d03f72e140fdc10103f7237c0fdc1f903f704ac0fdc7d103f730240fdc10303f72fdc0fdc4e903f7102c0fdc57303f700e40fdc5e503f727340fdc7a503f707ec118c9d902c507fe4ed81ff934e07fe539874e83ef0d340fbc3f303ed07ee04e81fb970a07ee08081fb91be07ee0fc81fb812e07ee4ed81fb92fe07ee09581fb8fa207ee60481fb820607ee3dd81fb97ee07ee27481fb881607ee2b981fb807207ee4ee81fb880a07ee41281fb939a07ee4fa81fb86b607ee60e81fb983607ee0f781fb842a07ee0ff81fb80ba07ee4ed81fb92fe07ee0f381fb869a07ee19a81fb83ee07ee1fb81fb87d607ee23a81fb83f617420ffc81b03ff27540ffc8e303ff137c0ffc99903ff037c0ffc0ef03ff21540ffc27b10b507ee26981fb89ae27a20fbc67b03ef07ec0fbc1ff03ef021c0fbc39303ef07dc1ca41ff837a07fe20481ff8eaa07fe330838483ef03ac2d3416393ba058e3cc816388f6058e3ce82be82570274095cb8502570404095c8df025707e4095cbf70257275c095c99d02573024095c4e90257102c095c0a70ca102760b1809d93920276118809d88320276118809d825602760b1809d96de027614c809d91be0276450809d939a0276621809d989a02760fb809d939202760f6809d93ba027627b809d826a0276642809d945602760ff809d947e027604b809d93b602761f9809d80fe02761a2809d854602761cc809d813a08d611a82758b9e302211ac8f3046b237c11ac1f9046b2fdc11ac103046b13a411ac9a7046b16ec11ac405046b209411ac35b046b1d2411ac77b046b28ec11ac34d046b101c11ac7fd046b275411ac84b112504ae0b1812b96de04ae14c812b91be04ae0958235945608d648f8c848463058c118cb6f04630a64118c8df046307e4118c231046b025c11ac163046b2dbc11ac299046b237c11ac7d1046b276c11ac9d3046b244411ac197133908c60818231981226720f0c9d303c315a40f0c97f03c31a7c0f0c6c50383274c0e0c8f7038320040e0c9850a25058e4e681638382058e0f7816382c6078648f840c8383247c4e8419980f60666015819989ee06661708199854606661ca8199874a066624088fe832f25fc46a41638d461d1a09ac3f3026b021409ac2a30f99040e4e6810397ee040e46f810389d2040e194810389d6101204bc0971035036e14c84e8812f1d1c04bc09701b72e1406dc10101b7237c06dc1f901b7070406dcbf701b7302406dc4e901b7102c06dc57301b700e406dc7d101b71a8c06dc40501b7273406dc7a501b708c406dc4eb01b70ca406dc03501b707bc06dc7bb01b708d432840ab8e5e162204bc747012f07bc04bc9dd012f060c04bca35012f1e7404bc097015710344e6409791a2025e4e980978e8e025e4ee809782f6025e2b480978306025e4e880978f7e025e51a80978f3a025e1ab809782c6025e0848097923a025e6048097830e025e034809797ee025e0f780979392) (q (ReplayFast.packedGroup 6 0x7a61f981e8862f17bc3f641e993a607a618b81e8869b27441a6c6a113c10b8e6ef82e38c220b8e6cc82e38ad60b8a155c2ab0da10806100872485c7228c171c84105c70f1417142fb841e0bee48682fb876e02ba0a4c14905f719ac17dc4a305f5055e4ea815793ae055e1db81578ba2055e473815786d2055e24d8157893e055e4e68157811e055e4e481578476055e29c81578b46055e3d28157835e055e0ab834d8eae0d3617a895285f7275c17dc1ef05f70edc17dc9dd05f7125c17dc9d305f710d417dc43305f7126417dc9df05f724ec17dc93105f7169c17dc34105f7221c17dc40b05f7232417dc3cd05f70e5c17dc36905f7126c17dc9cd05f7161417dc69305f7023c17dc2fb069b27241a6c291069b27541a6c465069b168c1a6c953069b1f6c1a6c643069b229c1a6c9d1069b0d3429c44a38cd6128e0f784a38292128e1db84a393ba128e24b84a393a6128e21a84a38866128e4ef84a39276128e49a84a391de128e47b84a39396128e52a84a389461a564ef8695868a1802251c7e30947273c251c4a30d2b1eec34ac7db13a119ae0a4866b93ba19ae24c866b892e19ae4e9866b886e19ae219866b93be19ae49d866b926219ae55a866b877e19ae4ea866b894a19ae335869593961a5634a86a992221aa635486e38bfa1b8e36886e38ace1b8e35b86e38bfe2732354c9dd0d531264354c9df0d532ad4354c4330d530efc354c9d50d531294354c4970d53274c354c93b0d5324c42d346958fb62742335c8f70b4d052649c8149829219ae4ee866b892e19ae4e9866b893219ae219866b927619ae498866b8b4e19ae486866b8d6e19ae109866b8cd61a564e686958bfe1a564ea86958bce1802335c7db13a1169e4ef85a793ae169e42885a7874a169e0f785a7893e169e29685a78fb62742296c9cd0a5b275c296c3410a5b2444296ca4d0a5b272c296c69d0a5b1944296c82f0a5b1f94296c9c90a5b17d4296c9d50a5b023c411414993ba052624b814993a6052624c8149886a05264ef81499272052649d8149926a05264848149926205260a4852d93ba14b624b852d927214b6484852d926214b6486852d8d6e14b6089852d842614b64ea852d8bce18020a4c9d702930d3c0a4cab5029307bc0a4c9cd0293102c0a4c693029327540a4c5a70293274c0a4c5670293144c0a4c14502930524296c1410a5b14b4335c9d70cd712a4335c69d0cd71f94335c08f047514b64e8852d83da14b629689ce8b4f0b942d3c7db0b4f27442d3c9110b4f29342d3c9cb0b4f0fbc2d3c65d0cc1102e4ef840b93ae102e1a7840b8866102e4ee840b892e102e4e9840b8932102e484840b920e102e20585a784261802205c6b70817083c205c40b0b4f077c2d3c5a713a1180630089dc8cc3273c330c7bb0945180624186008ca7010c53c41018202194e52f865389fe194e2a78aae8c7f17ac31fcc110c7f13fc31fc1ff0c7f2fdc55746278a0e189e52886278a6e2fda0bbc62702ed07ee28781fb8bde07ee31481fb8fda07ea0c4c5eb031118e66a489aa8c6b35244f946319a92194a316cd4713e50276467809c8c4b233c699461d8f660272305c7b31a650ade63d82b68c0f31ec515460398ce31fa146c28d18a117c61468c5280170a34005413f827e31422f7c13f18a5143e09f800a815302a428745178152145a283c0a9189d0a6614c85068a170a6428541018202141a15ac2b503d50dce38c8372842308444ee41f5930a213a045c2f70115077e0fa89de838303f40e040d781ae077a2f6c8451399173e4c287728b8726f44e8448d891a180a220c44113990ec61d889d0855b07b415642e785ce277a117c22f13ad102643589d081cb1e94072440589ea10221e4c5b308090d86426836084eb048413a42c388ee1db2052cd0f0149090e60882438b8a297a0bbc62902ed07ee531824282ef07ec12140a5939a02961e480a58586029664280a58c6a02960bb80a597ee029612280a5827e029662180a598a2029633f80a58b92029646f80a593ba029608080a59706029605289de879305dc1e4cbf7079309141e4c13f0793002c1e4c6290793310c62841778b8605de2f68177827e05de14681778a1605de6048177820205de14c8177970a05de5c1817796de05de1e4817782ee17b21e4c5cf0793277c1e4c3c90bdf27442f7c7ab0bdf1a5c2f7c7bf0bdf175c2f7c5410bdf15a42f7c6990bdf27742f7c17b0bdf215c2f7c9db0bdf25fc2f7c9cd0bdf1c2c2f7c7090bdf07044a643c993ae0f261ea83c882ef0a340bbcc0902ef05dc3a345ed801617b662185ed98a217b631485ed858617b664287da8bd7040428545c393a6170e48f85c3990a170e16185c38b86173e14685cf873630222e4c9cf0b9331642e4c5210325171650e85c5904a171637f86068b87002c2e1c6290b87310c6284333866618722ddc2910981169e06f89ce86ab1a7c1aa43b18d3e0ec21aac7bf06a902d625880b485f3272417cc9cd05f31ebc17cc5a305f31b9c17cc74b0ab10846241821081170b5c045c2f90115162e35186f8816b02d431845638522073a28cc1230a33049c28cc51909f1157e2f2855f9316275a06fc97f01bd006e010801a8aa30a4405c44f793a213de362840c89d31a54274c56f09d31b0c274c10902a511d62608475929611d604783cc887f) (ReplayFast.packedGroup 6 0x3112205c53708172944205c53708173214205c9cd08171b6c205cc5b07eb318c0a443df8a3e0f7e6bb8d7e87b7274c1edc80102a90f164e883c58be627821d2c9dd074b05fc37c4099876e026647b809991de026626e809883d3274c0f4c49703d10e3e68b860a808f012402343658db6316a1acc47b06b3061c2324315804a1192152c0db054b292c152c979054b348c152c9d3054b096c152c2a505250c3e047830f87a211ba17dcd190a190b8e4eb82e387aa13b2161c3d10c190aae25285d285531a0c154c3d108d50a6628b829994960a6609189f0852f274c14bc97f12e1025e4e580978ad2025e161809684ff380c13fc9671c0909ae536826b8a46274a0ffc16903ff07fc5fb42678552099e27d826787e60e3a105cc090c7d077e2ec8a4a82e32ab40b8c63902db26bc6964169853205a652f816989fe05a62a780da809b0dec026415788220d620a4cc43029327340a4c9370293181c0a4c5210293316c52540c7829a05c204ac769012b1d9404ac76f012b20dc4f5406b8e021812034c4fd00d313c42df404d878a01360638d928027075c52f4011939a0046008801393ba004e24c881a8023082c008cd230023343c008c91f00233214008c04d002324ec008c9d300232744008c93100232444008ca4d00232e14008c5eb00233024008c63f00230c5c008ca6300232554008c1fb00231874008c9df0023273c008c4f10023316c008c1490023004c008c16f002305a4008c16d0023084c008c157002301a4008cd9f0023275c008ce1300232774008c81b002311fc008c6010023120c008c43500230044035c46500d709ac035cd0f00d73214035c9d100d7277c035c57300d701ac04ac9d5012b358404ac999012b0f4c04ac297012b275404ac999012b358404acd23012b274c04ace3f012b277c04ac291012b02540efc27f03bf1b340efc7c303bf05ec0efc0af03bf174c0efcddf03bf2dbc0efc17503bf2fdc0efc03903bf310c0efcd1703bf145c0efcd2d03bf115c0efc63903bf35ac0efcd8503bf196c0efc62103bf0b8c0efc1df04cf0074133ca1d04cf25e4133c26705250a5e01f82978cce0a5e3d1871e84d709ac14bc2d90d2509ae14b89d484cf29c412d41df9a46077e4e981df9022077e49981df84ae096a0bdc9d502f726642c3404d923e0136009804d93a20136109804d93be0136026817b868a1802026c81b009b10d4026c9df009b0524026c5b9009b13bc026c7bb009b16ac026c169009b05b4026c213009b01a4026c9d7009b021c026c931009b1744026c391009b127c026c6b9009b01340bdc9dd02f7120c361404d8c0201362c2804d82a601362f3804d85220136104804d82862752009c20b0027274c009c9090027241c009c013009b273c026c3df009b037c026c91f13a100563e282fa8027277c009c013002b0d1400ac91f002b24c400ac93b002b052400ac157002b082c00ac6b7002b083c00ac013002b277c00ac68b002b13c400ac9d3002b021c00ac909002b241c00ac9d1002b0054026c9d1009b2774026c0df009b05ec1fa401584d600562b3801584ce0b82009c6b70027083c009c1df0027277c009c4f10027004c00ac1ed0ba5004e4e88013920e004e034801393ae004e49880139272004e4ef80138d6e004e10580138292004e0438013809a004e00a801380260bea135c9cf04d71a2c13542678d8a0aaa023c0470da1082e4ee820b892e206a0b5c4ef02d70aa451840f5913203d637480f482af055c0b5c9dd02d7125c40d41579276055e4e581578fb6055e4e881579262055e4e981578db2055e4888a4c828b1a84257414181de05064e98141930a1592034c9df00d30d04034c9df00d30524034c14100d31004034c9d300d3206c034c43300d310d4034c3df00d3247c034c9d100d305ac034c069028b24c40a2c93b028b021c0a2c14502af16dc0abc5d102af127c0abc16d02af03bc0abc21302af18040abc5e702af1a743564145871a05161f78145939605164888a4c828301a40a0c9dd0283277c0a0c1490283021c0a0c939028324c40a0c6b70283206c0a0c497028310cc0a0c43502831f140a0c90d02830edc0a0c341071901a613380698d6e01a6107806993be01a60348141939e05062788141923e05064e881418292050604381419272050649d81419262050648381418802050640d814187be05064e98141886e050621a81418ace050636281418da20506526814184aa05064e5814184160506325814183de05060f881418d1605064e68141862a05062c281418fca05062e8814186ca0506047814193aa05060ab81418a2605060a2814182820c3e101823a84cf277c133c06904cf273c133c4f104cf247c133c9d104cf0524133c93b04cf24c4133c16d04cf05bc133c3a504cf127c133c40104cf0f7c133c52d13a502be2e880af939a02be24f80af8cce20d2034c9df00d30524034c08700d301a4057c91f015f2744057c9dd015f2424057c931015f241c057c0ef015f0c3c057c9cb015f0f7c057c0df015f1b14057c7bb015f094c057c04904cd01a635b8069842601a62dc80698b6a01a64e5806989de01a6328806987de01a64288069868201a605f8069815e01a61c6806980d20f6e21a83da872f17741cbc7ab09e50c3e4ee830f861e0e5e0bd83f48293052440d41e98552)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x166218005949600164e7800593920016002848c8dfb168c3f44127970a049e4e58127904a049a091cb6d0247048c4e44691955a1a460b88691803e1a462d5869194760fd22dfc50b0b7f05a42dfc5ef0b7f114c2dfc73b0b7f298c2dfc1710b7f2ab42dfc6910ebd15ae5b6856b939215ae2df856a824718e4091c1230ad51bde2298c628deb0fd43c346f18f5e1bc6333871e8ddf273c324c6fb0c93162c15f429593aa0a5614a86488dcb25e4372c4eb04ad1b8e30f84048c7315ac31cc5370c7313ac31ccbf70c711b664d386d98cf61b663dd874e8da735dc369c3a30f111b1e01289e68c93264c2c141239736048e5cc81238246192632489f088132744204c7bb08110dde4e483778b2e0dda2fbc3a313fd16662fb89d4857725f415d426b89be037a0b6c16d04d709ac2cc46a99a4a1aa64bf826c8b3335842ccc9d50b3335dc2ccc16d0b3305c42cc454b9396152e479854a8c8f273c323c1eb0c8f1c3c323c675053500666bf8019803228f22d8c1010b6331342d8cb6d0b6327242d8cc630b6324dc2d8c6070b630084323450f827e143a1d3c5b1074d0bce60482f396da0bce5fb82f381b60bca136c18b04db14bc1364695803e2a7a112c9cb044b089434ac0d103c11a4e445825a85e7292c179c7cb05e50c5624183148d23007c348c5ab147508be4eb822f8bca08ba340cd230d03274c340ca630d032554340c5930d032ab4340c9370d0300843f346798a5e3072339c35501bd19ae0868d6a8cb7164c32dc3311ac119661a387f0824f049c05a44198ffe1062327cb85046b175c11ac7bf04690bce5b682f393920bce1798a4a846b16c411ac62f04690bce3a482f38a2e0bce14c82f3827213e20b2c16505e51936314864d8cfa19362188df28c8f13e428b460f8706223a1dac809076b1d0c1dac783076b0ed4307436f8cf60dbe4bf836f8ad20dbe3e3836e83ff158436940578a1607fa029c5f10fd90146028805380ae014a0efc00303bd166600c8599948e166231cc0a9126d090e3c189328327316c0c9c3170327090c0c945b59bbe1df2244c5070c850806100873282db12ac0b6cd1702db16d40b6cd2d02db18840b6ca5702db19b40b6c16d0c71025604a848990721da20abc9d902af12240ab401d803a1caa0ebc1d70fe919161e580bc8c870f2c0d6463f9afe18fe1358a3c8313075c0c445998caa166639e85998c42166231cc5bd0c73228c31cc1ad0c73217c1e5462d8cfa18b6314862d870637c2311cde50c4518ae687861c85930b2433c4629908219e2311c8411bf9186e6c28d988c33360c32c46139b063662287c50f0c51002e00586288b7b38fc34045079c7e186a1e5ce3f0c3109d6418827481eb225407a414b8e02052a1b8c3cb13ad0d661b889d482830d644ee40f781ee05020e0c3450d21037607d81c081af037406b40f981f22722213c42713a101ae03589d08153114c054449b8f521b1a229c1690a0d113e3d2844f8e120b120c4c18914bd107e1e9865686f7184c6b5427f88a609fe4b4827f86f6126a0cac19513a5087e20f821f84fe087e10f844e854b348c152c9d3054b2e14152c9cb054b16f415242b993920ae647182b888d721b4235c64708d500162d6800485bf274c16fc57d05bf2a9416f460d8d9e02ba096c44f025b04b4416460b8016182e314860b98860a32240cd0f0f0d077e0ef897887cb12041f2460593be181619a844a8ba31fbc26045c58882171607c894c8b7f24dc2dfc80f0443049c110c5ad044116f612d85bd804216f64b287e682db35dc0b645b9914e000a0b6c62302db05b46c145b59aee16d632c85b58caa16d66c185b5874616d66b0817082db18b40b6c16d0c6914be25c852f847a14ba2d6cb9b0b5b193c5cc43cb87aa0f2a297c6e90ddd01f603e852f874220c2222c037088b1224222c285144104ae05b812a84eb09d44e943cb8796275a13ac7790b7904be631812f8a0e04be0978a50821b3464086cd2d0219052e3d0844481632724058c03701630f54058c2850163052c058c0b10a5d0086638802184ea31ba00fc021003f007c25e426b81fe09ae090826a8b5704e42d5c13b04d5006600b8019803212f22c9cd0f02e115262d685498b2615222d3c5ef0b4f01ec10345999146166671f872c8b1b0dac42d412f86b604ba2b5caa1029115961ab8d6a8a9f027c10440139822004a296c9cf0a5b269c33943f598b60fd20c6c18d0a5b1b8410441bd8eaa06f62d581bc895f2944257451d94ae18d2286c5f50a1b1f6c2c644dd8406137227fc9d709ff279c26e44fb8a3a2a1a24dc7e7093512be62d84af98c612be25782b686e30a3c1b8c4d906e102ee1e880ba89e724dc279c5c5029113b626784ed812627020b8cd1702e113761f1859887eb29441fa41db94a22a820a8c1db13d5027e0a8809e82e318940b8433193ae0cc61988a88895f310c52543bb8f2e27720fbc03703ef00ec0fb414f93be053e27785d0813f053c1794053939e014e03e80538eb2014e029809e85a70eec169ce1305a500165c28005820200166218005989a00166318005939a00164e58005800a12be54384a3824e08821cbc517072f25e41cbcd0f072f096c1cbc88b052503e607b80f981f20e5a24dc00312f512665c282a488d71914235c87b08d7193431544578fda115e33f84578db6) (ReplayFast.packedGroup 6 0x1cea1b9ca510e750d5e1ab863486070d5c6b64189831218e215ec4ff13910ae62c389d0856f1c0436c424b9546277a0c9c24b139900760c989ce802f005c00e414b8296274206bc3a101ad06260c48626854b0b1c315427b94c609ee0bb862a84c70dac05c425d93ba09764ec825d915209760c38aaa80cb276c032c06504bb277c12ec25d04c7273c131c8d304c707cc131c5e70c11097612e8263923e098e4ef8263939a098e0328263905e098e4e48263806a244212ec9d1123d05ae0b5825d8d82119a11bc3f7046f292c13f420787de27220f4c9d503d3266450041b593aa06d64e481b591c606d642581b58bca06d643b883e80cb01940dac9d1123d019648f8065939201964e680658f4a019603281b593be06d60da81e993ba07a6241879c836b157c15f416393aa058e4cc816390a627e2091cc4302472db4091cbf7024705a4091cc4d0247048c4e6415f93aa057e471815f9296057e2cc8820821b0d6c28c406593be01964ed8065939e0196086806593a2019612e806583da01964ee806580ca057e0b1815f865a057e32c8236821b2734086c9df021b273c086c1b5021b2774086c10d02bf276c0afc9d302bf05ac0afc13502bd04364e4810d93aa04364e7810d836a04360f4810d8b4604364eb810d8bca04363d2810d91c6043643b810d9b3e04365b6810d933a043602b810d98860436626810d98120436029810d8c1604364ed810d93be0436709810d9aee0436278810d98b604366b0810d82da04360f7810d83da0436103810d990a0436163810d922204362c3810d8a8204365c2810d84aa043615b810d813a04361e9810d83ba0436282810d845604362da810d8a0604360c5810d9a1e0436200810d9a4604362c9810d8c32043608682638b26098e6b5826393fe098e451826385a2098e4e782639be6098e4ed8263857a098e4048263810a098e3088263881e28520eec9dd03bb07c40eec9d903bb22ac0eec18703bb1a2c0eec2e10fa905b64e4816d93aa05b62d1816d8bca05b63d2816d91c605b643b816d98b605b65b6816d933a05b602b816d988605b6626816d98c605b6604816d80a605b64ed816d93be05b6709816d939e05b6278816d9ac205b6285816d898605b61a4816d85d205b60b1816d90ca05b61a3816d8bda05b60e5816d8f1605b642e816d9a1e05b6531816d83f605b649b816d8c3a05b61e9816d83ba05b64ec816d82da098e25b8d2283bb27240eec27b03bb27740eec9d503bb0774117c03f045f1b04231416d9be605b64ed816d93b205b66f0816d870605b20f4c9c903d31e940f4c9db03d3277c0f4c4f103d3192c0f4c34103d30a9c0f4ca9703d31d4c0f4c73903d308bc0f4c26303d3003c0f4c53d03d3231c527415f892e057e0af81e88453348c114c9d30453316c114c9cf04532db4114c693054907764e481dd93aa07762d181dd88de077607c89fa836b277c0dac9d5036b273c0dac1b503bb07bc0eec1f303bb18240eec2b903bb27540eec9df03bb06d40eec9cf03bb27340eec9db03bb27240eec7a503bb07bc0eec9dd03bb07c40eec1f303bb18240eec00103bb120c0eec46503bb061c0eec81b03bb168c0eec02503bb1ce40eec1dd04510ae64eb82b990960ae62f682b9868a1ce2114c4ed13b107764e481dd93aa07762d181dd8f4a07764ed81dd845207762ee81dd845e077655381dd909607763f281dd850207762dd81dc845f2724117c7a5045f2754117c5a3045f1734117c559045f17b4117c3e306e506d64ee81b5890606d64ed81b593be06d64e481b58ce606d64e981b593aa06d64e681b58b4606d63d281b5939e06d627881b584d206d617481b5836a08be4ed822f93be08be4ee822f939e08be241822f88ca08be012832c836b275c0dac22f036b14ec0dac5e5036b238c0dac2b9036b07dc0dac9a9036b207c0dac81d036b1f6c0dac9b3036b26d40dac56f036b21dc0dac27b036b08c40dac6b3036b1ad40dac6af036b22640dac94d036b04240dac2f5036b0c0c0dac5c3036b1ca40dac761036b06d4363c6dd0d8f088c375450583de1412339c40113b50cfe4eb833f86820cfe19f8a4e856f316c15bcc63056f0adc4e7460993ba182624186098d8211922c3c9dd0b0f27242c3c2c50b0f1a8c304456b93ae15ae4e4856b8bc625d229bc71b0b0d0ade15b85378a6e15aa307c27f0c2114a651d806c87df1554373427f9c0609fe702827f8f0a09fa0c4c18900ad09be1f7826f890609be232826f830e09be0bf826f8a5209be32e826e8c13120c23245b5933206ba125c59d049516c64b28936886710d4219c4330bd106a623d81a9883606a2281cb850a070bcc281cc090a072fdc281cb6d0a072724281c5030b6316b437245178f52145e3d28517857e145e01a851793ae1b1a281cbf70a072e14281cb6d0a073024281c2f30a07049c30444899aee12261d1873c857b29dc15ec67d057b0af424440d18f7603464e580d181a219ca251cb6d09472724251c9cb09472e0c251c6370a2d12262818488857b382c15ece0d057b183c2da42b798b60ade5b682b797ee0ade0b482b7989a0ade63182b7939e0ade49b82b78f1a0ade2d882b7857a0ade09284a284432db4110c16904433134110cc6304432724110c22704430adc110c2210a2d00165c2800598b600165b6800581b6)) (q (ReplayFast.packedGroup 6 0x120c0afc06502bf1ce40afc75302bf26b40afc7fb02bf174c0afc1f302bf14f40afc54d02bf18040afc56f02bf060c0afc06502bf274c0afc9c902bf238c0afc5e502bf27340afc53902bf1e940afc5a302bf21dc0afc9ad02bf1fec0afc5cd02bf06040afc1af02bf25fc0afca1302bf057c137c75b04df2434137c58d0d59060e4ec81839502060e14281839176060e46181838702060e41d874082bf0d8c0af40c193ba03064e880c1830603062418464817f273405fc0c1017f23f405fc9d1017f272405fc7a5017f275c05fc3c1017f0d0405fc3ed017f0da405fc911017f0b1405fc2bf017f272c05fc9cf017f02fc137c13509c50306060899c847712240ebc62103af228c27b400b8016048e0eb85f08027004c2f840c1824603064e680c18a9e0306060823b8bc608ee34b823b939208ee3d7823b93ae08ee1a0823b952e08ee15f823b939e08ee137823b866208ee3f2823b93aa08ee047823b8b4608ee39c823b84760dbe367891484df275c137c34104df0b144e540c1824603064e980c193ae03061a080c180ca03064e880c1818209be4e5826f86de09be40989ce82d327340b4c9d702d30d040b4c2c51395048e4ce812397ee048e5b681239812048e06d8123939a048e285812382d2048e2f7812393ba048e2a7812393ae048e1a081239aee048e03281239392048e62181238cfe048e2e88123952e048e3d281238bc6048e642812384f6048e5318123824609be2e8826f8a9e09be2f1826f939a09be4eb826f86820b12091c9cb02472e14091c33102471f94091c12304df2754137cd6104df023c137c65b04df168c137c53904df21dc137c6cf04df2444137c3d304df0afc137c9cf04df316c137c73904df140c137c26f0b97172c303c9ad0c0f06bc303c3b50c0f37c4303c1390c0f229c303c18b0c0f35fc303c9ff0c0f0f1c303c5990c0f0b3c303cde10c0f0b4427bc98709ef18a427b42c593920b163d282c58d9e0b1648882c48bc7275c2f1c3410bc7274c2f1c0650bc703042f1c78f0bc7272c2f1c1970bc7204c4e745d1923e27422dec98709ed153e2a785bd939a16ee4e485bb8f4a16ee4eb85bb868216ee54b85bb8d9e16ee48885bb928616ee3cf85bb8182263a2a7c9d1123d14ce0a4878683b71f9c273414983b605220e6cd610399002647880088a33019428cc5350a33153c299416590ee059614087e482b32db40acc05702b3316c0acc9cf02b327240acc72302b324dc0acc60702b325940acc5190331027e04f81598afa05660ac81648b3327542ccc9990ba115d60d288588ad727542b5c9990ad7169418440cf93a6033e47780ce840f178c10344b79a4612de2cf85ba821b3024086cb6d021b036c086c057021b0fd4086c749021b3024086cb6d021b036c086c057021b316c086c9c9021b1e34086c3f5021b043437b409598de02566388095800602560928094874f272c1d3c62f074d114e17d856488270d1435d43e38dea28f21edc3e307b7248c229423f87b60822055c9d501570c24055c2f5015507360e6823f826e08fa1dacd230cd50e563b3839592ba15d20e6cd61039b27540e6c809039b073411fcd23047f0ed44e94191899a06465378534809b261c026c67d009b13b4026c0bd009b0f2c026c509009b10b4026ce05009b1e14026c04d0ef905b64c3856a80cb2734032c19100cb08fc032c16d00cb104c032c9cf00cb01941cac9cb072b276c1cac9c9072b1e941cac8d3072b07bc15c419182da06464ed8191882606460c889ce847f05b411fc9db047f104c11fc9cf047f06444e841c9803e07262d587f282db01940b6c9cb02db276c0b6c39502db27640b6c4b702db274c0b6c16d039323ec0e4c9dd039311e40e4c9cd039327240e4c7db039327440e4c5d7039327540e4c9df0393104c0e4c9cf039313c40e4c7bf039315a40e4c6ab039308fc0e4c911039323140e4c1ef0393025c0e4c2e9039309a40e4416d93b605b61ca816d93b205b625b816d93a605b64ef816d882605b64e7816d939a05b63ed816d93a205b62cc816d93ae05b66cf816d83ba05b22b5c67d0a0f1424283c5070c890e564ed839588020e5227bc50909ef141c32143958fb60e564e8839580ca0e564e583958f7e0e564e983958b320e564eb839591ee0e564e4839593aa0e5647183958bae0e564ee839589060e564e683958b460e563d2839593320e560b183958ad60e564e8839590aa0e561ca84f78d9e13da2b5c56b0b7b170c2dec9c90b7b27542dec9d70b7b238c2dec9df0b7b27742dec2310add16662cc87da8b77343c1ab45b587460f8a280c50113a916664ed859990a216664e6859983de08fa2c3c6fd1391057e4ea815f8412057e3f7815e88fb11f44ea45018fde140645385008abf228c2afc0bd0abf261c2afc5090795104e209891e891b0d143ea44139392104e209848d93ae12364e8848d939a123601a89108827276c209c85108272734209c1ef0827247c11fc065047f272c11fc9c9047f274411fc9110819051e2468147816a051e68c823e8163051c058c4130161075e28581d783ae015a009c20b002717ac00943d79c1a0f5a216ce0d0859141e70585068a13382c21644ff9a321892276ce130b79119e709850881c3038430c44538c6218621e9c3d30c310fbe070865487c718c432b43a188a6) (ReplayFast.packedGroup 6 0x7363f381cd940e139a0dcc9c90373238c10341b7876a06de51e81b7803e06de2d581de830b05dc311418394c607b20c0c3b5030328f40c0c69512f105de6b08177876a05de6bf81cc82a335fc0a8c61b02a3228c0a8416f8e7a05be51e816f914605be6bf815185a2054640481518592054653b8506827f35dc09fc955027f2ab409fc3d3027f188409fc66d027f13b409fc0bd027f0f2c09fc509027f261c09fc8a3027f1cf409fc613027f1e0c09fc3a9027f35fc09fc811027f14cc51e40f98d4609c2068c4df01a102fe23e80bf8a020822002c99d000b03e4002c005017f273405fc0bf027f1b6c48f40f9939a03e64e480f9800a03e63d780f9817e03e64ee80f980ca03e64e780f989ea03e647e80f993a203e62f280f981f204fe5b6813f8a1604fe621813f827e054602b81518cfe054647e8151990a0546531815182ee0546002815193a2054634b8151939205464e68151817e05464e7815189ea05463d781519aee05460328151886205460c18151866a05461d181518c0a05466ef8151844205460a8816f83de05be0f8816f855a05be220816f939605be5c2816f9ac605be09a816f84ce05be05d816f9be205be6cf816f844a05be04e816f8b2a05be310816f8cda05be276816f835a05be1e5816f8a1205be4c3816f914605be2c9873c82a3273c0a8c0bf02a300140a8c8fd02a327440a8c18302a313d41df40f993b203e630280f993aa03e647180f98b4603e632f80f9901a03e607c815182a205be0f7816f83e205be455816f830e05be345816f85c205be000816f8a9a05be39c816f85f205be540816f82de09920a8c9d502a31a5c0a8c4f502a327340a8c99b02a30d240a8c2e902a306040a8c1cb02a3160c0a8c94d02a306140a8c1d102a306e40a8c20902a326cc0a8c9b502a31dfc0a8c66302a314d40a8c4bf02a325dc0a8c1b702a108965b6822580ae0896194822580420562110c8fd044302fc110c00504432744110c9c904432734110c221044b07bc112c9cf044b13d4112c1f3044b0194112c215044b274c112c699044b089411dc597047707ac11dc0010c01089605f82258306089619a80ae84430014110c0bf044323f4110c9cf044313d4110c9d104430efc0c141ed8b2607b62d88680830727340c1c9c903071ebc0c1c9d50307058c0c1c8e30307168c2e24005800a060e4e4818393ba060e4e681838906060e05f8183830607b648f81ed806a1b0a0c1c9d1123d0606265818185562a020afc9d302bf1c140afc1e1032d03063dd80c193a603064bf8224800b057c002c523000b0304002c9d5000b0e8c002c335000b358c002c9cf000b13d4002cc5b000b2fdc002cb6d000b142c002cc43000b04fc002c057000b19fc002c50f000b2734002cd77000b0194002c401000b37c4002c0050303057c0c0c401030337c40c0c9cd0303273c0c0c0c1030327540c0c335030313d40c0c3a30303358c0c0cc4303032db40c0c0570303316c0c0c723030330240c0cbf70303036c0c0c50b030304fc0c0c67f030335dc0c0c065030323f40c0cc85030305dc0c0ca6303031e340c0c44b030302740c0c9d90303377c0c0c595030310c40c0c183030304d40c0c18103db367c0f6c62103db19b40f6c4ed03db06b40f6c3cb03db14240f6c98703db228c0f6c5930e79060e6bb81838746060e5b6818380ae060e28581839886060e09f818382ee060e33f818394c6060e04e81838b2a060e4e481838c6e060e291818397ee060e6048183939a060e5c181838946060e372818389fe060e55681838912060e16081838cda060e2768183835a060e1e581838a12060e4c381838da6060e6878452800b272c002cb85000b00140c1c135030708840c1c2c7030702740c1c595030723f40c1cc850307140c0c1c44b030706040c1c4ff030727640c1cddf0307367c0c1caad030710c411d4181801e0b0a0afc0c102bf358c0afcd7702bf27540afc3a302bf2db40afc50b02bf310c0afc13f02bf015c0afc67f02bf06040afcc8502bf09ec0afc59502bf27740afc9cf02bf13d40afc33502bf27240afc9cd02bf112c0afcddf02bf298c0afcc0902bf2fdc0afc0db02bf316c0afc72302bf1e340afc59302bf12240afc2c102bf01940afc9d902bf10c40afc15f0307120c0c1c5d3030707cc0c1c6c3030718040c1c2ad0307179c0c1c503030737c40c1c3b5030719b40c1c6d30b790606060818193aa060619a8181939e06060f6818189ea174a002cc5b000b310c002cb85000b0bcc002cb6d000b015c002c723000b2fdc002cc09000b2734002ca87000b13ac002415f93a2247a060c9cd018302fc060c9c90183238c060c0c102bf0d1c0afc34502bf0cd40afc4a5030103060af80c18182060e4e78183830609be0f9826f939209be488826f8c0209be156826f826a272a0c1c9cf030713d42e9416d914605b20c0c9dd03031b040c0c9c90303168c0c0c21103031be40c0ca7d0461057e4e4815f939a057e2d1815f817e057e471815f93ba057e4e8815f82be060619a8181894a060637d818193b206064cc8181846225220afc9d102bf204c4e740c18182057e1a3815f868a1802060c0c102bf02fc0afc9cf02bf27240afc9cd02bf168c0afc7a502bf238c0afc5e502bf21dc0afc9d302bf06cc0afc53902bf13d40afc9dd02bf))) (q (q (ReplayFast.packedGroup 6 0x1364e9804d87be013629d804d96de0136091804d9b3e01364ec804d9bbe013601e804d97ee013628f804d8ae60136691804d9be6013613b804d9ac20136052804d9a1e0136642804d87420136531804d8c3a013620f804d8c4201360c4804d8f0e0136225804d9be60136006804d8a3e0136687804d8fb60136052804d990a01362b9804d97ee01365b7804d933a0136604804d824601361d0804d94c6013630e804d883e0136310804d9a4601364ed804d831201363c3804d93a60136701804d9c0a01361fb804d8f0a013622a804d8fce013651e804d93fe0136451804d809a09fe308827f84fe115e62184b0889719b4225c4ed089702f4225c3cb08971424225c9870897228c225c1e9089727fc225ca3d089708ec225c01f089728ec225cc4309610f8e531859286f3212c1bcc9d106f317cc1bcc3c506f30d341bcc2b306f31a7c1bc418997ee06263ed8189933a0626604818996de062606d81898ae606266428189988606221efc69d13bd08de2d58a5c807b274c01ec00d007b212c01ec51f007b15cc01ec9db007b277c01ec4f1007b348c01ec277007b358401ec7db007b274401ec0a5007b343c01ec99d007b302401ecc85007b1b6c01ec211007b316c01ecb85007b082c01ec013007b115c01eca63007b187401ec955007b00f411bcd9f046f14ec11bcb6f046f0f6411bc2ab046f102c11bc691046f1e1c11bc41f046f08dc1efc9df07bf12341e0423798b608de00682378a3e08de6f982379a1e08de3ed8237990a08de4ec82379bbe08de310823787be08de6f98237801a08de28f82379a4608de4e9823793b608de68782378fb608de64282379c0608de70282378f0a08de22a82378fce08de51e823793fe08de4518237809a08de3088237988608da1efc66d07bf0e141efc4ed07bf27fc2af43c1809618021cec7db073b27441cec7a3073b1a5c1cec8ef073b15c41cec50d073b207c1cec81d12990e1662d8385988606da01ec7db007b274401ec7a3007b1a5c01ec00d007b212c01ec483007b00dc01ec9df007b0f5401ec0a7007b0cb401ec465007b285c01ec1a1007b00f41c2c1310a0908464e882118f4608462f982118ea6100a0bec16302fb17940bec699143100663c380199aee006201ec483007b1f6c01ec9d1007b276401ec9d3007b231401ec037007b0f5401ec9bf007b026c01ec445007b22e401ec8cd007b0c0401ec291007b182401ec96b007b034c01ec03d02fb05f4108c2eb04210dd6140837587aa09e20a0c81b028305041bac03f06eb0a141bac41706eb1a2c256427793ba09de00682778a9a09de1b581e2842317d4108c5e501d1003600689dc83af2ab40ebca3d03af16d40ebc5f703ad028e24180a3806e028e3ed80a393a2028e1e780a3861a028e10880a384e2028e34780a38f52109a006c9df001b2754006c1e3001b0a0c006c601001b11fc006c00d014707cc2c740458fb601164e88045808a028e051827686df078c1b7c2830c010da64e8836983c20f121b1c9d306c7033c1b1c6b70b9d0d5e0a6835780f20d5a026c04d06c7261c1b1ce0306c71934283435780e2149a1a4c1e306930a0c304417b852205ea0dec1bd139d0cc64e983318ad224a2194c9d506530bd4194c8b706530c24194c39d065316843ef432193ba0c862398321891e15ba119c9cb046717cc2db415b80b2149a046c9db011b056c046c817011b08cc046c08d034d006617c801982420062161cd7705871cf4161c61305871e0c161c3a9058735fc161c81107c508fe3cd89d28403274c100c2010e4907a64ea81e9827607a609281e9831607a62d581e99ac207a64ff81e9890228f20edc82903b501864e9806191de01864ed806192fe01864e78061875a018638880619342018633d806180c207a64c281e981be07a62d981e992da08fa0c0c38503d5052638b853680fb277c03ec33500fb24dc03ec14900fb040403ecc5900fb13d403e4149970605266218149829224da073c9d501cf0984073c0e703031a0c0f441498292060616180a8822f28f408bc5ab030100ce08b80328083275c020c0570083082c020cb6f00832e14020c8e306e900666bb80199ac200664ea80198e7a006630980198032291a019c03300830c84020426d939e09b6136832983160ca64d1871c85f3358417cc17105f31e1c17ccd6105f3275417cc73d05f3184c17cc63f0315005e5b780179812005e4e58017970a005e2b98017802e0be615582f993e213ea137c05704df3024137c80f04dd0bce60482f384d61b92161c63d13e10aae5c282ab84160aae60482ab87b209be37b826f8f96280a135cc0904d72abc135c19904d718f414c4101820209ae3a48a0284cf272c133c8f70cdd09964ee826588f609960d48884848f085413541c98a3a07260e48356847b35dc11ec3a3145908ee51e823b8392114a097c9ff025f0f7c30d410197060406080812f825e272a110c6710443255c110c6df0c6506de69181b789e606de3c381b6840f1904103c61d040f007c103c5ab040f1764257409f800a027e4e9809f91de027e032809f900a027e4e4809f82aa027e04f82078b2e26120f6c9d503db00140f6c9c903db121c0f6c80b03db0bd429b4005800a277a0efcd8b03bf36340efc4b903bf08f40efc51103bf22b40efc8a703bf25dc12341cd8e92) (ReplayFast.packedGroup 6 0x34e3f780d3838e0ffa01ec7db007b274401ec007007b272c01ec3c51221001e4ef800793b6001e003803d891a0f02003c9df000f001c01ec69d007b367c01ec9db007b09dc01ec00d007b1f6c01ec9d1007b267401ecc09007b321401ec9d9007b377c01ec03d01a70cb4069c03901a7310c069c91101a70a34069c04d01a7015c069c20b01a72dbc069c2ad17090136687804d9a4601363c3804d9aee01364e9804d9be601364ed804d9ac2013633f804d94c6013613d804d8b2601361e9804d80320136310804d914601364c3804d8cfa0136276804d809a06b2041c483010700dc041c7db01072744041c7bf010717cc041c3c501070d34041c2b301070dd4041c6a3010722fc041c6c501072534041c59b01071a24041c0c701071d14041c43d010701e4041c52701070414343404d87960136284804d885a0136701804d9c0a01363c2804d8efa013622a81da807b003401ec9d9007b266401ec9df007b001c01ec69d007b367c01ec085007b120c01ec037007b276c01ec4f1007b09dc01ec7db007b274401ec0a5007b343c01ec99d007b302401ecc85007b1e8c01ec6db007b084401ec667007b2e1401ec5eb007b004c01ec01d007b298c01ec61d007b00f4026ca85009b1534026c04b009b0904026c0af009b1824026c8bd009b1104026c4c9009b01cc026c56f009b0c84026c465009b0a74026c2a7009b0954026c40f009b1254026c19b009b0684026c5e9009b0bac026c43d009b0314026c083109100f64ec803d93a600f63ed803d93a200f601e804d82fa2dba01ecd23007b1f6c01ecc85007b267401ecc09007b1b6c01ec9db007b277c01ec4f1007b084401ecb85007b004c01ec5eb007b007401eca63007b255401ec20b007b316c01ecddf007b276401ecd77007b15cc01ecdf3007b358401ec3d9007b0aac01ec40b007b1a4401ec787007b006401ec3db007b0e1401ec8a3007b0b0401ecd7f007b261c01ec67d007b13b401ec0bd007b0f2c01ec509007b10b401ece03007b381401ec785007b296c3be40078906001e01b800793b6001e4ef800793a6001e13b8007801a001e3ed800793a2001e425800791de001e2a680078096001e12080078e72001e30480078ade001e23280078002001e0848007892a001e01e800789a2001e26a8007850a001e13e80078f22001e05c80078562001e48180079162001e07580078856001e3d18007833e001e0cd80078342001e12c8007800e013639a804d8f8a01364f2804d8842013610d804d8c76132201ec03d009b276c026c9df009b120c026c56f009b0424026c7db009b2744026c99d009b3024026cc43009b0a34026c911009b0034026c739009b0904026c32d009b26d4026c9b3009b212c026c51f009b15cc026c037009b274c026c277009b3584026cc85009b2764026cddf009b0134069cddf01a72764069c9db01a700f4069c9df01a7120c069c56f01a71254069c7db01a72744069c99d01a73024069c4f101a7310c069c28d01a71194069c00d01a71ce4069c24101a70cb4069c9b501a726cc069ca8501a7147c069c57301a700dc069cd2301a737cc069c27701a73584069c0a501a7343c069cc8501a71e8c069c6db01a70844069c8bd01a71414069c19b01a70684069c66701a71104069cc5b01a72e14069c25501a71edc069c07301a71684069c4c901a72dbc069c2ab01a7082c069c80f01a710f4069c60301a7060c069c1b701a7081c069c3d501a70f9c069c3dd01a727fc069c41f01a7367c069c8a301a70b04069c98701a719f4069c4ed01a706b4069c3cb01a71424069c21f01a704b4041404d97ee013601c804d807e0136148804d8f8601365b7804d80ae013633f804d94c6013613d804d8b26013620f804d809a034e6cf80d38c42034e05480d3970a034e3df80d38ad2034e21380d38daa034e3d080d381ea034e29b80d39312034e2d083308153348c054c9d3015337cc054c9db01533584054cd0f015307a4054c8a30153261c054c67d015313b4054c1ad01530f2c054c509015310b4054c3f701531df4054c0b5015312c4054c80901530ed4307404d9096013601f804d852201363e1804d82120136241804d806e01361ea804d814e013645b804d91960136180804d84620136069804d80e60136098804d86520136074804d8432036201ec00d007b212c01ec51f007b15cc01ecd23007b274c01ecdf3007b276c01ec277007b358401ecd0f007b1f6c01ec9d1007b267401ecc09007b321401ec03d009b2fdc026c04d01530e0c054cc4301530a34054c27f0153367c054c53b01530de4054cb6f01532e14054c057015302a40a0c3a1028306240a0c183028309ec0a0c7870283107c0a0c3df028300f40a0c00d0283212c0a0c9db0283050402643df9bc20f7e31083df8cda0f7e27683df817a0f7e1e583df8a120f7e4c383df91460f7e4ff8237947a08de11d8237803e08da0a0c9df028313c40a041e98f0e07a66b081e983d20f7e4ff83df947a0f7e11d83df803e297213fc4450781013601e804d97ee0136006804d909601362b9804d93a6013613b804d9ac201363ed804d93a201364ce804d98120136642804d87be013629d804d96de0136091804d86f201365c2804d874201360c4804d87c601363ed804d93a201364ce804d98120136006804d9096)) (q (ReplayFast.packedGroup 6 0x2de64280b783d602de4a680b78b3602de2ff80b78a6e02de0ba80b7816e03e610a80f989be03e60f580f98bfe03e624180f9933203e62cd80f98a6e03e60ba80f9929a03e60d980f99aee03e621880f99ac203e63dd80f980a603e653180f98c3a03e64aa80f98d2203e61e980f98c4203e601680f99be203e633680f989da03e60d680f9879603e628480f9930e03e645180f9858603e6121873c816f02dc07cc48301f3276407cc99901f3277c07cc9d301f325fc07cc01101f30f0407cc6c301f315bc07cc65d01f3070407cc23101f310cc07cc3b701f30a4407cc8b301f3229c07cc1c501f322443c040b79be202de02880b796de02de3d280b791c602de21380b7846203e2028c01300a335dc028cd6100a30e84028ca6300a31874028c95500a316fc028c3d300a31884028c66d00a313b4028c1ad00a30f2c028c50900a3261c028c8a300a30064028c73d00a319e43af402d8ee200b63dd802d84aa00b64ef802d89ea00b6241802d933200b61e0802d829e00b6190802d8ade00b632e802d846200b621b802d886600b624a802d8ab200b6115802d87d600b633b802d841a00b6028802d812200b605b802d881e00b601681a681d32744074c9d901d3137c074ca5901d30854074c99901d325fc074c69701d31e8c074c66701d30364074c81f01d3159c074ca0b01d3154c074c6b501d31abc074c46101d30bc4074c6d701d31fbc074c77f031903660c089d081a70034069c9d301a7001c069c9d901a7137c069c7db01a72744069c21501a7277c069c27701a7212c069c0cf01a723bc069c08301a707ac069c59b01a717fc069c48301a72764069c99901a7034c06cc28101b308c42b7408393a2020e4e9808389be020e10a8083819e0602035c9df00d70034035c27700d7001c035c9d900d713d4035c9d300d71f6c035c9d100d72674035c1b300d7120c035c03700d7137c035ca5900d72664035c97f00d7049c035c9df00d70034035c27700d7001c035c9d900d70364035c4f500d7274c035c7db00d72744035c99d00d706cc035c4df00d72964035c43100d70854035cddf00d7348c035cd6100d70294035cd0f00d73024035cc8500d715cc035c69d00d7367c035c06b01072aa4041c8550107044c041c3690107091c041c6c501072614041c20f01072e14041c51b01070104041c57701070954041c05301070e34041ca6301071874041c0f5010737c4041c0e901072dbc041c7a501071a64041c32701072fdc041c87301071eb4041c05501072abc041c075010712f4082406b801a01ae13b806b800e01ae4ec806b81b201ae4ef806b8d3a01ae27a806b93a601ae26f806b8fb601ae4e8806b94b201ae4cc806b8a7601ae03580838f7e020e041812b869a170a035c00d00d7001c035c9d300d72764035c27700d70364035c9df00d71a74035c12d00d71f6c035c9d100d72674035ca5900d72664035c06b02571c04095c7bb0257091c095c8ed02571a24095c5ff0257209c095c737025504b63ed812d93a204b629d812d96de04b66cf812d8ae604b6218812d9bbe04b6096813f93b204fe006813f93a604fe3ed813f93a204fe003813f94b204fe1ba813f8d9604fe148813f84ee04fe06c813f93be04fe34e813f84f204fe46e813f91c204fe29d813f96de04fe6cf813f8ae604fe241813f806e04fe26f813f933204fe008813f827e05063518141952a050635081418d2e050643881418d8a05064a68141886605062cd81418d12050629b8141875e07e209fc9d9027f004409fc7db027f274409fc99d027f302409fc3d9027f2e1409fc057027f35dc09fc431027f377c09fcd23027f358409fc0a5027f343c09fcc85027f298409fc51b027f316c09fc053027f1edc09fc7c1027f0aac09fca63027f0ee409fc183027f1e3409fc61d027f15b409fc3d3027f006409fcbf7027f188409fc8a3027f18a409fc4ed027f02f409fc3cb027f142409fc623027f05dc09fcc4305e504b66f880e8824f272c093c7bf024f0da4093c569024f0f14093c34d024f170c093c59b024f1c2c093c855024f0df4093c6a3024f14dc093c689024f0dd4093c14d024f01e4093c301024f149c093c6ed024f0ff4093c3af024f1de416f4105988604fa07ac4f501eb197407ac43901eb1a2c2fe40e98fb603a64ce80e9981203a61ec80e980ae03a66bb80e99a4603a66b080e9814a03a668780e9990a03a662d80e980a603a615580e994c603a60c180e98f1a03a630e80e987a603a600c80e98c4205b206cc9d301b3276406cc4df01b31f6c06cc9d101b3296406cc21501b3212c06cc0cf01b323bc06cc37501b307ac06cc59b01b317fc069c9d301a72014069c48301a700dc069c9d901a72664069c97f01a71b2c069c30101a714dc069c29101a71cd4069c87f01a70bd4069c67101a72244069c0110eed001e4ee8007800e034e4ed80d3892e034e241856e800f001c4ee4063911a055a01ecd0f007b348c01ec787007b2e1401ec9d3007b358401ec177007b02d401ec1270399001e241800793b6001e4ef800793a6001e13b8007801a001e3ed800793a2001e4ce8007800e00f64e5803d8f7e00f62f9803d91ee00f62b4803d80c600f6133803d807a034e19680d38e72034e0ee80d38ade034e48880d38212034e19880d38eda034e46180d39166) (q (ReplayFast.packedGroup 6 0x34011c2150047008c016c54d005b105c016c4f5005b1b3c016c5d3005b07c4016c1f3005b22ac016c7a9005b061c016c56f005b0ac4016c1cf005b03ac016c02d0083274c020c4df00832964020c21500832664020c97f00831e8c020c66700830604020c5d500831b84020c81f0083159c020c55300830a5c020c815138500b605c802d833a216a011c7db00472744011c99d00473024011c9df00470054011c00d0047001c011c04b0047310c011c28d00471a74011cd9f004713d4011c9d3004706cc011cd770047137c011ca59004710c4011c215004715cc011c4790047348c011c27700473584011cd0f00473214011c023005b1f6c016c9d1005b1a5c3fb402397ee008e016802381de008e1078023869a008e3508023903e008e1238023970a008e28d80238082008e064802398b6008e557802384aa008e02980238e46008e1db80238132008e0f3802394c6008e13d80238306008e3c68023871a008e1e980238032008e07a80239146008e6f8802385a2008e336802389da008e05e80238796008e284802394ee008e0bb802385e6008e5b780238f4a008e193802390e6008e25680238f5a008e02a8023882e008e03a802380460812027c84b009f020c027c0b90add00b601b802d822600b60f5802d86ea00b6109802c809700dc025c9d30097137c025c7db00972744025ca5900970854025c84b0097033c025c375009707ac025c213005b23ac300401593be00563ed801593a200564ce8015800e00564e9801592fe005613b8015801a00564ec80159332005610a801594b2005626f801580d6005601b80158906005606c80158fb600564e88015933a00560068015800e00564e9801593be0056035801581a60056074801597ee005612280158d3a00566cf801589ea00560d98015890600564da8015936600564ec801589be00562188015842a00566ef801592fe005613b8015814a00566878015981200566428015802a00b645d802d918600b642a802d822600b6123802d8d8a00b62b3802d921a00b62bd802d84ea00b6075802d8ff600b6263802d900600b61c6802d947600b63fa802d80a600b6531802d8c3a00b607c802d955e00b606d802d970a00b65b7802d828a00b60838104802b1f6c00ac9d1002b267400ac00d002b001c00ac9d3002b277c00ac06b002b034c00ac0e9002b13d400ac483002b00dc00ac9d9002b137c00ac215002b266400ac97f002b09dc00ac015005b2e14016c7bf005b23dc016c02d00971a84025c0f70097227c025c83300971684025c8ad0a6d00b64e9802d8ad200b647b802d890600b64da802d936600b64bf802d83d600b64a6802d8b3600b62d4802d8a6e00b60e3802d805a012e351804b84e2012e063804b8462012e376804b9166012e33b804b8412012e3e4886e805b274c016c97f005b15a4016c8f7005b071c016c7bf005b2474016c2f1005b059c016c209005b0b7c016c6f3005b108c41940158fb600564e88015933a00560068015800e00564e9801593be0056035801581a60056074801597ee005634e80159b3e00562b98015836600566bb8015806e00564da8015936600564ec8015886200566ef801592fe0056691801584ee00566b08015814a00566878015981200566428015841600565578015816e005607780158d4200562b38015848e0056029801594c6005630e801592aa0056348801587a600563108015802a00b6069802d93a600b63ed802d93a200b64ce802d9a1e00b6052802d801a00b613b802d800e00b6035802d806e00b62b9802d93be00b634e802d9b3e00b605b802d903e00b60d9802d89ea00b64bf802d8ace00b613a802d8d4200b6074802d97ee00b64da802d936600b64ec802d94b200b6218802d933200b66ef802d9a4600b6604802d990a00b63bf802d8ee200b6025802d8fb600b64e8802d8efe00b64ef802d89ea00b6241802d806e00b61e0802d829e00b6190802d805a013e2b7804f8cba013e039804f8b46013e21b804f892a013e1db804f87d6013e106804f8122013e3ec843c809737c4025c05100972dbc025c5a30097238c025c22d009715d405f401585e2005636880158a5e005639e801591460056314801589da00560d68015879600562848015930e00566f88015809e005602580159282005206cc9cb01b31efc06cc8f701b3099c06cc12b01b3274406cc69701b3227c06c412b825a04ae089812a825b1a8444f412b93a604ae4e5812b8ad204ae47b812b8f7e04ae4bf812b83d604ae4a6812b8b3604ae29b812b838e04ae04b812b8d4604ae138812b818e04ae118812b8dda04ae459812b89ca21ba093cc5b024f0a34093cd77024f348c093cd61024f343c093c053024f1c8c093ca63024f09ec093c183024f0f4c093c621024f19b4093c4ed024f06b4093c3cb024f1424093c987024f228c093c019024f1cf4093c937024f3634093c3a90b710416156866881f3348c07ccd0f01f3255407ccc5b01f335dc07ccd6101f30fd407cc69101f3006407cc3d301f30b0407cc8a301f318a407cc4ed01f3310c07cc1ad01f3292c07cc3cb01f325e407cc1850a1102de60480b793a602de4ef80b781d202de5fb80b7955e02de10580b7890602de4e880b7936a02de4d980b793b202de26f80b7886202de10a80b7933202de6ef80b79a46) (ReplayFast.packedGroup 6 0x13d4019c08500670fcc019c68d00670a8c019c39900672274019c0c5006714dc019c3ff006701cc019c281006719dc019c43d00670c74019c3110067093c019c24d063100b64e5802d8d0a00b64ef802d89ea00b64e5802d91e600b62f9802d8f7e00b6241802d909600b640d802d911200b6232802d922200b62e9802d807e00b60c3802d852200b6345802d800200b60f5802d880e00b6254802d91ae00b60b9802d82ba00b6441802d896a00b61ff802d864619da011c61d00471904011ca6300473494011c05d00a500763ed801d804600763ed801d93a20076003801d801a00764ef801d802a007600e802d950a00b6015802d890600b6042802d89ea00b64ec802d8cce00b63ed802d93a200b63d1802d8d2e00b64cc802d8d9e00b6444802d842200b6232802d8d1a00b645e802d8baa00b60cd802d80fe00b6238802d84aa00b6019802d852200b610e802d85aa00b6230802d841a00b6024802d8d6206fa011c9d100471e8c011c9cb004717cc011c6cf0805007600a801d800e00763ed801d93a200764ec801d93be007610a801d89ea00763ed801d93a2007634b801d8d9e00762e9801d8fee007630b801d83e200760f9801d821600760228446802b001c00ac00d002b1f6c00ac9d1002b267400ac9d3002b25fc00ac015003b01d400ec9df003b005400ec479003b1f6c00ec9d1003b267400ec007003b274c00ec97f003b348c00ec277003b003400ec0a5003b343c00ecc09003b321400ec573003b008c00ecde1003b00b400ec9b3003b26d400ecc43003b0a3400ec041003b13d400ec69d003b174c00ecd9f003b077400ec8ab003b37c400ec7a9003b061c00ec68d003b11c400ec285003b161400ec2b1003b03ac00ec04b003b277c00ec015003b00b400ec041003b008c00ec4f5003b174c00ec8ab003b061c00ec68d003b0a1400ec585003b03ac00ec479003b0ac400ec56f003b077400ecdf1003b1a7400ecd9f003b1f6c00ec9d1003b1b3c00ec9d3003b267400ec1b3003b310c00ec00d003b1ce400ec9b5003b26cc00eca85003b378400ec573003b001c00ec277003b302400ecc85003b1e8c00ec6db003b084400ec8bd003b2e1400ec255003b082c00ec903003b067c00ec421003b01dc00ec01d00ab04dc02ac17900ab0ff402ac8bb00ab230c1c0401d9ac20076146801d8bd6007600e805584f601566bb80559a1e015662d80558e4601560c1805587a60156310805580aa01ae39e806b914601ae4c3806b807a01ae316806b901201ae276806b9afe01ae0d6806b836e01ae1e5806b901e01ae284806b96de01ae235806b878e01ae2ab84a080972fdc025c04b00d70914035c8bb00d7230c035c73500d70eac035c58100d72e14035c09500d70cbc035c83b00d7082c035caaf00d701ec035c5a700d71164035ca3b00d709ec035c0f900d701ac0284075939601d63df80758be601d61aa807591ee01d62b4807584ce01d6096807581ba01d608980758b86012a035c03516dd01566c580558f060156226812680830054020c00d0083212c020c04b0083274c020c8ef0083001c020c80500830034020c84b00830054020c9df00831f6c020c9d1008300b4020c73900832a14020c47900832674020c97f008309dc020c697008313d4020c6cf00830844020c8bd008322ac020c2550083061c020c68d00830a14020c58500830ac4020c38900831cd4020ca0900830124020c31300831334020c847008322cc020c179041100f6311803d8c5a00f6276803d835a00f61e5803d8a1200f6216803d9c0600f6217877c805b008c016c573005b277c016c015005b001c016c277005b0034016c7db005b2674016c041005b1a74016c02d007b015401ecc09007b310c01ec28d007b367c01ec9d1007b321401ec853007b215401ec6c5007b0da401ecb85007b082c01ec67f007b298c01ec27b007b348c01ecd0f007b255401ecbf7007b310c01ec9df007b13d401ecd77007b378401ecd61007b321401ec9d1007b1b3c01ec5d3007b0abc01ec1dd007b00e401ecb6f007b37c401ec787007b164c01ec019007b0f6c01ec2c1007b228c01ec987007b18b401ec4ed007b02f401ec3cb007b142401ec42d007b380c01ece05007b1df401ec45b007901560168055802a0156025800c805b1f6c016c9d1005b0054016c9d3005b06cc016c023005b0034016c7db005b2744016c697005b277c016c4f5005b22a4016c6cf005b174c016c7f7005b061c016c617005b1a6c016c5f5005b17e4016c68b005b0954016c001005b00b40f54041801a010600a804190960106020804b93be012e40d804b9152012e05c804b830e012e142868c80830034020c9d30083001c020c84b008325fc020c39d00830104025c00100972074025c35d00970124025c5c70d1901063ed804193a20106006804193a6010600a8041909601060118041836601061ce80418d2e01060038041819e01064a68041866e010608580418c2e010612a802d93be00b627a802d8fb600b64e8802d8db600b63d1802d806e00b623c802d8e7200b6454802d894e00b60cf802d830e00b60d0802d80e600b6130802d8d1a00b6076802d822a00b6238802d850a00b6102802d80ee1082011c9df00470054011c47900471f6c011c9d100472674011c0070047274c011c97f0047))))) (q (q (q (ReplayFast.packedGroup 6 0xa63c380298bea00a64ee80298db600a62418029806e00a65fb8029981200a600980298b9200a6531802992aa00a605280298c3a00a66f980298d9600a645f8029805200c66cf8031806201061928041850a01061c180419ac201062df804187b6010600c80419146010616880418cda0106020804593b601164ee80458fb601164e880458db601164e580458e02011620b804593be01162778045895a0116022804b8d860352020cde10083261c020c5090083119c020c3cb035900c64ed803193ba00c64e58031800e00c60068031802a00c601480319b3e00c63ed803193a200c62418031917e00c636580319aee00c66f980318d8600c66ef803193b200c668780319a4600c64e780318a4200c63ed8031990a00c64e88031933a00c64e580318ae600c662c8031970a00c62f2803196de00c61378031926e00c63c38031950a00c62fa80318db600c601b803197ee00c66048031802600c62e4803194c600c64aa8031814a00c630e80318f7600c63808031884e00c606a803192b200c6018804181ca010602c804185d6010641e804186da01064088041843201066b0804180da010617c80418b7e01060bb8041914601061ed804194ee01063be804185a20106314804080933584024cd0f0093348c024c7870093274c024cc590093273c024c4ed009306b4024c3cb00931424024ca77009305dc024c06d00932094024c35b00931d24024ca0700931f9c0b740458e8a011632986c080831424020c3d70057381c015c2d3035900a634e89de802b1f6c00ac9d1002b17ec00ac5f9002b2a1400ac9d3002b273c00ac7bb002b1c0400ac84b002b277c00ac8ef002b0eb400ac69d002b0054014c281005315e4014c0fd00531a7c014c6750053191c014c42700531c54014c71700530fa4014c8810053220c330401593ba00563ed801593a2005654280158e0200564e9801591de00562f280158bf200562fa80158906005601b80158f7600563658015917e00561808015802a00a624f8029933200a6208802993b200a6175802987fa00a64ac80298d3e00a60b080298d8a00a64c28418802b274c00ac8ef002b1f6c00ac9d1002b17e400ac9dd002b120c00ac701002b0054014c69f00531dd4014c6c5005321c4014c98500531ffc014c10900532514014c581005314944ca4015852200564e9801591de005642580158fb600564e880158bca005654280158bea005601b80158f7600563808015884e005606a801592b2005607280158262005602c8015823a00561b680158a6e005623780158792005617a801590fa005645a801588a200562b0857e801b273c006c9d5001b2774006c7db001b2744006c701001b00dc006c5e5001b17d4006c911001b0d24006c0d505b5001e4ee8007800e00360068015802a00a64eb802987aa00a63ed802993a200a64ce8029879a00a61018029876e00a64e580298f7e00a64888029806e00a62418029911200a640d8029860200a6513802993a600a62b48029908e025a00ec809007900564eb801587aa00563ed801593a200562fa8386801b277c006c9db001b001c006c9d7001b0f54006c7db001b2744006c99d001b13c4006c3cd001b0e1c006c911001b1d4c006c203001b0c84006c3b7001b17d4006c0ad001b272c006c7bf001b1034006c8bd001b1504006c251001b00dc006c483001b201c006c09b001b1004006c609001b0d24006c301001b11b4006c9d3001b0a14006c093001b02cc006c569001b025c006c05b001b0234006c545001b071c006c83b001b021c006c57d001b1fe4006c391001b032c006c029001b1174006c0e3001b117c006c05f0765001e4ee8007802a001e003800d93be0036209800d915200360c3868c800f1f6c003c9d1000f2444003c041000f367c003c7db000f2744003c045000f26d4003c9b3000f0054003c00d000f09dc003c007003b0074015c02b0093272c024c9df009313d4024c401009337c4024c48300932674024c5f300931efc024c0a50093343c024cc8500930844024c9df009313d4024cc0900932e0c024c0130093082c024c9cb00931194024c8890093174c024c1870093310c024c03900931a2c024c67f0093298c024c61d009300fc024c54700931574024c15d0093021c024c5e10a5501063ed804193a201060228041936a01064d98041801a010613b8041800e010600a8041803a01060158041939601064ce80418f7e01064ec8041933201061ea8041918e01061f68041887e01060078041879e010645b80418e7e0106151804187fe0106488804192de01060208286808b00ac022c9cb008b1f6c022c9d1008b24441e24041824201062ae804190ce0bc201fc9d9007f10c401fcddf007f35dc01fcd61007f05c401fc3d3007f188401fc66d007f13b401fc1ad007f0f2c01fc509007f261c01fc8a3007f1cf401fc6a9003100ae00e802b802a00ae4ef802b805600fe09a868c80671424016c3cb0359007600e802d93be00b600a802d915200b60c3802d88261a3200ec01d005b001c016c00d005b1f6c016c9d1005b2764016c99d005b0854016c999005b0054016c277005b00b4019c01500670034019c9d90067277c019c01d006700ac019c483006700dc019c9990067212c019c27700671534019c81b00671274019c03f00670a44019c7c30067) (ReplayFast.packedGroup 6 0xb6003802d939e00b636d802d890600b64e9802d8ad200b63dd802d8e0200b64ea802d8e0a00b6016803193b200c60188041936601064da80418ade010646280418d8601064ef8041805e010636a8041897601062138041852201064c280418f4201064378041866201060ea80418b4201062d780418a62010626d894a8053010c0144031939e00c638280318fb600c64e880318db600c624180318be600c63dd80318e0200c63da8031876200c6344803191da00c63868031896600c64138031816200ba016c9cf005b2754016c705005b1b6c016c9d3005b15a4016c9dd005b2744016c7bb005b1c04016c999005b00b4018c9b3006326d4018c46500631ea4018c427006315bc018c7a100630424018c6d5006312ec018c985006321bc018c33100630754018c02f00631684018c5310e9900b64e8802d8be600b6380802d91da1192006c9cb001b0dc4006c9cb001b15cc006cb85001b2774006cdf3001b276c006cd23001b274c006c7db001b2744006c99d001b001c006c9cf001b1eec006c701001b0294006cd0f001b3024006cc85001b1b6c006cbf7001b120c006c00d005b00c4016c9d5005b00b4020c9b3008326d4020c46500831ea4020c17f008300d4020c42700830354020c56f00832dbc020c7a100830424020c02f00830a44020c04900830a04020c3d500830f9c020cd9f00830104022cd0f008b348c022c007008b273c022c521008b1f6c022cc85008b2744022c99d008b272c022c573008b3164022cb85008b2774022c9db008b1b6c022c483008b1194022c7a9008b00d4022cb6f008b09bc022c937008b1e1c022c031008b3584022c9d5008b15bc022c02f008b0124022c2f7008b34e4022ca3d008b0f54022cd9f008b0294022cc09008b004c022c5c9008b298c022c61d008b2554022cbf7008b16fc022c3db008b1254022c321008b1c04022c0d5008b05fc022c037008b082c022c0450097310c025c26b009725e4025c25b00971844025c61b0097228c025c2d10097012c026cddf009b106c026c285009b1344026c28b009b069c026c819009b2124026c1d905d901064ec80419bc201061c18041850a0106268804180a2010640c80418f220106425804180820136130858880972754025c01300970134025c51f015101264ed804993ba01263ed804993a201260038049939e0126241804993be01262b78049892a012619080498e02012623280498f52012606a80498f7601262138049806a01260bf8049806e01264e58049887a01260398049808a01264ec804991d6012640c8049890a012602c80498ed6012608c80498236018a022c007008b273c022c521008b1f6c022cc85008b2744022c99d008b272c022c573008b3164022cb85008b2774022c9db008b1b6c022c483008b0034022c02d008b1194022c7a9008b00d4022cb6f008b09bc022c937008b00c4022c9d5008b15bc022c02f008b0a44022c109008b1eec022c701008b109c022c7a1008b26d4022c9b3008b3024022c013008b082c022c9d3008b2664022c94b008b0114024c69d13bd01166cf8045808201160a780459886011620b80459bbe0132020c9cf00831eec020c3ad008303cc17a402d939e00b64e5802d806200b66b0802d93aa00b64ee802d8fb600b64e8802d933a00b636d802d890600b601b802d97ee00b6691802d9a1e00b6642802d981200b65c2802d802600b62e4802d94c600b64aa802d814a00b630e802d8ae600b66f9802d93a600b63dd802d8e0200b6290802d98b200b628d802d881200b630a802d8d1200b62c8802d91da00b634f802d96de00b603c802d829a00b6089802d84de00b62df802d86ea00b649b802d8d9600b6293802d82b600b63c3802d8f0600b6053802d87b600b6621802d9b3e00b611b802d93fe00b6451802d85a200b6020802d988600b65fb802d93ba00b6691802d93a600b6290802d933200b60d4802d821e00b66ef802d872e00b64c3802d8c2200b6326802d901200b63be802c80832764020c8eb008326e440c402d885a00b61eb802c80632774018c7db0063120c018c03700631194018c3490063061c018c0a100632774018c48300632744018c70100632444018c47f005300d4014c0d505b900561f080158fb600564e880158db6005601b80158f76005638080158812005634480158b220056476801586ae23a2006c7db001b2744006c99d001b001c006c9cf001b1b6c006cbf7001b348c006cd0f001b3214006cc09001b2e14006c013001b1724006ca63001b2554006c0a5001b1874006c9cb001b15cc006cdf3001b276c006c521001b3164006ca85001b1794006cb6f001b09bc006c937001b1e1c006c00d002b0054014cd77005300a4018c3e100630f54018cd610063367c018c5bf00630f6c018c0190063228c018c2d1006300c4020c383008319b402440319b3e00c64e880318bca00c65b78031939e00c636d803197ee00c66f98031990a00c64ec80319bbe00c64c380318c9a00c6018804198b201064e780419a1e01062848041885a01061fb80418efa010603681768063119c018c3cb035900a6003802993b600a64e58029801a00a600a80299a1e00a66918029939e00a629080298fb600a6642802993a200a64ce80298ae600a662c8029970a00a62f2802996de00a61378029926e)) (q (ReplayFast.packedGroup 6 0x358400cc57300332fdc00cc03500332dbc00cc5bf0033148400ccc59003309bc00cc93700331e1c00cc3db0033109c00cc7a70033274c00cc97f0033054c00cc9d90033277400cc037003311e400ccde1003319ec00cc5c10033310c00cc2370033010c00ccd770033006400ec69d003b09b400ecd7f003b0b0400ecd9f003b0b3c00e404593ae0116222804588fe0b8a00fcc59003f273c00fca3d003f159400fc01f008b16ac29440438a5a010e42580438536010e17a80438e2a0522014c623005101064e9804192fe01064e780418cf601063dd80418e02010614d8041840200264da800880672764019c03700670f842704031806e00c6008803193b200c64ea803187c21382008c9dd00231f6c008c9d100232674008c9d300230034008c0070023273c008c03300230044018c7db00632744018c99d0063001c018c9cf0063274c018c00d006300c4020c2470083084c020c9dd06dd00463ed801193a200464ce8011800e00464e78011801a00460608011806200464ef80118d3a00466cf801193a600461238011806e00460af8011970a00463888011842600462b9801194b2004621880119a46004605280119a1e00466048011808200464ee8011939e004636d8011890600464e9801193a20046123801190aa004638080118f7600460de80118b360046388801194b200460608011933200464bf80118cf6004635c80118022010e3518043884a010e231804383fe010e2198043805e010e1048043914e05ea008c0110087274c021c97f008719ec021c9d100871eec021c1530087146c021c6a500870824021c7fb0087072c021c7b10087253c021c8af008722cc17740419be20106488804193ba01064e780418db60106241804197ee01064e880418f7601063808041990a010601a8041884e010606a80418a3601065b780418f4e01064da804180a201066ef804184ca01063608041850a0106017856e8067080c019c9cb0067120c019c6c3032d00c6006803193a600c60038031939e00c63ed803193a200c64ce8031808600c64ea8031808a00c64ea8031801a00c621880318fb600c64e88031933a00c64ee8031800e00c64e780318a4200c662c8031814a00c66878031990a00c636d803193be00c65fb80318d3a00c66cf8031806200ce01980419be201060248041806a01064ee80418fb601064e88041990a01064ce8041981201060528041800e0106006804193aa01066b1804187c201064e780418db601064ef80418d3a01066cf8041806201062188041806601066f88041874601066bb804197ee010633d80418e020106290804198b2010668780419886010614680418b92010653180418c3a01062ca80418082012e5b7804b8f4a012e0c9804b8096013601c804d926e0136391804d841601361df804d970a013627e804d84720782025c9d500970e8c025cd770097358c025cd230097274c025cd0f00971e1c025c17100971cf4025c8a300970b44025c66d009713b4025c1ad00970f2c025c5090097261c025ca770097377c025c23d00970d641bd404993aa01261d180499aee01266b18049981201265b7804980ae012609180499886012639180498cfe0126113804984be01262ca8040808b20bc4ef40439396010e0cb891080832754020c3a3008335dc020cd630083348c020cc090083015c020c0db00831c8c020c93700831e1c020c1710083045c020c73d00831b4c020c23d00830b44020ca7700530b24014403393aa00ce4ee80338fb600ce4e88033800e00ce4e780338db600ce2418033806e00ce1f28033801a00ce33d803393a600ce15080338bce00ce01980418d46010623480418866010624a8041891e01060788041849a010606b81aa80671f6c019c9d100672674019c6db0067120c019c03700671eec019c701006709cc019c42700670354019c6a7006701bc019c07100671b04019c14d006701e40f24031939e00c64ef8031842a00c64e9803192fe00c633d80318f7600c638080318a5a00c60308031819e00c647780318e2200c64028031934e00c600880318eba00c60f58031930a00c60aa80318d7e1d3a016c621005b228c016c66d0057261c014c4ed006500364ed800d801a00a6014802b93ae00ae1ea802b805a00ae691802b9a1e00ae3ed802b990a00ae003802b93a200ae4ce802b981200ae4ed802b93ba00ae006802b805200ae1b8802b970600ae009802b8b9200ae531802b92aa00ae052802b8c3a00ae105802b93ae00ae1ea802b9b4200ae4e9802b8ad200ae6f9802b939e00ae3dd802b8e0200ae290802b98b200ae1c3802b879a00ae2fa802b815a00ae1db802b917a00ae390802b8f2600ae488802b88ee00ae5fb802b9aee00ae206802b890600ae304802b869200ae557802b96de00ae236802b888a00ae4ea802b9ac200ae080802b812e00ae0c7802b82ba00ae6ef802b926e00ae2d5802b85f200ae0c5802b8fba00ae3c3802b82e200ae070802a805b2764016c387005b02b4016c4450c1100ae51e802b914600ae160802b9afe00ae4c3802b8c5200ae404802b8a1200ae3be802b88ce00aa014c7db00532744014c9dd0053001c014c9cf00531c04014c0370053120c014c02d00531194014c3490053130c014c7a9005305fc014c187005100b64ee802d8fb600b64e8802d933a) (ReplayFast.packedGroup 6 0x5400ecb83003b004c00ec5c9003b298c00ec61d003b272c00eca91003b35dc00ecbf7003b2abc00ec20b003b00dc00ec523003b148400ecc59003b0c9400ec7d7003b078c00ec3e5003b0dac00ec3a3003b276400ecddf003b0c7400ec31f003b0a0c00ec431003b034400ec515003b349400ecd9f003b255400ec3ef003b188400ec66d003b13b400ec1ad003b0f2c00ec509003b261c00ec8a3003b122400ec51d003b1e1c00ec039003b24dc00ec4ad003b280c00ec9f50785006600a8019800e00664e780198fb600664e5801993a200663808304802f343c00bc7db002f274400bc0a5002f321400bc007002f267400bcc09002f005400bcb83002f004c00bc5c9002f298c00bc61d002f004400bc9cb002f2a4400bcd77002f273c00bc6db002f2fdc00bcaaf002f082c00bc00d002f277400bc483002f00dc00bc523002f1eec00bc701002f148400bc9d5002f358c00bc325002f1f5c00bc1e3002f0e8c00bc595002f276400bcddf002f0a0c00bc431002f100400bcdf1002f11fc00bc0a3002f367c00bc621002f19b400bc4ed002f06b400bc3cb002f142400bc987002f228c00bc489002f2ab400bc171002f255400bc07d002f349400bcb6f002f0c4400bc51704e100560038015939e00563ed801593a200564ce80158022005633d8015801a00564ee80158db600562418015806e00563dd80158e02005600e8015802a005e54280178052005e3ed801793a2005e48880178022005e3ed801793a2005e4ce8017800e005e4e780178db6005e00a8017936a005e4d980178f76005e4ee8017803a005e2418017806e005e3808017806a005e213801781aa005e00c801796de005e3d08017802e007e687801f8fb6007e4e8801f814a007e642801f800e007e4ce801f9812007e091801f8b92007e531801f8c3a007e006801f8802007e6f8801f93ba007e061801f9b3e007e4e7801f8cf6007e241801f8f76007e290801f98b2007e2b7801f9112007e274801f805e007e129801f803e00c62b980318fb600c64ce8031990a00c601c8031926e00c62e980318dc60aaa00fc03f003f007c018c6e30d9900a64ec8029806600a62e080298c9200a63618029911200a62748029805e00a6128802984a600a60218029852200a614280298c0200a61f98029810200a600f802987f600a630f8029871600a61de8029880a00a610480298e2a00a638b802982860e4a00ac7db002b274400ac911002b0054014c9d900530034014c7db00532744014c0070053273c014c7bb00530044014c67b00531c04014c39f0053035400fc9dd003f1aec00fc3f3003f170400fc9ed003f222400fc601003f124400fc49d003f011c00fc111003f046400fc11b003f1c9c00fc88d003f212424540178f4e005e4e780178cf6005e3dd80178e02005e42580178012005e14d80178086005e38b80178e2a005e0a980178fc214da00ac9dd002b120c00ac015002f1f6c00bc6c313a100563ed801593a200564ce8015800e00560068015939e005636d8015806e00560088015803a005600a8017802e007e6bb801f8e02007e30a801f842a007e089801f8862007e6b0801f9a1e007e052801f990a007e604801f8812007e5b7801f8246007e2e4801f94c6007e30e801f8f76007e4ee801f8186007e6cf801f8ae6007e5fb801f8a42007e62c801f853e007e1cf801f884e007e06a801f8a36007e0a5801f970a007e155801f8f4e007e085801f94b2007e49b801f8002007e073801f9a4a007e1c7801f8f0e007e0b8801f8ec6007e1ed801f803e00a6014803182a200c66f88031892e05aa014c1df0053291c014c97d02a5005e4e88017842a005e4e780178e02005e30a80178cf6005e3888017934e005e0f5801786c2005e00b802993ba00a62418029880200a624d81c2802f273c00bc9d1002f1c0400bc615002f085400bc711002f07ac00bc7eb002f1eec00bc67b002f0a6c00bc751002f1adc00bc009002f044c00bc999002f0a7c00bc427002f035400bc37f002f156c00bc7a70fc1005668780158fb600564e88015814a00566428015800e00564ce8015981200564e78015881200565b78015824600562e4801594c6005630e80158db600565fb801581b600564ee8015801a00560088015803a005606180159b3e00562b980158906005601b80158a46005638080158a42005662c801587c200561448015864a0056019801583c6005600c8015802a005e6ef80178862005e52c80179332005e1af80178eea005e2fa80178be6005e62180179a4a005e29280179b16005e0668017970a005e4aa8017802e00a614c8029902200a63c3802992f200a60e48029852600a61ed8029860600a631080298bee00a61668029914600a64048028803b277400ec7db003b274400ec483003b275400ec6c300331f6c00cc9d10033001c00cc9cf00331b6c00cc00d00331eec00cc7010033109c00cc0d500331a9c00cc071003301bc2214011801a004620089da801b0044006c9d9001b0114006c7db001b2744006c911001b1f6c006c007001b273c006c9d1001b2674006c7bb001b003400cc701003300c400cc9df0033343c00cc0a50033321400ccc090033057c00ccb850033004c00cc5c90033298c00cc61d0033348c00cc95500331b6c00cc0110033030400cc0330033))) (q (q (ReplayFast.packedGroup 6 0xe21880038092000e20080039be2000e291800393ba000e36d80038816000e4e780039a1e000e0258003813a000e01580039b3e000e6ef8003805a000e27a800387e6000e04280038036000e6218003800600ba011cbf700472444011cb6d0047277c011c39b00473024011c12300471dec011c05700472724011c5ad0047203c011c3730047002c011cc850047298c011c2c700471d7c011c09d00470194011c43100472774011c0350047273c011cc5b004700ac011c2570047377c026402193ba0086241802191fe00860328021970a0086642802188620086024802196da00864ef80218736008660480218246008620080219be2008602b802193ba008623f80218906008629180218a1600864e48021806a00864e7802198b600863f6802183f60086015802194c600866ef8021808a008601080238e92008e01880238cca008e032802393be008e1cd80238ce2008e10c80238276008e4ee80239392008e01a8023939e008e01580239bbe008e642802396da008e60480238246008e02b80238fda008e53180238a16008e0fd80238862008e4da80239366008e20080239be2008e23f80238906008e2918023800a008e36f80238442008e1ca80238ed2008e68780238096008e01180299b3e00a6014803f80ca00fe5b6803f939200fe4bf803f92ee00fe692803f83fa00fe4aa803f901e00fe0eb803f88161e1a014c53500530954014c81b00531194014c029007f061c01fc1a3007f066c01fc1a1007f0b6401fc7d7007f153401fc31d007f0c3401fc311007f0c2c01fc2d7007f134c01fc4d7007f047c18c403197ee00c60868031813a00c640d803188ca00c62488031893a00c60c3803185b200c62a6803189a600c626b8031988600c60948031806200fe0a3803f89fe00fe0eb803f807e367a022c9dd008b277c022c39b008b2724022c035008b273c022c02b008b377c022cc85008b2db4022cc09008b048c022c057008b1fb4022ca63008b142c022c1fb008b316c022c065008b2e14022c431008b0124022c47f008b120c022c81b008b1194022c491008b1274022c187008b0b64022c54d008b134c022c4d7008b310c022c129008b0564022c199008b0274022c051008b2db4022c9df008b0e6c022c057008b142c022c1fb008b3024022c123008b1fb4022ca63008b0274022c9dd008b273c022c02b008b377c022c065008b10c4022c401008b37c4022c523008b068c022c7d7008b343c022c04b008b29ec022cd9f00890146281804c807f0ccc01f404d880201366f8804d8a460136687804d809601366cf802c809711fc025c33900970f44025c03f00970c1c40d40498092012e4ee804b890623fa024c9df00932724024c9cb00930194024c00500932a44024c2ad009313d41df404793aa011e4cc804793ae011e4ef8047800a011e4e480478412011e17a8047912e011e3f78047869e254a022c979005900de1a980368087193c692403f867202ea01cc9dd0073276401cc479007322a401cc28f0073136401cc41d0073019c12e4037939200de3d780378b0e00de1a88980805b13fc016caad005b0bec016c453005b16d4016c5f7005900ae37c802b830e00aa019c86313a100c601080318e9200be604802f990a00be05a802f92f200be5fb802f86ca0662006c2c100190076241801d803a00be2b7802f84c61532015c3a5155500a624e8248803f00941dd401598b6005669180158e4600563c680158f0e0052003c9df000f001c00fc9dd003f0d1c00fc345003f1b0400fc483082900664e88018803b277400ec353003b0cf400ec33b045d006601a8910802f277400bc0251151005611d8015822e00562758a4a80270c544ee401191de00464e880118bca004650c8011903a2182006c66d001b0b3c0154007800e00363ca800c800f277c003c011000f0034003c9dd000f1f6c003c9d1000f2674003c0070027273c009c6db0027120c009cbf700271eec009c0a50027343c009cc0900273214009c0150027272c009cb8300272a44009c3fb002717cc009c2bb0027005c009c019002726cc009c401002711fc009cdf100270074009c01f00271f6c009c9d100272444009c01d00273584009cd0f00271f6c009c9d100270294009cc850027001c009c99d00273024009c01500272e0c009c01300531724014ca6300531874014c0110053272c014ca91005335dc014c00d0053148c014c9cf0053005c014c0d100533494014c95500532ab4014c3d3005310c4014c6db00530064014c401005337c4014c47f005326cc014c7bb00532fdc014caaf0053082c014c2bb00531c04014c52100533164014c0350053109c014cb6f00531e84014c1010053077c014c93700531cf4014c787005328f4014cd7f00530b3c014c2d1005319b4014c4ed005306b4014c3cb00531424014c987005329dc014cddf00532024014c6bb005314546cf401f93b2007e6f0801f8df2007e2e0801f8c92007e4f6801f8d76007e361801f89d2007e28b801f8922007e24e801f84a2007e28a801f832e007e1e3801f96de007e6cf801f9a4a007e028801f8266007e1f3801f89aa122a00ec00d003b1f6c00ec9d1003b267400ec007003b273c00ec6db003b100400ecdf1003b277400ec47f003b004400ec017003b343c00ec0a5003b321400ecc09003b) (ReplayFast.packedGroup 6 0xe001801b8b76277a00bc9c9002f000c00bc8fd002f102400bc9dd002f273c00bc033002f07bc00bc483002f11fc00bc465002f061c2c740038006005e47e89d08007277c001c9c9000711fc001c01b0007275c001c003002f279c00bc5d7002f0d2c00bc0271395000e00280038006005e4ef80178036005e00e801791fa005e4eb801781fe005e09c801780ca005e09b8017856e005e4e7801793ba005e23f80179392005e3d280178b3a005e2418017802e00860028021800600864ef80218036008600e802193aa008644d802193ae00864ee802188fe00864e480218f4a00862ce80218906008603280219332008610a8021804200ae013802b87e200ae1a5802b88ea00ae015881a802f276400bc5c1002f005c016c58b005b1ce4016c02d005f009c017c285005f133c017c30b0e8100b64e4802d8f4a00b62ce802d939600b6227802080570a44015c74100570c2c2c2402193aa008609c802181fe008609b8021800a00864e4802193960086317802183da008620382e4803b001400ec9c9003b022400ec82f003b1c4c00ec3b7074d006e4e4801b8f4a006e001801b8b3a006e10b801b93ba006e241801b800a006e542801b8042006e44d801b91c6006e425801b83ee006e00e801b8006006e07f801b8272006e002801b80ca006e09b801b856e006e4e7801b9392006e3d2801b8042006e425801b8b3a006e0fb801b9136006e4ee801b8906006e00d802b90f200ae148802b86ce0bfa00ec01d005726a4015c5890057127c015c29100570bfc015c08b0e8100865b6802193be00861cd802180ae00866048021800a0086001802181fe008609c802180ca008609b8021856e00860298021939e00865428021805a008647e8021990a008653180218a1600860fd802198b600864ee802188fe008642e802193aa00866b180218056008600d80219bbe00862188021804200be6cf802f988600be687802f880200be6f8802f96da00be1cd802f80ae00be4e4802f826e00be09c802f89f200be291802f800a00be391802f926e00be04e802f809a00be1c7802f92f200be0eb802f833200be0218786805b0014016c9c9005b272c016c7bf0a9500860028021939200864608021867200861d38021866602ea001c9c90007000c010c9d50043168c010c9df004323f4010c9d100431e94010c021005b2764016c02f005b00a4016c02d00632724018ca850063238c43b402d93ae00b600b802d93ce00b2017c02f0063275c018c9c90063000c018c9df006323f4018c9d100632774018c02100632764018c0170063279c018c5c100631e94018c47f00632754018c5a30063120c018c0350063009c018c285006300c4267403593a200d616289ca80630c2c3a0402f800600be4ef802f873600be47e802f93a200be4e4802f93ba00be010802f93b200be1dd802f8a2e00be4e7802f8b8200be0c3802f911200be2c5802f88fe00be4ea802f800a00be542802f91c600be425802f804600be1708025827600964ee80259392009647e802593a200963d2802593aa00962d180258e7200961188025835e00963bf851880472754011c0050047212c011c9c90047238c011c5a300472774011c48300470bd4011c0ab00471624011c19f0aa100864e48021800600864ef802191fa00864e880218f4a008623f802193aa00862d1802180ca008610a8021803a00864eb80218042008e0148023804e008e00080238696008e2ee802c80432774010c483004323fc010c0030043277c010c39b004323f4010c9c900432754010c9d100430084011c00500470eb4011c66500470194011c01d0047275c011c99900471e94011c5a300472774011c483004700bc011c023004b241c012c465004b2224012c02500630af4018c4bf00631ee4018c13d102900be001802f93be00be47e802f803a00be4eb802f939600be4e8802f86820b12016c7e5005b023c43b402793ae009e4ee80278852009e1658027804a009a014c00500532724014c9cb0053175c24940238802008e002802391121692010c00300430074010c9d700430fb4023401d93aa00764cc801d800a00764e4801d91fa00764e8801d8f4a0076200801d8b4600764ee801d89060076032801d950a0076471801d9096007632f801d935200764d9801d936a00760da801d87f2007643b801d8f860076224801d83a2007644c801d8ce200763a0801d8dd20076191801d8c6600763b0801d852a00764bb801d8ad60076485822280072394001c021000723f4001c9c900072774001c4830007008c001c9df0007006c001c003003b277400ec005003b212c00ec01d0053006c014c00300530194014ca8500532724014c5a300531e94014c8e3005321dc014c005005307dc014c9dd00531f5c014c323005312d4014c665005300ac014c5870053120c014c037005306e4014c6b5005310ec3dc4023939e008e47f8034804323f44e8401b950a006e4e4801b8f4a006e4ef801b93b2006e01c86ee800723f4001cd6300070124001c0030037244400dc9df0037019400dc00500372a4400dc9c900370ab400dc4f5077d000e5c280038042000e011800396da000e4ef80038736000e60480038246000e3bd800380ae000e4e480038b5a000e407800386e6000e0058003990a000e5318003858e000e092800380ca)) (q (ReplayFast.packedGroup 6 0xe2788003800600364e9800d80ca00364bf800d93aa00362d1800d800a0036402800d93960036014800d91f600362b4800d83220036156800d8afa00362a1800d84d2003617487b080170034005c00b139d003647e800d939200363d2800d92220afa005cdf100170034005c00900172674005c8fd00173214005cb6d00173024005c00b0023000c008c9d300230194008c97f0023015c008c9c900232754008c5a300230014008c51f00233584008c9dd00230004008c9d700231e94008cda100232014008c50b0023004400acbf7002b036c00ac01b002b170400ac01f002b244400ac165002b1ce400ac7e5002b0afc00ac08f002b316c00ac317002b14e400ac231002b298c00acaa7002b0a9400acc43002b343c00ac723002b005400bc183002f04bc00bc41f002f228c00bc2d1002f006400bcde1002f005c00ec03d003b380c00ece05003b0f1c00ec459003b202400ec961003b08d400ec825003b184400ec85d0931006e5b6801b933a006e604801b8022006e5fb801b81b6006e6f8801b8012006e47e801b990a006e005801b80ae006e6b0801b93aa006e002801b80ca006e001801b93a6006e285801b93b2006e6ef801b8862006e02e801b9a1e006e18b801b94c6006e152801680331ce400cc4c10033166400cc9190033244c00cc9ad003301a43a940178002005e6d08017800a005e28f80178006005e691801796da005e2858017862e005e531801792aa005e3488017883e005e31080178cda005e2768017835a005e62180178796005e00a80178a12005e09788428023000c008c00900230034008c9d500232724008c5a300231e94008c9d300230194008c97f00232774008c0010023275c008c00500232014008c011002f007c00bc165002f1ce400bc7e5002f137400bc4a7002f023c00bc555002f1acc00bc559002f0b9400bc94d002f0c2400bc30f002f06ec0d8401193b20046282801185ce275a006c8fd001b00040b440098002002641780098fb605a2000c9c900030004004c5e5001323f44e8400193be00060068001801200064ec8001939200060328001800a0006000801193aa0046471801180060046067801193a60046425801193ba00463e7801191fa004600880178032005e4e780179152005e0c380178b82005e2d180178f4a005e43b80179222005e4bf801788fe005e0118017826e005e1708024801b23f44e840098012003647e89d080130014004c00100132754004c9c90013212c004c9990013058c004c00300130194004c0cf001325342f640019392000600080098bca002647e89d08003277c000c8fd0003000c000c9d300030194000c97f00030014000c9c900032744000c7a500032674000c233000300bc000c03100032674000c9c900032744000c0030003274c000c00500030194000c21500030024000c5df00030174000c0df000300040154009800600264e98009933a0026004800d8ad200365c2800d939200364e8800d8f4a0036032800d92fe003610a800d813e0036002800d819e00363ae800d886200365b6800d98120036005800d8466003602b800d990a00364ee800d89060036402800d9a46003662d800d80a60036531800d854a003600b800d8426003607d800d8b2e00362a4800d8e160036352800d805a0036195800d877e00360f8800d98860036232800d90360036300800d844a00360c3800d86760036141800d8b0a0036125800d803a00363dc800d809e003621a800d9bbe00365fb800d8a060036332800d9ac60036255800d9be200362cf800d896e00361da800d8a7e00362da800d8bee0036687800d8042003200bc003002f274c00bc99d002f002400bc569002f272400bc9d1002f1e9400bc065002f25fc00bc215002f027c00bc005002f033c00bc75d002f08cc00bcc85002f277400bc483002f23bc00bc805002f07d400bc6b7002f0d8c00bc1eb002f0e0400bc2a9002f343c00bc2b5002f0a4400bc7eb002f0bf400bcd63002f040c00bcc43002f2db400bcc09002f002c00bc057002f014c00bc003002f298c00bc2a5002f316c00bc723002f060c00bc41f002f217400bc001002f2e1400bc005002f019400bc0cf002f085400bc75d002f274c00bc97f002f272400bc02b002f37c400bc5a5002f006c00bc4f9002f167400bc80f002f066400bc015002f25e400bc5f7002f005c013c0271bbd005e03280178862005e0018017801a005e0108017802e2fda018c02713b100be4e7802f8e2200be15f802f881200be34f802f936600be04f802f83ea0102016c6bd005b1b24213402b91a600ae0f9860880132724004c9d100131e94004c0030013274c004c065001325fc004c2150013027c004c0050013033c004c75d00130024015c8ef00572014015c9dd0057144c015c2df005708fc015c19500572864015c94d0057165c015c549005726cc015c8b300570ddc015c343005700ec015c1d300571f5c015c84700570824015c85900571ba4015c9910349009e19a84c480431844010cc4304510076032801d8d4a00764e8801d842a0076001801d93a600764bf801d800a0076402801d939200762e1801d929a00760f5801d8d9200762cb801d865602ba00dc065003725fc00dc0050037241c00dc6bf0635005e19a801789ea1832001c003002f23f44e84003802e) (q (ReplayFast.packedGroup 3 0xe15f8003939e000e4ea80038b46000e002800380ca000e00880038016000e47e80039392000e3d280039222000e15f800380060036006800f8002003e4eb800f801e273a008c4830023004c008c47f0023206c008c46500231ce4008c241002310d4008c18700230ae4008c9cb00231f94008c08f002308c4008c26900232a9c008c1f30023158c260400f801e0cfa006c00b001b0024006c8fd001b2724006c7a5001b0004006c9d7001b2444006c2bf001b273c006c9d5001b168c006c9d9001b2664006c013001b090437840038016000e4ce80038012000e47e80039392000e3d280039222000e15f8003939e) (ReplayFast.packedGroup 2 0x4e68001800e00064ef80019392000600180018bb6000600080058ca200164e48005800600164e580058bae001647e89d08007000c002c8fd13a1000e4ef80038012000e47e80039392000e3d2800393ba000e000800393ae000e00580039222)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4040000001000000080000000000004000004008024000010200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4040000001000000080000000000004000004008024000010200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4040000001000000080000000000004000004008024000010200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 74, 77, 87, 98, 122, 175, 204, 234, 242] 0x4040000001000000080000000000004000004008024000010200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 49 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j3.mp hpred)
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
