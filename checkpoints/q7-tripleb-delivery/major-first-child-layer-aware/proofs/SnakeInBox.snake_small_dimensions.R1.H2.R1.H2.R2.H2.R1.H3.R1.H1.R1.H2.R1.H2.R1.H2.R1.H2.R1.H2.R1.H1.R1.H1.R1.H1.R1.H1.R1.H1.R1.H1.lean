import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0xfadee25c)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x161ebc576)) (leaf 0x1fa3ec798bb))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x12ce52278)) (leaf 0x1e234466891)) (.fork (leaf 0x13e2744d893) (leaf 0xc357f23c)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x110e1a432)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x13623445883) (leaf 0x2b3)) (leaf 0x2023f44087d))) (.fork (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x144e82286)) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16e2bc548a7) (leaf 0xdf5b724c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x106605262)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x151872)) (leaf 0x11620c05803))) (.fork (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x139e6c280)) (leaf 0x1b235c6a899)) (.fork (leaf 0x1be2fc4f88f) (leaf 0xd1d9c336)))) (.fork (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1388c0)) (leaf 0x19a324628c3)) (.fork (leaf 0x16a2644a893) (leaf 0xb255d2b8))) (.fork (.fork (.fork (leaf 0xd619431823) (leaf 0x14785e)) (leaf 0x1f63cc69873)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0xeadce252))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 21 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 50 6 (by decide))⟩,(up h 125 [126, 121, 93] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 35 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(prev h 27 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(start h 1 (by decide))⟩,(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 42 4 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(inc h 24 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 39 3 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1005f93f0)) (leaf 0x1ea2e45a8b3)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x1696cb594)) (leaf 0x5d03a))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x13466127c)) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0xca58d240)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x13683c)) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x12223c46889) (leaf 0x1de39c578a7))) (.fork (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x149e8c288)) (leaf 0x2023c4748d1)) (.fork (leaf 0x1622a452889) (leaf 0xe45c124e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1338b6)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x1021f43a86d) (leaf 0x1816fb2a8)) (leaf 0xee19c1b827))) (.fork (.fork (.fork (leaf 0x1a214427811) (leaf 0x13f677282)) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1422744c821) (leaf 0xd95ab248)))) (.fork (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x125643274)) (leaf 0x1d236464889)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xba56d236))) (.fork (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x15aeae292)) (leaf 0x1fa3d46a875)) (.fork (leaf 0x1822c4578ad) (leaf 0x12c828))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(prev h 22 7 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 52 7 (by decide))⟩,(filled h 28 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 37 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 43 7 (by decide))⟩,(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 62 [64, 58, 54] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 40 7 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 33 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 48 6 (by decide))⟩,(up h 122 [126, 106, 58] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x12f8ae)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x1656c3584)) (leaf 0x7))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x13165b27a)) (leaf 0x1e635469893)) (.fork (leaf 0x17627c4d81b) (leaf 0xc6d8623e)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x113e2026a)) (leaf 0x17a2d45689d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1ea3545a895))) (.fork (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x144858)) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ce2bc53827) (leaf 0x12781e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x10960b414)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x17a6ed2a4)) (leaf 0xba1340e80d))) (.fork (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x13be704de)) (leaf 0x1f23646a899)) (.fork (leaf 0x14227c4e891) (leaf 0xd5da4246)))) (.fork (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x12163b272)) (leaf 0x19231c62889)) (.fork (leaf 0x16a2744a815) (leaf 0xb6565234))) (.fork (.fork (.fork (leaf 0xe619c31823) (leaf 0x1566a5290)) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x17e2bc4782f) (leaf 0xeedd63aa))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 51 6 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 36 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 6 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 28 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(prev h 25 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 39 7 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 32 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 47 4 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1035ff260)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x16f6d729e)) (leaf 0x7506a))) (.fork (.fork (.fork (leaf 0x18e19c27847) (leaf 0x13766727e)) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x17e2844f897) (leaf 0xce595242)))) (.fork (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x13783e)) (leaf 0x1a631461883)) (.fork (leaf 0x1a228448889) (leaf 0x1ba354668c5))) (.fork (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x14d69328a)) (leaf 0x1ea3cc59873)) (.fork (leaf 0x15e2b45588b) (leaf 0xe75c738c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x10e615266)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0x112a23) (leaf 0x1568fc)) (leaf 0xea1942a845))) (.fork (.fork (.fork (leaf 0xe616c29813) (leaf 0x141e7c4f6)) (leaf 0x1e639c718a3)) (.fork (leaf 0x1c629c51883) (leaf 0xdc5b1360)))) (.fork (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x128e4a276)) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1b22644b889) (leaf 0xbf57723a))) (.fork (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x15e6b5568)) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1822c456891) (leaf 0x12d8aa))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(inc h 23 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 54 5 (by decide))⟩,(filled h 52 (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 38 5 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 44 7 (by decide))⟩,(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 26 7 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(conC h 8 (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 41 5 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 34 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 49 6 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0xfbdf03de)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x14c8e8)) (leaf 0x2023fc7d8df))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x12f65727a)) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1762744d893) (leaf 0xc4d82302)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x111e1c436)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x2bb)) (leaf 0x1da3345688d))) (.fork (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x145e84286)) (leaf 0x1e23a473869)) (.fork (leaf 0x1ce2bc538a3) (leaf 0xe05b924c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x132834)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x1776e72a2)) (leaf 0x12222408809))) (.fork (.fork (.fork (leaf 0xde17c2884f) (leaf 0x13ae6e4da)) (leaf 0x1b235c64859)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x123896)))) (.fork (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x11f637270)) (leaf 0x1ae324638c3)) (.fork (leaf 0x16a2744c895) (leaf 0xb4561234))) (.fork (.fork (.fork (leaf 0xe61ac33863) (leaf 0x153ea028e)) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0xecdd2254))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 21 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 127 [128, 125, 111] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 36 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(prev h 27 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(start h 5 (by decide))⟩,(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 42 6 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(pinD h 25 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 39 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 31 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 46 6 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1025fd260)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x16c6d129c)) (leaf 0x6b056))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0x13f8ce)) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x121812)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x11762744c)) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x14224446889) (leaf 0x1722dc5a8b3))) (.fork (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x14c69128a)) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1d22c454889) (leaf 0xe65c5250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x10d613266)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x184f022aa)) (leaf 0xee1cc1b833))) (.fork (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x140e7a284)) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x14e29451883) (leaf 0xdb5af24a)))) (.fork (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x126e46274)) (leaf 0x1da3346284d)) (.fork (leaf 0x111197) (leaf 0xbd5732e4))) (.fork (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x15d6b3294)) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1822c457891) (leaf 0xf4de2258))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 23 4 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 53 6 (by decide))⟩,(filled h 42 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(prev h 29 4 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 44 5 (by decide))⟩,(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 26 5 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 41 3 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 33 7 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 49 4 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0xff5f725e)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x1686c929a)) (leaf 0x5602c))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x13365f27c)) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x13a2544681d) (leaf 0xc8589310)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x114e2226a)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x15e27c4788b) (leaf 0x14227c4e89b))) (.fork (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x148e8a288)) (leaf 0x1fe3bc738af)) (.fork (leaf 0x15229c52889) (leaf 0xe2dbe37a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x10a60d418)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x17def42a6)) (leaf 0xba16c0e81b))) (.fork (.fork (.fork (leaf 0xa213c26849) (leaf 0x13de74282)) (leaf 0x1c23746689d)) (.fork (leaf 0x14227c4c821) (leaf 0x124898)))) (.fork (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x12363f272)) (leaf 0x1b232462889)) (.fork (leaf 0x1ae27c4c897) (leaf 0xb8569236))) (.fork (.fork (.fork (leaf 0xea1a432863) (leaf 0x149862)) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0xf0dda256))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 22 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 52 5 (by decide))⟩,(filled h 21 (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 37 4 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(inc h 28 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 43 5 (by decide))⟩,(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 14 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(prev h 25 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 40 4 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(inc h 32 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨⟨(up h 50 [49, 52, 58] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1318b2)) (leaf 0x1722dc53837)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1508f0)) (leaf 0x2402803004003004))) (.fork (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x13866927e)) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x17e27c4d897) (leaf 0x122894)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x11b62f26e)) (leaf 0x1a632c61883)) (.fork (leaf 0x1a625449883) (leaf 0x1ee3cc738e3))) (.fork (.fork (.fork (leaf 0xe619c32863) (leaf 0x14f69728c)) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1762b45582b) (leaf 0x1298a2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x10fe18268)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x15226444809) (leaf 0x1578fe)) (leaf 0xda1ac32863))) (.fork (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x142e7e4fa)) (leaf 0x1ce38c63867)) (.fork (leaf 0x16a2b4548a5) (leaf 0xdd5b3364)))) (.fork (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x13c848)) (leaf 0x1c2344668c9)) (.fork (leaf 0x1722844c889) (leaf 0xc157b2f4))) (.fork (.fork (.fork (leaf 0xe21a433865) (leaf 0x14b8e6)) (leaf 0x1ee39c6b877)) (.fork (leaf 0x16e2d4598a3) (leaf 0xf8dea25a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 55 1 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 38 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 30 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 45 4 (by decide))⟩,(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 27 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 41 7 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0xfb5ef3dc)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x1626bd578)) (leaf 0x2023f47d8dd))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x12de54278)) (leaf 0x1a233448851)) (.fork (leaf 0x17627c4e89b) (leaf 0xc3d802fe)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x11161b434)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x2b7)) (leaf 0x17a2b44e88d))) (.fork (.fork (.fork (leaf 0x1b21642a819) (leaf 0x145683286)) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ce2dc548a7) (leaf 0xdfdb824c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x107607262)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x176ee62a2)) (leaf 0x14620c11803))) (.fork (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x13a66d4d8)) (leaf 0x1c23646b8c9)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0xd2d9e33a)))) (.fork (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x11e635270)) (leaf 0x1aa334648c5)) (.fork (leaf 0x16a2744a893) (leaf 0xb355f2bc))) (.fork (.fork (.fork (leaf 0xe619431843) (leaf 0x152e9e28e)) (leaf 0x1e638c59873)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x12a824))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 21 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 50 7 (by decide))⟩,(up h 126 [125, 128, 110] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 35 7 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(prev h 27 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(start h 3 (by decide))⟩,(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 42 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 24 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 39 4 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 31 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 46 4 (by decide))⟩,(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1308b0)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x14e8ec)) (leaf 0x6704e))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0x134e6227c)) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3705009d1342504601c) (leaf 0xcb58f240)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x116e2626c)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x16224447889) (leaf 0x1622bc568ab))) (.fork (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1458da)) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1d22a452889) (leaf 0x1288a0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x10ce12266)) (leaf 0x1f62f45d89b)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x15587a)) (leaf 0x1622bc1882f))) (.fork (.fork (.fork (leaf 0xe616c2a853) (leaf 0x142854)) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1c22844e891) (leaf 0x12581a)))) (.fork (.fork (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x125e44274)) (leaf 0x1da3346584d)) (.fork (leaf 0x1ae27c4b817) (leaf 0xbc5712e0))) (.fork (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x14a864)) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1e22c4578ad) (leaf 0xf3de0258))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 53 1 (by decide))⟩,(filled h 38 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 37 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 29 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 26 4 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 29 [30, 21, 13] (by decide)),(inc h 33 5 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0xfedf625e)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x165ec4586)) (leaf 0x4e01c))) (.fork (.fork (.fork (leaf 0xa611c21803) (leaf 0x13e8cc)) (leaf 0x1e635c69893)) (.fork (leaf 0x17a2744d895) (leaf 0xc758730c)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x11462126a)) (leaf 0x17a2b44e83d)) (.fork (leaf 0x19a2b44680d) (leaf 0x1be35c4f897))) (.fork (.fork (.fork (leaf 0xc21742d855) (leaf 0x148689288)) (leaf 0x1da3345686d)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0xe25bd24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x109e0c416)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x153876)) (leaf 0x13a2540e815))) (.fork (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1418d2)) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1c22844f89d) (leaf 0xd65a5348)))) (.fork (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x12263d272)) (leaf 0x1b232463889)) (.fork (leaf 0x13e2644b893) (leaf 0x11b806))) (.fork (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1576a7290)) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x12b8a6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 22 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 51 7 (by decide))⟩,(filled h 13 (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 41, 1] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 28 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 43 4 (by decide))⟩,(up h 118 [102, 86, 54] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(prev h 25 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(inc h 32 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 47 6 (by decide))⟩,(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x103e003fe)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1706d929e)) (leaf 0x2102202402803004))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0x137e6827e)) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1be2fc5089f) (leaf 0xcf597242)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x11a62d26e)) (leaf 0x1a631c61883)) (.fork (leaf 0x340580a012223846010) (leaf 0x1b235c6a8d3))) (.fork (.fork (.fork (leaf 0x10aa13) (leaf 0x14685c)) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1762b4558a3) (leaf 0xe7dc838e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x134838)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x15224444809) (leaf 0x188f0a2ac)) (leaf 0xba16c2a853))) (.fork (.fork (.fork (leaf 0x1aa15429845) (leaf 0x14267d4f8)) (leaf 0x1ee39c71867)) (.fork (leaf 0x15a2a4528a3) (leaf 0xdcdb2362)))) (.fork (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x129e4c276)) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1722644a889) (leaf 0xc05792f0))) (.fork (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x15eeb656a)) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1622b448831) (leaf 0xf7de825a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(prev h 23 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 54 7 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 38 6 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 8 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 30 3 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨⟨(conC h 4 (by decide)),(pinD h 45 0 (by decide))⟩,(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 41 6 (by decide))⟩,(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 34 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 49 7 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0xfcdf225c)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x164ec2582)) (leaf 0x5))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x13065927a)) (leaf 0x1ae35469853)) (.fork (leaf 0x17627c4d893) (leaf 0x11f88e)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1358ba)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x2bf)) (leaf 0x17a2d44e895))) (.fork (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x146685286)) (leaf 0x1d239c64869)) (.fork (leaf 0x1ce2dc578a7) (leaf 0xe0dba24c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x108e0a264)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x152874)) (leaf 0x15222414809))) (.fork (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x13b66f4dc)) (leaf 0x1b235c4c859)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0xd4da2246)))) (.fork (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x139842)) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1aa2d44c895) (leaf 0xb5563234))) (.fork (.fork (.fork (leaf 0xd619c31823) (leaf 0x148860)) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1622bc5388f) (leaf 0xeddd4254))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 21 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 51 5 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 36 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 6 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(start h 7 (by decide))⟩,(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 42 7 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(inc h 25 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 47, 7] (by decide)),(prev h 39 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 47 0 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x102dfe260)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x14f86e)) (leaf 0x72064))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x136e6627e)) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1be2844f89b) (leaf 0xcd593242)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x11862926c)) (leaf 0x1121bf)) (.fork (leaf 0x1a224446889) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x14ce9228a)) (leaf 0x1f63d479873)) (.fork (leaf 0x15e2b4558a3) (leaf 0xe6dc6250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x10de14266)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x185703604)) (leaf 0x20230440841))) (.fork (.fork (.fork (leaf 0xe615429813) (leaf 0x14167b4f4)) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1c629451883) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x13b8c6)) (leaf 0x1da3344684d)) (.fork (leaf 0x1422644b889) (leaf 0x11d80a))) (.fork (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x15deb4566)) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1e22c4568a9) (leaf 0xf5de4258))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 23 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 54 0 (by decide))⟩,(filled h 49 (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 38 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 29 6 (by decide))⟩,(bitC h 30 1 2 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 44 6 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(inc h 26 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(prev h 60 7 (by decide))⟩,(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 41 4 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 49 5 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xffdf825e)) (leaf 0x1722d4598a5)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x168eca592)) (leaf 0x5a034))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x133e6027c)) (leaf 0x1b235462855)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x120890)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x11562326a)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x17a2d4568a5))) (.fork (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x14968b288)) (leaf 0x2023c4778e9)) (.fork (leaf 0x1722a453889) (leaf 0xe3dc024e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x10ae0e41a)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x154878)) (leaf 0x1422741081d))) (.fork (.fork (.fork (leaf 0x1a21442784d) (leaf 0x13e675282)) (leaf 0x1ba3546689d)) (.fork (leaf 0x1822844e899) (leaf 0xd85a9248)))) (.fork (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x13a8c4)) (leaf 0x1b234464889)) (.fork (leaf 0x16e27c4b893) (leaf 0xb956b236))) (.fork (.fork (.fork (leaf 0xda1a432845) (leaf 0x159eac292)) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0xf1ddc256))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 22 6 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 52 6 (by decide))⟩,(filled h 25 (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 37 5 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 28 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 43 6 (by decide))⟩,(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(prev h 25 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 40 5 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 48 4 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x105e04262)) (leaf 0x1ee2e45b837)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x1736df2a0)) (leaf 0x3f07c0f01c030040))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x140850)) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1be2fc4f89b) (leaf 0xd159b244)))) (.fork (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x11c63126e)) (leaf 0x1c634c61883)) (.fork (leaf 0x1a62cc49883) (leaf 0xb155b2b4))) (.fork (.fork (.fork (leaf 0xe61ac32863) (leaf 0x15069928c)) (leaf 0x1f63cc71873)) (.fork (leaf 0x1762bc5582b) (leaf 0xe9dcc252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x110619430)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x18c7112ae)) (leaf 0x2023c440871))) (.fork (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1438d6)) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x15e2a4538a3) (leaf 0x12689c)))) (.fork (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x12be50278)) (leaf 0x1a233464851)) (.fork (leaf 0x1b22e44c889) (leaf 0x11e88c))) (.fork (.fork (.fork (leaf 0xd219c32849) (leaf 0x1616bb296)) (leaf 0x112a23)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x12e82c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(inc h 24 4 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 55 6 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 30 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 45 6 (by decide))⟩,(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(prev h 27 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 13 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 35 3 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 50 5 (by decide))⟩,(conC h 8 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0xfb5ef25c)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x1626bd296)) (leaf 0x1fe3ec798bb))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x12d653278)) (leaf 0x1e234466851)) (.fork (leaf 0x13e2744d88b) (leaf 0xc357f2fc)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x11161b268)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x19623c45883) (leaf 0x2b5)) (leaf 0x2023fc4087f))) (.fork (.fork (.fork (leaf 0x1b21642a849) (leaf 0x144e82502)) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ce2bc548a7) (leaf 0xdf5b736c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x106e06262)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x1518f2)) (leaf 0x12620c09803))) (.fork (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x13a66d280)) (leaf 0x1b235c6a859)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0xd259d338)))) (.fork (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x11de34270)) (leaf 0x1aa334628c3)) (.fork (leaf 0x1aa2644a893) (leaf 0xb2d5e2ba))) (.fork (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x1478de)) (leaf 0x1f63cc59873)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0xeb5cf252))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 21 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 50 7 (by decide))⟩,(up h 125 [127, 121, 93] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 35 6 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(inc h 27 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(start h 2 (by decide))⟩,(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 42 4 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 24 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 56 1 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 39 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 31 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x130830)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x14e86c)) (leaf 0x6604c))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x1346614c0)) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0xcad8e240)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1368bc)) (leaf 0x17e2dc5789f)) (.fork (leaf 0x14224447889) (leaf 0x1ee39c5b8a7))) (.fork (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x149e8c516)) (leaf 0x2023c4688b1)) (.fork (leaf 0x1722a452889) (leaf 0x128820))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x10c611266)) (leaf 0x1f22e45a839)) (.fork (.fork (leaf 0x1021f43685d) (leaf 0x181efc2a8)) (leaf 0xde1ac1782b))) (.fork (.fork (.fork (leaf 0xb615429843) (leaf 0x13f6774ec)) (leaf 0x1fa3746689d)) (.fork (leaf 0x1822844e891) (leaf 0xd9dac248)))) (.fork (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x125643484)) (leaf 0x1a23346584d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xbbd702de))) (.fork (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x15b6af292)) (leaf 0x1ea3545a875)) (.fork (leaf 0x1622bc56891) (leaf 0x12c8a8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 53 0 (by decide))⟩,(filled h 37 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 37 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 43 7 (by decide))⟩,(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 26 3 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨⟨(up h 62 [64, 54, 46] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 40 7 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(prev h 33 4 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 48 7 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0xfe5f525e)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x165ec4298)) (leaf 0x87))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x13e84c)) (leaf 0x1e635c698c3)) (.fork (leaf 0x1422744d895) (leaf 0xc758723e)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x113e2043e)) (leaf 0x17a2d45683d)) (.fork (leaf 0x15a2744680d) (leaf 0x17e2dc4f897))) (.fork (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1448d8)) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ce2dc53827) (leaf 0x12789e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x109e0c264)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x17aeee2a4)) (leaf 0xba1540e815))) (.fork (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x141852)) (leaf 0x1b23544c859)) (.fork (leaf 0x1822844f89d) (leaf 0xd5da4346)))) (.fork (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x121e3c272)) (leaf 0x1a232463889)) (.fork (leaf 0x1aa2d44a815) (leaf 0xb6d66234))) (.fork (.fork (.fork (leaf 0xe61ac31843) (leaf 0x156ea6290)) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x12b826))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 22 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 51 7 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(prev h 28 4 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(inc h 25 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 32 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 47 5 (by decide))⟩,(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1035ff3fc)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x16fed829e)) (leaf 0x79072))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0x1376674cc)) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x17e2844f88f) (leaf 0xced96242)))) (.fork (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1378be)) (leaf 0x19631c61883)) (.fork (leaf 0x1a22c448889) (leaf 0x1ee39c6b8c7))) (.fork (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x14d693524)) (leaf 0x1f63dc798e3)) (.fork (leaf 0x15e2b45582b) (leaf 0xe7dc8250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x10e615428)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0x13224444809) (leaf 0x1887092ac)) (leaf 0xde19c27847))) (.fork (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x14267d284)) (leaf 0x1d239c718c7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0xdcdb224a)))) (.fork (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x12964b276)) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1422644a889) (leaf 0xbfd782ee))) (.fork (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x15eeb6294)) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1e22c456891) (leaf 0xf75e725a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 23 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 54 6 (by decide))⟩,(filled h 56 (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 38 5 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 20 0 4 (by decide)),(pinD h 30 1 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 44 7 (by decide))⟩,(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 26 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 41 6 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 34 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 49 7 (by decide))⟩,(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0xfc5f13e0)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x164ec2298)) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x12fe5827a)) (leaf 0x1ae35469893)) (.fork (leaf 0x1762744d88b) (leaf 0x11f80e)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x13583a)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x2bd)) (leaf 0x17e2bc4f88f))) (.fork (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x145e84506)) (leaf 0x1f23a473869)) (.fork (leaf 0x1ce2dc538a3) (leaf 0xe05b9370))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1328b4)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x1776e75cc)) (leaf 0x1322240c809))) (.fork (.fork (.fork (leaf 0xde17c27847) (leaf 0x13b66f280)) (leaf 0x1f23646b859)) (.fork (leaf 0x3785009f1342584701e) (leaf 0xd45a1246)))) (.fork (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x11fe38270)) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1aa2744c895) (leaf 0xb4d62234))) (.fork (.fork (.fork (leaf 0xd619c31843) (leaf 0x1546a128e)) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0xed5d3254))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 21 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 51 5 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 95] (by decide)),(inc h 36 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 6 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(start h 6 (by decide))⟩,(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 42 6 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(prev h 56 7 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 47, 55] (by decide)),(inc h 39 6 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 31 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 46 7 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1025fd3f8)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x16ced229c)) (leaf 0x6d05a))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x13666527e)) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x14227c4d897) (leaf 0x121892)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x117e2826c)) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0x16224446889) (leaf 0x17a2ec5a8b3))) (.fork (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x14c691520)) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1d22e454889) (leaf 0xe65c5388))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x10d613424)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x1857032aa)) (leaf 0x1722dc1c837))) (.fork (.fork (.fork (leaf 0xe615429843) (leaf 0x14167b284)) (leaf 0x1be35c4f85f)) (.fork (leaf 0x16629451883) (leaf 0xdbdb024a)))) (.fork (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x13b846)) (leaf 0x1da3746684d)) (.fork (leaf 0x13225c4a889) (leaf 0xbdd742e6))) (.fork (.fork (.fork (leaf 0xce18c23827) (leaf 0x15deb4294)) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1822c4568a9) (leaf 0xf55e3258))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(prev h 23 4 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 53 7 (by decide))⟩,(filled h 44 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 38 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(inc h 29 5 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 44 5 (by decide))⟩,(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(prev h 26 5 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 41 4 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 49 5 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xff5f73ec)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x168eca29a)) (leaf 0x5702e))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x13365f4bc)) (leaf 0x1ba3646a855)) (.fork (leaf 0x1ba2744a81d) (leaf 0x120810)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x114e22442)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x15e27c4780f) (leaf 0x17e2ec4f89b))) (.fork (.fork (.fork (leaf 0xfa1742d855) (leaf 0x148e8a512)) (leaf 0x1de39c5786f)) (.fork (leaf 0x1622a453889) (leaf 0xe35bf24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x10ae0e264)) (leaf 0x1822e45a839)) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x17e6f52a6)) (leaf 0x13a26c0e81b))) (.fork (.fork (.fork (leaf 0xa213c26811) (leaf 0x13de744e6)) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x14227c48821) (leaf 0xd7da8248)))) (.fork (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x13a844)) (leaf 0x1d232462889)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xb8d6a236))) (.fork (.fork (.fork (leaf 0xea1b434865) (leaf 0x1498e2)) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0xf15db256))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 22 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 52 6 (by decide))⟩,(filled h 22 (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 37 4 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(prev h 28 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 43 5 (by decide))⟩,(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 25 7 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 40 4 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x105603262)) (leaf 0x1722dc4b837)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x172ede2a0)) (leaf 0x640a813024043084))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1386694d0)) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1be27c4d88f) (leaf 0xd0d9a244)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x11be3026e)) (leaf 0x1c632c61883)) (.fork (leaf 0x16625c49883) (leaf 0xb0d5a2b2))) (.fork (.fork (.fork (leaf 0xce19431843) (leaf 0x14fe9828c)) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1762bc5588b) (leaf 0xe95cb252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x110619268)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x19226444809) (leaf 0x18bf102ae)) (leaf 0xde1ac33863))) (.fork (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x143856)) (leaf 0x1ce38c53867)) (.fork (leaf 0x16a2b452825) (leaf 0x12681c)))) (.fork (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x13c8c8)) (leaf 0x1e2344668c9)) (.fork (leaf 0x1b22844c889) (leaf 0x11e80c))) (.fork (.fork (.fork (leaf 0xf21a433865) (leaf 0x160eba296)) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16e2d459893) (leaf 0xf95eb25a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 24 3 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 55 5 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 38 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 30 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 45 5 (by decide))⟩,(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 27 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 50 4 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0xfbdf025c)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x14c868)) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x13d84a)) (leaf 0x1ae354698c3)) (.fork (leaf 0x13e2744d81b) (leaf 0xc4581300)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x111e1c268)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x2b9)) (leaf 0x1ba3344e88d))) (.fork (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x145683504)) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x16e2bc538a3) (leaf 0xdfdb836e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x10760740c)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x176ee65ca)) (leaf 0x18620c21803))) (.fork (.fork (.fork (leaf 0xbe14427847) (leaf 0x13ae6e280)) (leaf 0x1c23646b859)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x123816)))) (.fork (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x11ee36270)) (leaf 0x1aa33462845)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11a804))) (.fork (.fork (.fork (leaf 0xe619431823) (leaf 0x15369f28e)) (leaf 0x1e634c59873)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x12a8a4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 21 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 51 0 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(inc h 27 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(start h 4 (by decide))⟩,(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨⟨(up h 45 [46, 47, 13] (by decide)),(prev h 42 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(prev h 24 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(prev h 56 6 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 39 5 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 31 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 46 5 (by decide))⟩,(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x101dfc260)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x16bed029c)) (leaf 0x6a054))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x134e624c2)) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0xcbd9031e)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x11762726c)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1a224447889) (leaf 0x17a2ec568ab))) (.fork (.fork (.fork (leaf 0xba1542681d) (leaf 0x14be9028a)) (leaf 0x1ee3d479873)) (.fork (leaf 0x1722c454889) (leaf 0xe5dc4250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x10ce12422)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1558fa)) (leaf 0x7e0ec1b833))) (.fork (.fork (.fork (leaf 0xb615429813) (leaf 0x1428d4)) (leaf 0x1c237c6b89f)) (.fork (leaf 0x14227448821) (leaf 0x12589a)))) (.fork (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x126645274)) (leaf 0x1a23346284d)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0xbcd722e2))) (.fork (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x14a8e4)) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1622bc56831) (leaf 0xf45e1258))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 23 3 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 53 5 (by decide))⟩,(filled h 41 (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 37 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 7 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 29 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 44 4 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(prev h 26 4 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(inc h 33 6 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0xfedf63ea)) (leaf 0x1e62dc59833)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x14d8ea)) (leaf 0x4f01e))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0x132e5e27c)) (leaf 0x1e635c69853)) (.fork (leaf 0x17a2844e895) (leaf 0xc7d8830e)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x114621440)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x15e27c4888f) (leaf 0x1ee35c5b897))) (.fork (.fork (.fork (leaf 0xc21742d81d) (leaf 0x148689510)) (leaf 0x1e23bc738af)) (.fork (leaf 0x1111a7) (leaf 0xe2dbe24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x10a60d264)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x1538f6)) (leaf 0x7a0ec0e81b))) (.fork (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x13d673282)) (leaf 0x1c23746a89d)) (.fork (leaf 0x14227c4e821) (leaf 0x124818)))) (.fork (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x122e3e272)) (leaf 0x1d232463889)) (.fork (leaf 0x16e27c4c897) (leaf 0xb7d68236))) (.fork (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x157ea8290)) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0xf05d9256))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 22 4 (by decide))⟩,(up h 89 [91, 121, 25] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 52 1 (by decide))⟩,(filled h 14 (by decide))⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 37 3 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(prev h 28 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 43 4 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 14 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(inc h 25 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 40 3 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(inc h 32 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 47 7 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x131832)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x150870)) (leaf 0x610a212422843084))) (.fork (.fork (.fork (leaf 0x19a1b426845) (leaf 0x137e684ce)) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x13e26c4b88f) (leaf 0x122814)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x11ae2e26e)) (leaf 0x1c631c61883)) (.fork (leaf 0x16625449883) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (.fork (leaf 0xd619c32863) (leaf 0x1468dc)) (leaf 0x1f63dc79873)) (.fork (leaf 0x1762b45588b) (leaf 0x129822))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1348b8)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x19224444809) (leaf 0x15787e)) (leaf 0x20238440861))) (.fork (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x142e7e284)) (leaf 0x1ce38c638a7)) (.fork (leaf 0x16a2b4528a3) (leaf 0xdd5b324a)))) (.fork (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x12a64d276)) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1b22644a889) (leaf 0xc0d7a2f2))) (.fork (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x14b866)) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1762dc5a8b3) (leaf 0xf85e925a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 55 0 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 38 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 30 4 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 41 7 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 34 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x12f82e)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x1656c3298)) (leaf 0x85))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x130e5a27a)) (leaf 0x1e6354698c3)) (.fork (leaf 0x17627c4d88b) (leaf 0xc658523e)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x11361f26a)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x63e)) (leaf 0x1ba3544e895))) (.fork (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x146685508)) (leaf 0x1d239c54869)) (.fork (leaf 0x16e2bc53827) (leaf 0xe0dba372))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x10960b264)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x1528f4)) (leaf 0x19222424809))) (.fork (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x13be70280)) (leaf 0x1b235464859)) (.fork (leaf 0x14227c4e899) (leaf 0xd55a3246)))) (.fork (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1398c2)) (leaf 0x1ce35c63847)) (.fork (leaf 0x1aa2d44e895) (leaf 0xb5d64234))) (.fork (.fork (.fork (leaf 0xe619c31843) (leaf 0x1488e0)) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15e2ac5388f) (leaf 0xee5d53a8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 51 6 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 36 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 6 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 28 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(finish h)⟩,(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 42 7 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(inc h 25 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 39 7 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 47 1 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x102dfe3fa)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x14f8ee)) (leaf 0x73066))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0x136e664ca)) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x14227c4b88f) (leaf 0xcdd94242)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x118e2a26c)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x16228448889) (leaf 0x1f63cc5d8b3))) (.fork (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x14ce92522)) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1762bc568ab) (leaf 0xe6dc638a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x10de14426)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x15687c)) (leaf 0xda19426845))) (.fork (.fork (.fork (leaf 0xe616c29843) (leaf 0x141e7c284)) (leaf 0x1e639c718c3)) (.fork (leaf 0x15629c51883) (leaf 0xdc5b124a)))) (.fork (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x128649276)) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1722644b889) (leaf 0x11d88a))) (.fork (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x15e6b5294)) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1622b454831) (leaf 0x12d82a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(prev h 23 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 54 1 (by decide))⟩,(filled h 50 (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 38 4 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 29 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 44 6 (by decide))⟩,(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(prev h 26 6 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 41 5 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 34 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 49 6 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xffdf83ee)) (leaf 0x1722d459895)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x1696cb29a)) (leaf 0x5b036))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x133e604be)) (leaf 0x1ea3646a855)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0xc9d8c240)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x115623444)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x11218f) (leaf 0x17e2dc578a7))) (.fork (.fork (.fork (leaf 0xba16c2681d) (leaf 0x14968b514)) (leaf 0x2023c4778d1)) (.fork (leaf 0x1d22a453889) (leaf 0xe3dc037e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x133836)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x1021e434859) (leaf 0x1548f8)) (leaf 0x7e0dc17827))) (.fork (.fork (.fork (leaf 0x1a214427849) (leaf 0x13ee76282)) (leaf 0x1ba3546685d)) (.fork (leaf 0x1c22844e899) (leaf 0xd8daa248)))) (.fork (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x124e42274)) (leaf 0x1d234464889)) (.fork (leaf 0x1ae27c4b893) (leaf 0xb9d6c236))) (.fork (.fork (.fork (leaf 0xea1b432845) (leaf 0x15a6ad292)) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1622bc568a9) (leaf 0xf25dd256))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 22 6 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 52 7 (by decide))⟩,(filled h 26 (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 37 5 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 28 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 43 6 (by decide))⟩,(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 40 6 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 33 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 48 5 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x105e04406)) (leaf 0x16e2cc4b837)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x173ee02a0)) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1408d0)) (leaf 0x1f23646b8d5)) (.fork (leaf 0x17e27c4b88f) (leaf 0xd1d9c244)))) (.fork (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x138840)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xb1d5c2b6))) (.fork (.fork (.fork (leaf 0xd619431843) (leaf 0x150e9a28c)) (leaf 0x1f63cc698b3)) (.fork (leaf 0x17a2c4568a5) (leaf 0xea5cd252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x110e1a268)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x18ff1862e)) (leaf 0x2023e440879))) (.fork (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x144681286)) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ce2a4538a3) (leaf 0xdedb624c)))) (.fork (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x12c651278)) (leaf 0x1c234466851)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xc2d7e23c))) (.fork (.fork (.fork (leaf 0xd219c32829) (leaf 0x161ebc296)) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16e2d459833) (leaf 0x12e8ac))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(prev h 24 4 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 55 7 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 45 7 (by decide))⟩,(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(inc h 27 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 42 3 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 35 4 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 50 6 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x312630d8095044a2eea623c52f16ae14d2622c61f0be21102621cb7d08120ddc1b94c41812a07b261fc3eb07e2308261ec61b07120f4a61dc629099a14ba61cc5370d6614d261bc6290bda14242974c1d875a307261ac0b90c3530ce2b7857116e530c6314816902ca14bc617c5ed0c6530b6191861498570724614c2550465309e12b85fb0c3d308629e8c20984b18ac0cf818d184705bc0b88b709827304c2938c218a822dda60fc3270c2930761c4857106e5306e30d83dd0d420f5a60cc5e30bb208da60bc5070a162dca60ac1c30c59304e313852316b6149a608c62b181a303e0b3816316e130365e4862a981705b40b58b70981305640ad8b74980f29fc5474bbf977e2362602cbbf11ad300e5df88d498032efc4694bff977e23425d6cbad0fd92ff65d687ea97f72eb43f44bf9975a1f9a5fbcbad0fc92e865d087de97eb2e843ee4bf397421f6a5f8cba10fb12fbe5d087d6974b2e943e14bed974a1f025f5cba50f7d2fa65d287bc97cf2e943dd4be5976e1eca5f1cba30ec12f865d1875e97bf2e8c3ae4bdd97461d6a5edcbaf0e7d2ea65d4872e97b32ea43964bab97561c825cfcbab0e3d2ece3888bb3173e1c0a5ebcbb30dfd2f56309839497a7184c1734bd18c260a725e7c611007d2f360d0862a979704943164bc9833206325e3c38307b52f161ef837907912f0e47588ed1783133c3144bbf919a2dfc4674bbd8f8a0dec3e34bbb816a186a5dcc62302762acc0a14af38c320f2434283c697371cdc39c8b9585a218725cbc2e50c512e963db8b7d0f712e863e987d5173b2e741c783910c3e026c3174b9d8c36025c04c861f072618ba5ccc7ef0fe22e9e05386190766186a5d6c7e1170a1f8a578c7a50f461dec32e877c976f2edc3c887a0976f2edc5788ba30ec62ec43aa8bad0e8a2ea439a8ba717322e745d08ba5172e2e545468a8b0d892e565ca86d2972f2e5c3704ba5974a1baa5d0cba10df12e765ce870897332e6438c4ba7974e1c9a578cba317622ebc5d48bab0eee1de43b387610ea21d4c3a487410e5e1c845788b9f17361c0438186fd0de22bcc3774af18e222bc43864bb797462ec45d7878d0f1e1dec3be8bb50ee61d843a9873f0e6e195439c4bb58efa1dec3b2865b0ecd2ece5d986ed16f21bba5d9cb9b0de12bc619b861697471d5c5c1875897632ebc5d68742975f2ebc5d88ba3173e2e6c38987150e1a1c0438186fd0de22bc43774bb197561c8a5d7cba90e612eb65d68bab174e1c925d6cba90e652eae38d8b810e392ea63948b7b0e552e9e5cc8ba30e2d2e665ce8b990e0d2e765d08b9d0ded2e865d28ba10dd12e965d28ba715162a243614ba7972a1b425d2cb970dbd2e8e5cc8b9f0e092e665ce8b990de92e765d08b9d0dcd2e865d08ba315122a1c3604ba3972a1b3a5d0cb970db92e7e5cc8b9b0de52e665ce8b990dc92e765ce8b9f150e2a1435f4b9f972a1b325cecb970db52e6e5cc86e317362e745418a810d752e765ca86c897372e5c36b4b9997322e6c5428a830d792e6e5ca86ca97331b645cbc6110da92e5630686c697270024341800a97230024340800a971f002433f800a971b002433e800a9717002433b800a97130024336800a970f00143278006970b0014326800697070014325800697030014324800696ff0004323800296fb0004322800296f70004321800296f30004320800296ef184c307863a96eb1844306863896e7183c309863696e31834308863496df18240054b6d8c0a002a5b5c5a300152da62d0800a96cf167c0054b658b3a002a5b1c4e1000d2d8626f800696bf13740034b5d89b6001a5adc4d9000d2d6626b800696af13540034b5589a6001a5a9c4d1000d2d4625e8002969f12ec0014b4d8972000a5a5c4b700052d2625a8002968f12cc0014b458962000a5a1c3ab000d2d061d48006967f0e9c0034b3d874a001a59dc3a3000d2ce61d08006966f0e7c0034b35873a001a599c39b000d2cc61cc8006965f0dc40014b2d86de000a595c36d00052ca61b58002964f0da40014b2585fa001a591c2fb000d2c8617c8006963f0bdc0034b1d85ea001a58dc2f3000d2c661788006962f0bbc0034b1585da001a589c2eb000d2c4615e8002961f0aec0014b0d8572000a585c2b700052c261598006960f0ac40034b05855e001a581c2ad000d2c06155800695ff0aa40034afd854e001a57dc2a5000d2be6151800695ef0a840034af58506000a579c28100052bc613f800295df001c13e800495db001c13d800495d7001c13c800495d3001c13b800495cf001c13a800495cb001c139800495c7000c137800095c3000c136800095bf000c135800095bb000c134800095b7098c0044ad984c2002256bc25f00112b5612e800895a704d40024ad182660012567c11700012b3608a80009597044c0004ac982220002563c0a100092b1604f8004958702740024ac1810e000255fc08500012af602a8004957701440004ab9809e000255bc04d00012ad602580009567011c0024ab1808a0012557c04300092ab601480009557009c0004aa9804a0002553c02300012a960028021000d2a8e002801f000d2a86002801d000d2a7e002801b000d2a760028019000d2a6e0028017000d2a66000801500052a5e000801300052a56000801100052a4e000800f00052a46000800d0005) (ReplayFast.packedGroup 6 0x17c41c086190882110c6278415082e323c59d8b430c4203cc24a8c69189a18bc2668b26986b32c430f8c670c2e128c66a8619005e188c5558b790c520b8c61a862f189a32c430f86170c520b8c63384a30be233545bc8c870a6a2e046238b77164a111c20b8c81005a18541a78aa9155600c430c8c9306920c1466b8cca990f187c2f88513190a323c1c38440986b187c31485f11936104c6478c851875335e24a8cb981e61882633c619005e188c555861b18ce1654318820f045218925eac2050c79319e6588ab115562aa4553802d00622e045bc8c6717aa185a67cccf90c292f5630c861517aa124430e4bd58c3e18a417185f10c362f5464f8cb91902111466b841718ad2f5630d862517aa335c61a8630997332e430c4bd58c3e18a41718cd50c2a2f5430f85f10c32144c6428c8f190e11025eacbd5072e09c414f8bd119252f5630f86290be2311c29a852f16ee2c946408447173a104c64784cd17a9321e5968c8698cf32c430f8411005a185430c848d00622e045bc86290be2185c66a830509360b8c633844106920d3c5bb8c4719123212633c61f0c32327c65c8448996332c43128aab005a185430c8c6b192e00bc311803116f218a46338595189a18c4106820f0c5e305411585ed19fe0f7c1c185850afa2cf426683cb075a2dcc162861c99ff2aac01686150c3200bc3118c670c6218942ca820f189a08ac1068c151962185c66a8c9717022de467e8b770592187267ec62919fa18ba633c02d0c2a18646358c97006231a463383790c39319e658861719aa2aac64b8c6719fe18bc2cd86310416083c33c862c98cf2aac01680310c2e2e045bc861519fe319a681cd030c6133e61978337064133ce27c8cf299ff189465e862c98cf18646358c6918ce2ddc164861c99632aa430b8cd50c4a2aac01686150c3231ac64b8031005e188c5bc8a9118ea157465886270c5605a43148cff07be33e42ca8c4d0c620834107862f182a08ac2f683830afa16142668b3d07960eb45b982df196e102c30e4cf98c3200b430a803118d631a41bc861c99ff2aac5548aa7005a18540188629005e188c30b861918d631d42ae86270c5632c40b4862515662e045bc8cff0b2a3134318862d041a083c31781c3045617b467c8b7705b20d3c61d8c1f06022dcc1d683891886187267fc6290c2a18646358c750aba189c3158cb102d2158c2ac8c6919fe0b641a78c1f060231c431283ad0c622dcc6808629099a30c2680c62f0446082c0db862c98e30f141f083e518ca14bc312863118e2340267fccff0c4a18c4115820b041e19e43164cff96ee185430c8c6b18ea1574313862b196205a467f8cf89a07082c33c820e997b18c41118cbc9a0318bc2668b7306ee187267fc6250c62088c10581b70c5933f62f684cb19f215f41c48c8499f7082c3184b278c5e17b4619858098cf18a43178cf90bda132c5868c8518ce2c9c2be4b8d946e2e3451c4cf98c5218bc2f684cb188e14e416f8c5d1866161a64ac66701e53136626863098bb2c6462e4c978c4a186c5588aab154e325c32f8c9499ef13342be4cf5940e28242c6858f16ed33ce1aa856c99e32ddc262852a99df06e43164ced8b9a1abc2e84ceb859e189c674c62b031e19d40c54c7d98fa18c25cbcb970c2d339e4b0897699cb27345c589ce99b3296466c4ce3839208ca670c44b0c3d337e0de823499bb1894114815099b7145c63b4ccf998e33346674ca19942298a66ccca114c132ae655862699af1284085862099ab15ac3144cd3875a0e246214cd1894612742548c8b0c3d333e2c1862e98cf2d446334cc5998a0d2265fcc93197e332a666c62316ba2d842774ccb8c320f341e783c49993185424683050641331e3118b5316aa13ba662c68b0695330630f80d519821872661c1270c593306228844a997f0c5418b8348997b06dc1054b398c320f1459c83c2996b32d430c4cbb8c5e15fc35c858298c32c7c6304cb9967e2cec1e04c6198c22dda64fcc9f0c31326e64d861e995b32b430a4cb786020afa65acb41167a0f02659c6250452054a658c565195f06343154cad98c631fc63a4c618c4631845af84ee995705f4338817e98c32c7c6304c358c3608a461a4ca987c20f9431f4ca7940e08045044ca5949a092c5274ca387c212ba650ca5d171e297a649cc930c2d327e5988b330781327620d841916e5326e2f7838d0881321628a8c84992b186c64a80ba993311e4357847e992f186c61a8c95845218c2649c3430d320d12648cb2516ed323e20a841316e531d663a8614991b18542468305063d322e31080c918ad32261da8c87964e0f0a642c51316e5320e05e861a9903187c22586ad088531fe248861c98fb165431681bd041931ee5908b3b16ed31e61e986a507a931de0c5862a98eb0c7c34c831c98e72f043174c71844604c40a94c6f8aca31b60c7862a98d7124430e4b2396462dda634c61907861a941e04c4f989e187a633cb2b16e531962f385eb0c7d31362ca8c4d0cf60832631c62b0aba15943138165031931865ad8b7698bf18a429b86b70a6131765b18b7698b721d406e8876989b1654626862c98b303d43104c139826189a62bc0f10c4131563128c530ce60542629c1550c4931462088632989f10446224c318c5615742b2862718620632626c1b70421312e02982d30c4d)) (q (ReplayFast.packedGroup 6 0x351e30d80a301222eea664c615052233226a2c82307ce20926a1c1c116e135065c98266978f186c1ef8bc69667186c60d8b3307c62dda689cd130e1d2ea65d4879a994b32945294d3f994a29425cdcb9b0e75341e683874a9a7b13cc3114d3b927a057449f4d3990ea115c43b4d379322150c4c94d35970e2dd2699c8b3176a22c2698c883110a21d443b88690cd62182697c4410c3d34b6315818b0cb20642695c13f0c4534a624e84749a4f121c23b4d2584561892691c09503e5348631181430ca204fa68fcc230475347629f853b0c7d30a661486329a371854039865100e134663168123048a07825f2c62b032a06bc0c84c458c3e0b8c6224bb5976a128430b4bb58c42042430f84a50c2d2e8e06980d116e12ec60d98617175f0b8c1a14bb78306150c3134be185362f8e0a98624974b18b40de821d03c12e860f7862e975b187c1c2845108892ece49e8161127d345668a8bb3175a2e845f687d1174a2f8c5f08bb7175e2ec45d187b30f6a2ed45f287670eca1e943d187370e720194189861497cb1cfc3a98be50ece1e943a4832b0c2d2f963b0874f0ebe1dd43c487910f392f865f0876f17ca2bc43c24be397ca2bc45f187890f3e2edc3da4bb397321fea68ac7fd10192eae5cc87f897db2fb45d58ba90f3e34545f1878a97571ec45d487910f352ea668a87870f0a2ed468bcbdf0ed534565ef8be10ee12f7e5ef8d151a2e2ea45d58d131765345e5cd873c9a2b341c3a64d138c4a344c30b870d05361c2a689c61b0e1a00f43854d11917e2e244604d0f91f22e1c47d4d0d8c2e270466a89c2989f18b45118cb5144932963168ca5149e313c5264ca5994a18ca5edca6f172229c2685ca77172629e25f1cbe10eea2f8c6838bb10ea12f865f08d0b17362f6a685cd070e9d2e6e39b861d0e722e6c6258614973318643f78b990c420ee43f84bc38c4a23b44758bc3026218ba684c0db0c3d341e3a38b970e9134163d187a506ce0d845bb4c3197062dd2680c38307b131c62ad85550c7d2cf662785a7047133fe21a861c9913281c1018a0897a30c0c143828499af0c041818b72990314843134b25885a1872599c61b18de2ccc1eb4ca390ea21dc231861c964f18c41118214989f091c3164cb3893a0d0a5a6c3c50c312e9e5d383b90c412b160b9862a962b185c1a38b1515a70d445bb4bb98c46050c5dc862d03ce07845698ac516e9325e1928614997f07f40ff8b74967707540e98b7099a313f42828b76962b185c1a38b1506852c4e291862699fb09140de823a98bb18a429c8c5d0a5d2cae2a7855316ed30561f4863e996b087c3184c6f87a6186a5e0c20d0c61315643a80e310ed314e1f983f10c7d31ae1c48b72986b18842468c34994b29345278ca50bb6189a559c3db0d160f62675c6210936104423d4cad891a11da66ec54d0a922dda61ac621075e0c1424e8c98955318640178623005a18540188aa9186a185c66e8633195a33ac30e4aab8a6618a2553c1510c49337666e8aa7186a00b430a802f0c462aac0188619156631ac3128c5318aa0544317859b178231bc1c18cbb196a1654318820d182a15f42f6862898df30d45598aa719ba314c62a862f178218940a8859b005a00c455486170c2a00bc3118c6f155618646358c7517022de459585950c62083460a862f0c52336c2f6858719fa2c7c5898cd099fb2ddc67e8b630d2a3342595cc3515662a9c62a862f005a00c455486170c2a00bc3118c6f0c3231ac63a8b8116552d16414883c96170eb461e4cdd8c3630d45598aa719ba18c2595cc610c5217b466d8cd10d2a2c4c595853899a318a42f685331782314a586c6290bda144c558c4cd18ff14e434a8532986b18640178623005a18540188b8115562aa45bc8c350c6631f463f8ab118d22c341bc861c961b2c3430b86230c3218cc63e861518c632b46688cd50c3e31fc634862905c62c2c3148c61168a30e459d862496172c2c65f844b084e1872558caa9155600b461a802f15662ac40188b81154e325c5a686230c3218cc63e861518fe32d464f861f0c3618a43128631196608a467d81d7039218bc2fb8c4e989b18841d7847e9677321c3174b0d8c4a185c66a8633190e2c32595ccc716ed321e31881c9044633ea586c6230c3218cc63e861518c632b46308cd118fe31a43178b0d190e188c30c863318fa31843178b0d18d218541d7830519920f141a9834f06aa0f945bb8b2b198e18a43198623168a130429c85f504ae17a431f862b0c622cec0648c4c967711fc211861c990f188464580c90202321c3148c610c66188c2668b45187214e458985f504ae17a45bb84c109de13ec27c862b0c622cec31f8353164e328a643cb7306ee1872593c4270c39333e2958626967731343194b2b96562dca586c62905be2c3461c4b2b8c5e0e245958b3b199d2ca62cd8d0296172c2c5948b72989b31340de862c989b18cc119823702ca189c2f0852a996332c43184c4f97821602658c1c9044a33ea5a6c6150c3218cc3118c630c2e32b431186190c6631f466a861f0c3618a41718625169a18a4630861f0bee14c45e08cb30c612d36317822f0176054c0f58cfa968b188c5a28b4d09e1319e29c86970a6d30d661a8c671962187c0178623005a18540188aab15522de4314861709460b8c6274b3b8b36340c3164c4f8c3e) (q (ReplayFast.packedGroup 6 0x25ac4c34bdb92d62602679c94312b12e6648c892c9a1f24644994d119a22343a710c87b112138a643d889697ff387c4324bfb909e2192600c84f10d52f9e5f3883c97ef2fdc40d4e2b9006206a717cbf7102938c640188149c6738b471989969c5b38b471889829c5b38b4717896c9c5b2f0c716895a97872f0c7158944978734cc5e1892e9a6734cc6008bfb17fe238a699cd33123530067138c011c5222a2713ce251c4e224a712ce231c4a21f2711ce1f1c46219a70fce1f1c42214270fcbe71c3e20fa5f3cbef17ce20aa5f7cbf717de205a5fbcbf717322012693c0a50c4202ac6938618971715645c58cf2996f14541628b7b08160b7c65b4c4f8bfa0ba25efc1b500812fb65f68bde9a0f2fb43cb8d07189e1eaa5fbcbed17ee2f6c3cc4b8d971a329271ace35194938e65c68e389cd738d471c4e69940a2852733ca03142939965028a129cc7280c5094e6193c627d272fc9e313e539764d88b9e9cb7263c4d14e59931a268a72bc98f134139564c689a09ca725844bc4e5192c625da727c939129d393649d89509c972fa44924bbf913a2efa724c89f177d391e43988869c8b21c44434e4390e62222720c84510b538fe423885c9a2b345441a4bdf8f2e2fda5f6cbed17be1db25f6c7690f05301e5338c0697d729946034bf594ce29aa5feca6514d538f671e881e975738f440e4d159c7a34544104bf997f2201a71ece3d17562ff45fa8beb17da1f3a71ecbf9101538ee5fc8808980f29a46034ca194b63282652ca4b194938e65248ca49a7f291c69f4e37948a34fa5c6ca21171938d650f8b8c9a2728746894d0d9436344a5ebca1917ad2e7e4df8b9e97b326f45ec4ce59376339468689c699cb33944e94e3392fe38c64b48e2f92ae38b64a08e2b92562f0e699891697d323a45f44bf191ce2fc25f9c8e517e5343e4708bfa9a672ffc6998d0f11be2f0c4774d0f9a1e23f2699c90712112efe4578bbe980b22b46024c039156300a688c8a718012ffe7148bff1a22229469988b49a2334444614e29911e389e43c8e2590c6388e4268e219076387e4138be790262fbe5cc880097ef1ea46834b99989e2e645fb8bef0f921e9c5f34b9997321fca627c79517b71da43bf4bdd8dfa2f72685c6fb17b9301e6038d0b17b629d2685cd0b14f9301e6038c4f17b629ca627cd0b14f52e365c68a35189e28aa5c6cb8d147d344e6898a33189e28a2689cb8d14792f5e5eb8a31189e289a5ebcb8d14752e7e5cf8d0d13952e7e67289d697b32f6468689c897b333944ea4b9b973634344e24b9b99ca27425f4cbe917362f0c47b4b9b9a1e24125f4c90712212fc65f88be9178623d25f4cd0f12052fc6483890e97e72fcc5f88bc311e52fc6687890097e7241c4864bfb97f62fcc5e188f097e7343c47f4bfb920e242a5dfcbbf17f634cc45e4bfb9a22232a602cc0517f634cc45d4bfb9a222322601cc0317f634cc45c4bfb9a22231a600cc0117f634cc45b4bfb9a2223125fccbf917f62fac3e68bf297f32e643fb4d079a0e2fe45f88be90f95341e5cc87f497bb2f746838b9b17b22e7c5eb8d129c3b0a4c5d486149c37070c3164e19945a34945174e17936e2f344da4cd599aa185a60ac53f0a7630546104e1596f60b0c15f4d018c360f7c6804bd196f22f42585cb0b0c35384e2f6862f0be217cc620861e998303246604bc5978a1862708cbb5095530765be8c1c985730ac3194b93844e2e4c0d882669c1f1854190868f183d383630e84370d2210d2705c2cd1706117c2a882fe9c1308dc3194c47988e18a2669c57119a5326664c86209c0f0f5c30d4e0587ba186a701c2370c65380611986329bff08e43194dfd83da18ba6fdc4490c3d37e6222861e9bef10cc30e4df5886218726f9c4470c3d37c6221861e9bdf0f6c30d4ded879618626f5c1790c4d37a65bf84be9bcf161c3174de58b0218ba5c7cb8f0bfd378e2be862e9bc316143174b91972209926efc0710c2937760c8862a9bb70c7c30a4dd9863a18526ebc3210c29375623d86209ba711dc3104dd197060bfa6e7c5290c4d373629886289b9714e43144dc98a4a189a5e9cb9717a5371e5bf81189b8b149c3134dc397020ad26e0cb8b0ad936fe27b86229b7b07843164dbb96fa02226dcc17b0c4d36de0c086269b6b05fc3134db380de18526d8c13b0c4536be5bc802a9b5b079c3164dab83ca18b26d4c1e30c59369e0fa862e9b4b07cc3174da383e218ba6d0c0b70c35367e5c080489b3b084c3184d9b841a18c26ccc20f0c61365e5be83729b2b2e240874d938286188a6c8c1410c45363e09e86229b1b08543184d8b878e18626c4c3c90c31361e27786229b0b0f0c30c4d8389e2188a6c0cb910c0d35fe27a86229afb055c3124d7b829e18926bcc5350c5135de29786289aeb17343194d739726182a6b8c5c90c6535be23e86209adb10bc30e4d6b8ba218ca6b4c5cf0c65359e2e586329acb08d43194d6381ee18826b0c0f90c41357e1a48616987330e43144d5d96f60afa6adc34d0c2d35661a186169aaf0d1430b4d5588fe18826a9c3470c2d354623c86209a9f11d43104d179726099a5d4c0370c460a5430c4beb97d62ea43d687af15e2345c5d487ad0f461e941ab86169a2f18543c887970f02345c6a6c7650ece01743154ba98f222ea26a5c99119ba264a6a4c1a518d9) (ReplayFast.packedGroup 6 0x127474c4cdf8c66091466f4f79807a18925ecc1310c493bbe3c88bec9cbf18ac6078ece9cbb18ac0cf8cae9e1f15642b1863e9e6b189c79a8dc89c3318b470c8f0e9a170c146aa4e179c32385c68589371c9a339c72a8e5d1cbe3bbc4f789e117b226b44ce898912e6257c79e894c9aaf38646ab4e359c3238d27bbce171cb92e6e6858e1717352f5e70c8bd699cb385c6724e3b977a38ea688cee91a2134ce5de8ee917ba34cc4994bf39dd22fca712cbbd17ba389444b4bf19dd22fc2725cee91c952eae5de8baa97f32ef45fc4bf797ba2ef45fb4e3d977a38f25ffcbbd17ba2ffa711cbbd17ba388a716cbdd1dd22ef47164bc397ba2ef47748bc312b138be5ee8bbd1c5d389e5de8bdd1c4d3dd65ee8bbd1c4a22425f3cbbd17ba2f9a5f7cbbd17ba2fba5f6cbbd17ba2fb270fcbbd17ba387c4354e419e8e390271fcf471c7d39ae70c8e6a971b38645c64e399c3238e2689ce191a25343670c8d0c9cc3342c7304f739a16397a7b8ce1717b12e7e70b89b3173d3dbe68589de9edb342c4f04f6b86120c2c5b94cc38ac636025e5cbcb1986189a7b4c0931b7534a669486209ecf2e9c30c4f65815a02bc5b84f639a6221244294b158c2e2ba414b8b149ec3118422e8b769ebf37243588dc49907143c2888b729b4336843318c829ebb18c411480a919f53d6e0988dca9897312c30e4d718c6610442f88d709eb31e941ab87a29a9b1d943b38d4d060e1852675c62108221884675849b0d4e11d26b0c621014a04146b04f578c320a1c7aac4911b093d4e5ee8bbd17de2d145f38d4510213bf677e86289ea318846a88d6f061e32727a7c9290c4a252c4a68f4d9a7624c4489891c9dd7251c4a48d3b12262e62776cdf10d5234ba68ac3ff0c393d1e5de87fd1e8e3452685c63113b2386c4ed4bbd8c322ef430e4e199c3218c25eec61917ba38746854ee99dd23bb43134e17936e26d47a58e171dd6188a7a5cf2b0c293d265368c069e8f2fe471e4eb79d6e189a7a2c223042d3d0e6a287fe9e83088c6fe4f3f8c56016c7674aa980722aa46d74f3d925224c2794cf291bc13aee75d861e9e7717c42fd8dfe9e730ddc6c24ecf9d9e18aa6afcd5f15f2356275cc61506a20a3475c8f378d1a375a75cceb90c293cd63478cce972b2e541678caa9e671854248829118e93cc665a862c9e5f047c796c12d1b8d3cae79585650352188a795c5610c4d324e30b82e3192531e663c861a9e532d646f14f27847a08ea792c61b07be0e047024f238c3e17bc74d4f218bda3c0278fc2e308993c760af8b749e37094431e4f1984aa08ea78bc61907be0de45e286891bd93c5610c863c98af18840828c569e270f7c5bb4f118c5217c41718d769e1f28047348d571e1b283c5088ca713ee27f2785c9fd14153c2641180c31049341e416882f15e335144088e309beb187422982cd0c3a37d434e8df697db2fb45788d069e0f24744984f0590460fbc4124f018c52308463f8c3909963c02781cc2118fd3c0616c8b769dff186c1c18de1168237ba63fcc7f0c512e863178ba10ce6369277ec54105b235e277dc9eb13f93be65fe8bea9def212c4294b2b93222cac4c94ef59be62cd46974b1f999e2c7c5894ef3818a031c5b84ef192ce25ba777c62f13f2329c73189ff141e355a776c8db19862372775c9b5169226da774c8db17962372583c1fb160d2c666e58b191aed3b9e43a845d10ed3b9607f80fd0c793b8e1ba8d969dc317c41718c45166a37ca76dc44f1db53a6e30f84511d353b7e3d287a300f201fc5ba4edd974e186276dc4550c7d3b664c4899c9daf26744d64c57814a315a76ac2231b193b4e0978dc69da330846bc4ecf833a32ba580cd8516023622766c69d16993b2e4f78ec993fe283a763c2e30c2d3b165db8b749aaf39ac6868ca11c6e2ff466c8bea960f07e431e4afd95fa2c1c6ab4ea58192187c58186971d493b0e2298b769d830eb41d88b729d7f214c4344e879d0e18c275ecd3d0d6235fa591c6290c2e0b8c6bc8c471646357a75dc45305b637ca6aec2c51ab92c0e30f838108a237ea6a9cd5b0d2a354a6c1cd83160636fa678c627182630841668cf09d730a341a88c969d6f30845bb84c51b9d3ad630b834f05b2357a752c0c91d4a187a755ceab0c613ace11082169d6318542ae82910c2a0b3c2488dda9d5f18c40528cfa9d5b18b410c823d0c793aae0528ea9845233ea753c221043236326b1c62101fa04046b14ea587023302751c61f071a0b8c2fb8d2e9d2f123474b4e778bc639dc3134b1d9ada2c7467f4ea18c2a0d3c1648c2c9d1b3a3430f4e9f890e313274ec05700b22dc274dc3851bf53a662438e97875e120274ac083010218f2658ccb10c3536461db83b516e5363e6c7866f1b212c5e58b8b211abd3a4e30a82cb069e30b2748c0a50c32121c5d38d549d1f08747434e8d85ae114c67086a31be53a2e16a8e14995b029430c8ba719593a265ca86149ceb016473a4e879b36198c6c64d43837e350a742c497090a3262741c11b1b8d3a0606780cd16e139fe08f8dc69cfb02446dd4e7b83a2073c5b84e79848a08ea73bc24b0c5939d601980a91b5d39ce1868d5c969306b42af862696a32d445a48de297972f2c26386229ce318841d784871add2c9e10e8631036e2c9a737c9e913f52e6e4ee89b9173539b64ca89a6994b)))) (q (q (ReplayFast.packedGroup 6 0x18a44bd8c7f0b7e14244b38f48a077189c81c805f00b6350c30a8d8d052215747988d86a073189c6368c770abe40de7f18cce9d8f335462f8ec70c5140d63158627199e3cd42af861500b632ba819c6310c5626944c98a170c5e2ba45768cf513ee295c3198a43037a363467d821d122618643fe8d4517f2398481983f70c3940ce310888d1a2a3aac05780ad106e203c61188431032254c66f8e3f105a2594420861d109221644298d3912f62efa818c631043a06f46c6502f814602a4611502d8c6206f478a8d8ca05718ac0d7819718d93a8e30f84a31d453fae601887f112930167cf89ea957b37ac55e8db69627189c1678b1299cb3f446728bbd1dd22f7471989aa98073f446014bbf9fa2391c4378bbf1106392c44c8e4f180a339c7b78e55126a3e8c4a58e6312be3fac6ab4d119fa23442814cfd1180939267e88e48a04f3f445df4bc39fa22f0a589c6270bb22c4a7f7c61d059e3fba812c24317213d267e888591c8e21b45df8ef71e912ade55b8ab91a11408e04a81f69d97285c4f38ecaa04318542ae82911bb5407e31985d90a1235d280ec2291a05394648e8937203639344af8e5112e639544c48fa3133a398c7db8ecb9d96355a80dc9371e9d3bde4418d311a723bda70dce1b0c6135863108d610cae315a80cc82307ea2092773cee70c39405e41b8ff710714056440884917f5404e1d78618a01f27dc0f489f89cd33f444fb8c0110fe2254601891d1262251c4ae896f130a26647cf8be913fe39a45fd8e211a222e646798bdb1cda27b44fe900ea023128c1c6844ca01f28446868b8d19423be466c8d3f17ae3c7650689e71cdd3e0e5038a090b1e3e0a5d9c93d127e2ecc78e4def95322a4c611862a9c0b38146f78f791a4a35ea806cded0d1236227c5cf8b0c39402e5748aed1d6d4026242848f0c7d401e5c38b7695872b0c6d350058c5230847f082db1871400e7b38bc09e833d043174e938812102c5b94cd1927a334449f4c418c5e08bc6204fdb8c2a3f6c3428e929c7b0d741b18cf49fa3228c7e888a09cc3398471e9001103138f671e8830a003208c41288110cca203a7c1ca071f0628227ffc1651d9d3ff625186169ff70d641ad8b769bc334941118de09ff3064c0d181970c79338e1fb8405080e187c319825502ca338a620c62f04aa310276ac1c91da93fde203861c9feb0c341878b729fe718a46bb86b51b993fc605280fa9fdf18742ec849108123f027f6c82d1a8a18627f5c973141e26244ff899d1f6e3e2264ac621192a31626e2cdc51ebe3fa65e686229fbb3f743154fe78c52144c61d4fe599aa31b27bccf790c2d3f8e28b86289fc318a46108b771fbf132c6e54fdd833237727edc61505960d3c64b4bf3839607347d84e43850e307a723ce471c8621d443b886d10c219ac42f4b1b9bae2c6c6ed4f6d80b639ec6e94ead8c2e1e446a68bec9e7324f449f8d3b0a06188a6d7c61916f236bc5b98ba91e712b6656c8eac996b32d43164f779eee3db25cfcb9f1ed93dce5cf8f729807300c5f94bab975620c2730ce3d10653db67b68e6097d33db44f84bf197e23ba45f489269fb32fc44914f6f97e22482672cce51edd3dc64d78f709f63017c7d84fd79a4a18c27eac3070c2d3f4e31485fb04b6187a7e8c6190926187273dc3110c2d2a5e54b8e7a9dff3bfc3174ea59a2a3a92797c1631e5d342e310849d1a152c565738b149dc33b8430f4fcf83763cba658c3af174e32c27e6c21d0c593a7e74f86209ce7100c1638e729d0b3a143104e8f9d1e18c27e5cd250429348e31782551a453e0e1048f829ebf3d7c3134da19b42186a75ecebd0c453f262008377076a365a6c7cd8f0c452c9e59386309a0f341c715ce3b1c553bb6776861e9f8f17b46b54d698bb235a27e2c2210c793f0e0e581cd16e1359e2028d669f830ddc6b64fbf839218ba633cc670c513ef63188fbb843a366a7dcc1cb1e593ede4d68f709f6b18a460b8b73168e372a73dce7b1e593ece31485090be235e27d8c06116e13ebe1488e1d1b613eb628486329f573ca45bb4fa986fa3b8a65acda91b5a3e2c65a8d849f4f032478c4fa5838a071c5b84fa39eee3dca7cdcf9b0c5234dc3134f799ef20a6c30d4fa193323e7e7b789a919c93c4e1f18f129f3b103c2068b729f3726440c289929f332a8c5508edf0c2a3d6430b4ed79dae3dc27cbcca719ea18ba736ce6d17353e566f9869f1bf139de73b861c9f2718bc0ff808f174135761fd82e11ab92c1e583807700fa32fa7c8c95502d2254a7c7c61f10be34e47c6c86910fd3d5630c82911ea93d2672588991c9e30146738bf11caa24847bb89351ee6252c731895f1cd625cc65089891e92267466c89ad1c6e3dc46868ecb9eda3b2a62acc5518b618f2639c61f1abe3bd45914bd5806636c278ac21b1e2934c64428d3110be21a2662ccc50c2d32265038a0919122f527b0c8751ec221da5eccbd918e53e2e1bd86189f070804103862f16ea16347c14f899eda27ba7c3c62f044a3692744c6271b6e194c6dc4d2f893634ba6f3c62f1bce1a846f24c4b98963a227c2c5d91ad93e0e5c08b769bd313346f44f819f0218827bfc5f10bda3dfa7c0c4991ce13dfe3178f690c3d360e315819d02d232ba6dfcdbf1b062d7c5bb4d159a2a032c30f4eb384323aca569c34f15a53df610e862c9ef7) (q (ReplayFast.packedGroup 6 0x1a1c60f4df7860a185a63dc45701c2187a6b6cd6d18f637da80bc627098a405a819c8371a2a20e27b1c61f10c221b47b14b5d8c6609140b28d64a007386c8014dad8c56016c0cf8cae96ab18cc0b28cde96af18bc5ab8b55127e36b431689e716ba0e3479486311a4a1894494903296bb18943158b5d1b5a18cc5d5863115da18bc574862d043a06f46c68aab101e285c43089e712f6290c79f8965134a2d5449f8b5713263f5c68a883714ae33d44fb8ffd044e08840b989531aca3ab41208e3b0c3a21247308819179a39044218fed035e215c4208c551252391c43688531ec621a4724887f113640a45f88e4f19ce39547d18e631aae283c4ff8f891f6e26744c4897312be252c49a8f6f1fb224546019017112a1854445805b1cb93ff66838616979b189c6968ddd0c2a2f347fe4dad9e7e189c6d685090c5136b6683861696932d243114c0593fa26646024f3f8c6218bc31484cb1bce2d7479f86331b5a2eaa79fcd4d0c563cfc58886290c5e132c5768ae91bce279c2c6897b1f2226945ab89931fae345441b8a5719ea27dc7a18cd51b96317c30b87911d5a14242e38513087e38ec4b38a4110c239844218e3f17ee101430e4bf78c42223402d86150ef63d645fb8fed10822164723886d204e3d8c44c902917e22d8c6a6862b1d5a38ec7308d15106e210c71f805b0ef61e4430b86151eb22fdc7f6884110b2391c813886d1ec622648148bf100c218b402f8d4313ce3e444d28123043a36ac7c5861d17a23a4a5b1c9131ede285c72886190ffa300c7a9901511293d0e7a184050c393d0e6a6862916ba18ac5aa862f1e7e3d0c6ee819917562d8c6b5850912ce34b43bd8eef1c7639847eb8d15106e210c71f86230c2a3cac7a48a411226066c0ca8aed15d2279c316897b1f22269449f8b571326295c67a89f70c422234030805f1a86185c3c886191eb22fdc7f68841142e363442c87fd1ea621543128929044e088481a4d938292364a5e8cd4d05323d6430c87fd1d822f447a98f57202a139444a8a17122a40ea5b1c5bf1a0e185a7a1cfe31a0e185a79fc6290c5e132c5ab8f3f1fc6372c66a8ce89ea312747a84f3f9e7e101430e4f3f9a9a3f5c317862909962d5c5ae862b18ee335462f843f10c2372c2848967181a2eac520891315da2ba44f3897b1f2226944c98d15106e295c67a89f70c42223462b880f1e7e18543bd8eef1c76398440c88431fda38fc42088591c8e21b48138f631c9622648148f6f0c2e1e4450b8f591ca238bc6018895202a2d147a18b6296232d5c588862ea07b3e244ff4dad8b1a18b410e8dac97ab069c5ea4f499e62361c1488618974b18b40918ba4962318a42658b109c4338846884e1d9c3a18626b0c1231b252d866a18f651b352d565aa8b611bcd36b61228123037a36b2765c87501be21da5b1cd15106e2d8c7778fd71c62203c7fb86151d9618cc6b084050c3935863188d151ac12d8e5a28d450c312d5e5ab8b631bcd40de68a86af1ac1341e31786290996379c5b18c7e9d972d745d5862d1dde38c44078aab8c6206f47474bd398fe2f4c5554c63958a31da56acf2b1bb93fde6a686170f223d645f74eef9dde35366a68616a02b2154434901496bb2d4c5ae8de697572eac3184d159a2a3fdc310503b98063dbc728503598aa2efa5d5c61d1756379c5b1862d0c463f5c81a903b15aa379c5b190170c2a18ac02d86270abe32bc5628c6295ab2b543118bab1bce2d8c30e8fd7206a405c30a903b1a2a20dc4b28aed0c5e2ba431681bd16c224fc4c989e7122633d44fb8a57080a0fdc521886112f6318c562862b134a254c4248e410c4a3ab471d8e611252210c42b8e4710da016c6578b491902107c43b88831c92392c7278ce71caa3e8c7318eca95ab188c80b86151a2a06f466785c7158a38046b28ad504a60904315805b1ac632bc0cb86251e2a18f41108d8c9d972d8449f8b631326244c75586190ffa203c7658d451a0e38c47db8b451082267442a898910d225cc43f895f1136252c814902d9ede24d280bc6270aba3ff281dc6231756379c5b1861d1fae40d44b2862715da18bc574862d037a264c4f38b6119ea295c310840507ee101c521886112f6318c562862b134a254c7008d6515aa094c12088492076188480b8e41111624fc48989f70c4a06bc7568e3b1cc2210c42b8e4710da409c72589291c9e339c72a8fa31cc6285c6ab8a0f13fe3e247db899d131225cc4af894b126a3dbc81488991106316c62a8221205940ee6ee8d2d0abe18547fec2cf1901318e63f8616a06b379c3168b630c56059458785c718fe185a587c245037a337c3348dfe96232c445878aaa9d8f2234236888a975718bc265862896b310042018b729faf18bc7eb8de7099618a27ebc62f0c3e0e3479486251fae18c4494885f15d22bb467a89f716c62d745ac8b610c5a279c49f862b206610443108d15106e340c05780a50c321ff44078d4517f22eac40c8843105a21047638631082218843158d030c3202b40578ae915de171c0de9031184636343118f31206a3cfc30a82911b0e3cac6318ddd1faa3ff466a8b229d8f2904763903b043a36346a1805f19d231b463b8bcd206d40ee3158ec70c6210443108d030c3202bc49f8a170c46244c81d862b134a3e441fe884b0822188468a88371c8222344c98a570c2e) (ReplayFast.packedGroup 6 0x33ea84bd097140d437e0518b709ceb00ec73a50dd837a3632638c3f318a62c145848d1d18e1436e20284871add43662848628a16f212442990b70c3935be6e9869b1add435e43f9028a13b187c2fb909ca1ab04e465750d38c2a0a341a88dd6a19b3bbc86650d185c637ca692cd250c61433e4a58b1097ff2ffc596ce211a721872647cc8f165a3112866ce2b20e12e0e5d98b8319a1432e4298f8e99ef30cc67b4b15962a2dda864c63307fa407a58fcd49163d2c4e2ae8b12a18f18042458d6ea18b0b5c67050c39cee176472e4e258c3e12641fb90b0a0fb040c7f84e299c5241f47124dbfa052392281fc2cd207d2c7e58f8dbf199d43065738b149ee326647b8508b8c36127484550bf9fb224d285ec99b1ee141fe83f8cd0a163187c1c08451216142ee34b8ce0a1730fdc7618e0ca16f300466c50b5819a30aa5f5c0cf18552ff65fe8beaa16718841fb84991aa942c66708697160542be7c790549ff71e947fd87a2a15b244c67950ab9fd63f5a854c4891a15429e5f68e30a14b252c7a14c0792f62f6a614cc2318513a563d28e950f4532864f689fd142234345c68ca1180e417c5eb8a0b141a329c4f28e6ea147244c7294dc193162672638cc711b813cf679e906e9ca7343c71f8929173134fe5058d3e9b9f1a446e74e07852e381a5f8c16f1e5939267248bf0a04f409c5f84e4b9c92392a5fad0271c9532866508bf497fb32845fe4b119622394a850cb1112e93d0e58889729cc339847a15029913640a27c8c82f1f2135b66b68614a07333a481c4b6196c218c284dd09b0c55300e601862a9fff3ffc3154d519aa2188281ad0350c292f565ea8622a0172bbc805509f9ffe18aa76aced50c61344680e8630952f2a4c54b5073a0e618825d5cbab0c293ea61d68fa89e5f06ec797508da11a3442781c5771e0541a64308f63202a226444a902920d142761c58d2ea0f71e943d1907b1dbd426e0b2819d195d33966728a089a5f187c1718d2ea13326744bd89889b8f04a46e34f759eea3442828d051140d425e2c48a08a12b21fc7144cd999b24052849cf9f133242464bd8984962b185c5748b14980705945e44e259c4a300a7d2cfa51ac92d8e0ce8c0f195d374616c8dd0994721d443b8ca316c53b267318ec89ae7129c6b9508f968a3002846c8491ee9422e14c8c6ea11326647db8f9f1f1227ac4ff89fd141e282c728cd0d17ae3942843cd0d1a7d421630f85f705c6128c1c68eeca10715ec2ba8eec9d372cbc5a58ff49c7f252471f5073860a126c8394d51860a354266cd07d10fd3be64f58d0d13fa2e345058ca11df141b63d287a320da3b7a69fcb8d17ae328469f8bf519b2301a739c2dd1ce53a367468e9b16ed42062ec8632975b1a4c5d6507f970a2eca83ecd3910c130c65038a0919ea08241038c30a0f72e1c7fd4d5b90ea21dc06f8d5aa0f32fa44ff4aff95fe376a83bc07b160d41d644c9028a0e70fdc2448dd4a0e320b47c8506f928e38fa836cb851ff541ae7188b44977f21545df50699ede300c7eb506792de2612828d051141141965a28854a0c72d145fd4f39927a24fc79c84ff0c7d3be677c906197ae417e69f8cd8a0bb247c498505b930a41664a38e3f12dd3bae7758e3e9daf262476b8e689a0b2e1c6825057930a3e8282ac8951805414e5a2885510d12ffe3bd86150c2e1e447ac8bfe979f3de45e74e279c4e34427d5ceff1f553b267648d56a0a3081c1048b749beb187c68a8df4a09f3c9c772504d85b230e2825cb7320930b7c7394d51893a34a43558d50a08f34ec48950459d6e1a446784cf3973233ca821c2971e0141061fc83fb16e540fe2a08f5e9acf18cc2ec8d66a07731b46748dc4961f18cc0b28b0e98f721d463d88769eaf0ce419e8c369ad717946b5503585160d447074f49870e365a749ccd51a592f465e3861b16ee0a5c5994dab899631fa5b1c45b0c7d2fde30c83df06f237b2719cad31c1d30b630c83e305162d3257fcaff18592ef67958cae97bb0c1430b4ee99f46398a6adcc7b16e939465c68d3f1ca13bae4948625123e24c47754d738ad235ca58acad3162a0a5c34a8d5a95f32be45828e0697372e0c5bb4d939b263772793c24f1e4d33962c4858b0c7d3536319823d049a37fa728cca119b23be27fec2e30bee3fca78ec9f713fa3c7271bce3719b1380e319823d049e380a7ebcfd71ffa3942734cffd1fae39a2819cfd7206635346724fd19fae35348198fd117363ba45ee8bbd1c66269a5dfcfd71ffa2efa70ccffd1c31385e7eb8ffd1c2d3d4e8198d4d1ea5355e7fe8d5699e73f5c6794d33a06635347e88d329c4b35348198e249ca73f5c7294ce79fae339a5ffcd4d20662ffa711cd4d2066388a716cfd7206635347e88e2c9c5f35347174e279a9a40cc7134f759a9a40cc7ba4be79a9a40cc5f34bef9a9a2fba5f6cd4d17d92d168198b449c3f40cc6a68e1e9c8340cc7204f47a0663d1c422885c99433ff46504cd99ffa336271fcfd712b93d0e81988429f2340cc4204b119fae257a72ec6331bfe19a46b24fed860a2b4c1944ec388a23b0a5e1d0331fae35344948bc2979b2d6474f4eada06635343fe8be69c5338a46014ffd8c523ff43178a550bf2295a7feca551fa6295a7ebc62b12a63f5c4a986290a1a25527ebc62702d2255279fc86f1a6135b66b68bab985a))) (q (ReplayFast.packedGroup 6 0x40647f04de58c5231fc6f28de316ca347281bc6330bda40dc3168e8f1c36407c30e4e738c5e39cc0db862c9ce72b2c316866f045236326c0c55b1b0143be29d8c21051e43ba6b4c633080a35a282dcf9f20b626627c3c2511f0d2b2e56590b9045239cc5a786169ce7188c56586150aba123414890b90c6618a42848bcb0452402c6c38b39169a2dac5848c211b022b2430b4b4f8c461854148855d091a18cc314850919920c14869835306aa18b40db862f0bda340c05290e9093e0cd41988f0118722ce429f85930b2218fa564c6230c2a0a443148cc906a60d545698c65198e31fa6c0c6010baa3602565c617217218cc314850915962b2470d8d670c392b2656590b90c662b24202861c95933aac6b784870c392b2e5978629217218cc81b8acb1c3618b40db862f0bda407c30e4acba17218cc3018601165e40dc3c8862b0c4618a45208bcb0452402c7558cfb1b1a028c56590b90c663aac44589130f222fb471d8e611e8e08a467d87fd15e221647238bf501463d746c686232016285c3018601165e40dc4d2862b0c52142469b897b148233540d88ac9217218cc1148cfb1b1a40dc31485091e222f6431681dd169e39cc30e4ac990c23d8c83a8f6f0c5a086c0ee821913ce281c56485ed0c3a121c80f90490ade15c46198ff505123a147488b39169a12747808811203231c4718853f168a31fc80a857920aa27dc7eb8965023e2e3a565cd2d159605d48708e9d16f640ac6368adb1e722b6c4b287fd111642e43198a170c06180481b89a50c52126c874877d0c5a07744f38b591ce6187279cc62d03ba08644f38f390bda187424385d9203e43dc81c4f398c5618bc5d08ac8a1ef30cc29f853b05122ce487b4ba184b204345c94b59940e086431486330be22fb471d8e6115e221647a389130c46142469b897b148208a431789f9012a2d645d08c7f04a2096429f8f151d2a31544948b891ea63ce45df4b8f9d3a397a7f6cb391fd92b2650389131d56222c5f6822919f61ff45788e3b1cc221647a38e4717ea028c7ae8a17134a18ac31186290a1234dc4bd8bcb0c5e27e45a7809515922e8474e82511cbe3a544b2861d20d22c4c5c74e738c6617c4284901f1ce643f41878c3296b32f645a786330be215e480f861c969f18bc04a8da2965f185c85c861f0c52187431985f10822407c70d82290a12176467d80a31b1a3cc4755849b1dc234bc87e90e9165e18b47fa86151d1e07745a78b59163d30ee61d8ff4a1d312341828c9896b318a430f84110be234bc5ce850919aa3c448768bd91b4531ce66a8c72963f18ac5e58d2d159605d474e8b1e971f1df47a950b9a17206f43164f0b8c5e27e46538f0a968318a45808d891fc22d0459f83ed1a3a2e3c31f50eb974e340a85cc62d155618b43158ff10c5218742438bcb0452188c80590b9059e3d542ae829106f20ddc5a68d87161230846818d8d205e077c5ee8eb11a5a335487590c31cba436429650b98c4618544f388490c5a1ff47778af110a6269431586290c3a121c5e58229217218b4314861d090e08a45bf8acb0c2e2d646818d8d1d56077c87f830f21fa187c72e84050b7a35ba5acc62b0c2a2b2c69681b1035e33543c886170c5a047c4b28ac916fe188c4f38913109239043fe8bf91cc2215c723877d1dde2bc4429886f1a62392c4d286291a6e25ec30e84870452285c6818d8d1d56086c0ee821903be222c83a8f6f16b20de41bb8ff520960a244948b4d126a39346738e551f4643f430f88612186310462a90e91cba21a486c85ed10fe40fc780905519a22c147a787a51e863d4c76b4b59959634b466a861715922dfc314861d090e08a45808d851b120a245ac904b1c1a365c59f8b9d1842368c75e909d163a39745bb90d91fbd42e630b8a171a0636348708eab205e086c10c81df00ae222c696909b205632bc66a81b1034a42e41bc837721d6430c72e80cf080a43647938f6d1b9e333c31e86010c060a3c29f8b8918e22d3285cc91310921ff45fc8e6110ae21bc69890751ede39047238e4b0c4618a430e8487160236146c482892172397420290d91c1a2cfc6e750b992ca244c31186291a6e25ec30e861f1f1e0fdc79d90b920aa34bc2848c17123a0e2c5218e169f8310047e04ff1974e3442805cf311b1943ae30b86290c3e0fdc24d82e31e7643f487585071fe9373e6788c211b9d42e630e83f721723834577900b085633c2827c03b1b5d3db66b78f6d014a04140648eb3209e3fc287fcb59209635bc59785bd1cba37fc6138d2ea1fb0fdc24d8e909fbf17b47ef504b982e412a75ecacb1a5a335430b862d0c5218742438e770bb2430c6ff861f184e42e41718dcd09963af287dc3f70936355286fc0a921bd43e61f68d1ca1ef43bc61050f58ffa2bc2879ca171a1943c605f8da0a1df314c5a650ed8c520b8c2fb8d7709363bd484e8afd20092d1e0d88c6c9d7b08a40de8d2d0c3e335431482e31fe62f646978b9d1b4607746c64f3d828e24f479e4afd8c460a3c57e8d5f1d7a2d1c7fa50eb9af2188c314862b18e63bd473d8c21195e0a3c57e81a51b0d35667bc8d589a13187c12a80951a1143a612a90229f1b214c7c6905495e338ac8388af11f212ebe24d8bae9bd330cc6f450e78c5e02340ff8ba09dc70dfc77150e581522dc2871cba719f543861148f5d21be) (q (ReplayFast.packedGroup 6 0x2d1430e8f05203233c26f2ce0d0c6618a43578de50bda407c30e4de5988238343198eef1c7639847a3822919f61ff457888591c8e3aac445862d1d1e244c5fa862313ce028c87186291a6e185c4bd90d9142e269452090b90c5e27e47968ca71d3a3b3c4b28de51c1a08a467d80a3217218bc7968e9d0c5a3a3c4f38eab111634b40d8848d0efa35526f2cc990936127483488111c622d1430e8f0520323692598cb311b15406e2bc8573168a27dc5049068a1ef18a47698f8f186e372c16f90f69b4b17646784c419c1a18cc7778e3b1cc23d1c11487fd15e221647238eab111618b4747891317ea188c6c6821b0432279c56290e30c5234dc69681b119aa1e4430b897b142e269435786030c02290473d830d060a0c3c2328ecf0efa25946208c330c5e27e46538da50c520b8c7d98d8921dd310630b83050efa39ec31486331aaa17b480f861c9aab3b3c4b28eef1c7639847a382290ffa2bc442c8e4712262fd46c6821b043218a469b879112f6285c4d28a410c5e27e46538da50c5218cc2f890c90c39369630f9069012a3d4c74a81fb04a23692877c53f21dd3fb624382cf05223fb27fecffd0c5138367068616958b3cc46c64e0d9c1a06f43164e0d9c1a1854182848d158a17042db86af217208a48718eab1b1a33ec6aa8f31205e2ed424d861f188218542468305206a18b4747901b0c4531063178c4117e2095404a8cd521c22adc63b501ba0420a441658b3921d9383670681bd0c59383670686291a6e25ec5628a170b5a17042db85bd0d5e180c30089a5217208a48718eab1b1a33ec742888b1e62028c81787fd1dde34b45fc8af119aa06bc0d88e6110b23bf47a38e472036121c30e501b99322ed424d849d0c3e21847b1881120ea38c47248c411fc22d1442a901520aa3f6431689e71d1e086410d86231226315448e901b126e39345888e551f46379430f822919f6028c7ae8d8d17e2095487080cf1a3e34240ed8b969bcb37947698e9d1252426c4b28f43131226747db88491b1233447344de59dfa18a463f8de50a7e14ec8778b3116812e5e5cb902317b230da620c61f0c5e31045f88bd921c235dc0678b971a11383670681bd0c59383673d846508de0c3c234830d0c522b142e085b70d5e180c30082291b1a33ec79880a3205e38340c58caf0c4633540d2862d1c2e0a3c5808b4d07e62c241f88d1d1a7a3ed41bb861c9c2f08a46c68efd1e6242e470b8efd045233ec0518d8d1e623d745f890e11a4636248764d239a4618a41718f111f662f6429f90ef18823b82691c61f04aa033c69181db1a3d385e3178d8921d92b1656281bd0c5943b63148c211b562dda706ce7518493e3e243861c958b2b14555862ca09f187c7ce8d2e9c671854182848d167238ca562c623158a18b43fe8bf91cc23d1c3148d3712f608a48058913209e290c4d290b90c3a212442b8e47142e3aac6888d8d111640bc10c821b17ea3bbc6968af10f2206c4429886f1a623e3c5878beb1cba25944fb823d1d2a279c8558869180221847a98e0d21f93e3e48987fd17f239844248857205e3bbc578885310de34c483a8f6f1a5a33547a38e4717ea18743148d3712f6269430f8f8f07ee43f482a90ed1cf6247484d896513ce385a562c615060a3ac430e4e0d860a1df26c4c61d06f2362459f8e0ca09f1874316904f0c5a2aac5628d2d0c52142c2838d3712f63bbc71d8e610c5a1ff457888591092214c4378d310c3a121c7a38e470452438c52189a52172244c8058e4b20fa285c7558d111b1a086c6d78eef1c7639843fe8af110b22124429886f1a62222c83a8f6f043608647a38e471c9634b40d887911a6e1874243822921c6290c4d290b909360b8c87e8e7b060a0c3c84d877d21fe259411e81db1d2a279c5038f53216e415448e8fd71c2e27dc5b890829b5f187c4308e5d161e2dc4434896513ee279c855507d958a3bbc71d8e610c5a1ff457888591092214c4378d311e8e391c4898e4b0452402c69686290a16141c69b897b0c3a121c8718a43134a42e44f3907d0452402c5628d2d036206bc66a86290a16141c30e84870c5a438c85c849b07ee0b8c6d7862905c608a4871862d0a0e2b146968cd52016279c0d881af0a1618742438a4321722a5c6a68ca71ab23fd47398c711f9139ce314861d07ee3bbc71d8e610ffa2bc442c884910a621bc6988f471c8e244c7258d3712f6121c4d28e7b08e63fd484d888b1f920ddc4b290751c1a3dbc21c8f8f20aa39ca6d7c62f0bee3fcc76984cb1b5e3fd460b8afd1aaa35645bc8e8d17463c9a83ec61f10c239745878869048225945b889f72155413e30a83051d622aac3114beb952e2fac86f50ab836206bc1148a171d563634445821903b641d462a8a071ede42aa5b8ca97216a2fac74e8b7121be413a6d7c38b1f9131c61c589f89ab30fdc24d82291aaa356487e8c7100b636bc7598f1517463b9483e4e73942e3f5a719c615091a38ca85cd0b9045243ac31650b9a17239cc31986290a122cbc70d8d670c392cbe30b822921722cbc30a8e730c5a2b2c337863316ca101430e4c71814a085a5a7d00b1699312686f8b71007631225b2c305195a085a81bc0bf16e939ce56590b90c6618a4357862d1d1e2c9c70d862f0bda407c30e4b2f95962cbc85c86330c52142473985ed206e35a430e4fe19e0a) (ReplayFast.packedGroup 6 0x1ff46a2906a95872b0c6fe4d898a8e152c31f4bf789222fda74dcc270be238027f6cd2520613e3e3128223025a35ea85cc62f21722dd2738c621080a39c287ece1f20a941a64cd8f9e9f0f312c6f54f859f0a18725d0cdcb0c492ee655e8bb8a10f27dc4f689fd1e3a28448434ef790a63d8c4378ef695a30f9c05f861a99b331dc6968fd50c293fa62af8fe89c3f3bbc71d881920e2215470f8cd90c3942ae30c83af1e2d2fae1de8cfa9acf125c64c4e299c4638a281bc8611ee933966728a069aeb386c0de8d749b3b18c40db82251b393d2e0d28f4a9e13208c41286191a8a186c78490369d5b3ab4315501b8bde0b5c2264eb599aa3ad2817ce7b00b63262768c6291dea3b426e5cdcb205e18cc30e901b1c36359c2848628a17332fc0958da69b23364486d4dd98c2a15741488dd8a037185c114902f0c6618746e5862d1d5643ac86d4d99814a366274bc49d1d2d40be30b902f0c2a0c1430e8eb10c5a2aac311502f8c5a34443fe8bf91cc23d1c315902f1dde2bc442c8e471a5a185c3148d3712f62694052888b174e406c68a862d037a372c85c861d21b60fdc5218b551aca187c4308f6312ca09045f59075109227dc724885310d2279c55589132155406e31682292036340a6a0c1b104a63502553caa715a235ea80dc62d1fe2372c80d84870c39384e6238ec2a03702946b7861698832f646bd4c27984e18a2878c08b21e138ce6738e54a013165c8044e0d952a2a647064d5f9abe2c8a706c1d521c136062478d809d5b3a746574dcb8c56372c70d8ead1c1a18cc35786290bda407c30e4dcb9b9618542468e0d0c66180c300822921c62b1475586290c5a3a3c3118291167243bc71986169d5b372c30a848d1c1a18cc3018601045218bc3168ff11a2206dc59380a5158a188c1488629167243bc30b8e338c2a188c2ae829121d2332471983350662331e6638c5e9b97372c70d8e0d0c661abc75686290bda407c30e4ead8c5e372c0db862c9b97185c70686331b963ab42d48f5d188208a467d80a30c5a3a3c489862313ce303c7558ac51fc6269430186011482406c243861ca03715c42b78ff50c5217b43fe8bf91cc23d1c69b896512f6222c8718a171932126c24e88110f222fb45788e310c3a21647b1903f2096391c7258289167243bc8768c7f2032406a756ce0d0c6618a43578dcb0bda407c30e4dcb8c2e372c747862c9b9727e43178e0d0c6608a467d87fd17f239847a38f5d1882028c3148d37181e25944bd8eab1116363456290e31fc6285c4d28a410c46244c6e58ead0b5218b410c821b194e384c5d08f8713ce1e445f68af110b2391c5fa906921fa1872834d0691f1e3d4c3be82910aba187459c8fed15d233c2709c22919f6187c87e861c9b170f8c6c54ead9c1a18cc755822921c6372c67d8c41014618a435786030c0218b47c78c99093612744088ead1d3a2b34709901f0c393ab63198fe304523634317861f13ce086410d8ba11f0e218465389130c4627e467d87fd17f239847a38f5d014625ec3148c0f1d56222c56289a5148240ac62a8e4517ea3ab43be8291167243bc74d85a51ebe0b3c30e4e9ba03e1872756c9131a6e1ff45fc8e6112ca3aac4458a171dde2bc442c90690f223ab26e5c6230c5e38343198f5d188208a467d80a3181e3aac4458d8d158a438c7f18a17134a1abc3018601148211a418284650efa372c2d9862d13ce3a6c5d087910432086c7c3862f194e244c3fe8bf91cc23d1c7778af110b2391c5fa862313f218a469b896512f6362448987fd17f239847a38eef15e221647238bf51a6e259419687a51ea621544378d3120ea3dbc7eb90b720a936267a98d8920d13a6e3148c451d36361a6e5c9a50c5a1e4411486331fc636347ae8cfb014618a44f3862f194e086c10c89131d56222c3fe8bf91cc23d1c7778af110b2391c5fa862313f234dc607896512f6285c5208dcb17b204ac6c38ba1159241a47a98edf1d2a09448734dcb8c5218cc709901f0c393e1e31780950f4a1e8c7cc8e9500fe32fc7c34d898c520b8c3148d791b1243ba564c6290c6617c4864861c9b0f18a430f8ee10be243bc63f4c419c1a18cc3578c411b0e386c31486330bda407c30e4d87988218bc0db862c9883310430a8bdd091a383431986010452438c562862d1d1e188c81082910aba0b2c59c8b4d1c1e2c146308b77098a361c27d86150c46157431486170a122b22620ce0d0c661abc3148c411c3618b40db862f0bda407c30e4c419c1a18cc6968cd50c2e18a486c86af0c06180485c822921c62b1467d80a30c5a3a3c3118c410abe32bc74e8ed31f7218bc2f68dcb0a3243dc6ba4c419c1a18cc75586170452438c6208e850c5a3a3c489862313ce33ec0518f5d158a18a469b8d2d19aa436477789a50c06180452090b91bca16cc2d48f2d1fc2259472f8e9d1da63ee461b8dcb05be147468e8c330512361c2808b6916ce2dac7808b3119753f8686c8efd1fc208a48718e3b1cc23d1c3fe8af110b2391c4458bf50c5234dc4bd8a17217243dc8708b7b18660a246aa84870c39355664c8b390936127487788111b9638c480d4f2d9dde38ec7308f47045233ec3fe8af110b2391c755888b1d1e244c5fa86230146438c30b897b0c52285c4d2862f13f23cb46538e9d1d9e25947c78c990936127483488111c62))))) (q (q (q (ReplayFast.packedGroup 6 0x188c313812302ca2ee2596cb2d206d39ce311812317a935661188cae9a9b3b8c5bd8c209b3f367c5ba4da99b5218b254bc5ed0c51420e7bf80fa9a2f096468b4ab18c52141c5584ae195c632145704b47968e18aa5b8cf491cf632627b0cb4d1f163cc46de4f759c423dd47738f60980f259c6528c069aa7185c14c849d1aa53bb6776861e963718541488b1aa1ff185456a8cc897bf2f7c0594daf9fc618ca5e4ca951522303c5e44ec196e60ddc7604cbf997e18c25ccc1c9047538fe71f8929173141f631880af190d374e3108df70912374a691c61f09460e1c6224ea98c62349c7544fb599a618b4593862e9a7b39dc1228cec99bb33743144c97986618ca79bcf37192d2c2668a90a90c39353e73d8b511a9d310e1c38c429ad318cc2848d68960324a43128e4d1c9e411c7b74dc3852e370a868c5f121a1385e0b18626a047186c4078d451ed12d0677b90749cd318ac7a58cae97430f7c5d08c1a9e5b3cb47624d899b1226425cbc62f025607f483b4e4d9c9a24a449a504f870e413a684c8491ded38c67778e309a5f3f4c6974f8d8c3e2184064884911163e327b4c81920e1432e83a90292196222a67bcd251db93dfe08081070c792cce1d78618999b188424e8c4c99c3128c1718ce09ddb128c1718eec9f5721b44414f299e5218c25cdd01917353ca659d8eaa97e72fcc6dd4b459c622d12869cad31d2d3c3e78790d2a09b30848268b7696a33d243164e9789123a5a697cb9d01b234ba59ecb3d0c3136ee318822319f537965bb8ec305b6113277ac61f09360b8c77a4be38c360e0c8454ef19a6e3bc278fc49b1e3d30a6614863295e73cc45794c09981204ac5f14dd185963742646c49d218139f64248e289aa7354c30b4d899b12264a7a4cf4900be18aa7a4cf490c5601846a186309ec33b2c83d4d359d9634d47b04e9785922eaa682c4870c393d1610e8f449f333e647828d051e11361610e8229042d2d7630f84111a5d3d267a4862701da1864315805b16ba185430b8d850c4a3aac30d8e97080a1872742c619076a3a126c2c6250c3a11c4315805b0c2a186424680ef1a623aac30d8c2d197a03b47a48d031a4a3eec31180610c4e2d743578291167236147c58e7d08d6185c3188e7b1d0a32342da85bb1bca36ec5ce908b16a23ca47d58b7315a60b045d54de58c5e186c311805b0c2a0a4424686171a4a39ec6f2862917b2052c6428de715aa0a646668ea11665323623880ef1a623eec311862b00b618547428619091a0a44755861b185a32f431780ed1e92340c69280610c4e2d743578b391b0a3e2c73e86170c6232347c5861516ba36ec5ce908b1efe18a2646cde50c522f640a585ed18fe2b546308c8c9eff36ec5ce862f1efe33da73ec6170c4e2d74607862916fa36ec7bf8b9d1a5e39f47b4908b0c5e187467bccb719ee2dca59ec2911b0937461a785411ba143e65768ae915de18a42fb90ec9f833f0430e4c3f987e43e27a4cf4901de185c3188d9b043a18643118b3d0c393eee7dd86309e93016c31550e3a026186c11490e30c313b7676e8cfa9d833b047a44df1824618b2700ce21170331ec5c04d919b221882670cce11c0237c268fc631014a344273cc1651cf135566a18e8e9bb318547588491059e1a646ec50dd8c62087486e4b819a723d8430f8b811d962dd25bdc61b052e0f8c60d4d41820e089c6a04cbb8a12360c3134b319a2a03247514b6b80ce01946f54b9b9e0a2e6c78450cb8192187442490ca972303fc5c84cdf9a962e047624c59976a126462c4ba38c662e8c66f4dff9cee16bc6ff4f938c5e09540dc8f929aaf08743164d8792de262c72d8fa31cc6361c6ab4c07980e266a5b3c06900da37aa5b4ce3d19c92cf630a83051d6135ee3188aaf9b9618626d8c631039a33ea60fce1d183d3d4e7a986189fa73f4c31785f90c5137166e28bcb1b613fee5768aeb1ff6185a6fdc305059615741a78291091a0ca2843c1bd0c5937a673087fd17f1387e30c8ba7016143be87786189c5338a430e4c499892186a6e7cdcf0c4d2f9e5f38e1ea1fb2f9c87e50e1a1c218c2570cae11bd143d687a861897ef2fdc30c4d999b3218c2706ce0d0c61436e86d8620a1e343c430d4e97860a3a5a5d7cbaf0c2d43a68748620a15342a431050b5a16a18ca81fd03f0c4d431e863862096272c4c3134ca19942421a7cacf950c3d33b66768632a177187c85d8dfa9b03164c6c04c4199aa31026b7cd6f0c412fc60e78bf0a093142c8244ec59d8a2642578caf10c313f1e7e386329b672a7c54d8f0895432a945508f0897532ea46d94d7d9afa2abc6bd4d659a2a39dc2d88d64984f309c59e4d1d843a363261bc631037e3a3a7f0cd3712ce2f6a5b0c631043a2d82700cd15184e16e47004f2d970a352a65fcf6519f53ef60df8fbc9ea33d443104b8b8a8a159c5c550778c5e369c3308da29d8b264c7cd8ec495a318ac0d88ddc968b1df430a87910c2e2d147a98823104a3c14568907a9967185c14c830f19652c1e583907700ea32fa6f2c05f00c23ec46a18e7e9d0b18641bb8f54a1ef3ae45bb4da9823e36a2873d0f50c312b26318821d037a3a1a67fc43d19fd3586311821d1ac1361e50789ff1f123edc7ebd091133d34c67988d9a9d6b3ad43144e0f9c1e307c6eb8c4b1e9637aa6fecf671b3541ae407861b0c32) (ReplayFast.packedGroup 6 0x42fc775908d1e0a406466e8dcd16ed2aae3178f2f036e02546c68aab1776368410c821b1e352aae5628b4ca1ff34b487f4dcd89963732814ce691d9e3322693c6250c6208a43168df71a4e340a78dc0c11e352ade4308869156e40a26c4cd891a953d3685f8f4c95ef3fac63d90549e1f2184787861e9e8724747a14f99a0ca3e647154afb95f62bdc5a64bb98c5a06f4311821d17713cae8328f2aa11f41948474d8987da36227ebc9e70c5a285c31889150c4618a41e888111e8e1e445a28ae11c8e3f5c05180a5015218643fe888b214e2fd43158aab186e3a3c3198a4121be386c0db89a50c5e27dc2f6901f0c4e259c0cc81231822059c6b88ab50ef6185c4248deb1eb2126c4298ef703b23d4c30f886121ca281c5eb8bfb1ede24746c34fd78c5a40743124d879e22339c7a18d0f1c7e361a7a1d06b15593c3e4248ebf17ad425e5038a09212e3e5c2c58f0ea1cb2184434861f21ae40a463d8ab79092418a5ebd05518f63faa6c3c9671b0d36b648e8fb720d636b282fd05f142e2f5a5ddc61b0c3e351c5dd8ab721c938f671e8f9706ca33927a6d0a51e9a3d0a775c9290c4a259c50b891f1dd624c44b78f4313163f5c4c28e5b1ee63edc7c48e1913d63e7c4cc8c071322264c7cd854d1f0641fc76490ac9e5721a482a4b978c5e088c5cb4ec9942e2c9c7644db99a6e25f44c24e8996f643b26dbcdb71d1236e430a8c4b1e5612246ed4da59b4a189a5accfab10963bda79cc91d20852b6e1228e5c9e933d2473d8c4c9b0b06f46c24d1b98960c6c68d50ab8c32121c8554d9d9e6236725c7c3df0c312d9673d8cae9f6b3d2c63650a98c4210148544bb98c4618b4313824503322ee2869d0d30c293c467108c7b21192bc648f8d0e9bdf18842028e9e9b332e9c30c4d7f9afe1882668ccd10c4634ec3124bb3976618926abd027162135c602b8e5ea02b3bbc81187fe9b1f067c6c74acb9a8a429c8314b41901e2d025cdcb9b20c536b64ce8989155b3d0c813c9291261348631181591a412cbe6928d8ca0030a2c63a4f918c3612741d78bd09d9327dc7644aa9815e2aa268ec1b7044634725d2cf8b0c5a09145d24eef9dde41c47c890011c614156424861d1fd6415469c886120c53e061fb8f809b1f00d46c750b99fa642e2873c6170f223d647174b458ffa2fb2771c19d1e963cca69ac7fd17f536fe0e5812d1e8142de317822320ed35fe2468c4ca117186c1dd908a96bf2d6c5af8d7e9a9b3b047b14bed97da41c47c89001214d2d0662088191f22408c3ff90a6a19b18643fe8d45219939067208b409d1b30047608e471f563a32726cc011d82391c7b18e8c9e8725347a150a1929a4282588c94d16213f667ec8e4ca0d73f6449b4f6f9ede3932821cf6f126d40a64409028a0ab220482a4de99bd2215a570cde910b13d1e6f48f469cc3398442b4ec19cc22162600ce611e8d3d4e7a98c0097f73d4c5fd4e2b9ea62152777ceef1c5538ee7778e3a97db2fb47154e7d9e6234946c64be797ce39f2820d0411d812f365e686209c532f9c7144c43875a310a5e4cbc90c552c260648b089d2f3a5c30a501da03a18c256fcadf15c13cde79b8614a1eb356431990f50ffa2fe473086192046410c3c88bed20d6353485b8dbea1eb2aac3164d599ab2222c87a8d350c323b8c3fe88111bd2185c3c8830517da2d148738b2e9dc7185c87a8d59111618c469a8de90c363b8c202849b1d2218b468886249dc73b8c8139075155a439c3c88bec9ab318c469a861b0c5a02946888624a1eb43d477790e6968b3bbc5a250f5911a37a48218859204e41d44248ef69abb14546ae4d35909234d47778e3b1cc23d1c44588571c8e409c83a90f51ded2d067238b409a6b34d448a86250c3235643c88bed1c76398431590f52086016c3148cbb206e33546d686171596127424390ab202a18a430b85f105c635c42398d5ea02b21845568e492052405483586310452355c6cc4d598c56067c02d8631195e35646f781711eca3eec3164dad8f222fb469a89150c56016c30c8acb090e42ac6d690371fc6335431286290f222fb471d8e611c361ff457890430c2e127430c8eab20d635347249029202a218478885f105c63ed45a58ff51abd2b2e4468e3b1cc21ff4578904310b2409c83a88491ded2cbe6a690431d1b41d48134b419682409a556c8591ec531065f68e3a9a9b216442a8f3e9a6b1ff44248bf91cc23d1c42b8e471c963bdc578879117d93eae30f885f1a723eaa63dcc7b1b66406469a501185c617dc8084d2182423482771cf471c8e212442b50439e8e21647234eff8c5631b45d0cbb10c512e5e31781b7172d377e7978e9c9693372c30c4b2d8a1218a2711ce231659403680686189a37185468d8b491bbd39ce33c8e731a852a5e54b8615060a185a54bc62d0c4a18c473d909b0c4e2abc30d8afd152e101430e4a978c62189430b8e7b2136189c557861b0c5232ec186830f18661a6c54b8ba11a4a088c77f8629161a14f42a08d2517a2186277fceff1fea30f419d90429743186431881bd0c4a185c3158e7b2136189c557861b0c5232ec186830f18661a6c54b8b7b17423fd45be8ee31a9a3c0463f8cd5188234b46118aad19f52bf61d7861897431a6c3148a97161a30845d0833706763f9a6decabf1b7931c666a90378c56067c6364bb98c5a)) (q (ReplayFast.packedGroup 6 0x32fa6b5c5d31ad5348e2098d229943279c3168e5917b63e8c8348e6713d6328478689fd1cda39444c889931f36282c2a68f8297871dec30a86170f222f0a873c77b21ce185278dd0a51e35419e8338d3e9ee702b46d84e579f6e279c72b8fa11ee637325e1cf591785339630a8ce516d215646eb4dcd93ce18b44f58dcd1e1a343471b8e1917f92a6e72c896718be36844b78ed920de2a6c7964eeb9cae3e847d18eea9943399c6504c5f92f639644c28d6d1b41405671d90149ec72b847b14d178362345a754ce3717f92e6e5c08b9a96c72d8c3154d9199a233ca69fd03d141e343472b8fa11f4627ac5f489fd1a7d2f5e3fe8eee974f189483f86211a3e18b27d2c2451f493fe60d78ff89b0f3edc7a68ed8a00f3e6c8034cdd930a337482c4b498ffa2fb283fd07f1692189283fc6190c5a18ac31286310c4e41fc0b1816721be344283fc6310c5618943168d1f20fe189c58786171b0e18a45d3856f17ae14542dd8d9097af18a4316862b1b0e185c318907f0c4e2c3c2028487174e25ec31287fd0f22347c2b785711fea333440890a717da386c620888b0bda06744b38a17134a279c6888caf1bba3a1c7478bd71d52028c62f8ddf19aa244c08f8ed31cfe16f46a68e4d13ee2c6483a8f0f16023d0c48e8ce71cb23cf47d1896f130a39147db903d1776281c7c181db15792e9e4b386250c6218ac313819d0c5218b46c3861720fe2c3c20284871bba34440548caf00ae350c0518e9d1cfe2e9c6aa89131a3e222c5b28e9109361e443fe8bed199a20448538f0f123a3cf44b78c411c9a353483a8b0119ce3d0c56882291b1a086c5f2821918aa051c49e814d10922b14430811f1b8e3b4c6ef89f7176a301c4948cd51fe217b450b89a513ce25ec72c8fa3130a39147db903d1cce2e3473285c121e22eec5038c8903b603045b38b6b157a367a5c6c97b12ce189c69e8b1916d62af46f587a3200e3e0c0358a0f0efa34345c68fd120662ff44f58f1d20c12eee7338bbaa1df18648778379187e4032732d00d169a0ddc1448c849dd727ac5f48eeb1e1a39ac732507f8c3e0fdc318862d0c2e126c3128b491a22189c05480a31d2239ec72f4c078c4639cc7474f9f9c6e2ff270ccb8d1cb7399c7c48ca713ed35be4f58eea9b0f18c430c8d870c4e372c3124ba7814a2e9c6b74d878c5618b43178631036e18947978bd78c563d7454a90e09e373b646d0cfa31f6e398c81e8bbb9cd6283c732cbfd1a1a38da819ce2d133640ca737ce6f14192fa65f48e649b9b2fa45004f899f123992775cf89140135b64c5899e9cb3262472c4e459312267a600cc011c893d1e7a38e449c8f30047234b5f9e8e391a735ca411cd538e65208e389c6f290471b4cab948639aa5caca431c7135c65218e36a12f425c30a5071a0e2187a7ebcfd70c552a5654a8d709bab37543104d679ace1882862d0c50c3d3c3e787861c9e8b06dc7a24e8382c63a0a6dfcdbf0c5d347668e86309f033e043104f539c563d4a7a6cf4d0c4938ae7778e2a98a726444c98d4b0a96314a57acce71cad38f666e906e9b13352c1f58d889acf120c6b34dd58c06127c6ea4b6996d20d7c71e4adb8c66059456d4bd58c46048c5ea4b91843609240d58b90955708747988f550c45311e7a38e47109237a280dcec320352e6e5cd8e209dcf3b9c7178c471555401e7829019200d434e30a830515d6434a813d027214141b68468a9d20da2ece5528aa3176533765728ae719a12a765768aef19a12a6e54d8a9d1765317e24d8ff51d213b9e3fe8eeea00f401c7844ecb8c3e34e442f906510d242544249062a1970a648254d099d82342486550718192222c3be8e3b103241c430a8f8d1e563b2c773907b1c5d431622990c49d0b2a8483d4f758efa38c430a90631ee93a5e127823a9f4f06e47d3501f8c6617b480f4b49969218c26a3c6250c62351c6e58618967338fc4b74d478c56189c3168d471a2a10145aa86309f0f13b47c350d395da434a6a3c62d1a8e18c43128df71d22344257dc4050c653cae4308f2a988f1ff47154d8f8c46056c6c750e59882353430c87fd1c5643927cccab71a72435a55bd065156d30a631981c91851351e31886251a8e372c30c4d479a8e0fdc3138631080a187c3158b0f0c592aae4348af69f0f189c275819902463e1c6ed4fa782ca3e9a814c96721493e9e1228fa69a4f41bc85050ff891218042eb8cc29b4b189c2848da49a8f1894318862b0c2e126c30f8d470c32372c3138b0f0c593f5e74e909a9a8f2ed47bc863107a2189411486170936187c6a383330c563f5c30c8dcb0c5a189c68180a9181e43fc7eb86251a4e18c430b83330c32372c3138bb51ef20f44114849b0c3e351c315848908ce18b468180a9181e40a45f282910362061c5558fd70c4a349c314863108d2185c19986191b96189c5da8f7907a208a424d861f1a8e18ac24484670c5a340c0548c0f205211ac4458791102231045a28e4d1a9a41d4580896719ce279c3fe90a70522218465b833f06823d644d2892912f617b47cc81bd0b82402c6bb8c4715f62ce45ec8b771cfe3ab474b4f9994823e6431485ed1fce18c430c8dcb0c4e12243168291045230dc0df811f20163b4c7428afb1672317c6bb8b7319ba16ac57a8b9519562d7c0358d6c9f333ab43bd8e9717563e645ca886915ee) (q (ReplayFast.packedGroup 6 0x2fdc3128f558c6234441148d990c32402c1bc8f5497ef18b40de86309e3f0fdc22883851e3d42c631586251bbe42c45fb86230c3a18c43168629037a18542448bdd215e2bfc0b282451cf23a5c78c82531a0d2f768588bf70b6e17046ef86af0c46187431686290c2a122430f8bdd02ca37dc71e861b15fa12645b886191cd233a4148861718e633e45d84d078c4642bc4f38be50b6e16f42e08b151a0e185a5f2c9f70c5e25ec3118615091242bc57f816517ca269450b86010c0606f4489877b1c76186c4088aaf0452347c7438d4717ae259c30c87fd1dba2b144458f151d820a447188b4d171203047238ce510462fd48328f3f20ea3dbc6738b1b0ab22b546298cd50c2e1e4472a8baf1eb243f47d18861211a24747a18e632146422258dc1bd0c3608a476e86230c2a18641488489158a2d3435790af1a223a442db85c10c062c6c6ed8f37058a2c1471e8b771b56318470884cb17a6313c2564aff8c2a189c79182cf0aba2bfa857cdf70c2938f630a86191c7a185a5fbc6310c5a2d545eec6230c3a189c5ee8eb10c312f766ef8bdd0c292c5630a861721a6127458a50f7a1a643da6efc61d0c46377c31886210c2a18b430c849105222fdc30c8379037a42bc6888624a15f186c78b8c691e6237f26f6cd991bd9377e31586250c46187431090b11bbe170485786310c3218b42db85bd1d66366405280ad015e186c6118c570c4e09147d3862f19a6185c30d8615052212446838ad31c1e18bc30d862919ae33642668cd51bce31746bb833916f5383e79b8e0f1fc239a2759c6310c4242bc6a086230c3a42c46ef85c10b861864316897b0c5206f444689130ef638ec3fe8eef1d82391c5fa8615052212442db85bd1d6631f430b87911eb23764715862712ce3cfc12281651f4e41d474b862f13ee3dbc6738a171e522f0430d880f043631a46838d4513ce2b4c87e8929123a3d0c4988e19175618847ea8c8b17ca3dfa5d5cbab1c1e26945f282c9084e07747d18c5519a221248088a071cc641bc430896f1c5a42f262bcdd90c2d3ca63108f2918ad42be8588ddf0c3a188c30a8631215e18a42db85c30c42186424882910c5a2eb430b4bf79b3202945fb861a975b187c2288bad1dc20b8c31784a31bf2186c6ce8c9ea15f189431186170c3a42c46ef86290c5a188430c8dd9122622343bd87910c2a3d643fe8e2b215e247430f8d391c76217c6008bf51dde3b047d5886921ae3dbc8358d5712ce410c70c82e3142e16dc2e18d1f0c36203c4bd84a31a8a326c7ca89e717fe18bc4fc8cd1125226948518cf3194e3ba25adcb5b16a631fa6efc6310c5a18ac5aa8ddf0c4d3ca6030805f1e5142c685886249b3b02946ce4f958c3e0b6c2298f949e47189c2ae8da4975b187c1fe85ef175a3c8a6f2c5f7071a12646f250178c4e30842ae82cf1d6e2ddc0b990c3202d42c68588ddf8c3a188c30c8dd90c2d42c6858862aa0370e34251901aa163185c318862d037a311430e90b10c2a188c31386311bbe41cc75786210c5a186424889671a8206f4314897b02ca33f41278fa70c5e27dc5f28d911b323c5c44689130ef638ec68f90151d82391c5fa8d45101e1ff471890651e7e41d47b78ce71eb21e4487e8f43123a26944f38a171e66185430c84911b323c5c05682910c5a09140de89e702ca3f5407280e91f62409408f863d1c1e3d8465a835706a20d3c1f389291b2a3e5c4988ac720cd3cce7348f33059233444248e23214625bc84889851f6e40f4650892919e5364644689130ef638ec310862d1a3e40547608e4717ea18646a2880f0ffa38c48328f3f20ea3dbc67386151eb2188c3c890fd1e8624744d282910922279c50b8eb3178234c410d8c6918aa0de44248e23214625bc84889851f6e40f46508bc310c20ff4808892908a63642622c22104323632757c6151bee10147bd8618a0e718c43138b550c5942c630b90b10c62186c6ef861d20e63abc31650738c2a186c8398621080a32b43164e97847e3a5a858c6310c4e2d5431650739faa0c1462b4ddf8c2e18746ef86310c46185483986290c3e128c1fe85f1210a42c462290d11d7618bc11181c91daa3b7430c8f3109220a4459e8c2d19962d342148b7719260f946618b8b0ad23b6a839c6310c3a187c30a90730c360294688862c9bbf18c43138b550c59419e66f8b831db2419a796c96f1c46394a848d0911ad938664bd8e589a1b180c6b94dd78c3e104475150699b961ffa6d5c62915a631846d550bd930a35b485e9068a04b086c8124aad8ef61e4469a5043a0862ab26e6ce551e3534fe30a8305091a40d278dc9e70c5a3e5c6688f1a9df3388c6874e519d1e06dc3184ee99dd23942833cfb720de419a868d0d10c3d2dd67978c489dd7279c775862ca17706f472e4f9d8c3e2dcc7ce8387217530263128c0916e9348e691861e9c7b344468f8d990c42126c8745027a04e38f454d4cad8c6232b4688502583364092834d03d141e41a477c508992de3b644c290889fc3047c7d84eaf8c6208a40de8eae9f8f14247e34dc386a20f8c6e14f0b9cc2391a778c96f1de1331e6308cc69ca327e44f3862d12e226146b68fb7207a283c7288f0b13d63e847f090689f073d946814f619ec24032778c9851cad3f760a58fdc998b0b646625027a04e39646d08c5f1de23b62786c17102de) (ReplayFast.packedGroup 6 0x3b9c30c4e2b9c762d2476087fd1c55390e755861503323eba81acf550bda185481a90ed069e3d5430a82cf206a30845868e429a233d542f68509206a3c02721c615092232dc66b8e4316e52ace559861a998b185c1a78cc49ebb2bc459c4bc7994e27dc77d4e0186763802680cd010d162f1a700c337187133be6778c18a0bf38d477d8bfd1416417a54ecbb3153a38027aac62f1d5618b45938624a06b18542489034a127269484990789e6b259c82c4b5b8c4e14f45ad8f349d873b0c5bb838108992a567db8b9f1cc632ac54a8bfc99973bec8794eb59416344a588c97b16213f6e30a8fdb1d6a3fa46ee4a95a07a42846b84d339c52388c48f8d32a0372b9480d4d17845a041c68b4a918c562a4454a4e39942238e25caca11172943ce50890f29a27284468950b1941e38e26e4ca0f1729428650790f29cb327b44fe506b923e41aa655ca17195539ae50b8e6a9c6b285c71a50cfa19e3962588cb111cb1339e6738e589cab433c72a4f3f96223952715ce2b1e7d41968328f3e9c7f38fc8504c2d9c36366a5d4cba90c293e1e7c38eaa9bcb0fdc6f24f839f0618c2756c62b033e3ab26e2cf5f1b893e967d286329e3f17dc78f50bba17618ca7e3cfc70c6535ae6b586329ee73dcc3184df79bee18527a2cf651e892f26315805f17912c4e30a861909221764284855d1e2e33c45898c2c9b8b37146e44c8582363212606cfe318192c4e755861509d22c4a755c6250c463aac30e86191bb2185a755ceab0c612f0e5c08bc29d57185430c861d1d56188424490b11a2a37dc6658ccd0c2d332e3158ccb0c4e0594755862d0c42279c30a8df7048a06f43118619052218748588d150c3608a43148f551eba38346888cad1d0e43ac7488aab176a3e2c7978669019e2c3c5ba8e811726047c6d48be515ae36da797c6150c3a186c7558621216234546fb862d1a223a4430f849b0c2d3aae66586270c3a42c406480d30c5218b40de8eab0c363cbc0de822321fe32fa797c62f210a185a87fc16b1f9d332e3158ccb0c2a43fc3198619186a185a665c6270c6618b487f86211996186430e86151bee122430d822921d6326479789f70c5e285c8588d151ba6180c408877b0ffa38c444589131c762f5c7608e4717ea18a44d289e712ce188c30b87911eb2434c7588d6721ca218484b8f6f1dce339c48e8f4320d6317c4b78e53211a36cc5508f0520323b144bd8dcc9e5f186c68880a921622b046078bb50c2a37dc3118291045218740db8f2f18923d548058617157233a46578e6919aa3b8c6648eb921ee0cc46634ccba1fe186c30a86210c5a187430f8eb10c2d43fe31489a513ce18b44b386270c3a42c448986230ef638ec30a86170f223d6487f8ccb018e21247308f0b12f6285c68f8bf7101e40544fb90e71dee392c30c87fd1a8a3d4c7148f99123a3d0c7b7906b1aae377c5738aeb21563e5c54d888d1df1332e30b86330c3a42c431186150c3e42142f884a30c5e3bb411181b70c320a44248900b1996324c66a8bf319d143fe3168d1f0c352fde1118f2f1f052fee3bd86150c2e1e447ac8bfa97e718c40758bf2a16318c485886249ba743ac6e950b18c3a188c30b90b11bb21862858c61521622fdc316861d21fe185c75886330c36188c3138617060a12243158405093618648558f7b1e9233a43148cd51762357417185f11abe0a6428985bb20813ac61828633080a126c7488d10a1ff2fdc30e86150c46185c18290ff1d62186287fc61517ee185c182861d091242c4319840521fe127450b89670c46434c7ac879110c218b44d289130ef638ec30c87fd215643341488def1d3235147fb8ec11a9a347c3018601156e391c725862912f6203c7b790c1162a2f9c6738d4b171624747a18e5520d63b6478d8e5713ee26140db8b4f12de0f948518ca31092389a87fd0ff13ee18bc408861b0c3a08a44f3862d134a18643fe897b12ce244c62387910ef6185430b8f5916923d8c7258e2f21ca3dbc673861f10c2347c4458ee71e86386448e906b216218cc5fb8405060a12246ea8a170c460a4431490d321d632b46b3860119ca409c6d08d0f1db2401c84650ff8c361dec3c8861d0c2a185c7ac88111c5e2d24872891312ce187c30c88610c5a347c4458ee71e862474858863317ee101418284891baa285c4bd862305221ff40db8ca7188e3d8c7258f6f19ce08a431489a5201643ac7aa90ff169a21245568f111ca625bc4c290911f6e3bac4c889930a8e314a642c1631f712fde5fb861c991f187c2898c8f19092d3e3188dbb04463d9c5a74bf78c4a185c44689130ef638ec5fb90cd1d82391c5fa86191a8a1ff4310862d1a3e203c71890651e7e41d47b78a170c52279c4d290b10c4618547ac8dd912ce339c3c890fd1dba27dc4bd8ddf15ce2bac7cb8bdc9bbf25ec494891312ce3d0c48e89e70c4624c46ef8a071412082466f8b831db241bc7784edd911a1dec71d90cd1d8218646a287fd0c42347c4078e3120ca3cfc83a89130c4637644b386151eb218c43c890fd1e8624747238bf51ede339c50b8491134a088c0db8edd201630b478b8d4b12f63b6472b898510923cb25eec9291bbf40b44b3891d1e86377a5fbc61b0c5a188468f8624a0372bb480d4ddf9262409a80dc3fd203542c6858861d1bbe188c855862d2162185430e86230c36)))) (q (q (ReplayFast.packedGroup 6 0x311431850e7a1ce18c266ec629111a187c315863100b61ff45fc8d1f101e186c30c8d451ed239347b1907519ba18945cc8f110c4e18b46818227192a03fc815822118aa3fac7ec80fd191232f44fb8965109226944308d3713ce361c843897b0f223eec71990a712263e8c8318f431cc6388476c8f5d20bd361e44687fd17f23da47268f6320ea3f644d2897b1c6624a46c38ea89e2318ac312805b173206746748ecf1522058c788891316c218b2788c88d0c3e18ac02d87fd17f2347c407861b0c3235147b48e4d1ec641d4312879115ee3f645cc8c951e2227dc0ce8b47213633a481580fd01fe26943168d0319120524494893d13ce2c425b0c6310246340c10e8b61029200cc0a24fc58c463f143184f11997a18b27e2ce731f752e6630f862b0c62016c05780ad0c4a40ac3168b99019235048438c231e4e358c78a8caf1b1a068c7e24b998c5618c402d8f67015a02bc3128b630c4e2e6478885d90c5232ec81f89e70c5a34dc4b289a512f6223468f880f0ffa2fe430d86191a8a3da47b190751c9a1e448538af712522c047a68e331db23e8c7db8f9f1f4226147408619111a218469d8d1d20b227dc82e8ea910922e6a740c9131e0e41648368cd10efa124478b4f118c5618c402d80ad015e18945b186270c5234dc4b2897b134a223468f880f0ffa2fe430d86191a8a3da47b190751c9a188c48a8d3b184a3dbc3c88e3315ee3d0c76c8fb7173e24a47839059130a3e847cf8f111d012e6631880ad015e189430f862f173218ac318805b015a02bc5b186270c5234dc4b2897b111a1ff45fc8d1f101e186c30c8d451ed239347b190750f222bdc7ec8e3313f218bc4d289291e9a3b647db8ea4973318c43158d1700b640ac0648c231daa09545cc8d6315b141b63c8861710c241648368b38962340b4783897b0c52349c8488b111b71312e625831917512b2e30c87fd1595381e30d83e31c0d2bde430861f101e18643fe8d6d214e2bda66ec86110923afa722c9651e863c1c4b286271db2391466e8b2a9d9b186414783e31d9a362a573d0a720a9362e6c586189d4b18b44f38ca71d51316662c8ea495df2bbc5758ae709463b0a6c5c28f1b15417e7db8985207a3e8482f4cb996f62dda752cea519713e2e7b78f8a952b244c3118f431e0e279c7d1862d1db23edc54a903d140e2824733858f041232ac5c18bfd20b235c44c28c0521e52a7682c8a9d1eb93f3e31980af015a302c7e78ba29adb2d04407861b0c321ff46a290a720a5347e3128d1f0c5936e67db8ea99f463aa26e0cdc11b7235b2782c791214e1df430b8f751e0a31ec71087910c2e418c7428d349737281c50482070b1a2e6a709c5f10876384a5d2ceab0c6218b410e8625174a18cc7f6861d0c523d5430a862b1792185c65b8d1f0c3618646698e43015e02b47b28d43181e3a0c7ee8d8c9c873aac091862b0c62087430c8e431a3e186c7a2861703322f247aa86290bda18547dd8d03185a3ef459481c11a863ec45bc8ce9181a2dcc66a8149099a35846f38de3166e31746e184e309ce2b7a7a2ceab0c622f243158c851e892e96318862d1d562e940528d850c492e9630d8fed0c3a3aac3188619174a1854248862d1676189475586310c3206f40918245043a18543158c03033205947218fd518d23e1c6c98d8c9f1738cc7a18f8aa0bf428482f4b3b9fda3aac318862b1792066430a861d059e18a47aa86170c32124459d86330bda142465b8fef0c5a08740918faf18ea146c5868c7f16e62f645bc8d431e5e3a0c7b24b3b8c32185c7f68eab0c6218ac5e481990c2a300c0b28fd500c2377459d8cd50c4a3e147d2862c9f0b18747558631174a185424882cf0c523d542f685d91f0a344459285c5166a2cfc5a18df11f9a37847218ded042d3e967d280eb1f75439e0de8fba9fdb3fb43128631014a40743164fed8c52189c7f686330a1218742ec8f550bda279c3168625101e439c30d877b1c76212473086150c2e3d643c88b491dee34dc4b28f0b0c623aac4d28b2713ee18646ec8d451fde24548478f991c963dbc3fe8e291e862bd47d18b2f1c3635d47e390c916ae3b1c4308e231eba37047db8e811d523e845038a09194a081c5e14b2f8c4e185431886290a1217647aa85ed1d56087430d8b2f1bfa34045ad903519ae13345868f570a822f427f6c6310c5a06f47aa861b1d5618947f6861d0c52185c842821d13ce203c873877b1c76212473086151eb21e445a48ef70c4e34dc16789651e1618ac4d28b2720622f046fe86190ffa27dc05780ad1a0212446ec8d451ea6308c48a8e291f32430c7258f6f1e862bd45de8c752002387414586b50a1232044bd8bcb1db234ac54a815b18612ef63158eab0c62087430a8f4b177a364c08e8fb0a00318a430a900118252e4e0e48c2b04463c32754d03d1f123aa2788c9f71a3a27927b8cce7130a3b647d18fa11ee23e7a5fdc77b0f222fec7884f9f9ade3e7a754d0a121623aa27cfce811f3e27dc653862c9f7b18c47de8eaa9f3f2fa47cf4e81a0f2399c7358bfd1c6e2dd687989e71df53cbe3188f2f1d553e7e73590a11f3d3cbe6a18fba9f173b6454a4bb59f6e2aae81e90a096bf2f5c5af50eb9bd22d7a743cae116bd2f5e5eb8ae09e6b2d145705055a11e4152848ced9212234dc79a4cad90923c2a773c8610c3e) (q (ReplayFast.packedGroup 6 0x43d65d28620a1e718643fe8bf92046186c6a2880f111638c47954bc7a1422f1c8794d03a0163b3275ac9291e992b2e4078acb0c353bee6e48efb1d6a340a809d01321ea18cc7f186230c4a2f543168631043a18a468f86210c66101483f861b164e18bc80f85ed1c36400c2b785710c2e3f2c24e8ff52096354c8458be315f23c0a5eacd1f0c421894313862d0c32121c3118629202643d43198fe3080a41fc30d8b270c5e17b4669862b17aa185c69e8ccd0ade3fd25eac6310c4608745ea812302ce303c7398dbd1f8943d668f862120fe186c87a849907ee188c31290130c32121c626862b1cf631c40b981650c2e189c86e86290c360ebc24c85f71e3e401286ec62f164e18b2802cb7b20092fa67a18be8a1eb347c310907f0c36185c24e89e70c5a25ec31489150c4643d4445880f0ffa2fe430c8d451ed23d8c83a8f6f075e18c43129013164e439c86e862f13ee34945bd8d011a9634644b28e330c5626946c78fa30f2230c47318af71e863b647db903d214238d45fe8d71152e37ba68cc62d037a188c10e8bd51a322afc6054be99e0e3b6482c8fb7130a3e845f450138c46404c315819f1a3e188483f861b0c3e12641fb8caf1cf63a7c30c4be9973e41e45f48aef99562bba809c6310c4618ac0cf8d1f0c4241fc30d90130c66185c24e8ff90c31404e68f862120fe186c311862b2026203c3c88f351682185c24e8bb91982269487a8915111618643fe8d45090e37bc85390b31e564194430862912f641d469b8f6f1e72189469d8e550c5a2c3c86e896510923d0c49490631db2279c7838a9d1f6e3e8c4c28fa1201d3306315819f1a3e188473d8cae95df4284681cd7117f9403e6b78e5b19562ff46b890a121e6281c8078efa977318c43158bb91a3e188483f861b0c4e185c24e8623034e3fe430c4bb9977218ca7fcc62b1a3e188483f861b075e121c8178caea0374174823cf5d208e416268fc6171a3e186c80d8ff91a0618b4314838d0c5618c4312805b0946421478f8aef05c618cc66081bd1a82358c6228e031e4e05c40b78f6518b240ac772501b8c56406c31986250c62347c30d8d030c52185c8428d411662016c30c862d037a3114701902b1dca2b6c5e080fb02023c5256dcd1f1ff2340c314861b210a18ac318901b0c6606f456d86271662128c312805b1ece02bc0568b7b18463c9c63b8d6319aa37942658ffca03718643168ff91a3e186c6818617203618a484283fd2022128c315805b197617dc1c68b291ff2347c30d8d03203618a4251862b0c62016c65d85f71ece02bc0568b7b16c63dca594cb2918f20a5c8768e130c4e33546744f73a1da189a681cd1f0c363fe4681838108a218ac31886250c5e088c7b9862920fa18a468f861b1a063fe45778616a0fb18cc0e4907d184630a4670861695df17c41fe82e315dd340e4bd86290c5618c4312862f04463dcc4fc8ff91a72347c407861b0f222d0479a8e870c5a2c9c68181b7194e18643fe862312263d9c0578d45214e402c76690651a96392c7e78d1f0c3618c4312862f044618b46818f67036e2c9c311900b1d9a02bc30b8f731b4a18ac318805b0c4a18bc1118f731cbe189a7e7cfcf1852259442f90531092435c831909513ce26947c54da59ff218a4171862b00b630847d98b6319aa35246d24c298c6603246144ff98c62189430f862d1ff206f43158c4519ba03247018d4100b63c340b8816f1eca2f0410d902b21053c3678689650c4e18c4312861f0c323e0c780862d0c5234dc4bd89131a3e203c3fe8bf90c3635147b48f63188e392c3c890a7156e3dbc71988611ada3fe431580c919ba2e4c4fb8f271092316c83189a5212a24a454a50839dca420a780c62b1ff2016c780862c9e1b18ac7fc805b2135337668f861b19ba18647c18ff91e1a18c47fc8c2521ce18b2786c62321563c3431385d9165a18a42f6903f0c2e3a2630d83af093a3a22786c62b00b6426a612c0af015a30927c1c61f1ff218bc31881c901923374315805b1a3e186c30c83af090e3e0c3128223172641f476a8f0d1ee63cc45e28c250c463b343148e691b493096315805b18493c0631890e7015e02b46124f839ff218ac02d909a9ff318647fc862b0c66337402d8d1f0c2e3e0c86c8f010c513e0e68f880f0ffa2fe430d86191a8a3da47b18c470f22429c55b8e490c5618c4312805b19ba185c81589a51ff20ebc24e8b7b0c3e189c4b3819d1f062a446748ecf168e18a44bd89f702c63d9431689e716522e446818b611a0205244898d4b12522c0449e8e33205a429476c8fb71d5230c46448aa901fa040477980fa9e0318cc2ec861b075e12745bd8405209217b480f8c330532306c1ef8c211e0243b466a82cd20753fe666e86250c5e3e0c30c84871a3e186c1d786330c5618c47fc90d90bb2088c30f8d1700b618b465e8b27036e18a407386231b1a402c81f90ab1b02086c7668b77184233c42628f5f20723d2c2aa8c4b1a3633545a68b0707ca0f8485b8c651eb53fe6312862f0c4e3e0e315863100b6088c7b98a9116c62a4c7c1862c99bb187c315863100b633743198ff9192a03fc06486251a82358c3168d03037a380c110902b0c793fe6315861f19ba18c402d86330192358c31280af015a308c3168f278c6618c46a080c900b642ec0de8f27048231147fc863c988b) (ReplayFast.packedGroup 6 0x2fb287dc621090e43ea71bce3717f9385e02d86210c3618643128abb8c622aec6e58e1721c1305630d81630c4e30543194d7d9afa2f3c5ef8e1e9b5f05cc6d74c918c52185c171861b075e12642fb90f920223a246488e1516422ac45b94c6d99aa31b25d2cba50c41347e68f8e2aa1d721248754de9909237a2809d0131c5538de71b8cb11ae1327664e8632970b2e143194f219e4218ca7d9cfb30c653bee6588efa9a1b34343194ae795ce18ca5f4ccb117d12e566588b94995732c46554dc999623722647cc8f0c65375e6eb8632a17732c485d4b0f99622c3a6f7cdef0c652dc65b8863296bb2d7431950e9a1d218ca85accb121692d566588b549cbb32c472e4c83990618ca675cceb0c6538266588e08961b2c343194cd399a618ca64ccc990c652c2e3008632a1b310643194c2b996230aa82bd0570c513d4631482d91871327630d83af093a2e9464e8f5121b218046808b7b0c6218a45858c210532380460a8e8a9ea3186c1d78f511a5230747fa4b0b8c3612745d28c9d16163fd474f861c993b32742848628993b186c1d7849d193a0a6460d83e5174a1abc7a88485091e422c6808b7b196218a479085ed1ae630842b38c7f0c7e15dc6b54c1d983a0e241df8ab29d1718a428485ed075e12747908c211d1233545588c7f193a2f647458c6b1c0930563148d0d0a1217b465883df07c20f9460a8f211d122ac42b38c9d0c7e3a2c2e990f49be739ec0318620996332c4318505792f634dc82b4b178c2e187c16b8b171be532c66588d5f0c3932c66588c430c4132c662186291962187c30d8499082218b40de8ac915ce2a5c3178ba70b5a17043158619075e18941118b27158a188c30e8b031bde3b3484f8e7b19e2189c6a48fb30c2d2e9e30c8cb10c3e2b245d3861c952f186c658861f09322a5c30c8def0c3932c630c8cb11abe1872658cc430c42186c658862f152e185c24e8def0c3932c630b86250c52310c3108d51044609540e486191962187483f9013080a436c243861b20163c5c30186010b5a17042db8ccd1d9a39ec54b830f2136189c81f90ef16ee31fc5ec84c91e822e747384d0d8bda16646864e718c4212747388bcd0b7a3f247fa4f219e4218a25b9cd5316e5402630d90091f213efe2fb8fbf1d353ece66a862905c630847d94ba58c3a347c5d24ae38c3e2b8c8274c398c5214ec2b38c389d57067c7f24b5197da41644948f0698872b2468f861c971f2e3c60d4d7b844636c25c2cb851af6186c6218b511a3e1872621cc4315912d465a8849915ce3aac6748c0d1bee33546468b229887310c30e4c918c362dec6489010988718ac0ce8d7b0c362b9c6218e1b0c62353c73d86290c323e042dd8c6d0c2e3354186830f05c635dc6198bd9169618bc3168b73044607fc83b8d229a9f35ec30d84991bde186284fc62b02ca067424c841115ce427c314861715fa39ec1718d4f0b823772621c62b033a35ec30d849908222b9c31886290c2e0b8c30c83af090e37bc7fc8c43205e3f8c7fa8c6d19aa18b46bb8fe717b218bc11181b703fe2b0c697cd2f1b45357e83f8e2a9af735ec5644ddd9bba33546af4d7ba0fe1872573c5f10c512fb65f6861b101e35145734e479226222c7438bf515c218b465389e71dee41d47b78e331f46398c7358bfd1c6e428481e8fb71db23d0c82a87fd1c612e9e68f8ba71f02186a564ce2b0c3941fe68f907f0c413546715861ca1eb30cc6764e2b9c5618925f4ccd11a962fa2715ce2b174a1882715cba51c5643d430a8afd1aa2185a77dd03d1df543d687a8eab0c362b243164c8d8c52185430b8305191938ae3148e2b0c4e391c2a08d7b0c3618645d28621075e1854167862b092243d430b8305093a342c750834f05b237446628fdb16da155c60f8e0b083a10845b7817319522bcc6e24e479c56189c5d289650c42185430b83050c5234dc445877b1c761ff47778ec11af6203c71886190c36351483290751c8e392430a82cf0922408448a8f6f0c420ebc8598f2b1e862bd443089a521ea3d5430b87911eb234fc61a908d19ea3d746e08fb7173e3df476a89f72126398c5774f7d8c623df47554d7b9af62e943104e2b9c5643d47558c031b32439c3164c03a1ea18c47558c0316a2185430b8fd50c3218ac24890fb0c3e35a48548b0f0c5935a675590f50c362b243164e2b974a188287ad0f5174a188287ac62d174a1dec3c890f50c36185430b8f59102238ac71d8b491d82391c44590751c9218c46b48eab0c5606644d28305024618cc202897b1a7618a47478e511af6407461b81c113ee18643fe89671d2202a486f849b1822303c55a861f10c23b9c6da88491bd63f645fd81d920d6279c50390a519ce3e8c7318e6b17fa38dc850903d1f6e3b6484889931f3615245db8f09170234ca87ac6170c66185424484051666342a6b4c633080a1854244897b1eaa18a42f68eab0c62189c6b4901f21ea180c300862d13ce386c2b8856f134a35ec593879321c63dac30d8ba513ee42cc5d2888b0ef640544078f6320ea38ec72688610c3618a43138d3712ca18cc7aa86150c321ff458990f31a8a24547ec8f431c663b647d18fb71f3e40f47d08e67130a39ac7ae8bfd211a38dc3d28b69214143d67aa86290c6617b431886150c4e14242ec90f5091210146768e1b1af6438c30d8ba51a15))) (q (ReplayFast.packedGroup 6 0x88c5f589f91fa63a4c4b28eed1a6e25ec24c885f1daa3cc46b68ecd1fd630847ec8c671c662f647a08b9d218a18b44948ca7164e244c5f450859d263bb43128c430c42187484281c90446402e5f5861f07ee18a424c86191d3e402c7668f9519aa185c1718add061e305c7684f958c3e0fdc24c86191d3e39ec712901318c63ed47ca50858c3a18a431790850c2d3e5630f83f71d9a3e548224ba1844607248054e939dda18943148c430c42187c24c8d5102ca185c1718e9319662e8414b8ccb02ca35442fb8fbf0c5e07241118f3b1ffe05dc5f88e9d158236c2665cadd182e3b441fb861c9ddb1894314861f188618846a886270c2e3bb42fb862f0c3a07241118beb1ffe37cc87d86189ddb189431386170c3e18a46a88ba10c3a3bb47ff83cf1be643ec30c4b879abe18725d0cc430c4212646a88ba11ffd396e31486250c5a06f472d861b170e310c3108afd199639dc122861d0c3242ac30b849d1f8232e45cb4fc19886188430e84870c4e354416c82cd207e3f046d78c171d2632ca5cbc62f172e088c09581fd0c3e0fdc6974ccb8c32332c6138e5b101e1ff45fc90231d0e3b0430d8d451aa225ec31681bd1886188457e8d21153e279c4d28aa51d8a2e1c44586170f221274853906520ea39245d889651e4a39745cb8daf171e306c83d904d1e2637ec4948b010efa38cc87e8fa31e9a3b647db8f79134a25ec54f8aa51d8a310c445861b1a8a2fe48118ec1101e429c83290751252354483d90fd1e9a3b647db89e71d0e39245808e331f46188424e8b7b17662e1c5d08de51ade3aac425905712262d427bcc861211a417482d8d6e9e4b18b430c8ccb184e396c30d8c430c42185c24e8bb112ca203c3fe8bf920463a1c4458d451d821e44853906520ea39246a8897b15fa2a7c4f389a5154a3b145d9861f10be3c9483d8f79060a1df487e908d1fb241ac71990a51f463b647db8d6f20ae24a480d4f799cb6186c62186210c2e2bf487d861c974337cc32c8ba0976335440b28fff161e34b46f98bb10c3d332e3168e5b0c36310c3108afd1aa2189c7ff8b0f0c3a185c6f990fb0c3d309e61386190c5a396c30d8617052e332c7bc8b55161e37d27bcce5b101e18643fe8bf920463a1c621888b0c3635147608f790c2e1e44853906520ea39245808d51052e332c7fd862d1a4218846fd877d21fa2bac4948c2712f606f457e8a9f154641444f389a5154a3b144b28f4d1c663b647d18fb71f1242fc66a8c090c36310c310849d170e41345e38daf1cb9302631789f90446302477d89131dfd42fe6a88d2d1b5e40fc30e4c278c5a06f472d861b188618846a88617093a0a5c6658c271aa23de472d861b0c2e0a5c6658ffb101e18643fe8bf920463a1c621888b1a8a3b043c890a720ca41d47248b0105321884494897b0c5a2bf46908a9f154641444f389a5154a3b145d98b871bf61df487e90bf1caa3e8c55382230c5e27dc73190cf1d2605944b28f4d1db23edc81e90a11b912a9e2a082d915d6396c30d8c430c42127431681bd15fa2e1c5518aa5153e2a9c66a8efd1b5e35e482690b8984f189c0b28fff161e309c6b28e931be62c5a867caeb0c36310c310849d1dfa36bc8264efd837a310c31090bb184e2b7460b8efc9997396c621861b0c422e1c5bb90ab0c392ff65fe8618978f185c842861ca09b2dec8264e5b9abe1872690c623043a34826b7c9e70c5a35bc72d8bc719553bfe783905aa13334dc84c4af59e862bd272ac62912f639525d0c62b17423bfc7bbcc391a59356668f888b17ea35644894bcd9abe186c68f8621093a3fd45e650599e0e41644c28fa11eee41e473389e7199632aa848cfb71eee2aaa791ce5b1e45349e69390909cab39548678d37205138de76c8fa31f6e2aaa6c6c21d1b192aae4f3862d0c5e27e46538aaaa0b72e0c66f905a9cb3396471b89e71cde344a5dacfa317692aae7318aaa976b398c5da4aab955632aa5dacbb519553c8e8508caaa02f404c80b8f229c6f38dc5ca8e389b9338dc6e490b0995738dc6558e6a9e0b3c147154b8f971e186a7fcce2b1ff218ca6e7cdcf202533c667890129d4f3a9c3184add95ba2b8a7dfcfbf15cd318e6318cdb0c6533be67790809a03340430d4f23a0263c8c3194bcd9a3e2f3260ccc19210143ee68f90fa9d9b3b348094af79abe2bda848d0910c5137be68f8deea153347c8548632a07f40fc80950c79a3e431c3194e9f9a3e3a7a823d0470c49406e80d8624a15742ac8094d599c5635643194d2f9a5e369a61cc1891872058c5678acd0c4e3d5431086310c322a647aa8621187205bc56486171be636bc56781630c4e314430c8ceb1616126c3188629159a2dfc0c490f90c4a2aec64e8e1719ee1a848088b7b1c0a354c60a4a998c5e2a646e58624953318c454c8a930c4a3e3c1118d7d1b753d5602d8ac898732b2461c81651be6016c30b8f550c32188424d8def0c393d5630d8d5f0c3930e63128c391eaa383402d86210c5e18c430b849b1d3a37cc6bd8d9919321864243861c987338346d78c39174a18c261cce9d15912e963138b7d0c5237cc5d2861718a2126c17190f90c5a30e43128aaf0c36186468690111e92324422c8aeb201138366218d510c4a3a746f98e0d0c36185c3108619075e43ec30e4d538c36185c14c8d5318362c847894bfd8ffa) (q (ReplayFast.packedGroup 6 0x35627b8d0851ee12e168428b849e4342147904fb3a10a3eca686d0851a192b9e8428ae69c8f42147234ff9a10a3fe2647d085191d375e8428dd6a03f421480f4defa10a37ba854d08521512dc68428b7096bb42145ae4ceda10a33b2874d08521d1431e84290c6990742146414b0da10a2c32669d08519a5325e8428c96a10342148404c51a10a31427d6d0851f59436684290d895f72bec842d0850c553bbe7779069202941e683c8e6716ea32aa842d0850c61426684c86289c631ff477786191c62187469ccd5f1a72186c7f58d4520a542163129085188618846a88c870c5e39dc6d78c2b1a2a18746af861b0c2e12746968fff1be63a7c30c4d2d9a5a354473b8daf210a321c31782550392187430b8c2b1abe203c67d8d990c362c243c88b411b6641c46218621093a404c85a82231c82244c756815b1b7e3ee40968be1173a04dc7e58c6e968334b48428c870c5e39dc6d7861d1abe35443c88b41202630ac85a8e5b1ab63e3476a9085190e18bc73b8daf0c3a357c30d8c430c42354430b849d185634547ff8df31d3e186276ace4112263ab47dc81371da9390630e8d5f12523c1c6f488491886222c3c88b411c823bdc83a8f6f134a41944bd86290c4e25947228d3715ea3edc5cf86290c4e34dc4b28cfb1b32354473b8daf210a321c3178255039218746af861b1a5a24a44308c2b0c2e2c243be89a5101e41944248dff13f225ec621888b0c321ff46a28fc11e0a41b46688cf320ae2f6c83c8e6d1cb134b66a88e771b5e4214643862f04aa072430e86171a5a33546af861b1856345485a8dff0c52310c31080d705c63d046df8cb317b23f5c3138619182e3fcc243837719fd39de30e9085190e18bc0e48e771cba05944b286290c4e34dc4bd8c43111621246f48d5f0c321ff45fc90231dee41d4720879117da3f6471989a51b5939de6af861b190e18bc62186211aa239dc7ff8ce30c2e37cc24e8e9f0c3139de8328e771abe186c8098c870c5e088c0e4862919f636645eb8d0319e141966af861b188642ac3104bd78c5a321c3178ca713f2259431486271a6e25ec621888b1abe186c30c8d45202615743be9015101e2f5c3fe8e3120ca41d45af8e491aa21e4484288491cb63e4c76f8e291fb238cc7118eb51db226947db8b9f1cc61884855892920ba416c4f38efa990f18a467d8d9918861884643861b0c3242ec6d781650c4e2b9473b861d202642ac243903f1842310c643861b0c3218b457286210c3a39dc85d81651b5e18a481f81bd19f636645748ecd1cfa3e4430b4c21984233c47af85550ab6185c24e8e890bd217d4654900d1836108c7004ae5a17605943138daf0c32321c30d862919f6366462186210c3a404c855848715ca373c85d81650c4e18a4643861b1886188430e90ab15ca3084809862d037a36bc30c8cfb1b323fa42aa855b0c2e1274876861b093a186424390ab2026189c3148aed207e41342ee85691fca32a47a48425201943b68768fd30bd217d47048ca91a2a380460d4dcf99e2373c34885df0bba131426186171d6e12747a8904d0ad232a48068c1b06ee432a700ce011d3d2b9662186210c32187431681bd190e186c67d8d9915ca2ba47668e7d1f22185a85dd08521762c3c31650bb8c32354430b8cfb1b32321c30d8c430c4212745bd87911a5a06bc0d88cd51a8a1ff440789a50c524214445862712ca18b40de90bb047a090430e88491cee42ac7e0901716ee1df42658ffd10c23dd43148d3712f62fe47b48ae1214e419483a8e871c9241547ec8e331d6a3b647db8b9f1d4e35bc62a8e9520ae34cc8234c879abe187267dccfb0c5e321c3124cfb99f606f43164cfb99f6189272cce671cb133ee30b861d19f62fac6988c8713ee366c55586190452203c621862117ae2d7c80a830f0c3612744d28e7b1a4a18a43138d3712ca25ec4458d45075e18b410e89130ffa2fd4718906520ea3f6457a8f431db23edc6808149125224f482c4d018c4e18a46808e071842404c6318fb51b9e38042618c3d179934c64248cfb0452203c30d8c431116405430c87fd1a8a38c482a4beb8c2e18746cd8cfb0452186c6218621093a2fac4078c8713ee34c43148aab0c4e34dc4b2897b111626943168afd043a244c30c87fd1d9a42ac6a28e9f21f62fe46108f691ec6393483a8f6f1c661e4457b8f431db23edc5cf903d0802186424390130c5230642128fd318d22ac4825503d93ce3f0481e8cf51e45412e144904a97d7186c68a861d1d3e1862555d085161e18b2842d0850c36357c30e5085a10a18726d6c62f0c5a279c5938fa3122636b455550858c4a18a430f90850bee18bc0e48c430c42088c5f58fd31d2625947768d37170e203c4bd885f1116354469c8e25134a3d1c6208d2d1b5e30e45d090371f6a244c5fa86190ffa3b346a28bf91c6233c48118cef1a123b2c4f38f6f1e862bd471b4c418c523bb469b8e9312ca25ec621888b170e18943c88f3516822d6483a8c411d1a187c69c885f210a17dc3178f311b5e212475f8feb1fb238cc3108e250932185c824869719aa32cc2838f9d08a633444d283f7202627e476a861915963a7c7108e7b20d6435485289131db23edc49490589e63310c4458b870c4a1e4479a8b4116b241d46208e8d0c2e33544d286210c52389430f83f71a7242142fb862f0392) (ReplayFast.packedGroup 5 0x312862d1c5618bc6af861b0c52187468f86210c6206dc1118b331a8a347c3108ac51d9a42ac6a54d459a8a2694628861d1a3e188430b86291abe186c4b3888b109237a44078791168a3bdc83a86311c5618bc59990a9044606dc8758d591b1a2b145b889131d9a18643fe90ab17fa3ce47b78d371f6621847824d4592f6187468f88491abe1e445a286311c5618bc4fc8223134a06dc407861b1b1a18646a28e4696e3185c6af861b093a38ac3178619090e2dc467490809c5738ac57886209c57186430b8d5f0c36127471586270c3a2bec6f7830f061a407c3144e2b8c5638ac30b8d5f0c3612740ce8b7b02c63fe430e4b7b9c5618ac0ce86171abe186c24e83af16f634145be8e9d0c523eb4641830f061a3fd464b90d91f5231b47904c839abe186c30b849d1bde18725becd5f0c36185c24e8b7d1fea37bc30e4ff58c2e0c3c1868ff51906325c58686290a3e42146764d058c2e357c30d849d075e259c6828b7118a226946af880f0c361e445a28e871e6a185c3148d0d210a25ec24e83af16f6351430e88491a3e2bec8548def1ab2431c74f8ef711160b8c19b907510c22bdc60d89e70ffa24a45808f751e9a36247b84e9f9c5618ac6af861b033a185c24e8afb1d3e334c6c18c6d1875357e6af861ca10318ac31881b71abe186c59982230c4e42047d68ac51f6a3b348558cf0a03f325c80f4af19a3e1872628cc511a3e187269bc6291a6e25ec5788e3f1e7e42626c1cd831c55314630c86170c42187c6288ae70c5e3bd475186289deb186c6af861c95cf2b9c30d8d5f0c392b9e71587910c3e18846288ae70c523bd44bd8b5d12ce18ac6eb885f1afe1df471d8cad0c6226944458d451d4627e43128929170a2a4466f907b16923b045ac907517ea39245808b27190a38cc4f28fa30ffa2fbc76c861f1692222c42f8d390c393b667a68ed91f6e41e47d0898520364234870880e97eb18845c28cdf134a222c311891317ea2e0c7278e33205a429476c9090a1c3438473a8fc296bb18a430f862118a22b9c77a8b5d1bae217c71d8cad0c6226944458625125218b44f38b851b963bbc6538b270c36203c7608b590c46244c718838d20ea39245c18fd91e723c1c4fc8e549baf189430f86270c5234dc4bd862d12ca188431889a50c562b9c6e58eef0c36203c6a28dd70c5e27e459381b70446391c805884a9aff188430f8631093631441828d7f0c3631cc30f8621093643a41db8c8e98e7189c6e58624991f38ac182861f093618ac6288ae70c520b8c6478c731eee33a272ac97b1caa349c5da5099a13242427b8d01b1ee138ae715861ca10b42146174d59a10a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x41004004000000000000000000004000000004004000010100040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x41004004000000000000000000004000000004004000010100040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x41004004000000000000000000004000000004004000010100040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 44, 52, 74, 86, 122, 206, 218, 228, 234] 0x41004004000000000000000000004000000004004000010100040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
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
    exact (j7.mp hpred)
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
    exact (j6.mp hpred)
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
    exact (j5.mp hpred)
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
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
