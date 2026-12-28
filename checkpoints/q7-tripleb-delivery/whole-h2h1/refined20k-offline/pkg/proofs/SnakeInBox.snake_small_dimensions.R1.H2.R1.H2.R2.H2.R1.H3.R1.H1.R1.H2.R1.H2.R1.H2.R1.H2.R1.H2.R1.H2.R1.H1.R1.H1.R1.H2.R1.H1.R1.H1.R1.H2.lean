import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d636c668cb)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x17e27c4b88f) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1f23646b859)) (.fork (leaf 0x1021e43b869) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x610a212422843084)) (.fork (leaf 0x16e29c4b837) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1ae354698c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x10813d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17a2c4568a5) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1d639c71863)) (.fork (leaf 0x12223c46889) (leaf 0x11161b434))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x37c3f8600bf16c2b84f03e) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1a233c6588f)) (.fork (leaf 0xf61ac2582b) (leaf 0x123896))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ca2d452825) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1922a444809) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xf61ac1d82b)) (.fork (leaf 0x17e2ec5583b) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ea35462855)) (.fork (leaf 0xf61cc31833) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762dc59893) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11e635270))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xb4561234)) (leaf 0x1111c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 95 [96, 91, 87, 79, 127, 31] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 1 2 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ba3446684d)) (.fork (leaf 0x102169) (leaf 0x121812))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1e23b4668ad)) (.fork (leaf 0x14e29451883) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021fc3b85f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e636c698c3)) (.fork (leaf 0xf61d439863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1622b448831) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x16a2644a893) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1aa334628c3) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c2344678cd)) (.fork (leaf 0xe21b43282d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1722c454889) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023846e8d9)) (.fork (leaf 0x10e18d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xf61cc35863)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xf21d439865) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x87)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1de3b4758cb)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x125e44274))) (.fork (.fork (leaf 0xe619431823) (leaf 0xbd5732e4)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 98 [97, 102, 106] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 3 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d636c658c3)) (.fork (leaf 0xe21a432829) (leaf 0xc8589310))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1be36c6589b)) (.fork (leaf 0xfa1ec3983b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x18620c21803)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1e635469893)) (.fork (leaf 0x1021c436831) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1da3a472865)) (.fork (leaf 0x1a228448889) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x3045f0bc1702c050040) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de33c4784f)) (.fork (leaf 0xfa1b435865) (leaf 0x124898))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x2023c4768e9)) (.fork (leaf 0x1111a7) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xea1942a845)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1b235c698c7)) (.fork (leaf 0x1e61cc29833) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1d239c728c9)) (.fork (leaf 0x13225c4a889) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xb8569236)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(low h 96 [95, 94, 92, 88, 80, 32] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 2 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1da3344684d)) (.fork (leaf 0x1d61b43582b) (leaf 0x122894))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x10e1ed)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x14624c41803) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1f22e45a899) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xf61dc39863) (leaf 0x1298a2))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16e2d459833) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x117195) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x102159) (leaf 0x1ee3cc738e3)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1c2344668c9)) (.fork (leaf 0x1da1f43684d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1762b45582b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e63ac728e3)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x134838))) (.fork (.fork (leaf 0xe615429843) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1822fc5d89f) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ea1d432855) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x6604c)) (.fork (leaf 0x1722dc53897) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xc157b2f4)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 54 [62, 38, 118] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 4 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d633c658c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x108133) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1141d9)) (.fork (leaf 0x1021e434839) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x10714b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x108a0f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1e63ac718a3)) (.fork (leaf 0x14224446889) (leaf 0x1358ba))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x2023045f8b9) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x19e32c4784f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x114a27)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1be36c6b89f)) (.fork (leaf 0x13623c45883) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762cc4d83b) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61ec39833) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xca15424845) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1e62ec59893) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x139842))) (.fork (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0xb6565234)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(bitC h 24 0 3 (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 96 [95, 92, 128] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(inc h 1 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ba3346284d)) (.fork (leaf 0xf61b43584b) (leaf 0xce595242))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1da3946686d)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x20220430841) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xde14427847) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1822e45a899) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1e61d439863) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11862926c))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1d239c728e3)) (.fork (leaf 0x1aa334648c5) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1c2344678c9)) (.fork (leaf 0xfa1b43282d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1e634c59873)) (.fork (leaf 0x1762b4558a3) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1d639c728e3)) (.fork (leaf 0x19e2444788b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822f45a8ad) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xea1cc32855) (leaf 0x12d82a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x5702e)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x101163) (leaf 0xbf57723a)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 98 [100, 102, 106] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(bitC h 48 0 0 (by decide)),(inc h 4 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ba344668c5)) (.fork (leaf 0x1d21e434865) (leaf 0xca58d240))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1c22844f891) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfe1ec3583b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x19222424809)) (.fork (leaf 0x1722dc5a839) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1b635c69853)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x128820))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x10e1f5)) (.fork (leaf 0x1622b454831) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ea39462865)) (.fork (leaf 0x1a625449883) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1c631c61883) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfa1b43582d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1d22a453889) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19a2b44888d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1a233c2884f)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x2023e470881)) (.fork (leaf 0x1ea2d452895) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e23a473869)) (.fork (leaf 0x1722644a889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xba56d236)) (leaf 0x1ce35c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 97 [99, 113, 65] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 2 7 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1d61ec3786b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1141dd)) (.fork (leaf 0x15224444809) (leaf 0x105603262))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x7e0dc17827)) (.fork (leaf 0x17e2f45d83b) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ba35462895)) (.fork (leaf 0x1e61dc39863) (leaf 0xeadce252))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1762d459833) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d239c638a7)) (.fork (leaf 0x16e27c4c897) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xb255d2b8)) (leaf 0x388390660c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e234466891)) (.fork (leaf 0xe21bc3584f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1d62ec5582b) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e6394718a3)) (.fork (leaf 0x11018f) (leaf 0x110619430))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1c23646b859)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x72064)) (.fork (leaf 0x16e2cc4b837) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1d638c5586b)) (.fork (leaf 0x17e2844f88f) (leaf 0x12be50278))) (.fork (.fork (leaf 0xda19422825) (leaf 0xc357f23c)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 0 5 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 5 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d63346588b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11f88e))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x17e27c4781f) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1b23544c859)) (.fork (leaf 0x1021e43a869) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x640a813024043084)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12789e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1da2b44682d) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e639c718a3)) (.fork (leaf 0x16224447889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1161bf) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1de3446788f)) (.fork (leaf 0x1d61ec3582b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1131a5) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13623445883) (leaf 0x132834))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xee1cc1b833)) (.fork (leaf 0x1762cc5589b) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf61cc29833) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x110a1f)) (.fork (leaf 0x1e62dc59893) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11f637270))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xb5563234)) (leaf 0x1151c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(bitC h 30 1 4 (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 1 4 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1da374668c5)) (.fork (leaf 0x1d61bc3686b) (leaf 0xcd593242))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x15629c51883) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1c23746d8cd)) (.fork (leaf 0x2022043c841) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xde13c1780f)) (.fork (leaf 0x1f22e45b839) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1aa34c62895)) (.fork (leaf 0x1e61ec3a873) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11762744c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x1ca354628c3) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1a233c66891)) (.fork (leaf 0x1da1c43684d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1e638c69873)) (.fork (leaf 0x1d22e454889) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x2023846e8a1)) (.fork (leaf 0x11218d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x2023e440879)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xfa1d439865) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb212423809) (leaf 0x4f01e)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1b627c4d893) (leaf 0x126e46274))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x11d80a)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(up h 98 [97, 106, 114] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d636c6584b)) (.fork (leaf 0xf21a432849) (leaf 0x120890))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1da3ac728ad)) (.fork (leaf 0x14227c4c821) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xfe1ec3986b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1322240c809)) (.fork (leaf 0x1722dc5a899) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1021c434831) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ea3545a875)) (.fork (leaf 0x1822c4568a9) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1da39462865)) (.fork (leaf 0x12e25449883) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1c631461883) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xda1ac3282d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x2023c4748b1)) (.fork (leaf 0x1622a453889) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1be35c6789f)) (.fork (leaf 0x19a2444688b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xda1ac2684b)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xf15db256))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17a2d452895) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1d239c72869)) (.fork (leaf 0x1b22644b889) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xb956b236)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 97 [98, 113, 65] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 2 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf61bc3584b) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x18628c41803) (leaf 0x131832))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xda19416825)) (.fork (leaf 0x1f22e45a839) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ea3646a895)) (.fork (leaf 0x1e61ec3b873) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1762d459893) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1de3a4738a7)) (.fork (leaf 0x16e2644b893) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xb155b2b4)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1a233464851)) (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1d62ec558a3) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d6394718a3)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1dc39837) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x6a054)) (.fork (leaf 0x1ee2e45b897) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x106131) (leaf 0x1d638c658ab)) (.fork (leaf 0x14227c4d897) (leaf 0x13c848))) (.fork (.fork (leaf 0xd219422825) (leaf 0x11e88c)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 0 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 2 (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc758730c))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1be3746d89b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xba14426845) (leaf 0x12620c09803)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1b635469853)) (.fork (leaf 0x1021c436869) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1da39471865)) (.fork (leaf 0x1a224446889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x2023045f8a1) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1be33c6384f)) (.fork (leaf 0xe21b43584d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ce2dc53827) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19623c45883) (leaf 0x10960b414))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xba15426845)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e61cc31853) (leaf 0x12b826))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1e23a4738e5)) (.fork (leaf 0x110197) (leaf 0x12163b272))) (.fork (.fork (leaf 0x10915f) (leaf 0x11b806)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 96 [95, 80, 128] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(pinD h 2 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1da3746684d)) (.fork (leaf 0x1d61ec3686b) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16a2a4528a3) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x14622c41803) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x4207c0e81b)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba3646a895)) (.fork (leaf 0x1e61d439853) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16e2d459893) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1d239c718c7)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x13783e))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1ea3cc728e3)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1a233c64851)) (.fork (leaf 0x1da1b43284d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1762b45588b) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ce394718c3)) (.fork (leaf 0x19e27c4788b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x102151) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17a2d45683d) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf21d432855) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x5b036)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1b627c4d81b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xd219431845) (leaf 0xc05792f0)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 94 [90, 86, 30] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(prev h 4 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1da374688cd)) (.fork (leaf 0x1d21a432829) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1822844f821) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x102a03) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xba1340e80d)) (.fork (leaf 0x1822e45b899) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e635c69893)) (.fork (leaf 0xee1d439853) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1822c456831) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x16626c49883) (leaf 0x13683c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1be36c678cb)) (.fork (leaf 0x19a324628c3) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1da1b43584d) (leaf 0x12581a))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1722a452889) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x116a2b)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x1338b6))) (.fork (.fork (leaf 0xe214427811) (leaf 0x20238440861)) (.fork (leaf 0x1822f45d8ad) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ee37c6b897)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x107147) (leaf 0x85)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d239c64869)) (.fork (leaf 0x1b22844c889) (leaf 0x125643274))) (.fork (.fork (leaf 0xd619431823) (leaf 0xbc5712e0)) (leaf 0x1181c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(up h 98 [97, 100, 102] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 3 4 (by decide))⟩,(bitC h 34 1 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d61ac3184b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1181dd)) (.fork (leaf 0x15226444809) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17e2ec5983b) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ea3746a855)) (.fork (leaf 0x1e61dc39833) (leaf 0x12a824))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1e62d459893) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1de39c638a7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1388c0))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xb355f2bc)) (leaf 0x10e1c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1a233448851)) (.fork (leaf 0xe21bc2782f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x15a2ac5288d) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1d639c718c3)) (.fork (leaf 0x11518f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1da394568a5)) (.fork (leaf 0x1fe2fc5b89f) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1b235c64859)) (.fork (leaf 0x10a177) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x79072)) (.fork (leaf 0x17e2dc4b837) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x13e26c4b88f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xea19422825) (leaf 0xc3d802fe)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(bitC h 45 1 5 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 0 7 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 95 [91, 79, 127] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(prev h 5 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b63346588b)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11f80e))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021e43b859) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2402803004003004)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1de1bc3584f) (leaf 0x12781e))) (.fork (.fork (leaf 0x10a13d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1da2c4568a5) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e639c718c3)) (.fork (leaf 0x14224447889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x17a2ec568ab)) (.fork (leaf 0x10d1bf) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1be3446788f)) (.fork (leaf 0x1d61ec3584b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1de39c6786f)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c237c6d89f)) (.fork (leaf 0x11e23445883) (leaf 0x107607262))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1622b41882d)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e61ec39863) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x10ea1b)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xb4d62234)) (leaf 0x1131c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(bitC h 30 1 0 (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 1 3 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1da3446688d)) (.fork (leaf 0xf61bc3686b) (leaf 0x121892))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1c629451883) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1f22e45b899) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e636c69893)) (.fork (leaf 0xf61d439853) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1e22c456831) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1aa2644a893) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1ca334628c3) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e2344678cd)) (.fork (leaf 0xe21b42682d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1d22c454889) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x2023846e8d1)) (.fork (leaf 0x10f18d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023c440871)) (.fork (leaf 0x17a2ec5a83d) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xf21d439855) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xa212423809) (leaf 0x4e01c)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1de3b47586b)) (.fork (leaf 0x17627c4d893) (leaf 0x126645274))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xbdd742e6)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 98 [97, 102, 114] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 94 [93, 90, 30] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 3 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d21c434865) (leaf 0x120810))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b634c6589b)) (.fork (leaf 0xfa1ec3583b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12222408809)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021c434851) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ea3945a875)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ea3b472865)) (.fork (leaf 0x1a22c448889) (leaf 0x114621440))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1de39c678c7)) (.fork (leaf 0x19631461883) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xda1ac3284d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2023c4768d1)) (.fork (leaf 0x15229c52889) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x15a2444688b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xa213c2684b)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1be3646b8c7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023fc778bf)) (.fork (leaf 0x1ea2e45a895) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1d239c728a9)) (.fork (leaf 0x1422644b889) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xb8d6a236)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 97 [98, 101, 65] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 2 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d61bc35863) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1161ed)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ba3546685d)) (.fork (leaf 0x18624c41803) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x14227c1081f)) (.fork (leaf 0x1722d44c839) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b235462895)) (.fork (leaf 0xf61dc39853) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1762d4598a3) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1de3a4738c7)) (.fork (leaf 0x13e2644b893) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xb0d5a2b2)) (leaf 0x1ca33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1e2344668c9)) (.fork (leaf 0x1da1b42682d) (leaf 0x12689c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1d62b45588b) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d6394718c3)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x1348b8))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1be35c4f897)) (.fork (leaf 0x1822fc5b89f) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21dc39837) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x6704e)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x11e80c)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 0 2 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 95 [96, 91, 79] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d636c678cb)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc758723e))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1181d9)) (.fork (leaf 0x1021e42c839) (leaf 0x12f82e))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x11620c05803)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b635469893)) (.fork (leaf 0x1021c43786d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1d239471865)) (.fork (leaf 0x16224446889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x2023045f8b1) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1be33c6388f)) (.fork (leaf 0xe21b435865) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1be36c6b85f)) (.fork (leaf 0x15623c45883) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x20230440841)) (.fork (leaf 0x1762ac4d83b) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe618c29833) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023f4768dd)) (.fork (leaf 0x1722d459895) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x1398c2))) (.fork (.fork (leaf 0x10815f) (leaf 0xb6d66234)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(bitC h 43 1 5 (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 96 [95, 88, 128] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(inc h 1 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1da3746688d)) (.fork (leaf 0xf61b43582b) (leaf 0xced96242))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1da3945686d)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x12622c41803) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1822e45a839) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xea1cc29833) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x3283505a09c13025442014) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1da3ac728e3)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e2344678c9)) (.fork (leaf 0xda1942682d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e639c728e3)) (.fork (leaf 0x19e27c4888f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x1da3345688d)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1ea1d439865) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xb212422809) (leaf 0x5a034)) (.fork (leaf 0x17e2e45b897) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x128649276))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xbfd782ee)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(low h 74 [76, 78, 66, 90, 106, 10] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(prev h 4 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1da344668c5)) (.fork (leaf 0x1d21a432849) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1da3ac668ad)) (.fork (leaf 0x14227c48821) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf61cc3583b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1822e45b8a9) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e635c698c3)) (.fork (leaf 0xf61dc3a873) (leaf 0x1288a0))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1822c456891) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ca31452865)) (.fork (leaf 0x13625c49883) (leaf 0x115623444))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1da3ac668cb)) (.fork (leaf 0x388690ca18c31061842) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xda1ac2682d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ee3d479873)) (.fork (leaf 0x1622a452889) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be35c4f85f)) (.fork (leaf 0x19a2b44680d) (leaf 0x133836))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822f45d8b5) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1be35c63897)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12c828))) (.fork (.fork (leaf 0x101147) (leaf 0x5)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23a473869)) (.fork (leaf 0x1722844c889) (leaf 0x124e42274))) (.fork (.fork (leaf 0xd619431843) (leaf 0xbbd702de)) (leaf 0x38c398670c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(low h 97 [98, 99, 101, 105, 113, 33] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 3 3 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d61bc3584b) (leaf 0xd259d338))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1151dd)) (.fork (leaf 0x19224444809) (leaf 0x105e04262))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x620bc1682b)) (.fork (leaf 0x17a2ec5589b) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ba35462855)) (.fork (leaf 0x1e61dc39853) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xca12422843) (leaf 0x112a23)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x138840))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xb2d5e2ba)) (leaf 0x388350660c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e234466851)) (.fork (leaf 0xe21bc3582f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1622b45588d) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e63ac738e3)) (.fork (leaf 0x11218f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xba15429845) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17e2ec4f83f) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1f23646b8c9)) (.fork (leaf 0x106a0b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x73066)) (.fork (leaf 0x17e2dc53837) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1d632c5586b)) (.fork (leaf 0x1be2fc5089f) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xc357f2fc)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 0 6 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 95 [93, 79, 31] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(prev h 5 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b633c658c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x1021e434859) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b6354698c3)) (.fork (leaf 0x1de1bc2782f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1a224447889) (leaf 0x13583a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x118a2f) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x19e32c6384f)) (.fork (leaf 0x1d61ac2582b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1121ef)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x19623445883) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xf61cc1d833)) (.fork (leaf 0x1762cc5583b) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e61ec39853) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ae27c4b817) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xb5d64234)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(conC h 11 (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 1 5 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ba3346288d)) (.fork (leaf 0x1d61b435863) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1da394668ad)) (.fork (leaf 0x1662ac51883) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x20220438841) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xba1540e815)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1aa34c62855)) (.fork (leaf 0xea1cc31833) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1101b1) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1aa2d44c895) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1ca31461845) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1a233c66851)) (.fork (leaf 0xfa1b43284d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1e638c59873)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x2023846c8d1)) (.fork (leaf 0x13e2444788b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x2023f44087d)) (.fork (leaf 0x17a2ec5683d) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xfa1d439855) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xd212423809) (leaf 0x5602c)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1da3ac7186b)) (.fork (leaf 0x17627c4d88b) (leaf 0x13b846))) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x11d88a)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 98 [97, 114, 34] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 94 [93, 86, 30] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x19a32c6288d)) (.fork (leaf 0xf21a432829) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1822844f891) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfe1ec3983b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x15222414809)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1b635c69893)) (.fork (leaf 0x1021c428831) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x1e22c4568a9) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1da39452865)) (.fork (leaf 0x13625449883) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1a233c668cb)) (.fork (leaf 0x19631c61883) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfa1b43584d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x2023c4688b1)) (.fork (leaf 0x1722a453889) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1be35c6785f)) (.fork (leaf 0x19a2b44688b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xde1ac2784b)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1be3646b897)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0x2023fc60881)) (.fork (leaf 0x1ea2f45a895) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1422644a889) (leaf 0x13a844))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xb9d6c236)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 97 [99, 101, 65] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 2 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xf61bc3582b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e23bc738cf)) (.fork (leaf 0x16a2b4548a5) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x10e1dd)) (.fork (leaf 0x13224444809) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x15a29416825)) (.fork (leaf 0x17e2f45d89b) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xee1cc31833) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1ae2644b893) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xb1d5c2b6)) (leaf 0x3883906a0cc19031442044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c234466891)) (.fork (leaf 0x10616d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1d62ec5588b) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e6394718c3)) (.fork (leaf 0x10d18f) (leaf 0x110619268))) (.fork (.fork (leaf 0xb215429815) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c23646b899)) (.fork (leaf 0x1ee1dc39837) (leaf 0x12e82c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x6d05a)) (.fork (leaf 0x1722dc4b837) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1d638c6586b)) (.fork (leaf 0x17e2844f897) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xc2d7e23c)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 0 4 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 5 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d633c6588b)) (.fork (leaf 0xe21a432849) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ba36c698cb)) (.fork (leaf 0xfa1ec3986b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x14620c11803)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021c436851) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1da3a4728c5)) (.fork (leaf 0x16228448889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1ba354668c5)) (.fork (leaf 0x2023045e8a1) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x19e31c4784f)) (.fork (leaf 0xe21b43582d) (leaf 0x124818))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x2023c4778b1)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1be36c6789f)) (.fork (leaf 0x15626c45883) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xda19426845)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61cc31833) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f23a4738e5)) (.fork (leaf 0x117197) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x10aa13) (leaf 0xb7d68236)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 96 [94, 80, 128] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 2 2 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ba3344684d)) (.fork (leaf 0x1d61b43584b) (leaf 0x122814))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ba36c6685d)) (.fork (leaf 0x18622c41803) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1722d454839) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba3646a855)) (.fork (leaf 0x1e61d439833) (leaf 0x129822))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1d239c718a7)) (.fork (leaf 0x111195) (leaf 0x1378be))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x1de3ac738e3)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1a233c48851)) (.fork (leaf 0xfa1b42682d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1d62ec568ab) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ce394718a3)) (.fork (leaf 0x19e27c4780f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x107151) (leaf 0x1ea3545a895)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfa1d432855) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x5d03a)) (.fork (leaf 0x17e2e45b837) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1b62ec4d893) (leaf 0x12964b276))) (.fork (.fork (leaf 0xda19431845) (leaf 0xc0d7a2f2)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(prev h 4 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ba3446688d)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1c22844f821) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x130830))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xda1341680d)) (.fork (leaf 0x1822e45b839) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e635c69853)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1e22c456891) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1de3ac678cb)) (.fork (leaf 0x1aa324628c3) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1a233c668c9)) (.fork (leaf 0xe21b43284d) (leaf 0x12589a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1d22a452889) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023846f8dd)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xea1cc32863)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x109147) (leaf 0x7)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d239c54869)) (.fork (leaf 0x1b22e44c889) (leaf 0x125643484))) (.fork (.fork (leaf 0xe619431843) (leaf 0xbcd722e2)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 98 [97, 100, 106] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 3 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d61ac3182b) (leaf 0x123816))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x16a2b452825) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19226444809) (leaf 0x106605262))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xde1ac1782b)) (.fork (leaf 0x17e2ec5589b) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ba3544a855)) (.fork (leaf 0xf61cc31853) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023e4748d9)) (.fork (leaf 0x1762dc598a3) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16e27c4b893) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x11a804)) (leaf 0x10f1c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1da2b4558a5) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d639c718a3)) (.fork (leaf 0x11718f) (leaf 0x11161b268))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17e2dc4f83f) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1f23646b899)) (.fork (leaf 0x10c177) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2102202402803004)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x13e26c4b81f) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xc4581300)) (leaf 0x1d6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 1 0 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 95 [91, 79, 31] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 5 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xaee577866f0ea909d613a8af4857322840cb42b3836a1432046c08d0b922bb2158c6c30555023e57685c9011d0abe17d82f703290ab604285a915e90a2e17f828a810301fc0408a8115e905e646f817911c90aae5768aab0e050aa65408a6c854f2bb40af8232854b069c318866b0c510a8e3ea88de8543239c5ca88e4853f0734574429d94f628b4567429b95022a141c94297930626140cb4293927e251c584429189ee2ae4576428d91de0a32147c92912462c2213ac27511920a36479819e85170bf40ca408181021b72143c113022a0662142c881110a065a13bc08b15562bb213acaf5118a05ec464427386e60dc40ca4271878e2bdc43f891a84df0d341a9819884db3e647d44207840e3752135c2071ba509a61038dd084cf081c6e74265840e373207bc0f719cd098e07b8ce484c303dc671425f81ee338212ec0f719bd07160e28cd884b7071466b4259838a335212bc1c519a509560e28cd0838f071c65d4253838e32e2128c1c7196d093e0e38cb4849b071c659424b840a3162124c20518ad091e1028c54848b0814629424383e630da0fcc1f9184d08de0fc8c2483f707ec60c420983f6305a0f7cc09041207bc5fd423584122fda113cae10b950896570857484472b842b8422195ba157210fcadf05b1054656d8150811f2b7c047421d92562bda10bc2cf0f6a2be2109caf7173a246a108c7d7137d083e0d285a51116167a106c10b15c9082e6f387d91bd1081e6e480011b9507f665e863f197d07de38887130e2a1c5c0cf887710f22c220fac1c915d107c651d8ae900aa2bca0f5c07f00f507a64c38989032d00b65788315005a0c720e3ccaf034e32c20e2cccd199e058e574816315da193457d4133997a2cdc65f40f799b606b466e40eb990603ac642400b801632546418c850266002c1018205192a03dc6248c5918d6002c64b8c7318f904ce62e8b3118bd03de6428c83187e2cac620400b841603dc1028c5b040631340fe8c3d03f230b409981c703d207ac0f881c500163e9c7d28bbc8017002c5e541c5838a2f620f8c1f517c507ae0f88bf083d307ac60041c7838e3042099c1f7183d03de102820303e607e40fd8c6f18e2317462f8c591892312c61f8c411872309c60c80f703de07a45fc8bfb17ea2fa40998be681ef30246018c0501ee081a105cc73190108261048be503422f9a104c1e917d1081e2fe8ae4840b313c0d58c50840707cc0fe8c3a83e7080c10281f303de07a46058c0d180a2fe45fd8bf517d204c45f3420583f6306a101c1f9185107f60fe81fb03ee30720fec1f9185507ee6098003182907e661081a5184507de0e381f3181d071e0f581c717fd07ae0f881eb17dd07c60fa81f117c107d60fa81f71f4a3e8c5dd41f780162f220fac1c517ad07ce0e381ef17f9071e0f581c717d907ae0f881eb17bd07c60f881f31f463e845dc41f380162f1a0f8c1c517a907be0e381e917d5071e0f581c717b907ae0f581ef1f423e7c5db41ef80162f120f5c1c517a507a60e38bdb03d207ac7ce8f9b176507ae0058bc083d307145e741c7838e07a47cf8f9d176907a60058bc2838f2f440e2cadf1799002e56d8bbe801300245b4800a838700245b3800a836b00245b2800a836700245b1800a836300245ae800a800f00245a5800a800b001458c8006835b001458b80068357001458a8006800700145898006800300045888002834f00045878002834b00045868002834300045858002833f2b8456e8b0483332b7c56d8b02832f2b745708b00832b2b6c56f8afe8323002c56c8008831b2b4400541899496002a0c0c7f1000d05f63f5800682f71fa400341798fc6001a0bbc797000505d63c9800282e71e2c00541718cca001a0b7c663000d05b6330800682d7195c00341698caa001a0b3c653000d0596311800282bb188400141598bb2001a0aac5d5000d054e2e88006829f162c003414d8b0e001a09dc585000d04e62c18006826f160400341358a96000a099c545000504c62a18002825f001c2a08004825b001c29c80048257001c29b80048253000c29a8000824f000c2988000824b000c29780008243000c2968000823b000c2958000820b142c00441038a0e0022080c505001103fe24a800881fb124c00440fb891e002207ac3d7001103ce1ea800881e30f4c00440ef87a20022076c2f3000903a6178800481a70bbc00240cb85da0012064c2eb00090316174800481830b9c00240bf85ca001205ec2e3000902ee170800481730a8400440b5853e0022056c29d001102ae0be8004815305ec00240a782ee0012052c1750009028e0b98004814305c4002409f82da001204ec16b0009026e09c8000813304dc000409582620002049c12f00010246096800080f302b400240778156001203ac0a9000901ce053800480e30294002406f81460012036c0a1000901a604f800480cf0274002406581360012031c0790001018603b800080bf01cc000405d80da000202dc0690009014e0338004806f0194002402d80c60012015c061000900a602f8004804f0174002402580b60012011c025000100860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x3845714315862a2bc2257c1a1005d073e0e78ae886270c4c57844ad88162be2200c40115f1101e2038af8880b101457c440988122be20e5c1cb15d107060e08ae6837706ec57344a1800601aa0dbc1b715cd06f60de8ae6837f06fc5734499834e18a2116c22d15d908be1178aec845708ac576423184622bb218ec31d15e10c6e18d8af0862f0c5c578449793462be224ac9a515f1124e3478ae689231a24573448f934e2be2246c1c3159d0d261a48af2867f0cfc579448b94e22bf2004c00915a912165358afc89071d54577447f8dba2baa23ec99d15f111ee5398afc88f329bc57e447794da2bf2084c10915c9041e0838ae488eb135457e44718c1e2b92236c1a50b3d11a63048ae484a31d4457742478e9a2bba021c0090a450106021804115e2156c57341fb84a2091c6518ca5193632646398ae302362b946418c8918ee07ec62e8c5f08af17b457b4247848e320c22b8ae318e631dc0fd8c5d016e317a233ce8d065e3a3a0dcc1b915cd0c0e181830503291196350828c88c72ba40c9816103e9078e574815f03c6072a230caf717320d1a22fcae902be075c0e943dd87ba0652086c10d15c9014e029819888bb28145cd43d787ae301a123c24719190b861708f6c88b30b847b54457848e323a1e5c3cb18650e3e1c78c4288a328d4502444f95e200f402d8316888f3d1c51e8f48888b38f41aa8e3e888735c438c8d7282cf2bac57687130dca059c385443f9d1a23d4747443981162524572442f95e20c540628316884f00140cc44199b5e07cc6d644179afe36046b88d731aca2d246ae44159c7a219c71f44138e062bb218cc31915e1104657180db165a0362207c92b124e2bc417c831487fb17ac3a643fb8ebe1d3a1fcc48315e6290c57d43f795e20c7458e831887e7024c04881f487e30b2c57a405780ae15bc57243ef877e2bdc15c821283a3074457443ed94f629e458443eb95f22a045428af50596100a1f4caf7051e0d1a1f3c8f111da2c221a2c5a905332b8c0718b1d01bd092657c82cb09d2100a121c481030a1122102c66b0ce6065a101cac30ac107ce57781f305322ba20f9c77b15c9071e2e28608838b0e9c47a8af482670d1457940f78cea19dc0cb40eb95f20f64229840281cf2bac53f80c38c6a1b72005c13307ce03dc0e281f91996071c1248243001607cc1018205195632646568c5d18e6039c62e8c99185e030c57140e7986e312c0758c5f18ba326c64c8c3f1882039c2fa8ae481d731646238c5718da31f40758c908487090c6338c7318f50926639824918fa324c0058cac87cf0f2467a41339a12341c1f38cf7026633e21f3c1f9198e096c1318253879233ca0fcc25307ce091c64981f9049231fa1f3cca9048e32346418c85194e326c5998c98848f07e46398c7a83f707bc63141f983de090c63441ef848e0f9c1f481f903f60f5c0f743e9879630d21f3c38f18890f5e1f383d715ca300c2b78c0487cf2bcc5748c0500b2300a1ebcc0300ae3012003cdbb000e36f21eacdf5000a37da1e9caf71c0620521e8caf71d92252c763437d87a20df457c8f3f14523cf21e8caf107a20df457c8f3d14563cfa1e8cae71e7a11cc79f437d9e7a0d0479f42e185c23da41b78f6685c32be41708f6906fa3d9a170c2e115f90f367c481c31f15092e7c880091f2509261218c6d04960e3c1018c48848709241e683cb04850f361c78c46879730bc5758c31055a2b8a1e4cce915de19e4675420b84162bea114c22915d90f0657b8197100d0ede5758a7f076b18f436e43a395d2076c1d0c049053d0e3e61f808d1881073671b8e4b1c9a38f471f8e3116b2389a0e4cae90392027c0e6438d8dc62baa1c5c9dd13910e260b1808d0e0208a21c3caf913462e444d2438391862bd2119c23315d90df6275836f15f10dee57e8aa712f629aa1bcc97312ea065a1bbc80b15ed0dd63388aee86df2a4c57540e995e20c740168af90816100c07480a703310da62268457160d0d9e3af876315c62b9c01f80dc86cb1f5c474405780ae2ba21b1caf908aa0f6c201436187ca0f8c0ca435f95e60d141a48b2312b62b921aec87510fa067a1adc26f062d0d5e4628af48697267c57c434792362bda1a1cf1d13aa3c7a1a0c46d143a2bc219ecaed09a212ec114433b95d22bcc176848105c60cfc0e480bd013e066215cc8a305710ce657786690d8e1d3a19bcaa715f50cd63fe819686672bdc3fe42e19ece3da41708a8315e90cc657787750d861d4a197c90311fa067a194cb39039d00c60188ae2864b25fc4be819686470d0c57943219a4a34ea186cafb0c960c3218fc8e916e6238a087c10f15c90c464668af4861f23a45ba88e6861b2bec55482970617270c5c989c6861318cc31443079ea206cc7a942e58fae2a9c17242fd95ca0bee14a811085ef044457242f592920a82085cae51652042a046c08d0b8e2b92179ce611ce906c676a81b11dad0bae7b982ea85e32d6c26d42ef8e1a2bb2176caf309020d0a16fc2df1ef90bae16f8f7a85d3273c4e68b0885cf271457d42d185a21ecc57c42e58562237a171cae909020a7a170cf6709e23da216fcf77036a3de216bc6c90d8e065a158c89d05ad086e0b1821b05610b763378a0485b32bdc3fb42d79136065a0e9c1d315d1087e10f82cf8fb22bea158c2b115d90b0e2038b510811)) (q (ReplayFast.packedGroup 6 0xbbc5764215842a08640fa42cd842e0b3457a459195e2116c01f83148b1f08b459c822e83832b9c0dd8b3503811636573842f0ab606ea2c5c247170612fa185c30b15f516263368669032d161e4c08afa8b0b0c5c5a7831a8b072bd42d28a91053916060b1864b04590c263348308853b2bd43d7829c8aff12540be834a8afb25b44b781968af71d7c337875885df16e438a82ef170213b22bcc02b006e03822bbc0a9081115d64e889d3033d02160428ae287bb07cc25f432995d20ca414f43db87b60f722b9cafb15522bb22b8c2bd056915be10081ff032915b616082b48acb07cc1234561830e091a2afc27d097d157615f819502860f840ff8161096d06de0db8b3b0371156e0eb81db033113c657882cb08d60c521b7c36f09e22be22accae7007a076c0de4557806a066c25745558bc611b21dfc3bf12662bd22a9c97712f2065a2a8c55112560eec57a4551925e2bc228fc92b124e2bc4571845b007e0c5a10bc2170f622bc214ecaf5124e0d5a0e1c92d03861dac14e451d95c6038c59380dc8a373be478642699dd23af413445199d263a9a28bce691d05144e7348e7c8a23390c72c4007800e38b2286ce171c590f4e70b8e3284cb09941e9450b9aee3632284cd771b25141e6a58d608913352c6b3425d84ba34ea0cec19d1a2d108667e8d168833067468843d599fa34421e7c2590a3e3a5212cc2590a3639fa12cc2590a3239aa12cc2450a2e396a122c20b08323912105c00707aa38ba003c20b048a09640038dde8417082c70c4245879e09142898da4879f0f342888d8e879b0f242868d7887930abc2858d62855f0abc2848d4c855f09742838d3c84bb09341e48d2680d7006c00e800315ca0a1c025810f064e01aa126c19d04ba344a0f5c1a5002609cc0f5419d84aa093467f402f95de06140ce83fb15cd003e007800d03420144157802e861b049c090830c843702340f9821a87632b142e6437d958a15e204bc3cf012d055e244815686db147421043078a3a0ec211ac51d06d907be0f78c89046a0f34650425583de09541be8c8a85c30c1c1704525860e1492290c5210a49153e78d8f2c8a9b3c64796454b9e363caa2a4cf191e55151e7788f068a8b3bc478245439d660e3a2a0ce8b1d4114fe7448ea08a7b3a2c74f453b9d123a7a29cce611ced14de71c8e4e8a6b38ec72745339c763942298c2671c45081e6cc82068a5f366c103452d9ade360a295cd6f1b09002e0058d328a53002c69841ef8a5207bc632452998c231e2125cf810495098e7bf824a84b73e047c242539efe3e120fcc1f91a3508de0fc8d18801707e40058d1c83f708dc68041f98a52094c131825b03f607e46644529846e3412293c2371a05092e7c1824a85bf3dd416f42e19eca0b82292cf6305c111667b084588a473d7c22c43079e760c1a290cf39060d0f5e79b83d687a33cd41eb43cb9e620f2a1c7cec5071d09ae761826a83633b040d883d11d9d06c60d88edc8a3f39ec28dce670a33395c28bce41083338ac1eac20b1c29099e6f2826684c3378c130425f9bc2097a1e9cddd04b1082e00383d307aa376c1058dea87ab0f546fc43d387a6381a103cdab040d095e6d48256849f369c12742659b460912003c51304ca001c6d084191b61001e0038dbe8a27362c288cd750a1b357c285cd490a1334e4283cd230793343c12ec24d19f5095664f8234849b0f341e4825d04aa330464e824c87930f2467643cd990e0df66308c7484132fd4104426d97e60822125c26d04960f347c7424b84963e5a136c26d06fa0f347c6437d84963e52183c3071e9e0df47a24307860e3d621ebc3d71e9a0df47a143d7860e3d5a1e5c3cb1e960df47a043cb860e3d521c7c38f07a23b4a1c7c1b11dc109ae13583d11da109ae0d88ede84d309a41e88ecc84d306c476d426784ce09a41058df284d30f54700426787a6383a130c26104ce082c6f8426787aa37fa130c3d31c19097e12f8261041637ba130c3d51bf9097e1e98e0a84b3096412f820b1bd9097e1ea8dfa84b30f4c7044207840e096420c8db884b3001c6e3425784d6095c20c8db684af001c6e2424f84d2093c20c8db4849f001c6e1424584ce091420c8db2848b001c6e04237846e09840fd8cc504b108de1e48cf0846b08d412f8257049e330a11ac3c919dd0826122838f079608dc104823507ad14163208aea8a07010457145019d723adc2808eb707763ae2280c21d15e90f1e4ad8ae5078e255c579413d834e064c0b0813c87172bec3e6838a881706942d1859e87e329fc57c8a8515020fc4205407b834a02c4045807a87d729fc1f54309834e0c2227fc1f30f01083e2f786b5041d04465728037004e044227ecaeb0dca2dbc371410b8216043a161c2c315f102be0d580ae89a7134c57e44dd89ba2bf227dc70b15d913e63838aec89ef1b7c57544ef8dca2baa276c70915d913ae3828aec87270e4c57a44db8366296226cc9a115f1135e4e48afa89ab270c57d41b5836a2b02268c9bf15f513164e38afa8983070c28f40df81be2b8a25fc75315dd12f63a78aee8977231c57a4227811a089a15ac001056912e64648af48807100c57c44b7834e04f21c8c39115e90e561ca8af4872f0e5c57a439b87362bd21ccc39915e912c60d2807a81b3036457140e381c62b8a06dc0db15c5037606e8ae281c3) (ReplayFast.packedGroup 6 0x2ba457b81f30eea2b94024829f00b60d7c23083c706d90e161c2858a87432bb409e8ae8870b17c42f781970ff90db64a2832286bf17cc2bc43598122066406480ed01fe1012197c15b15d10c1e57b845515f203fc57540e384f2038a0f3c091027a15ca07fca7f15de1adc44a85f514ea25ac57d4025885a009206bc1a70561031e05f81988173179457540978f9e238a047c5890905006e5798103003a006c00183c712922b94025833f0646087c1ac8afb05b60c1c1b683af083e277c197408595de162c0f98ae903ce0e82015caf715e604cc1a4835f164611842f58ae4804b0e140428aef094a130c32783f915de031c2878515094a130c012852915ce062c5758ae300720e040ed8ae8804b2bbc3278385010a00940c5864d08060edc312802b01ae2b8a015c1bd03b62ba2012caef0c9e0e140428af715ce0edc57c8403028e024c048847f14be297452d80ff004a00dc0858154804b0e1457380ff010a0edc2018af9028e024404984ad15ee2bbc2ee85f3004a02141c28ae7076e100c57c814709de024404984ad0006004c57480b915ca023c04b81ce804b14742778ae700062bbc0158025039e074c04b81f315ca17ac2c545dd95d202141c283b70806024c57b865109021fdc57943f98bba2bbc327838515ee0fe457545dd95ce14a41db8af9080612b40a085dc87f30fe42018a7f0ca617d444a8a748ca725ac57d45f5954e2bea1fcc14315f229fc44a8afb071725ac141caa714e9059e4b582b082ab12fc0f981d2821717ac0aa8ae281ff02141db840301262ba40248ae501732bdc57785eb0ca2118424085f4812f0fe45758ae903a612040f9829515e6059c576838b0b31023e081802701fe02e4583827f01de0a0c085810f012e023a326caeb028a050c3264651810a2bbc294858b076e07cc20183f30122009c0e8464f8d6e2baa326c47f14fe2be2063c4a50986031c57883008c8b2b9c0a581bc87031d7c3b181ba86cf03b4256896b15f5031e5788381070a021457780e9062a2b8c01f80cd018e2b9c57583670bcb1adc1db4505857a065222bc20d00ce041a0a5c14b0a0a2be21b7c5f1057102de05b845715c90ac655382b114e9036e2f2836e80df036c03780dc853729fc14d82cb15f1190e57882cb08a60c52320c1b9014606ea31dcaf1058a0c7231cc11702322c1a2eec0ed03310166573863d142a124202bc05900ae2bca2d1c3b915ee1fdc578425583de095408d8c828b372bc41898b55063502b605c80ad053d111e22385dc83f707f46868ae915ce33e42e781fb1a2a34a22a1c4470b350efe1df854284d3168c1df82688797111c1e541b1877e06c2293c1fd0a4d0996280826484bf140412f43cd83fa08241e68d9284c3140413045318a0214c211bc1fd046d18be0fe81fa833b08240fe819c83f307f40fc420b83fa1404104820a800f08240fe8501000d0f260fe820907910966104850103fa0962122c20903fa14041228e58883308240fe84188c5708240fe83cd1b1909760fe820904b909360fe8209049909560fe820904a907be0fe820903dd0abe0fe8209055e359a290c4470a410b8622382e08a4b111c29243d7888e0f5a1e8c44707a1151e2d185468a8b168c2a2426b877e09aa1c7c3bf1d6a0e3a314c5a31dd9189e2d18eee85a3085c1688af481c72b8c08a803901c518960dc802b037d188e20b8d451a9d18865058a111611187e399872f033d18760708b1b01bd18660e58b3f03a5185e36182ba8c272bc41a9803b06350ab61568aea8c231b0c576460f95de1b0c57783310eea2e0c3a6460d9e4e3ca41a18f0b1e21182e10481fd1a1a0972304c3170c070d3c1a88b068bff38a45798e4b1c9a17f62228e311c22386a2fdce471c921114708850c8bef111c78b85db0a9e14941e885c985be148c17585f88b7f1dd436085be8a531d7c575400b83fa14a42e48d0b0b8e17dc00545c9846e002a2e3c5cf19ed168e77185871dc907f665e85a3197a32fc2e381fd15d5171e0a58ae68b472be42828cbe888f111c57d420984122b8a280c5c715ea168c2e48af0877f2b8c28083bf15e117e67c3824a8bef07ec0fc411b9936046c64c45f5929e2bca2f6c197064a192c15245958b2a2bb2028c051006517a64b88a748bcf2b9c0cb82050c62053a019c033095d178e238813908d1178657e8aab08f1011e0188047095d177e514834115f1137e27084de8bbb3c5c2a7859b0bb73ca47848f108bb3347c0f68d208baf34341ea45d595d61da438884fc8b7f16fc20941ef98e607ba136ca7f15d5082613680410411174e7238e1b1c61174668f86991a41173e68f81df1a41070657381990ab600e40e045cd84a6098a2e5cd471a9d055608a8ae482a705540a984b882d713b40b58412815f022405745c99bae0b446ec43bf9d6e0efc75c45c79bae085c6ec45bb91d2055446f45b99ae21cbc6b945b7850e03722d9c62b093116be38885ae8247326c64c811f024606622d8c499032d16be38b8b088b5b3a1474d407d80fa12c22d5ce9b1d5d16a62e181968b47375c1668dd885ab0b5415a459f851a23920a7c491029e124a2cecf151e4d07160e281988b3714841e882df0a46094c17582628b331c540cf45978b4e233a2cac7150b7a13b22c9c45504850dbe2e0846c85df2a541b78af482b311fc0ac838c8433))) (q (q (ReplayFast.packedGroup 6 0x3241d78453058e1b240cc83c106cd0ebe57b81a7065e0ae406b8a75154e2bea0c5caf115ce062c01f845b085e066422781bd0c8a050c26c413f827e05040648ae686cf00ec20540d7865e006c25284c3096a13242638a6101ae2a0457540d7834e2bdc15c8af504da2bc423083c701ae09b45788af70ff9035e0cb8367164e0fbc1ca881515d62bbc53f8af905920b0c2c5875f03e612f41ba85dd01ae06621b3caf515de0e5c1cd82ad15d611b453f808d15f20b242e182c315da162c0f98ae902c208a2161caf915ce062c22a8143058612dc0508199007206f42ad8ae8865f006c57b84a5098e0cbc1b3832f15022baa1b3c36704da2b8a1b3caf1100509b657a835f059609b457c432f95de2bac35b832f15ed05f657b8213102a05f4579435f95ea0ee41cd4125824a04741fc8aee865f225410b42ed8eea104a10bc5f514e9054e02a82ec81930ebc57c401b95de006c35b8aea80372b8c1fd83bb06be2bdc00d8af51112069c57784a50986132406484611006249c1e38197042620542c1858b02a617940c98ae882a72bbc2c1858b03e62bcc0a9813d15d1054e576860f15ca2ba40c980ee81930fec1af8af700362bd444484a50986132457883670192054c2a88347042620541e3821715e60d4c197860f15ca2ba402482ec865f2bb409e8ae8842f066419784b703262ba20a9c0c90992130c252801b07f6054c57a8611042e15e40c98ae88af32bd45788367096e0cbc0cc803b15f615e4229835b15e6058c57481e712f60c2a308caf70992130c252801b07f62bc457a888901d618440c98ae88c2312dc57d896b083e2baa2f2c1f3078e17765798ae9009a1204191805b05c5160e5738aeb09df2bd44938889150213ba2bccaf914fa25ac1d7440b86b62bca064caf7094a006c1fd8af115ea222406480eb14fa2bec4b585f514e90d9e573818b007e116c0de8aeb0ae62ba42ad80c906cd0fee1dd835f00362bd40b38af915ea29f457b888915f625ac5538a7482fb2bc409f803f04de0c620a9caf700362bd41af83bb07f6299c26484c3094a29740a9816715f2298c57a88890bd1059e577816702862bac2d283f915cd054e0a9819315d1054e57b8af51112069c25b8afb17522be42bc845315e2200c49381970b06085c0be840501da277c0a980a10815160e57a892711ea0c422bccaf50806102406482170142277c4ee81990006067c48284bb0b4e2baa205c0250331054e57a815308150ab61568ae28ae72bdc57a8ae7031612dc4448aef07ba079c57444ef8b06169457c835708aa085c201439f95ce116c1cf441f95de0f740f38ae887f72bec00d8aa715ee2bd44448aef07ba2baa1fcc75f0b1212f21eec6b7150229d21ddcaf710210ebe26c8b7d091d0e863618aa914e90e7e01f81b886b72bc417c835a86bf2bdc00d8af515de17c42f78afb052e2bac0d38aef0d6e2a041584167828e050c5738aeb0ebe1adc07fca8108fd009e0248198804b000c0cf401b834e2bdc5778027003617c42f78197100e2bcc2408ae88037009c1d78027086a006c0128aef094a130c26380ff004e10d40b3803b15c5059e57183b915ee2254575835f08c22514579848115d103fe1cf8ae307722bac57b81a70536059c07f83a082cf066406480d301da12b457d863b1006059a1d7caf115ee2ba42408af30fed0eae5788af9059603a21d2ca7f14e90e8657c814104910e7e35b8aea86bf190c07f8af886b32bdc183c80d078108b61098af2804f006c01284a50986132401341058ebe2baa07dcaed04622ca411640f580aa2b92079cae9039e2c840e840d795de0cbc25b889507b9009e0138af71029009e0138af71001009e0138ae701ae2bc41658af915ee03fc57540ef80aa0cea06bcae300572bc41dc8590804f2bbc06b80270ebe2baa013caeb15de2bdc01385f10bde17ac572802b03262ba2015caef0cde120c0d38af7112a07a40158af7012203fc197840304920d641af8af0805712dc1ee802b14fe0ac457d402b805607cc574804903e900ae015819881af1adc575408595c600ec1dc80e08057032407684ac80530ee4321402795de19bc57586b707f5006e012850f0a2a129426184b5099210ac214842300360c1c0d38af715de009c2f885ef032e2bac01486b70aa629fc1588afa80532be42298af10ff9009e57784b715ee22541ee8ae7004e0fe406b8af908a62bc4230802b1292034c0428ae4804f2bdc44a84b715ce03bc01380d30332016c01481ce804f2b9c577802b15e22ba41c281d107e6009c0cc83a5073e0da2077cae50c1e2524230834715e20eec07783ab020a2bec1d7822c81df03cc1b48af115ce2bbc07a80ef073e066407d8ae9083e009c02681d107422bca20fc1f507420c8a042c0850331035e57783f915d61d7c53f84bd15f619b44b580d687f31adc57543dd82822bac57c8afb0d6e29fc1c543af811a0bd21d0c3dd100e203416b40fb8ece036401d8ae281e703cc07d8b06870b2bbc0f982950c22162a00dcaeb060e2b9c57b8aef065e0d6404880ff15f2114c2258af106be101457b8895002e069c16c801b08c20db21b2c94506c9031e5778a69057219b425e402b95ee225423083c7128a2524579832300562b9402580c686ff1f5457d436d8be217bc19a435f81220dfc1d08af7112a2bbc35b81a7070a) (ReplayFast.packedGroup 6 0xcee2ee833a815f0084057421191120f720f3c21115f5026604c81e68b4b202c57b45a1954e2bea2c7c61715dd014605980508aab1ad42d285548aaf0bfc2ab41eb801a07aa087c129021d00ce027803281b7225c06d4025883a00922c5c61915d1161635685a10b6a11b22c1c58b15dd15e635986310cd212622b9c58515e11086293842088271ab42094559902620440cb447b954e11ea28cca8108f113be3eb8afa891b2a9c57d44659d5e09aa227cae3006a038220fcafd11062a0435785e0882f18d424c41458d5e05121f0c10f032d0f7e1ef83e1032909b61368af8882716940b8410f824e048435585ec816f02dc571410d95ca0434590810e88170efc2a243fb90022bc2019c0b3030600ca1b7c36f087e2bd202bc05715d10fe6572810d16460bda1f7ce97078318a475581b0875f163c576438d9a3e34842e8846482df05bc0cf436f9d1a0eb4747436795f23bcc77e8f170a9e148416f85f905d6148c30683d086bf2bdc405433595161232199ce850b5609aa197ce3d16b238fa183c51904d10bbe40880f68587200c19a42b185de2baa147c1971021084651d821085071874571426d8c7a28541a5425581a60662124caed1ab6110c10bcd651af507365718c7304a906060e685fe815f0a1c057417d95da170c36282aa82eb224c44b819682e3225c2e1846c82cf00d418a414b95ee17ac0a041479b02105c6ad8d6482832bdc44a894908c104fe57b83c7112a118206bcd710c3e35ca065caf7060d031e5788319169a0c5a049c297050500ee0a5863f15cd006e05880b30329000e57b8aef094a130c26484c70036035c571809302fa2be422980c702ce17cc2f5813f15ca09b406581410286051c5758ae7042e1d7c0ba8159071a0ab40b88025095a0b2c1638199050e000c01d819f01c206042a883108197131c26484c3094a2bbc57b801b01ae2b8c049817d02ce17bc2f8826d15f2114c1248af515f60a5c0658a8115d5009620d8afb03322774012426d8d6e2baa0b3caef02ce1adc575416795ee031c57c845304da2be45778aeb042e05d4156828f15f22bdc0b38810851f2bd41dc839684db03ac2048249058e107457a819915f627644ed8ae915ee2bbc0c9813d0ab22bb42c5876f0eee0a3c1f48213102a179210bca8104d9031e0d38aef06de031a0bec4c7094a006c06b8ae3012605f457d4105885e04120becba9065e2bdc44a8aef15d61adc5538a74820b113c0cc40ef8c4e3c02065c1a705622bea049cae300362bdc57784a5098613242638af106660d7c1b380cb01de024c44a8aeb14fe29d45538afa812702440498aef06662bdc57c80c70282059c0a1817d15ce2ba41d781990b162bcc0f9804d078103be57880cb06ce0d7c26384c3094a2bbc57b801b15c60ccc06b84c901de2bc410b889515ed03be57c80c705862bbc0828aef097a16241ba8ae901de079c25b42c395ce1154204841b058615cc57543c1890207d2063caf9034e2bbc4448af502fa0b0c08280c6842f032c577833315d629fc10b43af88c2251457b415b8eb60ba2065c3af098e132426184a515ee2bbc00d8ae306660d7c1b38a6508c20f1c40a8b9d034e200c0cb83c115f2056c5738455080610240658aeb058613ba1e0caef01260f044b58afa87832be40a0816702fa2bd416181990bba07cc2c543af92d62bea1b3caf70ff90d7e57b8aef0bde069c2f881970ff90cce35b8aea865f29f413642d1969a0e5a15cc5f10bde065a0becaf505920eea0adca6714ca006c25284c30992131c5758af715de05f457b812505720ab457b812515de1d7c0d385ef0b4a11842c584bd15ea0eec1cb8ae906ea0b241f784b702b620542f2819885730a5c57d417d82fa17bc2368ae9027a0ae20becaf7024a0a5c57d40ef95d2064c25b8163027a2bb457b8aef0bde16fc230858b15ca0f1c0f982d1011a11b4156817d0426205457985e501dd0b461e38ae5128a2bcc02a8107820e2cb408442b98b862bb20c5c08d11bd05f62a88927072d049657785f1024905d65758143028e2b9c3af847e81af035c4bd8afa81af2bdc57781a701ae17c42f78197102105165558a74827f2bdc2f881a70bde065c0ba40d795c60cbc00d84a5098e035c0c5817d05a20b345758aef0d6e024c0d38af7027e0514573875f0c7e162c06481f3075e11fc57a82ad05920e5c0cc83ef05710b4606b832f09861324168819315d10b460d38aef096e058c1e08afa859b0b341688af0857320542ee41458286051426c417d834e2bdc19782b90036129426184c9098e0eec1b384c7094a006c1dd80d7034e2bdc19782b902fa131c252801b0776035c197833301ae0cbc00d84a5098e0d7c57583ae86672bc4577833305ae059c57c87af019105f65738143028a2be426c87af15e2116c0be8551060216421b3c36715d50f062fa82b109aa1f5416b43bb95ea0e6c5938394875f2bbc35b863f0ebe069c57b847f0b4a065c408418b81ae069c57b832f0572006c57784a50986132426383c708c20d1c57888150aa2062c1af859115ce0eec57586b70ebe18fc1d743bb86ce2baa1d7c47f0b4a20440cb4367883e12dc0c98ae883172bdc57781a7065e0ae42308af101ae130c26482cd03162bec1d08aed027e04f4574418b95ee2bbc0d3832f0572118457882cd068e154440a80d70316)) (q (ReplayFast.packedGroup 6 0x1b066a2862a8d43119435042eb87a20baa0dfc1bf163606f20fdc1fb0b3117ce2f985988d17392434546ab83e6120a34cc5ef0ab111662fb8d7a84172ba468685cf04150bae17083cb05be116412d82eb04951a5e57c84ad166a1012308c11503b6128222ec32508b917de2218d5c8bc700142f145c99ae235cc11e86108a9f3c542fb854f1dfa3bd41a185c887fb1dd41fe41d983b21a62112c0570449101e35586968803101c5af84008ca7384c5788af31c521114288451b9c7a38fc329851a804b277c01246ad99f22b9c5748d0d0b9e1ab235ece310d5d1aee57b880083732b9c01f81b88d73365412b405b80b60952358cd290b3118ee1a6863a8d5f391c34546ad87aa0c82353c81515ed106e20d8f1e8413119474b82088d4b0c846a846a38ab6074a350c38f04130f04104469f8642141a34ec45905d51a6e283866c8a5b14b434545d381de3d742e946259b22093a2e9cf150b933c9c1e885c885532bf431282a88b3b174c345441d8a9203bc2ce85428837106c20e81988d3309e40dd46978c96105a34ac04f0166155a348c289041918b63168647098900d61be8562801f00d4007468f8ebe2baa346ca8f15122c222e0c1970aab17042aa4681888a384233fc97b154e0f72288c50d0a21041e0838ae4876b2bac54883b48a17099428582419ae209046b9467995de19bc35b84bc860f096421f83068a033c2477f84471e223ca4280466583e608c2326ca9d16111926577866f0979030e54880c28ba738a45798af11c2611142e945238a462bea308c241033117ee441864c8a5b38a45798e1d1c6217ea004c9590011135e7938f110a5a1722185cafb0aea135c18587cd0b9b19240cf45239566079a26fc4f309bd01160188044800f001c28844c189ca130228dc86d033d14061eb85250a460b7c17585cc888f2bec7848f110a350f3e29182ea84d313842728b0684131a0422341fd8cfe199433c861104d2140410481fd079e3a9a1b3c68106cd17de34085f68c1719e4332860a8a871a042a145118cfe14421e6c6650cf20f3229cc67f0a710bce33f82f2833b19940ce40078cca19e400343c98cca19e41e442598cfe19e4332861104b1106633284188c57199433c862a84bb199433c825c83df19940f743218cf20c82157c6790cca0aba005c6790016350c6ac42df8d020b7a175c68105d51a2e33f8e5c8d1319e46a045998cf234fa26ec67f1cbd011602284ae88eb2bf426e8b4508e9091638985988203100c0808406841719e433f86650416144419782448b931a0429285c88d0f19e433284190642171c12e45098a12093a0a1cae7007e050a189cb5306250ade578819904de0adc18d414395ce050c0dcc46b03711a163ba86a90af51a0e578846b06250cbe713832f1c511a0657d8f6f156a3dc233fce5315ee226472a467d9ad6051a0a9c15315e519ee0f984be84831c641208aec8cf334d42fc8d368c472bb46ae8d690c4500de01b81988ce703bc78a41678772059a338caf9059603aa336c50b04c90c76165831c81932be44e880c88cd735c411e8d72849b19945728c8502360932333c8e3174a23820e6c1cd0ccb317405b8c5e8ca335446b286508bf317e457746638b6a38d2330c6b30d6a065a1c1caf507062e8c25d465f8b8a23aa262c67509310b9e1738b95098919761278d7b1b21177e0a1840280e70e4c039839a849f184412742658c22099212bc61104ad14be308852e840f1844103420b8c22082a003c611000d091630882448b6f2b8c32085b68683177c1a08af089cf0ab423686bd15d50f6e1ed84530891111e7848afb04ce3c54223854f1dfa150c77a83431e4d138e27184e70be9196e27384c08cb32b8c01c851c830338dc0c042a995fa2224154465792ea105a2e5cd7f028e110c2e5461f8c3e2baa32acd1f0d4234822dcc5b915d5194e71e886f1c7d19466be8d450a0d05be0a7816f0925193e57b87f68a373c8c79283431dea146a307cf1d1e3e277c307464d94fa0e2a01dc03b15d50d662a889270b210476090811d06b109d62d382748c872be40758453014e12b21a4caab15ee251410983590b860d240b8463f82c603ea314cafb154e25ec57b889906e22bd457583dd15dd189e04483f8869322b4472413395e60d2459181328c4b1aec35e819686bb38f41ae8e3e8c3b185c24c461b8c96126230ccaf71015109624384251409185e3258afa88e72bdc4054341868211cc57c8a1515cd18565768a9f0e2e13e2308cd9f04fa36720fcc1f91a1a3452307cf1d004a3c7a243c48715e628ec57d45b18aa616c2306c47d17520d2a2f1c6150c36067a0c7c5c50bc50166573875f00b101460c780508c132b8c1dc803f082107ae00d81ea8bf31ae457545f583ba076458345f399f210845738d291a56173c68583d48bcb07c40fa45e1851a067c3e788e88a5b3c8c1eb452b8a5a14ac6b88d731ad235745a48d5a8bbb2be453f834a8ba302dc25e454795e20da4304454595f20ba45848a8709b10efe1df8546871f0e3c2a3425f871e1512127c24f04bd08de11b8d2c83f307e469745478c4e151a133c6271e0506c60d88e931d590986130850104ce38922dfc2611c4116d61308e1e836306c4314426b9d6209aa243c48715d109f62da827d15c516d6573876d15d50a3e1478af68b571ae4337875f0979) (q (ReplayFast.packedGroup 6 0x5bc571845b007e174418c8483069a07cc0d743db95ee15621dac5eb0d0909b657b85eb10fe25241a389f715d621fc2aa826d0d661562136caf915d62a443af83b5117209b2064caf90f5a03221b4c44d06a20fda153c60306d21bfc1fb4293830a156c0ea426380a20652114c29508c505b65758637092605b427e41ff8c9615e20f1c16f0929034657e86b7150211e2067c1e5033101860308afd11062bec5538aeb15fa1adc28c40618d4e2bac16680610b0e0f6457c8a9104d902ae35b85fa80c319bc0308aeb019e098c5a782bf058e2b8c06880ab0d661ad411440ab95ee1454575875f0ba2120c37a84bd03e62b942f786950526078c0ff82a709fa265c31880aa85272bdc575875f097a17bc57682930c621562149caeb15ee1d7c24184bd0bde13f4374855913ce15e2068caeb00c22bdc06782630526034435a86b30ab10e0e2f7841284532bdc2ac41ff832a069c2ac4119944a287c11440d1858e0afc5a78af70a2a2bac3af85d109061bd425e81f315ca17bc34a81e301a200ec31e8631015607fc0ca40d195ca1a5402a81f3058e0afc24084fd054e118c0ca40ab95ca16cc57b850f0a2a022c10083f9022e046414382c301a2057c055807a854f2b94045820107f20a1c11e82a683c72b9402a8aeb0ebe120425d8463007618f40ca808b07f2045c08c828702be078a149c0cf04c60b1c57b8aeb0ebe120457686a90646174424184bd15ca07cc2f78055035e025c3188558835f2b940c283a303920a7c1438199035e0bdc032829884c72bdc5788800847713f4249814f04c5033e57c82cd142a033a068caed01a203342a3835b04760a9a114c87f15d61d7c35485d5090613f43bb86ed0e2e1bac1f3829311c9033e5758af90c7a2a4423e834b17522bea031caf7129217ac230406195c6120437c85c1169e112415f819b034a2bdc3378aeb0ebe033c031806100be1c245728055045228544f384c107b60a5417e815f020e045c08c83c5015612ec01d81e284532bac3af8af709021be433785c1169e112415f819b034a033c3848ae500aa164c02f806105960b3411483db052a0bf40af8107022e04641e383c5070600ec31e81e2845319bc575875f15da025c3188558815708a4153849d0156029420444bb95d61aa424186ef09f9078e0f1858b04d215da1c1c1ad00be018c43f8aeb029e025c1468229054e2bec24e8291015602942f084090b4e2a441c14097829e025a067c6f9090217045a7844915ee0afc37f819b034a064c3378aeb0ebe12ec4f3870915ca015400d80cf098112ee37c84810b822d3c2248af7057e066c0d2866f15d61d7c38484bb0c62156225dc2bf09022d3c224819315ca006c0cd82cb10fe164c57582cd029e025c57686e707b6022c10081ad097612c2260c66f15d61d7c57685590d5218c426284fd0dd2120a067c08b04020a5417e84b1020e137c08b8119019e034406683c50982151a25dc28d055a12ea04bc87f15d61aa436f84fd090604bc375809715f51c2637a86b30ab1170657b8af1100107fe0ff813c850b0a142e046f995d60b3457c8a15152218f423e834b17522bea0cdc19b0df11c1e578833f0fed1c1605080a901e51c0e0b181f48e031d7c57546ff95ee200237ecae50c722c1c14483f88df7175c2e386b08c5b2b94193862d04dd1b360f2858a89d713ac27c8b8d15d9191e3af86610979085e6a782170c49090e22d82428baf10842eb83fc838f1dd40e3462795ca072436643db95ca0a5402a855705f2120416383db050e022c1fc45b395ca044c31340c58c8e16ca05dc0bb018a04ca1edc2bf07b61be60c981948def1adc3af86f48dbb35146a786dd15d511e623c8bb108ed1bd625e8b77090511766bd825685db03dc22e422595da2acc1764035806a0892126cae318e6093235ece4b09b9105620a8e128d372bcc71484450d79096e6ad869b15d9092e12d824a8de30a1c17b43a1852e0e82373c2b1150211d22fbc5090bee093a372ce9704d51b8e2df8e3480f7080403d465b84f6196a2cbc8f30b2d0cce199841c8d8b102c36246e1832e15f431a834a8dbf1aa412284fc8dbb122422c426382da0a32129c25304c5092612486248db707bc1ea46d79c961662289ce790a251b56135838e8d372bac6a284430d351b4e4b583a08d133a1c74d462d8112041a29ccaf7129217ac1a34531955617a20f5c013002a07aa130c97f0d6618b2103c20704c114be297853085bf081c298425b85be096a129c2df04a5137626e85388cf71374739459989ba39c211bc2370d1107e60fc868884af365c12b43fd9a561662191c3fd15dd059e0b38af081eb251457983c7129203d419140af803e02ba13fc27d04fd101e4b78406801f02cc0074425816e19ea173c2e715f5026e1a084248133026c04c46bf8d7e25bc325830882a300ec0a8422380ae088a360c039022a076c02484a084cb1b04132440188022be2348cae50c721a4458342ed8c960bb22f1cc9b1932178c09142ed95da171417642d385a60ad2366c28704191b2e13e84bc8187030c57546c9830605fc0ca462b8c56099220dc41b1e3901a61148069046119466bd850888b3116432843cd9cf23a0216bc2d70bf5093e1e6824e812f2acc122828d012d1b16232841d9e122bec57c8ef306861072190c321091108267408e9b0411) (ReplayFast.packedGroup 6 0x2bbc57b85eb15ca2b8c2f785f10d6e13240498af712222bbc2f58ae50bde17c404682770116237c57681770572185c155873f03d21872049c1eb15ea2a040498afa81e703ec11e8aec81d3177c57c40c194fe154c53a406b8d6e1d7c1db404b84ee07aa024c277096100e603980e8804b2bec3538b61099212d425284c705322bac11c803915de0ad416786b715ea2bdc44a8945154e062446f85bb0d2e0234060802500e6168c57140258d2e0d8c0538af908aa2bdc01281990092084c230855101d1012600080b70bd60ae40858ae5061a2ba402482fd15d900e657786b715ea005c00a8af715e60c0c15a82d315f604340c483630d2e029c0cc80f3021602dc2f58ae30cb22b941538039034606a402583a3039e086c03540f395ee2bd40798ae30056200a079caf7112a2bec5798af515d206142ad814115d212045538aef0d6e03cc02a816306520b8c0f984bf02fa13ec367809282832b940a0802b15c5062653f82d0821b005400b830315f62a9c57b889505aa2bd40f2806505be0eb403b88e9063e238c1e38947127e2b8c01582eb0b86062405b810d15d1062657d8aa715ee225457786b7055e200c16182970126160426884d503120fb2175c3af15d10b7e1dd8ae284732bac14c8af505822be453f8aef0d6e2bdc1688afa815f02bc11c823f160d0b4644a838a855f2bbc3ad876f097d0286574818509020282153c48115d10a6657d8af711122bbc33f8aea85233c2477f8f11088e3ca41754275868e22bc474422995d2120402a822883ef09f43af860915cd017e02f887103ed09b657b880084b72bd416883948477149c5748d0d1a2a1bea0fecd4f0c4635ac2e5406580ca01b41ca41e580f201c41ca41e183ca2ba20ecc2cb073906fe0e685271a2a1ac46a882af08b22baa0d7c1d915cd06061e485f682df06fc5734169809e06520a3c5cd0e1d04665728c850236106208bc6a90d0a158457340cf9a3e348457485d9019d034604e80a301e502d657e889506f500a60148af08143076c0268328812f24a419a406182d6167a021c0430d4d017e2d7887303ed010e0218afd15d62bec44180d08087010c57586b30d6a2bdc2ac404395c62bac3af8043016e1922021c66f00860284575875f02d22bdc08c826d07b2018424086ff15e2114c1fb8449069a0d4c2518125097a120c32185ef03e6066419f85b300022bb42f68afa80870284575875f02d22b9402a826d00c212041ba848303e61bfc578836908a60fdc1a780970946127427084e5008609b437f8af108a6028404b84e509c2127425582b100c20fdc1a7836915d600bc1ba81850ebe05a45728af7078e0f1415386fd0c72023402f819b00020ae4318847f035e0d144f380b50c3a18fc262404380861a4204bc11902d2061457b86ff15e20184136845307ee0d4c1a6837515d61d7c24181f3005e0f6432180eb04de0c2401d85b303362bb40008097057213f437489e70af10286575875f014202dc32440a18dfe2bc4030826d08a60fdc1a9834d09020f64337836915d61d7c0b48ae500aa04640b786ff15e20184136845307ee0d3c1a9834d09020f64337844506d2384c575875f1d4605a464281ef0a4e07e40058ae50236015457b81191dea0614241802f1b0e049467b81f318e617bc2eb860b1aaa35442958d6b028e0b7c35c85b50a6a045c1a78353069a114c572805507b212041e28327056a066c184864304d2078405081ca822f08340838457022e0a1c046841b1cf2190c21f887f09d209a46a286dd1cc61454021862505e6127c14884f51c3614ec7ae8aed1ab6096c57d8f090302102c22183d30bda15242cc8d0d0d5e0a8c3ea8e851cda25143338e9b1d0238a41c684651d2e07f4188416f88921454287848303e605bc13a833f050e0ad4193815882df0d3c572805509c209a437e8639053209bc0b781e10476100214cc065015a0a6219fcae50d2a0154240827501d60c241f98194862303bc1e08f150a010286050809d08010c2657282870332021c1fc427582de1014051823b813a07520d7c87f04760a8457d40bd817a054a0b7c0a9014207520b6c2970c3505a657b85eb15d61d7c324415995ca0154355820c817b02f419f41198cde09b4030848115d61d7c2e8848315ee1bd425e812503e62b942f78ae300aa05a42408aeb0ebe1bd45728055090604642048af7097a17bc092837902b105a6578845307ee28541bc834d035e05a20accaf70bde0c24209411982322bac3af8af7097a17bc092857d15f504660ac842b030a2bac3af86f515ca015457b8ae3090607cc25e85d10a2a18f413683d900c205b4578836907ee0d3c0b4811915da16cc137815f0b16028c0f080a904d210320b4c87f15e22a4431e875f029e12442498503081e0c541dc816f0f4a1eb415c857902d209d40cf416f952226a42cb831111de05ba0b6c18515d61d7c548863d0f5e289c4d4814f08c50566240826d07b22bdc23c8af715d600bc09285ef06f209b41ec8a1515d618f43af8593029e2a440ac816d033e1eb422689a888f311242298af11001118e0ac844d8aea2bea209caf7058510260f9870287b7289c578426d8cde09b457c896915f50e1e0af86cc84db2be450a8aeb04da1acc35a83da84db2be45758a910c7a0d2c3d78af10afe0e1c1368ae500aa1d7c030848102b2))))) (q (q (q (ReplayFast.packedGroup 6 0x129457b8b61014a039c579848100aa0c0c0608a1b019607cc068833b016e04fa068c05503e60724313829f033204fc0f6873f0925032e5778aeb0d6e14a415d408580b62bc4042864e812707840cc4085810a108c2158af715de032c2f7802515ce016c5788aeb0d6e1c045748af300aa0b0c577866909321024241408580b62bc416c8aef094a0094573803115c61c040428af916c2100c1608af7019617bc02d8af115d61adc57484c715e6120402a80d10cd212642418409033601ec0498aec81a317bc57882c281972bac0128ae715de1adc380866f097902fe5748af301fe0154036833a815b2bdc02189270459029657c842b017e066a049caef0d8600945738af70ffa0b0c2c4861c810f2bbc57b85eb08c2181c2c1408595de034c57585a10089016e2d0805a81030ab4294847e80b71294018867101a62bbc57580458d6e0e92018cae3014a021c5b08af7094a131c0128ae701a6038c5758aef0d6e024c02280c103320a1c02d8003003605440ab82810ebe143c0568085010200c2056caf715e22002018cae9032a066c02780310a3a02b413f40c181820eec1d380ed15f6062455384ad06ca10a405340a5808a0094573805b01c6024c052808715c613240128ae715d6034c26384a50106032c2d1839700da07ac01140cb95d22bbc575875f0d6e2bcc02a80cb003610941f940cb95e62ba402a811315de2bac3af86b700fa066c19b804b15da192457b891115ee2bbc3af80cb03e6163a065c2f703ea02340b188df0af20dfc15c404b852a16ca022c4c9098e0094573805b01c6024c052808715d6032c05b8ae3008a01f40118af309022ba2022c0d115de2bdc0658ae3016e108c21a84370126021c575802515ce038c02d80d3098e12942648b610006037c0cc8045032a07ac025808d11be042c086402395c6020c0108aef0d6e034c0128ae7098e129425a84c90b460e5c036807915d20ebc0478022821b13bc57940df8d6e03041dd80ed095a062457d40c1859a0b1416480c10bb9034657b894515e6120457440cb95ee2ba42408af3128a2bdc0698aef15d60094573875f15d2120457982130aa22bec19c809301c6016c26384a508c2032c57881a515c61a540ca800300e6020c165829b072e2be4369810c814b2bbc575875f0d6e2bdc2f58648812700945738aef15d61d7c35b8af715ca17ac3244087804a2b9c5778aeb0ebe1adc25a84c915ee02740528141096a02740128ae715d613240528aef0d6e2ba457d801f0006028c3af8af7024a016c07d81ff010e2ba40cd8aef03fe1adc57b812501262ba4051809d15de1d7c35b810b00aa03440e5837503e6120a049caf3128a0b9404680de810f03442408af3010e024c0d2813282832b942f5858306621992099c16902a9038657c82cb0c85037e0f58ae2811f2aac08e8af7128a034c0d38003075a0c3c47287d10b51008e571828715de2bdc4a285a30036065407080df0046113c018827d15e20664230806d075a17bc17b830f03e61f44047410d896a1324001809100f203ea085c48115d103fe5798055020e2b8a07ac949054503a615680ff15d5038e5778af715d608445538afa80b7016c5778af7091a0844575405b81c6016c1608af914fe2baa02dc0e314c200040128ae715de2bdc07a8b61002a005c0748303098e2bec16a80e314c2296c00080d3004a2b9c25284b509922bbc33781f315ee2b8c1dd810b15de2bdc5718ae9090207cc1dc8af102962b9402a80f3097a174415c84990c36058c57682310b1616cc02d410b95de2b8c1dd8ae9090201cc29484bd0dea2bac15c8ae50af207fc02a816315da08c402d858a81eb160c2f7858909061d7c575405b8712029402d80f511bd03ce3af8aea81d32bcc073caf71015038e0698aef01c6123453a40e38d6e2baa069c89515ed03061ed8af8817f0b042014025804a2baa053c0bb0776034c05f8132812717c42f78087832e201a031c0d10379017657181d70ab60a1c0418282804b009457786b715ee2bec553818915f225ec1088af505962bc440040498606098a012c049004a2bd402e8ae2804b2bdc02485510c322bcc01284c7094a2bbc571805d072601cc03f80030606065444a802b00a2018c572405d95ee0d6440a404995ee225457b8049068e01744a48ae480bb01241a38af715c625240498af70092205402e8347004a006c0d38a7f15de1adc57b88010bd2156401588dd010d024e57b8619009220541a383c715e62bbc35b8ae9030a120402a80bd0c4e07cc4fd8246810f083c57a405d80920d1c57b808716c22bdc30c8af30092205457c8ae3094a11540748347004a131c26480930992131c0128b61094a2be422a80e9003618645798051032a01f434b8403014e2bbc35b8af70a1e145413b843900ba2bb44a3893f055e27dc53a821107da2bd41dd839303660ecc07681030332038c583409380a2006c0ca8aef0d6e07ac2588af5055a2a0425c89f711aa29d2043c94915c901f6043807c80932bbc57b8ae30bd62b9430c8af30d4e01440128049032a069c2f78af70ab101263538aef15ee17ac5728ae30bde02dc2f8861915e61adc26384b50992024c53f80c1009609dc0248af500fa0ab41ab829d0f4a2bc415c845b0c6a039c1fb84f70e7609bc2d881630de603ca049cb61094a2be422a84030076) (ReplayFast.packedGroup 6 0x2b8c020822082071dd408b40ff83022baa07ec32b0c5903e63708af881e7093c078c25d037d03b6090816c81d72254298404b80962b92074c38715d1039e0e38ae481c70be412140df877a196a06dc8830cfd034e57e82f109a5033657e848b174e11da02fc05f15dd00c61b9803081971bd45774051860a0142063c8850aa902160428e8c818311ec57e401d803a006406740b9855a036a01ecaf1007a02e205fc1b715cd00b6229802c817b2bbc33786468177191c57740b986a615ca056c1ad08cd029605286a704860fea052c80b15e5026657785890c8d023e00083d90b2501ee57c8ef300f5021e03c806d04550216747836f038902061b7853b0816152474d846501de3c54793852504a60f3c1eb8f231e223bf41e08e971d0239b4285852c80f73bf403d407d830a2b9a03dcafb1e120d0c26b406588b6031a02fc2511712091a02dc4091676072a027c16303e9011e50a8a1315ce00fc578403180fe01ea017caf108a60c72013ce870a82102c2a4852104960f3c1e880259e4e3c54077846500470f3474e4017856229fc23a401583920a7c0888198800300945738aef15ee000457285eb15d61d7c33c401195e22bcc05d834d07ed0006574800115ea00945738aef008611cc579400395f20afc075400195de2bdc0008af10182000c2f885ef052e2bea001c00115e203045338a5d004a2b9c2528aef002a0044001800115e22b8c1dc86950182298c069802515ce131c2528aef15ee2d8400b81a5032a0a2c15e82b507260b3c0218af3128a09d200bc00115e2030400b800115e20304533802515ce2bdc0928aea802f0a5c57d4015855a14a4040803b017219c2008c00115e22b8c1dc80c114ce009457384c7094a2bdc00a8027002a2b8c041800115e21a540608a6314ce034c0128ae7098e12d42648aef15ee2d840218af3042622bc00b807900da0ebc0f58011011e0c044a28979032a23a40118af8804f01cc1658af90aa604945754023859e15b200bc3b90182131c25281d915f204742a9401595c6020c0008af10772009457380c114ce034c26384a5096a13245778127002a010c5798213117e11b4046801103b22be44b58afa802b030426384a500e60b2c57c896b15f5004603c8349075d000657180d3002211841e38aef004a2b9c1c28001002a004c26384c915ee01fc00d807b00fa2bb4361894515e6015400b802f15d5005e19d881480232bac577800115ee06940128ae70022021431882c2802317c40f4400181a6009457384c7094a2bbc57b800100062b8c08980110be202dc2f585ef002e2bac57b8aef0bde17c4011803b03d200c2011caf715de17bc2f880d309922d8409e8aed15f60a5c1d086d90109005e57586b70ebe005c01d803114ba11fa00bcaef0d6e000c00f8193002e034c2648af716c204f425b8aed15f6058c04c82970742021410886d109f613e40f9808d07f22bcc011401195c62bdc5778011004200640c9801708c20e1405683c70296251449f894715e6120402a822903ea041c19b8aed02c602340368aeb15f61b0c15784f90c2a096c1cb81c300be2c2440a83b30e0e06cc0a9821f06d608d416d401181062b8a000c02515ce2bbc0718ae316c2145428784a5098e009406980bf0002016c52e8a6700222be45778ae70102021c013804715ee1fda023caf30606120402a80a7008e2bdc2f885ef03d1011e1c280ff0676037c1608064804f2be4215844103360dd41608395072612b407885a302062bcc0a9805501fa1a4407985d0802325ac57d4001804a2b9c000863d15d50006074803b017e034c0128ae7098e129457b850f0a2a2d8402380a514ce021c00881650076029457c8aef15c6020c575812501f2033400082c10572065c1dd84050806139c0768423011a1c1401381068023013c00880cb01cd013e4a28195009e021c57b8af30606120405e8ae301f2037a066c0a515f2065400d804f041a03342578429086a100c16480de81f30e1448840e981a62bbc57b84610be217bc0748047052e2bea074c02515ce18f457540bf804a2b9c57780bf01c62bd40748989017d03a60428633008d038e021864f15e502fe57b8aef01a60f1c23085ef058501ae0c582f6808f01ac0608af1010a00ec0128ae7098e1294577850f0a2a2d8405280e315e60c0c07380470d6e2baa023caeb004a2b9c06980c115e2021c5778af900d6021426384a515ee1d7c02381f30575011e3188af300aa12045778043039202fc164810b15e6120402a81f502c607240748199067603e4023410b81fe04fc05b86f115c503a6046808915da051419b86d109f102fe5778395017e0db409f40e795de2bcc021830315f200ec57b819500020b042018405072a0e4c0a5844b020603c45838aeb051218c405f82b9027d038e0608af115ee1fda065caf70fed01ae0608af100d6032a06fc01b032a013c31340cb95ee1fda035c02515ce2bbc1568ae315d60214041800300d601fc01d84a516c22bcc18180cb018200945738aef15e22bdc57580850c6204fc2f782c281972ba402a80a5067607cc06540d19d320f02060c0850076009457384a50ce218f45754085804a2b9c577866f15de0094573805b15ca1bdc575405b95d22b8c0428aef004a2b9c2948aeb0d6e03a4069805b15e2021c156806b0106000c03f8031098e)) (q (ReplayFast.packedGroup 6 0x13720eace4b0cf5074e2df8232839b16fc71b41cb8b6a08ca0e1cd7d04ad06fe6be8624836f07e46a941a983f235520c5c60b091105fe3058d50827f0734210412f839a149a094c1ef084103fe57b80c70e1103c607880fe8183030457e412785f206a2086c23715d103b650981d4814f18ec578403380662bba049c12d025d002e639800b039a08ec6c381cd0a4e07e405386a901da1d7c33780ca8017361c0e6852703f208ec00582070d72043404940a78016029a090c55b065104366868ae915ca321408d868681db343408681fb0016361c10386b90316024a053c2070d72355431140a383de149a049cd551aa219f2047caed1ab6110c108401d8482007432a81b680ff0b1c1fb400b80163554295407d839a149c0fc800b1a8a354c295852f047607f202dcae5190a046c0ce4047808601f2022c27d019500de0bf816103a500ce3af867880030004571401383e2121c57481cb1676070a006cae903e6058c02d400195ee000457c800d03122baa006c6b715d5000600085eb15ed00065538af70bde17c444a8297000201145754001801a004c000804715e60f6405b86a715d200e457a8af70bde17c414b807f0d8e22542748481011e2b9c3378ae500aa2a9c0198013008e2bcc3538ae9011e2b9c57b807f0c622baa019c0ed09322bb40b182950096072c0fa8093033618a416a80a700660a1c01b80a3080903160778efd1e2e152c14840938072066c1608af480ff17bc2ac406b85f2066c0d4404795ee202a01cc593027d004e0098af310162bda019c20d078e01aa009c0130d322bda009c04700721b1c574824f1e5e003457b801303122baa009cae5098613341158e13190a07bc29381f9001608ec6aa852b0236343463986871aa219f4297897b0d8e2bc43538ea30952278451d86750252049c0908e7915f23bd41ef8f090066361c57386b9018a004c06d8aea80272bd4732801307720b2c57586dd0c2601cc2f38625083606fa023c6a7049e00e45748aa7016e2bdc4008911008e1b1c0c48aea808f011c06d8aea808f2be44bd86c715ca2bdc44a8a75056228ec33a8129024e048457a81ad15ce2bac2bc85ed02c626f457688df00960a54046833d012500e633a8129024e04844bd800d154e0bb450286a706822bdc44a804715f200e41ef807f15ea036c575403992f61b1c5788af7112a29d415883410d4e069c57c8aeb01b60fac1f88af507ea0ee40b38273007101fe57882cb02cd011e5788129024225ec16b8a15008e2bd457383b900fd093e2f58af680ff13c457c804515d5004e57a81ad0a522b9a006caf7001a2bd44418aa7034a17c414b83dd15d500364bd807f001a004c13981a5154e2bdc44a88010ab22bc436383b914ea0a6c5754243941e1142037c9f700dd0106020803f092106e6336862b0b7206e20a2ce650a2e0512107c6a90eb6083a10ccaed0d521dd410c409b8d5e1a2c197850c81270a940b1863115e21d7c5728ae900aa036c0c48af515f20ee40d682cb0072184c1a0809b0926029c04981ca837f119c0df423d9566197a11cc9cd09b5030e3ad80c2846f0154171423580620d82097c12f0c3d08be26584a704b506067148af3046614dc34085b480f73c242a4807a80e301cc038849b045d01c603c8071073102b60c08ae8810b02b404242338a6614d41978e34846335140fe4223839a17cc3568222845b07341ea42179aba35146c382168457200457b42278d72361a0e8c1d115f1088e36e86251b0d08867ae84cf1eb5037657882ff02cd014e06e842f00a5087e58382b313aa2bea10dc60d15f100b60168af084272bbc3ba84be842335a46bf41e194260782107c76f0eb108161b080e283ff0af42c841eb8d7e15620f4ca1505b906060af81d703010786023834103c22bc20dfce290b7e38d429985ff05e6166474285410816152474d846501de3c5479383d105c2094c34e83cb1e463c4477e83c11d2e06fc74041e58682116c502415d95f225d40ae84d882f317144a4817882d72bb43ba85c502d5078618981d483b30df41114187869a061a0eac341008e0c520e8c48f16fe125a0dfce1b037d071e31e869281ff351407f41c58cea101a004caad0ef228e400441b5836a1cd4119404f809e105a066c0cd15f9070e24385e4837f1a6c73641b98cd6178a0dbc66b084e035a0d9c7d509a906b657883b9007e13c20d4c45309021122060c297018103ce192861a819f182c6a28507039a175c36e8aeb0a1203cc12080d7000a033a0d1caf71015064e6a28489031707343564187858a0c6a03dcf1500f502a601d8631037100de054803683032ba40e88b2503a505f6577866f0bd6204440980ba81eb171455980f482ef08141928a0482df2bbc2fc868f019505b61af86bb1c52384c331416995ca17144a487750bd611c2033c06700ea08aa037c81110260aa2029c06f00a615ca066c97114fe03320b2caf108b600fc217415795f218f450a857e82ab010c0718ae682a73bcc743854100461b12012ce6d1d0e15042058549004a150a0a8c067075d030655380c1171612120a5ce6d004d05162898e988283089c46f413f80862b9a09ec29500aa0752099cae70292075c0b7411d897a12fc57481f300aa07d41ba818715cd045e55a8afa82231d8404b410d846e347c0fc862f19f233dc5a18d208217) (q (ReplayFast.packedGroup 6 0x1ae433186bd15f602ac7ae8ef3087e39e429d807b129217ac35487750b8a071410680f480f7098c2ce81d51d0a3a6c12f841d1d461192030c949004621fc14e8ae315da1aa43ba85c5076a2b9c0a38061129221fc06385eb1522045c5588aa101a60d1c2ac82ef124622ec31a820f0c420d2a011caf710163994042812b025a095c14e8e131c5204bc09b813b02d233e409f81a91a42047c352867d15c602945738af31b0e1ae433186d715e2002c29b82f315ea051c7798afb06860a247ae807b15f60a247ae8e65010a04ac0968257053a384c714812f026e04ec0b48cf9027e06a4690811f0d4a19f457180a515ce2bcc6c386b90cc61b5c005853705e62bd40a38ef30272326c1a1805700463cbc78481931d46095203dcae50062351409a8f091d460c847978025037e1672011cd0d1cca384c7148c73025e33e409f81a90d4a19f45718ae715e6361c35c86630dae2bc4005853705e62bd40a38ef3007e0ee422d80e305f20414053823506de09040818c830a7a357413182650b3a14447368d45028a3a1c011825904d6097c0d8807a814b202c7328ae3053a002c7098aed088604bc0428137027602940b48cf9027e06a40478d5b1a42047c3528d6508ba072c1798ae71e5e04ac096825715f638a433186d715c62bd457981471de638a457684431ab604ac09682571cca384c1448f5d1a8a361c751869f049219b42ce85111cda0514743802304d60f042a081e2823f343411640a5810a04dc09d816b15f625a45768443010a04ec6908139193604ac096825706862b8c14e8af115ea0ee4732800b1c2631cc097818502622b94642805b0d6235146c381a903fa353c14d86b9049219b40e58e1b005e0f4c17986af1cda3a1c0118541014a0f8c1f2843d0866006c0b2805d05122acc0e78f5d03ce047a0b5cae702d328540e34131853a2bc422d8ae3007e2bb40428af5077215ac1da8af305f2029c0814085810a2bda090cc73045a2b8c34f81b8810b0a740428ae70ebe18f45738a15101619bc248809b82620764085408595ee3994571829d0016384c0908d8718e604bc2e7805b0d6206a46a281fd0d72072c179809b15f6015c1448f5d10162bd4572803115e200fc7328e1315e638a422281470cc639e47798ea30dae3a142a0840b026a3cbc20e84651d3602141a98610826b1a5410241219016343457d812102fa33e479785cf1b0e0a247ae829d02d217ac57d86a9038a1dd4191813501e905a67328af115e611147098e29025e345435882110d72198c36b8ae315ea051c779800b0a6e0bcc7848343045a098c2ce8ea30049051e578803f07720b2c0d68b530d0503d60ba85c5156603d40bc8299048a051a090c5eb15c6026c57d829d15ea015c0068af3101504160c2843d08660594090400d95e2116c0c28969007e0ee424082f9024e0ca401581d7020a0b340d5857503a2278c4f682e7001a017a04dcafb15da110c2e78e6515ea2b8c14e8af10016384c639812f00ae0a247ae8d0d1a2a1ac40d4808f000a2b946428119023609743528d451b0e072c14d824905e619b470d802f07a6026c7368e87004615040b48f2f1016194c0a28ea30d4105a65768ab30d5225a41a18af115ea0ee40c2811f1476148c1858163035608ec2ca843b03e60594351411f95e22bcc3298127028a3a8c779826b0782097c03d400595da2acc0e286a912d22b8c01f8219076a25240b58575033e00143e78103068211ac40981d102ea05ec11e4035826200d4085410395ce17ac57183b90d521dd4081855f0376156c041860901b2047c0b4429d95ee200211dcaed0d5216f438a823a8537356c34f8d0d08310a660ba829881ef198407b81970aca013a0e3c75f0cde071a069c58712e2034a103c1250179078e12f820682af2be4573866f142a18f40ab81e2839f015c0b181ce853316140cb4297864206fa148c0310091098e6ae8262803b028c10881c30b9e2b9c67b817f003908d634a823485131adc0c442818386110c22e41c38d4a070a0c6c18d0c9909de05b84bc838735746b28281038503ae53f80ea84ab167401240738dc607d2017ce1b04b500b657a8af1059609dc017802d00e60952131c6a504c50a0e6428605190501ee077807a84b7073412d401d9aba3594576845d03860074140cd450d3d0096732802484ff3bcc36240698eea01a20ecc1d90ac509de57a82cb09d20e6a13ac0b70c9101960328af084cf39e421f8e811d363a5c36a420995ea398c21f8e6d041107d636b85fd03e9098e6b281be83b710c418a41bd9c3a38a42968e311cda07c4743854104be10fc74d41939b0e2ba457385cf03f61a940c981be82a32b9c22a813280eb01d40a8404d83b60134250412787b2049a04fc19701ee186a04ec09f013a06f20c3c18715e1063e57289490bd61dd40c7425d8d72361a12bc35d0a362bc42228af283df1af412b81ee84b71b5c0fa8257865e38c2129cae50116015414380b105f501fe578834d00fd093e5788603063103ce40980f30ab108ee276840909d504fe09f83fd1a1a08b20dfcd4515d619740df84431aba1a7a11bc4f309ea180a119c6b10b8e04a2115c2670a9d08460d48622841b11a409a805e840f03bc1b341f99aca1172094c12907fa343436d404f92de013a0cec0a3033907d6726859883e3393433d41ef9c9a) (ReplayFast.packedGroup 6 0x120c15c8409036501c6578869515ce010c57a83b90c7a1d7c17c828915fa2bb411a8a150cde01042498187005201c400bc96905122bf4573875f0c7a28543378493052a01540218af5090208a40e4832904e607b400b81990356055a038caf105f22bd41dc818715da00c414a823500aa1a54240822903920ca4139819503da0af42b880710b35033e573875f15ee033c35486bf0c921a62067caf1019a02e4573804315ea2bdc1448afd06ea0ee431e875f05f22bb4018819b057a285402081da80e32bb457a83b901fa06640b7808900e1033657b8ae70ebe2b942f586490d661ad42ac40c99d2e39e474040b995ee202c57940ab859a157410d40a595ca17ac073409d95da356c22181f8806b343410582651ae235cc01a85110e66095a04dcaf105960372031cae70332156c03140978902061414881610279024e01883b9051607fc0ca408199f232140948d451a9e361c1268296809b2b9c578846b00fe04cc01f804d04de070406a857280b700bc2ce814a80af0d4c36040239c4e2bcc3718022809b09bc0268198804b009407840359ae6024c6b840258caa033a011c6d7082a00ba002c005001b2bf435b80cc800b008c0028ae70cde05bc01a8af71001001657b8801012e399457a8ea3014a00942408005004606146a28d8704022bec1a185cf025e2b8c02b8af11c26051c0058205026a038c1dc8ef30aae2b946418f09044202dc02d85ab1a1a08540fd81051c3633e41168d5d013a073412d869f001a074c73c81ef1d0a15ac0404097814a0094002802315f6015c4008481030a08045718af1040a04d40d0855715ca02dc063881101ed00960128af680b7343404b402590022bdc57180a500b62bd40a38e130046361c0978d45036e17e40128afb02fa07ec0fe86b9044639940178e1b039a002c0e581ef1e5e3a8c0c485a51eba1674736815280b7384c011800515f600940be82231c36361c0978d45036e17e40fd81fd0d720734571800b039607bc6868cf90bd6029479785cf034616740c48949018e21fc7ae82ef0646091c6ae82830c020484329843f15e211140ea8e6f1d0e3a6c29e8ea30a7211941c78e79054222bc1044025814a008c571800b1c263cbc639812f1a8a06dc6c38afb0686173c2fc805b0d623a8c0fe8d4f03121ae47ae81cb1a1a0464784802518e62b8c01185f915f62bc40528d0d0232002c7098d87025e35140db85cf00b61ac40fe86b9039606247ae8ea31cf211147978057101610fc0648e290cc61af429d809b028e098c779859d081607541994025864206fc57a8e65028e0bcc0178ef3004a202c2ce400595ee00145788800800b008c57680ab15ee17e457187750bd6157c57d81c501a62bd40028567031e0a3c05c860881a72bdc0648afa81572bb457180a515ca2bdc0078afb038a02ac10281a50ab102ae01180ab1d46029457b8afb01a62bdc57d80c915d9034e4008d5b0b9e31cc571812f00b61ac45728af51a8a353c6b2800b15da110c04e81811cca0bcc7978e2915ee046c6428445068617e470981470cc61b5c0c48f5d05363bcc328859d1e120092064c1c507061562055c0a51091025e2fc8223012e1d7c10940a595e62bdc405409d835208c411340979b0e31cc0978d150d622b8c10b82630cd616e42f1841880f711bc06f400f8306003a030c7611422025a011c02315ed00d6573875f0c7a2854337814f0069008e030814d027601ec57d8085004617ac063887f00120bbc02f87710c020bd447688f107ce18840884085946a282c11c407b80c204ec09b807b02d22b9a03dcae3053a2bc401f8afb15ca018409b813b0046015c0b4807b08b606140428aed052a202c579813505f2120405880110b66094c04e829280f72b8c14e800b1c26361c639812f00b6321411981a900c204e464d813b026e05a467c817f0cfa1ae40e5811f15f63484095812d04ae008c02b8f2f014a2bec011807a814b098c70d81cd03de202c579859d03aa39e421f82891d0a14ec7ae8e9b01363d740a38ea304fd02165788ae5038a02140e28569100e0e0c0cb408595e604d40d2855880f707141c1855880c30a7403d80611cc6008c571829d15e2002c7098c73025e015c2e7808500b61ac46c38afb014a2bec01181c507061562052c2110d72072c179880b15e638a422286630dae10fc055853d1eba026a03dc07b1015026e7318e1318e604bc2e78ae300b61ac410886b91c52198c5788af3088a1b5c5768e791d0a2b9414a8d0d0232098c2ce8e6d04ce026c797845b030a04d417c84810022117c129409b9d460822042c023018e2bec17785eb00be18044a4887f018e0a8414682610ab100d601a849080c3068c0118a9115c60a74578800b1c2631cc0978af31c52111429b807b0b9e051c7798085053a018403d408595ca321402d811b0d623a8c6a28d87035207f46a786b90cc61af404d80311cf204d421f853b1e5e102c57d896901563d7420e84651d363a140ea859d010a110c1c181eb0cba33e40c540859aba098c6b2824d0cba021467c409b95da0e0c57d81c50ab1021606480d680f72b9c337809b00b1018601180c70bd60184302805f05dd018614e8af315c601842e785eb00ae008c57d800d02fa33e4797814715e22bcc2228ae3001638a429b8e131b0e04bc6868d150d6206a411686a50cfa)))) (q (q (ReplayFast.packedGroup 6 0x1767438e9c80b73a1429f40599eba1482027cf5d079d00de192809e804701cc01140358d62343468a402998e605fa013c19d0d61005e1c18558802b07cc03440138ebe1922002c00515ee2002006c5eb016e16ca002c0151aba2bdc0028f2f1c262bc403e8ea31a1a003433786750cee2b9c67c81fb0b9e18bc0d4862300261114014843f08e638a429b8017018e0a3a00bcae5190a046c36d8afb1e12070c1a182890cc63d7435e8c7301e200dc70d859d1cc638c40f881471de635140138d87002d00a60098005001a19bc57385cf15ee3cbc7518af51cca051c7798afb1e120d0c1448f5d0b4a013a00bc0351cdd004e57b8af3101500360028af710162bcc00a8811102619840068ae50bd6004c00b806110fe14e40638379050a18d44918afb0052002454888bb028e13640ad84bc80533c241448f5d190638a47098af100fa2bcc22285371cc60bcc21f8af70b9e028c6868d15046606a43118f2f1d46361c0be86b919f2198c36d86d704c614f42ce8e6d1d0e3a6c23283bf045603241e04017801a2b9457b80051022204c3308013002a17ac641880b1d462bd47328afb1e120d0c1448f5d15e6051c7798e291c262bc403e84450a6e0bcc2e780a31a1a345411981a90c463cbc25e875f19f21b6c0e186630dae009c736859d0325004e0068ae515ee17ac408881315ce02f2006c00515ee202c579881110261984353801515da3cbc751805915f60a247ae800d0bd6005c6398af51cc610fc01b400d800a00545768af710162bcc02c8afb12d22bc401f82951022204c33086a70d9600a4004800d15ea21fc03082850a7218d432b85511246058c2088013055a28140f481e5141603b405f82cd07fe030c2a2402995ee0054576800510162bcc02c8afb05123d7440888130cc21a9c7978ea3002e2bd4731843f18e600da006caf1007e00341dc80290226020c0fb827701c900de7148e1315e201f457984450a6e0bcc73c853b0b9e343464280a31a2a1ac47848afb0236046400e86630dae3a1474d8465077e08ac1e08e971d0239b42ce82631b0d005e14a800d15e200a42d98083002d00a6578803f0772061c0188afb12d2003c02a82950ab600dc014819503c2184c15b8a0502be004a02cc00515ee20444098661002a2b9c02c875f0c7a28540a78afb12d207a402d85eb0bde244434c89130216195c2b189bd13760ec42dd814080b72bdc5738811102602f2020c17309fe1e0c101810a805300c42824015802a173c002804115ee2bec0148af51cca0d0c784866f0d5203ac7ae8f2f1d461a9c40581ad1de6013e5788af3088a384c03e8e290a6e0bcc67c862f03f606a4686822d0d4a19f46a2832103260a0402d404195f6071457880150d522bdc2ac8699070605c43658af5055a18241918ae4802f07dc13b401595ee2b9c354875f15f6071434c8648800b2bec57880b905f22bdc00b8185007e116c002801515da0714027804115ea0e0c2ac404f93f62bdc05c8017002a2bb40e28005009e2bc43548277007e061417c83b9030e120c02e81f30219013e57a83830ab101063af827d15e20ee40fb80830b1900a61c182ee802b02e4002805515ee0a2457e8af1002e116c01f818509020a5400a85150a1e00a457a8a91008627ec02f827d17120e04320839f009e00ec01586990081017e57b828915fa02e400b8005002a1454287802915ea2bc434a805f15e203fc114809315e9017e0218af715e2116c01f818505f21204050805f016e012c031880b0021017e57b84bd0d661ad42ac404195ee0a5402a8af10d2a116c01f818505f2120423980110ab60a1c1298089021209c44f580ab081d00ae063855880530a5402a8af10d2a00fc17c8481077200ac0c3806501260af41a8834f02c2025c14985f501060ea40574015802e001457b828915fa02e4578845b007e061417c8481026a0694058803115ea21fc02182ef002a068c07f8539002209f4014401595ee00141448afd002e2bc405c8135011602c4025829500aa2bc422d818505f2120400a8377002100a62a885b6800b2bdc57289fb019a2bdc1448afd01722bc400b8ae513f600242f5894912d2116c01f8185000a1454287805f03e61dd43b880ad00e209f43af8b890ec20e041cf81af00520774578845b007e0be41dc8147005601941ad82cd069e08dc301808309c608fc1d480d9043e019c0e8816313c60b9a014caf5152221fc06383470ab2103c4918417059a0ffc174815c800b2bdc1448afd01722bc400b8ae513f600242f5894908b600fc0c28005024e029402f802903e61dc40d780ad019609f45c4876107020e7c0ef803b00822bc407183e3030a049c17c896908b600fc57b83b90056019403d835b059a0d5411b8083010a03642a2806700ea01dc0c881630ade08bc20b81a102ea0fa2020caf5152221fc06383471022204c4f58041081d032e4fd8af715ca032c35986b50ab1033657686a9064501c657b8ae513f6032c35986b50ab1010616680f880532bdc57285eb0ebe192435986b50ab1005e57880b905f2120457b8ae70ebe18f40218af50772033402a80cf00e22acc50a866f0082124c0c3802901a606ac11d8295002e10b4074835a802f1a54573804315ea0a2457e8235002d034e573875f142a18f4337814f12d21afc55986a900aa12042ba866f0c92) (ReplayFast.packedGroup 5 0x44c010801f003200cc3538811102615641778037034e00ec05f827d04f209ec00b815906120f141ef8195057e0404127402595da2bdc0008ae715f600ca00ecaf715e6202a00acc8501462b9408d8af71e5e000421f80051dea2be400a8afb01b6007473c8ea30d762bc470981470016111402b8e630836202c714853705e6361c29d840b004a361c0028af9028e398c578800b088a2bdc4058e290a6e0bcc73c800101b6173c64280a315ca046c7978ef5006a00cc0d48cf9049a00a46a283210cfa0a5c140859d0dc607d401640259e12152402c824b009e0f44793867308ca16b436b86630d7208446398026803b2bcc405401783e6120a00acaf715ce19bc00a89111022204c05d40159d46005400b8e7915ca2b9c57b8afb10022bc4222800b1c26000406d8055190a33dc094866f0ebe046c797843f10fe001477a8af9101620444098e290cc214dc13b80331aba31cc126801d1a1a198c35e853b0816010404682fd022a106c784854900b2092c02783d11e4e19cc23285ad03aa00942ce40419c5239e4709843f054223cc1c6860f01e2386c2ce8e3103e216b4232806100b2092c02783d11e4e3c243394033902620441c183e0802f2bec5738af700022bb40878016802b2bdc579880a800300045738af515ee001457c8015028e2002018cafd0d6e02d2016ce6d008100565798af71015000600a8af715f61adc0928033112a17bc00080c0802b1d7c57a8af7000a2be457e84e900620f6402d85eb00be2bc41dc845301c2026c031806505f219bc01683ab06e60dc4139806b0ade058412884b30029019657b8af31015018e1da8aec80bf2bdc02d89490bd6118444b88930132200a02dcafd000a2be401883d915ea13a43af8ae500b601541368af10772114c165867101c21a5417c80a7005a0eac143837306e209cc041806b012202541c884b300f201b403286a901f50106784804080bb0fbc77e805f0bb60f4402780630495016e57b8af31015010602d8e8108160174033403195ee19bc01885eb1026204405d403195ee001457c8af515fa13a43af8ae510022bc41dc82cb0062020c0898391101601b4579805500ca1acc35a855880632bd457b8afb10022b9457e800515f201c4576803110162bcc0a3807300d20102032c66f04ea019417b407395ee1a9c400800515f2051c57883b909d20eac020c34115ee1d7c40988110cc220043378649090617bc34c81770bce18c451c84910082124a038caf715f61aa408788110d32081a034caf105960f7c3538166804f04a42e3802680cf152423285d280cb07cc241406385c23c242a6406181de152a02fc0ef1e2d)) (q (ReplayFast.packedGroup 4 0x7740ac801707860c2413480030091003e578880080172bdc400400995ee202a003c001087e2bdc43f80051dea2be4797800f1002031c5788e1300163a8c0d1853915e638a4639821d0d4e2044409855905de111429b812f0cc2069c57d8225000e2bdc000800f129217ac40888130cc2031c177855915f61594192800910fe14e44948923076a16ac2bd857904861dc41f483e7031a1a340b182f511d202344dc81b4800f2b9c67c85cf08d600fc0a3803d008a04fc6a2807f062a398c2e480bf035207f415f82f3007605241fa80f30246014c78e8d5d1a1a361c00d822d0d72098c641816d0b3a00bc003825902420c1c736851701a206f434486e50189003e57b8001000a2be45728015003e008400e8055001e012c044829504a602dc05981070d7609c43538af11022204c10e8661017a2b9c235803f062a0c5c15f832d032a1b240b0814304fa0472007cea315ca007400a8241190a028c08d8af71e5e000421f80051dea2be45768d5b0d5200942e78afb01b620045788e13028e002c2228e63001e02dc6c38473002600d47148cf9010206a429b824d005235142ce8e1b011e0bcc34f809d1cda073433680230d12194c0de84650a2e0172007c02515ee0004572801d15f62004578803f000a2be4235800f15da0e0c20f86a9002a) (q (ReplayFast.packedGroup 3 0x2bc4026821d06b2147c3598247008a0c8c4fb803f06a20d3c0f9839f01522bb424c81af0a8e09a41fa8163046e08fc04382b280072b94003800115ee001457c8afb0062000c14a800915ee202a004caf3008e010c02a815115ce1154028880115e20be401f804d00fe044c044800d04a604242ae840f04e1000e57b800f000e001457c8af700022bec576803315ce06141c18003016e1aa4408881313f6156401b86cb0151000e572800515f2001c57b800115f62bb40198ae708aa0614099800915e60be4240800b00220a1c01883d902aa145401f81af00ae0e0c3548811102627ec2ac8037034e00ec054864504fa) (ReplayFast.packedGroup 1 0x2bac5718ae915de2bdc000800700de001457c80070002068c579804315ce115457b8003129221fc35380470bd60f6401c8801068e00ac4fd850f0a2a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080000800800000040001000000000000040044000000410000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080000800800000040001000000000000040044000000410000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080000800800000040001000000000000040044000000410000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 58, 86, 90, 102, 156, 174, 203, 215, 235, 250] 0x400080000800800000040001000000000000040044000000410000000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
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
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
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
    exact (j5.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 101 ≠ false
    have hv : Q7.OrbitH7.ext p d 101 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
