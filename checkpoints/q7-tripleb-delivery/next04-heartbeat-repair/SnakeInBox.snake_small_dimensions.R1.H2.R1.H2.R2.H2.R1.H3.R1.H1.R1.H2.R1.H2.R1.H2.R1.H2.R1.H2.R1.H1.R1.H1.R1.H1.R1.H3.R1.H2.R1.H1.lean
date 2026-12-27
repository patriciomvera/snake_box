import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x123896)) (leaf 0x16224446889)) (.fork (.fork (leaf 0xca15424845) (leaf 0x13b66f4dc)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1328b4)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xd219431845) (leaf 0x17a6ed2a4)) (leaf 0x19222424809)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0xeb5cf252)) (leaf 0x17e27c4781f)) (.fork (.fork (leaf 0xe615429813) (leaf 0x1488e0)) (leaf 0x1e634c59873))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x139842)) (leaf 0x2023045f8b1)) (.fork (leaf 0xf21d439865) (leaf 0xb4561234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0xe05b924c)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x146685508)) (leaf 0x1d239c718c7))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x13583a)) (leaf 0x1762cc5589b)) (.fork (leaf 0xf21a432849) (leaf 0xba16c2a853)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0xfb5ef3dc)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1656c3298)) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x13065927a)) (leaf 0x1e2344668c9)) (.fork (leaf 0x15224444809) (leaf 0xc4d82302))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 10 1 (by decide))⟩,(up h 72 [70, 68, 88] (by decide))⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 39 6 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(inc h 16 7 (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 121 [105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 13 6 (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 42 7 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(prev h 21 4 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 51 6 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 36 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xdb5af24a)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x14167b4f4)) (leaf 0x1fa3746a8cd))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x10d613424)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x1568fc)) (leaf 0x13e26c0f81b)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x12c8a8)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x15e6b5294)) (leaf 0x1ee3cc738d7))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x13b8c6)) (leaf 0x1b232462889)) (.fork (leaf 0x1ee1dc39837) (leaf 0xbd5732e4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1288a0)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x14ce92522)) (leaf 0x114a27))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x11862926c)) (leaf 0x17a2ec5689d)) (.fork (leaf 0xfa1b43584d) (leaf 0x17e2ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x101dfc260)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x16f6d729e)) (leaf 0x73066))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x136e6627e)) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x19a2b44888d) (leaf 0x121812))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 12 3 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(prev h 41 4 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(prev h 26 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(inc h 49 6 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 44 6 (by decide))⟩,(conC h 9 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 29 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(inc h 23 3 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 54 5 (by decide))⟩,(filled h 50 (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 38 4 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x124898)) (leaf 0x1aa2744a893)) (.fork (.fork (leaf 0x102145) (leaf 0x13e675282)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x10ae0e264)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0xda19422825) (leaf 0x1816fb2a8)) (leaf 0xea1541a815)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x12b826)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x15a6ad292)) (leaf 0x1f23d4798d5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x13a8c4)) (leaf 0x1aa334648c5)) (.fork (leaf 0xfa1d432835) (leaf 0xb8569236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0xe2dbe37a)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x14968b514)) (leaf 0x3b8740e71c431853066))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x11562326a)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x1da3345688d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xfedf63ea)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1696cb594)) (leaf 0x5702e))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x133e6027c)) (leaf 0x1ae35469893)) (.fork (leaf 0x19623c45883) (leaf 0xc8589310))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 74 [73, 78, 106] (by decide))⟩,⟨⟨(bitC h 33 0 0 (by decide)),(inc h 40 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 25 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [10, 26, 42, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 48 5 (by decide))⟩,(up h 122 [121, 124, 106] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(prev h 14 4 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 43 6 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 28 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(prev h 22 4 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 52 7 (by decide))⟩,(filled h 22 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 37 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0xdd5b3364)) (leaf 0x111197)) (.fork (.fork (leaf 0xa212422809) (leaf 0x144681286)) (leaf 0x1be35c4f85f))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x110619268)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x2b3)) (leaf 0x7a0ec1a833)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xf75e725a)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x161ebc296)) (leaf 0x112a23))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x12be50278)) (leaf 0x19a32c4684d)) (.fork (leaf 0x104a07) (leaf 0xc157b2f4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xe7dc8250)) (leaf 0x17e2844f81f)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x150e9a28c)) (leaf 0x1f63d479873))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x11c63126e)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1021c436851) (leaf 0x1ee3cc738e3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x131832)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xe619431823) (leaf 0x151872)) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (.fork (leaf 0xa611c21803) (leaf 0x140850)) (leaf 0x1ea35462895)) (.fork (leaf 0x11018f) (leaf 0x122894))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(prev h 12 7 (by decide))⟩,(bitC h 10 1 2 (by decide))⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 42 3 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(inc h 27 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(start h 1 (by decide))⟩,(cycle h [25, 26, 29, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 20 3 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 50 6 (by decide))⟩,(conC h 8 (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 35 3 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 4 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 15 7 (by decide))⟩,(up h 79 [80, 95, 15] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 45 7 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 30 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 56 0 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 41, 1] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 106 [98, 122, 74] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0xd5da4246)) (leaf 0x1a22c448889)) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1418d2)) (leaf 0x3d86f0d81ae34863056))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x109e0c264)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x17def42a6)) (leaf 0xbe13c0f80f)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0xed5d3254)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x157ea8290)) (leaf 0x3e87b0f41e634859072))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x12263d272)) (leaf 0x1c631c61883)) (.fork (leaf 0xea1cc32835) (leaf 0xb6565234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x12781e)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x148689510)) (leaf 0x1ce38c53867))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x11462126a)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1d21a432829) (leaf 0x2023e440879)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xfcdf225c)) (leaf 0x1101a7)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x14d8ea)) (leaf 0x87))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x13e8cc)) (leaf 0x1e234466851)) (.fork (leaf 0x1922a444809) (leaf 0xc6d8623e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 10 6 (by decide))⟩,(up h 72 [68, 88, 104] (by decide))⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(pinD h 40 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(inc h 25 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [7, 15, 39, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(inc h 17 4 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(inc h 47 7 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(inc h 32 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 1 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 43 4 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 28 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 21 7 (by decide))⟩,(bitC h 18 1 1 (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 52 1 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩,⟨⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 6 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0xdc5b1360)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0x107147) (leaf 0x14267d4f8)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x10e615428)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1578fe)) (leaf 0x7e0dc17827)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xf55e3258)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x14b866)) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x129e4c276)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1021e434859) (leaf 0xbf57723a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xe6dc6250)) (leaf 0x1be2844f89b)) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1468dc)) (leaf 0x2023c4688b1))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x11a62d26e)) (leaf 0x17a2b44e83d)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1ee39c6b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x102dfe3fa)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xd619431843) (leaf 0x1508f0)) (leaf 0x610a212422843084))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x137e6827e)) (leaf 0x1ea3646a895)) (.fork (leaf 0x13e2444788b) (leaf 0xce595242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(prev h 12 5 (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(bitC h 34 0 3 (by decide)),(prev h 41 6 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 26 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [19, 23, 27, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 19 6 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 34 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 15 5 (by decide))⟩,(up h 79 [80, 77, 111] (by decide))⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 120 [128, 104, 88] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 30 3 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(prev h 23 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 55 1 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 38 6 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0xd95ab248)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0xce13c24847) (leaf 0x142854)) (leaf 0x1f23646b859))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x10c611266)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x184f022aa)) (leaf 0x7a0ec0e81b)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0xf15db256)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x14a8e4)) (leaf 0x1f23dc798e7))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x125e44274)) (leaf 0x1ce35c63847)) (.fork (leaf 0xf21dc39837) (leaf 0xba56d236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0xe3dc037e)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x14be9028a)) (leaf 0x1d239c54869))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x116e2626c)) (leaf 0x1822f45d8b5)) (.fork (leaf 0xe21b43584d) (leaf 0x1be35c4f897)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xffdf83ee)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x16c6d129c)) (leaf 0x6704e))) (.fork (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x134e6227c)) (leaf 0x1e635c698c3)) (.fork (leaf 0x19a2744688b) (leaf 0xca58d240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(inc h 11 6 (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(inc h 26 3 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [13, 14, 29, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 18 5 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 123 [124, 121, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 33 5 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 2 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(prev h 14 6 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 44 4 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 29 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(prev h 22 6 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 53 6 (by decide))⟩,(filled h 38 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 95] (by decide)),(inc h 37 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0xdf5b724c)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0xba14426845) (leaf 0x145683504)) (leaf 0x3c43c8750e41c630851062))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x11161b268)) (leaf 0x1f62f45d89b)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x2bb)) (leaf 0x20230440841)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0xf95eb25a)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x14c868)) (leaf 0x110a1f))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x12de54278)) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xc357f23c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0xe95cb252)) (leaf 0x1be27c4d81f)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x15369f28e)) (leaf 0x1f63cc71873))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x11e635270)) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xb255d2b8)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x105e04406)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1776e72a2)) (leaf 0x18620c21803))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x13a66d4d8)) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x14224447889) (leaf 0xd1d9c336))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 13 4 (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 42 5 (by decide))⟩,(low h 113 [114, 117, 121, 97, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(inc h 27 6 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(start h 5 (by decide))⟩,(cycle h [32, 64, 96, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(inc h 20 7 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 51 0 (by decide))⟩,(conC h 7 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 35 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 5 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(inc h 16 3 (by decide))⟩,(up h 79 [77, 111, 15] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 46 5 (by decide))⟩,(up h 121 [125, 113, 57] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(inc h 31 4 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(prev h 24 4 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 39 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0xd4da2246)) (leaf 0x16228448889)) (.fork (.fork (leaf 0x18a19426845) (leaf 0x13be704de)) (leaf 0x3d86f0d81ae3484b056))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x10960b264)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xea19431845) (leaf 0x153876)) (leaf 0x13a2340e80d)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x12a8a4)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x156ea6290)) (leaf 0x3e87a0f31c434859072))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x12163b272)) (leaf 0x19631461883)) (.fork (leaf 0xfa1d439865) (leaf 0xb5563234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0xe0dba24c)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1448d8)) (leaf 0x1ce38c638a7))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x113e2026a)) (leaf 0x1f62ec5989b)) (.fork (leaf 0x1d21e434865) (leaf 0xda1ac32863)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0xfbdf03de)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x165ec4298)) (leaf 0x85))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x13165b27a)) (leaf 0x1c234466851)) (.fork (leaf 0x15226444809) (leaf 0x11f88e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 10 4 (by decide))⟩,(up h 72 [68, 80, 88] (by decide))⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 39 7 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(inc h 25 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 47 5 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 32 3 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 13 7 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 28 4 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(prev h 21 5 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 51 7 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 36 7 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 6 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xdbdb035e)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0x104147) (leaf 0x141e7c4f6)) (leaf 0x1ba3546685d))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x10de14426)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x188f0a2ac)) (leaf 0x14227c1081f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xf45e1258)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x15eeb6294)) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x128e4a276)) (leaf 0x1b234464889)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11d80a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xe65c5250)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xc214427849) (leaf 0x14d693524)) (leaf 0x2023c4778d1))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x13783e)) (leaf 0x17a2ec5683d)) (.fork (leaf 0xde1ac3384f) (leaf 0x1f63cc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1025fd3f8)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xce19431843) (leaf 0x1706d929e)) (leaf 0x79072))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x13766727e)) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x15a2744680d) (leaf 0xcd593242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 12 4 (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(bitC h 34 0 1 (by decide)),(prev h 41 5 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(prev h 26 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 19 4 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 49 7 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 34 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 15 4 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 44 7 (by decide))⟩,(up h 120 [119, 128, 104] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(prev h 23 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 54 7 (by decide))⟩,(filled h 56 (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(inc h 38 5 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0xd85a9248)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0x10c145) (leaf 0x13f677282)) (leaf 0x1c23646b859))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x133836)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x15587a)) (leaf 0x13e25c0f817)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xf05d9256)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x15b6af292)) (leaf 0x1ea3cc6a8b5))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x125643274)) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ea1d432855) (leaf 0xb956b236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0xe35bf37c)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x149e8c516)) (leaf 0x1f23a473869))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x13683c)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1ba3544e895)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0xff5f73ec)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x14e8ec)) (leaf 0x5d03a))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x13466127c)) (leaf 0x1e6354698c3)) (.fork (leaf 0x15a2444688b) (leaf 0x120890))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 11 4 (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(bitC h 33 0 5 (by decide)),(inc h 40 7 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 18 3 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 48 7 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 33 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 2 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(prev h 14 5 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 43 7 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(prev h 22 5 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 53 1 (by decide))⟩,(filled h 28 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 37 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x12689c)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0xd214424809) (leaf 0x144e82502)) (leaf 0x1e639c718c3))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x110e1a268)) (leaf 0x1f62fc5e8bb)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x2b7)) (leaf 0xee1cc1b833)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0xf85e925a)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1626bd296)) (leaf 0x1fa3ec798bb))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x12ce52278)) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1021f42e83d) (leaf 0x11e88c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x129822)) (leaf 0x13e26c4b81f)) (.fork (.fork (leaf 0x106151) (leaf 0x1478de)) (leaf 0x1f63dc79873))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1388c0)) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xb155b2b4)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x105603262)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x176ee62a2)) (leaf 0x12620c09803))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x139e6c280)) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x11318f) (leaf 0xd159b244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 42 4 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(inc h 27 5 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(start h 3 (by decide))⟩,(cycle h [25, 27, 57, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(inc h 20 5 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 50 7 (by decide))⟩,(up h 125 [126, 121, 93] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 35 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 79 [77, 75, 15] (by decide))⟩,⟨⟨(bitC h 39 0 2 (by decide)),(pinD h 46 1 (by decide))⟩,(up h 121 [123, 125, 57] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 24 3 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 39 3 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 9 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0xd65a5348)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x13de74282)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x10a60d264)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xda1a432825) (leaf 0x154878)) (leaf 0xba1540e815)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0xee5d53a8)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x101153) (leaf 0x1498e2)) (leaf 0x3e87b0f41e638869072))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x12363f272)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xea1cc2a835) (leaf 0x11b806))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0xe25bd24e)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x148e8a512)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x114e2226a)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x2023fc4087f)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xfe5f525e)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x168eca29a)) (leaf 0x4f01e))) (.fork (.fork (.fork (leaf 0x10b13d) (leaf 0x13365f27c)) (leaf 0x1ae354698c3)) (.fork (leaf 0x13623445883) (leaf 0xc758730c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 10 7 (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(inc h 40 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(inc h 25 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [10, 14, 42, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(prev h 17 6 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(bitC h 40 0 0 (by decide)),(pinD h 48 1 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 32 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(inc h 14 3 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(prev h 43 5 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 28 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 22 3 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 52 6 (by decide))⟩,(filled h 14 (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 5 (by decide)),(inc h 37 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0xdcdb2362)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0xa212423809) (leaf 0x142e7e4fa)) (leaf 0x1c237c6b89f))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1348b8)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x18c7112ae)) (leaf 0x7e0ec1782b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x12d82a)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x160eba296)) (leaf 0x1ee39c6b877))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x13c848)) (leaf 0x10f1cb)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xc05792f0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xe75c7250)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x14fe9828c)) (leaf 0x1ee3d4798b3))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x11b62f26e)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1ea3cc6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1035ff3fc)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x1736df2a0)) (leaf 0x640a813024043084))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x13866927e)) (leaf 0x1b23544a855)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0xcf597242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(prev h 12 6 (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 41 7 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [21, 23, 29, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 50 4 (by decide))⟩,(up h 123 [115, 107, 59] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(pinD h 35 0 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 4 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 15 6 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 45 5 (by decide))⟩,(up h 121 [122, 123, 89] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 30 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(prev h 23 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 55 6 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 38 7 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 8 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x12581a)) (leaf 0x1aa2744a815)) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x140e7a284)) (leaf 0x1c23746a8cd))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x10ce12422)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x185703604)) (leaf 0x13a26c0e81b)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xf25dd256)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x15deb4294)) (leaf 0x1fe3dc798e7))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x126e46274)) (leaf 0x1a232463889)) (.fork (leaf 0xfe1dc39837) (leaf 0xbc5712e0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0xe45c1380)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x14c691520)) (leaf 0x1fa3b4668ad))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x11762744c)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xda1ac3284d) (leaf 0x17e2ec4f89b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x130830)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x14f86e)) (leaf 0x6d05a))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x13f8ce)) (leaf 0x1e635c69853)) (.fork (leaf 0x15a2744888d) (leaf 0xcb58f240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 74 [78, 106, 10] (by decide))⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 41 3 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(prev h 26 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 60 7 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 18 7 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 49 5 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 33 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(prev h 14 7 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 44 5 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(prev h 29 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 54 0 (by decide))⟩,(filled h 44 (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0xdfdb824c)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0xa21342280d) (leaf 0x145e84506)) (leaf 0x10f1e3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x111e1c268)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x2bf)) (leaf 0xea1942a845)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0xfadee25c)) (leaf 0x1171a5)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x164ec2298)) (leaf 0x2023fc7d8bf))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x12f65727a)) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x112a23) (leaf 0xc3d802fe))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xea5cd252)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1546a128e)) (leaf 0x1f63cc59873))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x11f637270)) (leaf 0x1141bf)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xb355f2bc)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x106e06262)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x152874)) (leaf 0x1322240c809))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x13ae6e4da)) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1a224447889) (leaf 0xd2d9e33a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 13 5 (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 42 6 (by decide))⟩,(bitC h 48 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 27 7 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(start h 7 (by decide))⟩,(cycle h [34, 42, 50, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(inc h 21 3 (by decide))⟩,(bitC h 17 1 5 (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 51 5 (by decide))⟩,(up h 127 [128, 125, 95] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 36 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(conC h 8 (by decide)),(prev h 5 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 16 5 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 46 7 (by decide))⟩,(up h 121 [125, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(inc h 31 6 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(inc h 24 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 39 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0xd45a1246)) (leaf 0x1a224446889)) (.fork (.fork (leaf 0xca15426845) (leaf 0x13be70280)) (leaf 0x3d86c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x108e0a264)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xd219431825) (leaf 0x17aeee2a4)) (leaf 0xba1340e80d)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x12a824)) (leaf 0x1be2fc4f81f)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1566a5290)) (leaf 0x3e87b0f31c434859072))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1398c2)) (leaf 0x2023045f8a1)) (.fork (leaf 0xf21d439855) (leaf 0xb4d62234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0xe05b9370)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x144858)) (leaf 0x1d239c638a7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x11361f26a)) (leaf 0x1762cc5583b)) (.fork (leaf 0xf21a432829) (leaf 0x20238440861)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0xfbdf025c)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1656c3584)) (leaf 0x5))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x130e5a27a)) (leaf 0x1a233464851)) (.fork (leaf 0x19224444809) (leaf 0x11f80e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 10 3 (by decide))⟩,(up h 72 [70, 68, 104] (by decide))⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 39 7 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(inc h 25 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 47 4 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(prev h 13 6 (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 28 3 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(inc h 21 5 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 51 6 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 36 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 6 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xdbdb024a)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0x101147) (leaf 0x141e7c284)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x10de14266)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x1887092ac)) (leaf 0x1422741081d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xf3de0258)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x15e6b5568)) (leaf 0x1ee3cc738b7))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x128649276)) (leaf 0x1d232462889)) (.fork (leaf 0xfe1dc33837) (leaf 0xbdd742e6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0xe5dc4250)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x14d69328a)) (leaf 0x2023c4778e9))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x118e2a26c)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xe21bc3382f) (leaf 0x1ee3cc5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1025fd260)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x16fed829e)) (leaf 0x7506a))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x136e664ca)) (leaf 0x1ba3646a855)) (.fork (leaf 0x19a2b44e88d) (leaf 0x121892))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 12 4 (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 41 5 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 26 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 19 3 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 49 6 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 34 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(inc h 15 3 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 44 7 (by decide))⟩,(up h 120 [119, 116, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(inc h 29 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(inc h 23 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 54 6 (by decide))⟩,(filled h 52 (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(prev h 38 4 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0xd7da8248)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0x103145) (leaf 0x13ee76282)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x10ae0e41a)) (leaf 0x1e62dc59833)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x181efc2a8)) (leaf 0x7e0dc0f817)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x12b8a6)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x15aeae292)) (leaf 0x1fa3d4798d5))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x124e42274)) (leaf 0x1aa33462845)) (.fork (leaf 0xea1942a835) (leaf 0xb8d6a236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0xe35bf24e)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x149e8c288)) (leaf 0x1e23a473869))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x115623444)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x17a2d44e895)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xff5f725e)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x14e86c)) (leaf 0x5b036))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x133e604be)) (leaf 0x1ae35469853)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x120810))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 11 3 (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(bitC h 33 0 1 (by decide)),(inc h 40 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(prev h 25 7 (by decide))⟩,(up h 89 [91, 121, 25] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [11, 15, 27, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 48 6 (by decide))⟩,(up h 122 [121, 126, 106] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 33 3 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 2 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 14 5 (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 43 7 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(prev h 28 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 22 5 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 53 0 (by decide))⟩,(filled h 26 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 37 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x12681c)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0xb212422809) (leaf 0x144e82286)) (leaf 0x3846f0dc1b034050060))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x110619430)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x2b5)) (leaf 0xea1cc1a833)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0xf7de825a)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x161ebc576)) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x12c651278)) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1021f43685d) (leaf 0x11e80c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xe7dc838e)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x14785e)) (leaf 0x1f63dc798e3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x138840)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1021c434851) (leaf 0xb0d5a2b2)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1318b2)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1518f2)) (leaf 0x11620c05803))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0x1408d0)) (leaf 0x1ea3544a855)) (.fork (leaf 0x11218f) (leaf 0xd0d9a244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 42 4 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(prev h 27 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(start h 2 (by decide))⟩,(cycle h [25, 26, 57, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(inc h 20 4 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 50 6 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 35 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(prev h 15 7 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 121 [123, 125, 113] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 56 1 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 9 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0xd5da4346)) (leaf 0x340580a012223846010)) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x13d673282)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x109e0c416)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xda1a432845) (leaf 0x17e6f52a6)) (leaf 0x7a0d40e815)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0xeddd4254)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0x149862)) (leaf 0x3e87b0f41e638859072))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x122e3e272)) (leaf 0x1c632c61883)) (.fork (leaf 0x1ea1d439865) (leaf 0xb6d66234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x12789e)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xbe14427847) (leaf 0x148e8a288)) (leaf 0x3d8770e71c431853066))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x114621440)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x2023f44087d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x12f8ae)) (leaf 0x1111a7)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1686c929a)) (leaf 0x4e01c))) (.fork (.fork (.fork (leaf 0x10213d) (leaf 0x132e5e27c)) (leaf 0x1a233448851)) (.fork (leaf 0x11e23445883) (leaf 0xc758723e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 10 6 (by decide))⟩,(low h 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(inc h 40 3 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(prev h 25 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [10, 14, 26, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(inc h 17 5 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(pinD h 48 0 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 32 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 1 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 43 5 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(prev h 28 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(pinD h 22 1 (by decide))⟩,(bitC h 18 1 2 (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 52 5 (by decide))⟩,(filled h 13 (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 0 (by decide)),(inc h 37 3 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 6 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0xdcdb224a)) (leaf 0x1ae27c4b817)) (.fork (.fork (leaf 0x9211c22809) (leaf 0x142e7e284)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x134838)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x18bf102ae)) (leaf 0xee19c1b827)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0xf5de4258)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x14b8e6)) (leaf 0x1ee39c6b8b7))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x12a64d276)) (leaf 0x3943a86d0ce1963084504a)) (.fork (leaf 0x1021e434839) (leaf 0xbfd782ee))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0xe6dc638a)) (leaf 0x17e2844f897)) (.fork (.fork (leaf 0xc214427811) (leaf 0x14f69728c)) (leaf 0x1f63dc7a8f3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x11ae2e26e)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xde1ac2782f) (leaf 0x1b235c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1035ff260)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xd619431823) (leaf 0x172ede2a0)) (leaf 0x2402803004003004))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x137e684ce)) (leaf 0x1ea3646a855)) (.fork (leaf 0x13e23c4580f) (leaf 0xced96242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 12 6 (by decide))⟩,(up h 75 [79, 107, 11] (by decide))⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 41 7 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [19, 27, 51, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(inc h 19 7 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 34 7 (by decide))⟩,(low h 101 [103, 97, 109, 117, 69, 37] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 4 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(prev h 15 5 (by decide))⟩,(up h 79 [80, 75, 95] (by decide))⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 45 4 (by decide))⟩,(up h 121 [122, 123, 125] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 30 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 23 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 55 5 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 38 6 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0xd9dac248)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1428d4)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x10ce12266)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1857032aa)) (leaf 0xba16c0e81b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xf1ddc256)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x15d6b3294)) (leaf 0x1f23dc798d7))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x126645274)) (leaf 0x19231c62889)) (.fork (leaf 0xf21dc33837) (leaf 0xbbd702de))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0xe45c124e)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x14c69128a)) (leaf 0x1e23b4668ad))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x11762726c)) (leaf 0x1822f45d8ad)) (.fork (leaf 0xfa1b435865) (leaf 0x14227c4e89b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1005f93f0)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1021842e821) (leaf 0x16ced229c)) (leaf 0x6a054))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x134e624c2)) (leaf 0x1e635c69893)) (.fork (leaf 0x19a2b44688b) (leaf 0xcad8e240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(inc h 11 7 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(inc h 26 4 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [13, 14, 45, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 18 6 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 49 4 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 33 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(inc h 14 7 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 44 5 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(inc h 29 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(prev h 22 7 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 53 7 (by decide))⟩,(filled h 41 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 37 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0xdf5b736c)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0xda14426845) (leaf 0x145e84286)) (leaf 0x3c43a8730e41c630851062))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x11161b434)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x2bd)) (leaf 0xda19426845)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x12e82c)) (leaf 0x3483905a0a814a28842024)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x14c8e8)) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x13d84a)) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x20220430841) (leaf 0xc357f2fc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xe9dcc252)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0xb615429813) (leaf 0x153ea028e)) (leaf 0x1f63cc69873))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x11ee36270)) (leaf 0x1121bf)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xb2d5e2ba)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x106605262)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1776e75cc)) (leaf 0x12222408809))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x13ae6e280)) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x16224447889) (leaf 0xd259d338))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(prev h 13 4 (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 42 6 (by decide))⟩,(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(prev h 27 6 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(start h 6 (by decide))⟩,(cycle h [34, 38, 50, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 82 [81, 84, 90, 66, 114, 18] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 51 1 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 16 4 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 46 6 (by decide))⟩,(up h 121 [125, 105, 57] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(inc h 31 5 (by decide))⟩,(bitC h 30 1 2 (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 24 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 56 7 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 39 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0xd55a3246)) (leaf 0x1a228448889)) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x141852)) (leaf 0x3786c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x10960b414)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x1538f6)) (leaf 0x7e0bc0f80f)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0xecdd2254)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1576a7290)) (leaf 0x3d87a0f31c434859072))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x121e3c272)) (leaf 0x19631c61883)) (.fork (leaf 0xea1cc32855) (leaf 0xb5d64234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0xe0dba372)) (leaf 0x13e2744d81b)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x148689288)) (leaf 0x1ce38c63867))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x113e2043e)) (leaf 0x1f62ec5589b)) (.fork (leaf 0x1d21a432849) (leaf 0x2023c440871)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0xfc5f13e0)) (leaf 0x34c398570a814e28843026)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x165ec4586)) (leaf 0x7))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x13e84c)) (leaf 0x1e234466891)) (.fork (leaf 0x19226444809) (leaf 0xc658523e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 10 5 (by decide))⟩,(up h 72 [68, 80, 104] (by decide))⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 40 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(prev h 25 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [7, 15, 23, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(inc h 17 3 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 47 6 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(inc h 32 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(prev h 13 7 (by decide))⟩,(up h 77 [78, 79, 13] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 43 4 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(prev h 28 4 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(prev h 21 6 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 51 7 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 6 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0xdc5b124a)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0x105147) (leaf 0x14267d284)) (leaf 0x1ba3544e85d))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x10e615266)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x15787e)) (leaf 0xea1941a825)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xf4de2258)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x15eeb656a)) (leaf 0x1ee3cc6b877))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x12964b276)) (leaf 0x1d234464889)) (.fork (leaf 0x106a0b) (leaf 0x11d88a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0xe65c5388)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xe214427849) (leaf 0x14685c)) (leaf 0x2023c4748d1))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1378be)) (leaf 0x17a2d45689d)) (.fork (leaf 0xde1ac3382f) (leaf 0x1ba354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x102dfe260)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x150870)) (leaf 0x2102202402803004))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0x1376674cc)) (leaf 0x1b235462855)) (.fork (leaf 0x19a2b44680d) (leaf 0xcdd94242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 12 5 (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(bitC h 34 0 2 (by decide)),(inc h 41 6 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 26 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [18, 26, 50, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 19 5 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 49 7 (by decide))⟩,(up h 123 [121, 107, 59] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 34 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(prev h 15 4 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 120 [116, 128, 104] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 23 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 55 0 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 38 5 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0xd8daa248)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0x9e12423843) (leaf 0x13f6774ec)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1338b6)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1558fa)) (leaf 0x4207c0e81b)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xf0dda256)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x14a864)) (leaf 0x1ea3cc6a875))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x125643484)) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ea1d432835) (leaf 0xb9d6c236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0xe3dc024e)) (leaf 0x13a26c4a81d)) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1458da)) (leaf 0x1d239c64869))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1368bc)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xe21b435865) (leaf 0x1ea3545a895)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0xffdf825e)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x16bed029c)) (leaf 0x6604c))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1346614c0)) (leaf 0x1e635469893)) (.fork (leaf 0x15a2744688b) (leaf 0xc9d8c240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 11 5 (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 40 7 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [13, 14, 15, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 18 4 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 33 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 2 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 14 6 (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(inc h 22 6 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 53 5 (by decide))⟩,(filled h 37 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 37 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0xdedb624c)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0xd216424809) (leaf 0x145683286)) (leaf 0x1e639c718a3))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x110e1a432)) (leaf 0x17a2ec5989b)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x2b9)) (leaf 0x1722dc1c837)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0xf8dea25a)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1626bd578)) (leaf 0x1fe3ec798bb))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x12d653278)) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xc2d7e23c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1298a2)) (leaf 0x1be27c4d88f)) (.fork (.fork (leaf 0xb615429843) (leaf 0x152e9e28e)) (leaf 0x1ee3cc71873))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x11de34270)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1e61cc31853) (leaf 0xb1d5c2b6)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x105e04262)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x176ee65ca)) (leaf 0x14620c11803))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0x13a66d280)) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x12223c46889) (leaf 0xd1d9c244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 13 3 (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 42 5 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(prev h 27 5 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(start h 4 (by decide))⟩,(cycle h [27, 28, 91, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(inc h 20 6 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 50 7 (by decide))⟩,(up h 125 [127, 121, 93] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 35 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 79 [77, 71, 111] (by decide))⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 46 4 (by decide))⟩,(up h 121 [123, 113, 57] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 31 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 24 4 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 56 6 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 39 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x124818)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x13de744e6)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x10a60d418)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xea1b432845) (leaf 0x1548f8)) (leaf 0x13a2540e815)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xeedd63aa)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x159eac292)) (leaf 0x3e87b0f41e6388690b2))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x13a844)) (leaf 0x1aa334628c3)) (.fork (leaf 0xf21d432835) (leaf 0xb7d68236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0xe2dbe24e)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x14968b288)) (leaf 0x3d8740e71c431853066))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x114e22442)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x1ba3344e88d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xfedf625e)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1696cb29a)) (leaf 0x5602c))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x13365f4bc)) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x15623c45883) (leaf 0xc7d8830e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(prev h 40 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 25 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(prev h 17 7 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 48 4 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 14 4 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 43 6 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(prev h 28 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(inc h 22 4 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 52 7 (by decide))⟩,(filled h 21 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 37 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0xdd5b324a)) (leaf 0x32c2d84f09812e24843016)) (.fork (.fork (leaf 0xd212423809) (leaf 0x143856)) (leaf 0x1fe37c6b89f))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x10fe18268)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x18ff1862e)) (leaf 0xde1ac1782b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x12d8aa)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1616bb296)) (leaf 0x1ee35c5b877))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x13c8c8)) (leaf 0x1da3346584d)) (.fork (leaf 0x102a03) (leaf 0xc0d7a2f2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0xe75c738c)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x15069928c)) (leaf 0x1f63d4798e3))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x11be3026e)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xde19c2782f) (leaf 0x1ee3cc6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x103e003fe)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xe619431843) (leaf 0x173ee02a0)) (leaf 0x3f07c0f01c030040))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x1386694d0)) (leaf 0x1ea3746a855)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x122814))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 12 7 (by decide))⟩,(low h 75 [76, 73, 79, 67, 91, 11] (by decide))⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 27 3 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [21, 23, 53, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 50 5 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 4 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(prev h 15 6 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 45 6 (by decide))⟩,(up h 121 [122, 125, 113] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 30 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(prev h 23 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 55 7 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 38 7 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x12589a)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x14167b284)) (leaf 0x1c23746689d))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x10d613266)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xee1a433847) (leaf 0x15687c)) (leaf 0xbe16c0f81b)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x12c828)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x15deb4566)) (leaf 0x1fe3dc798d7))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x13b846)) (leaf 0x1b232463889)) (.fork (leaf 0xee1cc33837) (leaf 0xbcd722e2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x128820)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x14ce9228a)) (leaf 0x1da3345686d))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x117e2826c)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1da1b435865) (leaf 0x17a2ec568ab)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1308b0)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x14f8ee)) (leaf 0x72064))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x13666527e)) (leaf 0x1aa34c62895)) (.fork (leaf 0x19a2744888d) (leaf 0xcbd9031e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 41 4 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 26 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [13, 15, 45, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 49 5 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 44 6 (by decide))⟩,(up h 118 [102, 86, 54] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(inc h 29 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 54 1 (by decide))⟩,(filled h 49 (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 38 3 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 7 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0xdfdb836e)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0x19a17426845) (leaf 0x146685286)) (leaf 0x1181e3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x111e1c436)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x63e)) (leaf 0xde19c27847)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xfb5ef25c)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x164ec2582)) (leaf 0x2023fc778df))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x12fe5827a)) (leaf 0x1c2344668c9)) (.fork (leaf 0x13224444809) (leaf 0xc4581300))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xeadce252)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0xe615429843) (leaf 0x148860)) (leaf 0x1e638c59873))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x11fe38270)) (leaf 0x118a2f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11a804)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x107607262)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x1528f4)) (leaf 0x15222414809))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x13b66f280)) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x14224446889) (leaf 0x123816))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(prev h 13 5 (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 42 7 (by decide))⟩,(bitC h 48 1 5 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(prev h 27 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(finish h)⟩,(cycle h [35, 39, 51, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 21 4 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 51 5 (by decide))⟩,(up h 127 [128, 119, 111] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 36 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 16 6 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 121 [113, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(inc h 31 7 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(inc h 24 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 39 6 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x33ce36e82bd054e33c614182851875338667085f919df18446204ced88c61b2a675c0e701d230fa674c5cd0ba230f2673c6d303261cac0c74ce585da1b7a671c2bd0d95338636d85f5184e17e2647c6dd191e337e13d82771875323e64786dc99bb0a0413f8c3a99b7096c1308c3e99b32cbc59f4c899912263266bcc8913153356644898899a732244c34cd199122612631cc631155333e63188a8999b318c4534ccb98c62292664cc6311453186630889c998f318444d4cc598c22262661cc61112d3306630889498bf317c4404cbf98be21fa65ecc5f10f932ee62f887a9973317c43c4cb7990621c265acc6d103132ce6368816996331b440a4caf98da204a656cc790fed31ce63987e6995731cc3f24c7598ea1f62634cc750fad31f63e48c7d18d21eea654cc7d0f6d329e36484c6994b1b1425d4ca38d9210ba650c6c907dd327e36483ec993b1b1c1104c9b8d86083264cc6c30415325e3638086992b1b1c0424c93857e1b72648c2050dbd323e15b82a6991b03743664c8b933e16644d04c89930231244c14c8782761b42642c6d704822d941234bd38fde1fc4632c41d00f21b6a62fc875188e21da630c891112631be368811902361b4c26286e098d722b44578c67825a1b42631c89f189e2282638c44d01721b52640c86110be20cc391883497a32124068884a9907320c42d8849109631dc6418c7b18da216c5e88809103220ac6418c6d18f2216c5e8885d1082210c4198835104e205c640880698ef2074390881e97a3212c42487ff0e2a2002641cc8317a231b440d8c7b101a31dc3fe8c730fda31c46318c6718d631bc6308c5f167a2cec3be4c5f98be1e2a630cc610f3131be63787a298d731ac3d84c6798ce1f02631cc630fa131c663887de97a331b463d8c7918e631d44178831103a207c40c880910161ffc40087f90fce1f645e88c6918ca1ee43dd87b50f522f4c3d34bd18f921f0c3e280d317a1320e6368c7b18f221144238833106a31fc4158819101632063fb87ef0e1e1fc263fc8351066207438e881e98fb31f43d28c430f4d31f663287a897a311cc3664c6d901e31344084c7b98f231dc3fd4c7998f231ec6368c6918ca1f2c3e687c50f721eec3da87a917a21e9a63dcc750fb531e663987e898ef31dc63a8c710fb931de63987ea98eb1f4c62587d498e71f8462287e298e3318c63687ce98c7319c63187be98cf31ac63387ae98d731bc63587a098df31bc6388b3b16721dea638cc5f0f1131be630879698db318c63487bc98c7319c63187ac98cf31ac633879e98d731ac6368b39166e1de2636cc5f0f0d31ae630879498d3318c63287aa98c7319c631879c98cf319c6348b37166a1dda634cc5f0f09319e630879298cb318c3cd8c6518ce2ccc598877298cf317c3c04c6598c21e3a631cc6318ca2cd4599877498cb317c3c14c638f223186363878c98bf1b0c3bf4c5d80121d340054c5b80121d2c0054c5980121d240054c5780121d1c0054c5580121d0c0054c5380121ce40054c51800a1c040034c4f800a1bfc0034c4d800a1bf40034c4b800a1bec0034c4980021be40014c4780021bdc0014c4580021bd40014c4380021bcc0014c418d921b143764c3f8d8e1b0c3754c3d8d8a1b243744c3b8d861b1c3734c398d7e002a61bc6bd001530d6334800a9867199c0054c318cca002a617c663001530b62d38006985716940034c298b46001a613c5a1000d30962cf8006984716740034c218b36001a60fc58b000530762c480029837161c0014c198b0a000a60bc583001530562c0800a9827136c0034c1189b2001a607c4d7000d303626a80069817134c0034c0989a2001a603c4cf000d30162668006980712c40014c01895e000a5ffc4ad00052ff6255800297f711040034bf9887e001a5fbc43d000d2fd621d800697e710e40034bf1886e001a5f7c435000d2fb6219800697d710240034be9880e001a5f3c405000d2f96201800697c710040034be187fe001a5efc3fd000d2f761fd800697b70fe40034bd987ee001a5ebc3d100052f561e7800297a70f340014bd18796000a5e7c007079200125e6c007078e00125e5c007078a00125e4c007078600125e3c007078200125e2c007077e00125e1c0090776002a5e0c3b500112efe1d98008977b0eac0044bbb875200225dcc37300112ede1b88008976b0b740044bb385b600225d8c23700092ebe11a8004975b08cc0024bab846200125d4c22f00092e9e1168004974b08ac0024ba383e600025d0c1f100012e7e0f78000973b07b40004b9b83d600025ccc1e700112e5e0938004972b04940024b93824600125c8c12100092e3e08f8004971b04740024b8b820a00025c4c09f00092e1e04e8004970b026c0024b83813200125c0c09700092dfe04a800496fb024c0024b7b812200125bcc08f00092dde033800096eb01940004b7380c600025b8c06100012dbe02f800096db01740004b6b80b600025b4c05900092d9e02b800496cb01540024b6380a600125b0c05100092d7e027800496bb00b40004b5b805600025acc02900012d5e0028027000d2d560028025000d2d4e0028023000d2d460028021000d2d3e002801f000d2d36002801d000d2d2e000801700052d26000801500052d1e000801300052d16000801100052d0e000800f00052d06000800d0005) (q (ReplayFast.packedGroup 6 0x1b92656cb1f18b62c826e9cb2718ba2ca265accb3105a32d46e68c7b101132ce6598dd317a632b26e9cdcd100d2f4e3f78bd30d9601dc3f84c6b8d9e22b463586d509c222ba645c6d91342267c645821f0dc137460c686d29b9f24ac0d8892c9b9b1ffc68888009b97217c4308dc9894a127c6204dc780de01a25c6c6d102762e3409f4dc5989a30fa6e1c6210c3a1bc26e0cc4903f607d2698c6cb057e0adc6988cf69b7f2ae419f8aba9b7b2fac6204dbb8dca1a0c3b6868a9b73064c3694db78dc60d941a94db587161b7a6d9c4e70d9d319e63384e10da936c614386dc9b5f12346204dad82ae056461d4dab8dae091c64286df063a0c545d78b93187d36a62b286ce9b4f11843654da582b201a26d1c339067630fa6d0c2fd05f630ea6cfc6d904a6095c38486310d9936762e185cb1881366e2fa86da9b330e1c173837e9b2f066461f4d398382071c2a64d4182de1c2c0b94d6f86be1b8a672cce5069934ce49581a11259303650c85e31435364e25384a90de134de27c84f50de1328627b84fd0de1351636886d91ae60dac67e824f02762e9c5c68c3e9b2b1a8435286e11a161b4a6aacafd15fe355434b86da9aa31b542b7850b0aa1303e2b0854c96cb186c30b8c4096b70e4c1484b598da22d645ad8b651ae61b8a698c4170db534be12886d89a43238c47b4d49925606744964b638d4217642cb8d5b8c121d643014b5d81c21b325adcb5b16ba00c46ad803316ca2d8c01a8c4b16b2352469086d70d9e1b9469786cb1a62303c6a886d30da21b643718d6106d6362c17f82f30dc21aac6ca4d5d8bfa1b6a6cac5990c9d348636586cf0dca1b5c6908d951aba1b5c36786e51a5e18c436986d108521b646a28c270da61aac30085991ac21b8a6a2c6e106de050412983251b15365636686d905a21b7269dc1b70da9356e36780330dae2d743688d5b0cbe1b8c1a7836b0db136461a286ee9ab735245b18b5d16c22d6c5ac8031006a356c3688c4b1886364436a8d3b0c621b5436886d30d9e1b2c35284291b2a15a40db81b902c215dc06b85230a3a35146378c0902821b64650836f07e61b841de84c3099634dc6c94d958da610a435286d11b2a35446068d330a4235bc2898d1a9b2b1b4436c8d951ade33f43714c0d981a1b3a6cac6d90da610a431886cb1b2a1b4c35286cf0bb234dc6a08d390a3936566c984cb077a0fcc65086dd05a235126c9c6d30d4a309430285ff18822fec699852318de143c6a08597194d34e66008d389a771b340eb80e29b233524369850b00621b2c367856116c600d46258b5d16b2310c3528d910c6211142b784291b1e14746378d3501ae12242458c41184a34ec69b4d918d9a1b7416886d89b1f1b4c3678d51181a14926c6c6e306961d141a74d658dc60d946b24d8b86961b8a6a3cae718ae2ba26a4c6d90da22d8c5ae8b591a921ca46a34d8995722aec32b86591881361e36681dd01c534c62b08d309b0b31042c885fc9b071b3438980dc9b031b741548741054934be69786e29a23344421586cc9aff28545154d7d94fe31545404d71961235c26adcd5b0dc535ee36681d701b935e667786029ab71b446ad8b6516b235ca6bbc2e706f535d667d86e09ae71b641b582509aa7354c5894d719aa62c426accd590db535be2ba81d90da935b634e86990de130b61be873306f130a636b8c29185a16ca6b5c6d503721cc468d4d698d961584222845c98431b5c6108c230b65359e10386de9acb0b841a54c0b8d9e139c60584e4981f303c3674c978dc219343b886509ab7356c3714c2797ea309a606cc11181a138a6adcd5b01aa2d045a6842b192e023400d82290da22d945b18b5d16b22d445a28d650dca1b646b0836b193a0bcc1a54c27984e31026a8cd510d9d359631886d10856310c5a286d91ac233f41b58c9d043e050463781850da615dc3528d090bfe17646a04d5d9aba1b2a6b1c4430819303e6098c0f09c5358636c836b04a5357e15386dc9abb348469f8d311a51309e36b8c27185616ca6adc6cd0db20b4436e4d59852a1cf414b4c2797ea309a67ec6d106d633f26abcab9067a2aea6aacafd072a2bfa6a9cb0d18b22c3a6a2cd450d9935466028c0709c5353e28b85151879353667d86829a6f176c69b4d478da2351c0a04d4b8a9e1d942aa4d498da233f46a3c36b0dc53516242875b090d350e5fd8c409a8314442878c3c9a5334a43654d3f8d961584222845a9a7b00640444d3b89ba34e65fe84e49a6f176461e4d35828a1b42699c6d30a4e1d8c28f4d318daa15a40af81b69a5f197c36f82e7069934b615286dc9a5731042c885b29a53116c3ad8458993b3274693c5990dc1349615486dc97f32fe46204d0f9a1e1b4a691c69b0d3e1bc2690c6dd0c4618ac36d8279054d309e6138c409a3f181c3b786009a3b24ac0cf892c99c3338436d4d1b836a1b5268cc6d91a321cfc1284d1984aa1b6268bc50b0dc9345662c83ac9a27043436f4d11810210b43694d0f8a16342264ac6d3085a3252686c6df062a0c745c98339187d342e368811706ce321a612c5ff184a1812684c6d30d4a1472683c11706513416369810f0325340e2cb85fe9a03181c3b4860499ff1a842e785fe99fb04fc3684cfb8c6a18dc61e4cf98c0e18143b48cf50dc20b8c1bf4cf788be1b2a67ac3a10d5e1b4a677c60d19dd) (ReplayFast.packedGroup 6 0x257c66a4dd992b6334a668cee719a237644ac8dfb12d137666ec89769dcf250c772c92f1dc72464770c9031dbf23d476ec8e119732334660cc6b117933264328dcc98d736d46358cc91982221c4318cb898d731ac4584db5909a32b64108836995f1ed46574dd38f6632ba66cccd91ba632b45924dd39ba62cb266cccd91b6a32b45914db59ba62caa6a3cd4715ca36d456d4d479a8e2bba6edcddb15c636d456c4ddb9a8e2bb2654cca915c236d456b4ca99a8e2baa634cc691baa29f2634cd7d151132ae6558dd514f532ae6be8a8697a72f4c6ea8a7697a735f45414cbb99762f4c64589aa97a7375c4dc4cbb93762712661ccc31976322c4d44cbb9bae26da661c9bb138533166628cc31916269a661cdd7136933164dd89c0999b33346628c8b134933166eb89b2999b26ec4df4c89991233346fd8970999b37644bf4cd799ae33346fd896e999b37644be4cd599aa33346fd896c999b37644bd4cd399a633346fd896a999b37644bc4ccb9996333465e888b1989332e63588b49b9b37346658cc3197622226e6cc6b116532be6578dcd17a632ac6348ca91bb538261f28e090d953b6e17686de9bdf2b746f78ade9db329a46498a669daf18c436682d90db132de1c48397072632da623cc470252044c0834ed5988a01b40344ed3988a028c03f80689b4b31146d24d63988a358a768c6a10dc21a943538d070da53b3e63d85789d9b0d2c3714c5d86d2317416783b89d971b2c22e875519d934ee36a8d3b0e5a06ea62dc2bb18b60d841db4d839b062d726a5cd4b0da93b2662680a09d8f0df43724ec586521b82761c5230da53b0627686ce9d7f0a4436d4ebd9892163275dc64f0dc1316662c86b29d7331442d44eb78c961b8275acc5b076d3ace06586ca9d630ab436e4eaf85561b72756c45b0d953aae22c86ca9d5311743654ea78aa21b52752c54d0da93a8e2fd86da9d4317dc36d4ca39a22328a653cc6f194d3a7e68886c701053a7662481f49d3717e436d4e999896102a74bcc550c653a562de86d69d2716ec36b4e91862a1b7a747cc47020d3a3614986da9d170a5436d4e8985321b6a743cc5505bd3a1614b86da9d0731140344e8181921b2a73fc2410dad39f6621802e9cf70c7436f4e7986261b7a73bc3190dbd39d618b86de9ce70c6c36f4e7186621b82737c32f0dc139b619686e098af315c1ba4e6b827a1b42734c34d0dc5399e1a886e29ccb0d3c3714e63988e12ca730cc5303d1397e0c886d29cbb091c36b4e5b848a1b5a72cc3530dc5395e27486ce9cab13ac3674e538b661b5a728c4e50d9d393e2da86d69c9b316c35d4e4b8b721b5a724c2570db1391e12786d89c8b1a1c3724e4398ba1b02720c6830dc938fe2a986d49c7b1a343724e3b8d121b9271cc6850dc938de06d86cc9c6b03643664e3386f61b92718c1bd0da938be24486cc9c5b31142064e2b890a1b32714c4870d9938962aa86d49bbf153c36a4e278a961b52704c03b0dae0f9c3674cbd997a3824434886b10c2217c6408e271c1221a4640885f10c221ac24986cd1096213c41c8ddf103a31c440f4e278d9603bc424884f1072377c63bc81d103e31ce05886dc9c133824639884b109231dc63988491c4e38247128ddf107620846578dcd17a632ac6348ddb19521ecc38287b49c4f31cc4248e090d9620d441c8e251bbd31de419883918ee377a712c81d0152207a711ca4316ca2912710c6e50d46142c6dd4e1f843a086c67f86e09c3b02d40598c3a9c370b0c6924e198d9e36cc6058e1789f633ba70ac6d10252044c6434e138d960f8c6b44e1185d630ea707c0df0d9938361a886e29bb7376c3e34c7398e6214a6aacd551605382e6aa8b009c1331cc42a4bd397a61fca6e6cdcd1005381e2db86d69c0b05c439381749c0727c413189f29b8f311413d8dc69c0324ac296892c9bff290c3098a449bfb1b7466f82b9055537ee4b38c7b12c937e649c893b125624b448f8737122d37de28e86d29beb1b74152871b055937ce12186d69be315742a64def86da1b626f6c117065d37ae36b82470e06090a6f4ccf106fd379e36981911ba20cbc5be8da29bcb050c3684de38c1e182c3784de18d96033438180ca996f1a242e786da97a31b4c0ca819098ff1b7415882cb055931b636984291a1131ee63d8c6d03c61b42636c5750d9931ee36a81d503b61b4c2bb86cc98f30b4416986cd190710a42424c2d985a1b92659cd131a8132d614e86130db5317e12986d898c30cac3704c6398860f4a63ec9f104e227ca6eecddd18fa318c6308cbf111e317c65a8cb3190631e463d8c6d10e2217c439881d18fe2f4440f881d10c2217c3f787f1017e11543654bd18fee202c5e8881f103a218442f87ff1002033c23386cc97a320644038817105a21045e88856996732cc4138cb7190220f265accb7190232d44208859190621ca63ecc6b1171377645d88c898eb31ac45b4cbf997e31d463988591bba32d44214c7590de31cc4298849109621b4430872510bd31ce6ee883f107a31fc6efccb1104537766588cb3105132c66588ddd1bbe31cc63a8ddb18f9377e5e987f49bbb37344024ddb8db21b443e2804d0f8537664b98c5312e9375e4d68c51135d375636e8dd50d9a29cc16b8a749bab29cc3188a749b6b1b7c5698d6f15a9355636f8d5515fe36d457e4d559aaa))) (q (ReplayFast.packedGroup 6 0x2a4c5508ddd153a2a446be8a5b149628dc5118a111e7b27ec4fe8e03138e3b9a6eecdef15663f447918ef51bb63ff66a98ef31ae23ff269dc0af038234ea7fdcdd311763fec6ee4fa98dc62a2c76d8a8c9ba7220c68988849bdf37bc3714caf8d9e32bc7048dd29f4b3e947d486da9db329a45338fff1db23cf436b4fff9fc21b2a7fecb1d19b13fee6658ef89ef33de436d4ff99b3a34625acc03f16b239f27fbc9dd13c93fd643080ef10bd3fce15c82ae9fe31a943578ec69fdf172c68c4e2997ba2f9c7144f899f121b72717ce2f17b638aa7bdc6cb091a0f7c7bd8fed8ea63aa27bdcf7b0d953fae3aa8d5c98cb319420d8d589fd32d6401e8e7c9fcf1b2c2b383e31a5135ae36a812b03ae35aa6b7cd6f0dbd3f960fe8fe384363a72611cc2b1846180a7f0cfe10c560b1c36b4fe18c4e1b6a74ccd371d313f7e1c0837e9d273a4c74a4fdd84d230fa7edc39b0ddd3f661cf837e9f2701ec7c94fd786ae1bba68dc6d503a6346a7eac6a5085217fa7e9cab31e463dfc7e8cac11586355c5548aae9f9f0e4475a4fcd91ba054c46f4dcd925614c44964c8191963bba65fccbf190237327e5c14d01f639827e4c9d113c93a0646e84f311bd3ace7598b611d013f166778d5b1a0216547e24fc799de356a7e2c41f188131863708c610e7e39ba7e1c611083e18127e0c53318813efe36d8c910d86083a7dec071034a38127ddcccf19793ee631686f09f6f01b47024fb5920224227d9c38906fd3ec6495853312592fee5fd8bf31d353ebe07d8c3e98133b0c6048df697eb35745fa8d9a9f5b286c5114fab8dc22aac6ab8f1f15622b047bf4fa9931e359c4c84fa78d420e943704f3d94ce3cf45344fa5931e32444c84be9866e2fa27d1c4b51cc53e86352842918da30247614e938ea23a4a7cfcceb01c93e76430885f01f203fc61f4f979f2e1b327cdc15118ad3e6663386ce9f2f075c71a4f959476293a7c9c06b1d053e4616886cc9f1f1b540eb8d1b8256346a7c6c21d1d393e2e5f08bd91c513e2615c8d5e97c739445f18e549f0f2a847c2cab115813e0e1688df49f0332d461f4f7f9baa376c6a98ef3199e35c465e4be9866a1bba5efcbdf17d238a26c2cd850dc139a673486e29c97381c3b38e4a9efb0f6c72b4bf98d9a10a43028c2517f238ba6c2c33506c639ba716c40f1c592f967278be51d29338636d8ce119de10646c24f7b87be12346d34f7999de31042c88ea29eef0e347194f6d9eda1b8a7bac4251c593dce365862307c63dc6365841b0ace3ab27b7c6e30256362a7b6c12b06d6362a698c3970dbd338e67182bd091634c27b5c0ab015a30ea7b4c5171ec22fdc6a74f67820604043774f659c4e1d7c7534f6383a606fa7b0c4df09ba30f27afc1fd1b592fde1ed8c6297df2fbc5fb8e2e9ebb1b2c20b848b19ed3d6e09586cf0aba319c7124f5986ba39a27abc12b0d9e319c6074f5598ca1b2a7a9cc7b03a63a9a7a0c0ad1e8139a6734872f1cb138461748e109ea3073c0ef86ee9e9f15b42ad8d4a9e9b15bc3694f4b82d2059c61d4f4983fa3a727a3c2f905ee30ea7a2c0751d7d3d0e1c3837e9e8300dc0978e7c9e7f113c7164f3d8592189436d4c919922164c36b4db786ba1b8c1708db69e77170c13186d69e730d747334f3795362ab25e9ca8f14d62f4a79aca4714b13cce50f8a389983287c5194cb993ee283276fcdfb13c13b9e4e689e09baf27344f34dd99bb2375a669c93112893346498894a999b3b7448d4ee5920a246a774c905124131ae63588f69ddb22fc46a4eef917e233a778ceeb1de22922775ceeb1dde28d2775ceeb1dda2882775cc8b1dd6283a645cc8b1dd227e2645cdfb1916278a6fdcdfb1dca333466889969bf737ec4e74ee59dca334c773895c9dcb3b8c77289469dc73b8477189329dc33b74770891c9dbb3b7476f89069dbb31ac76e88f898d731ac65c88e498d731ac66088d098d7332463588c09be304ac36a81311be21b3a798c57f09793cbe33083f49e5b1ac42184f2b8d721322794c6b907e13c9e0f281cc9e4b0e9c1134d55874e022a656c3b1044936d61d7821099630ebc0e54cbf997e32c26e6ccbf109e37346da8866999332fc6648cad10a1351e6a38d549deb351c77a4dd59baa3bd2791cab7158d3c8655a8ac69e3f2ad45624f1d952a2a9a78dca9515493c665318c689e2f290452a4f15947e2952789ca4114a53c4651f8a529e1f28545164f0d942e28aa785c9ed14053c264f78a029e0f27bc5024f0599762762644c95119113c0e4a98c889e0324a449e4eff924e24f277ec929127d3bee47f89109bbb37744774cb1909e332265fccbf1962209265fc8211075336658b8cd8997b2c5466c4cc7962e2c6a667cb1516353be677c88d898eb3be446b4ddd9df2377446d4ccb9996230a77ccef918ea333c6638cbd197e223277ccccb118d3bde66588c499b32c6466c4d539616354a6aacafb1aa93bd657c8d549c172bdc7054ef395ea382a6a3cad11a8d37565678d469bb72b346ed4ca9959632a2634ca7118d132ae5378caa9afb29b46be8dd514f135f66be8a849de328c4777ca1d1ddb282c775c9f51dd3277c645cdfb139532ee4ce8cba9987266c6614cc5933233126ebc995199937ee6688dfb1bae264c64589a29baf375c4d84dfb937626f2644c9631911335e4b08cd699ab) (q (ReplayFast.packedGroup 6 0x430e6288c40a183030c0628e7ea17f33bc84a84211a0142f60b9816f1e8e3d547564b93972639ea85dc6d919b63582827c6e1022e413a85cc19b032a1bba85bc6d91c921c2462f50b593e236744f950b38db20dbc0258e469cc7130c7314d078dc20dbc68350b1893612846c450af8d9a0b440238e7d01863232856c9571e8e255277ccef91196234a855cab920822aea854c2791f113dc67b886cea14f125424b8c40973305b45cc816ea14b10a47174d078dc20e7c68350a38dca33747bb50a1889e114461e509f8db2012c1688e4696f317fc3b58600970f30fc6cb807317032e045c38b791d91427609581be9927289c5608a3b1562293c83b90529d373a6c80e8c930dad426e36e82d11b0142662ec8d02a12f3c6c723509599de31042ca8608a1270fac7234f1d85761bba662c6d5016e35aa742c6db1d0a1c447444efd8ade389a780cf011dfa24ac4968923122e1cdc48a4bf19d522fc4756502793e227cc70185c90dad379e6f386e098d331a4813502d98d240b266accd5198931d663a88ea9df33be44765027a04e3c7265dd0271545330e6618fa51976276a848ccc313ad40a666189d49afb35f4814502b94c240aa847cc73088e1b32846c6af074a1b4a7a3c6cf038e15a43654d4598e6114c3664da99ec236a42ab4b6996d235125a4cb491e8d422e67886dc97070c241868b82a1130bac36f4f63838202bc0958f62a10f09dc7f25051a0a21b8a7a2c6db07263d1280ac1d72029408e35286d30d423e9c8114fa19f421b4a842c50708263cfa7a7cf4f0da93ce679c86e29eb33d643714ded8dc20e7c6f650418692410280ed01d0db539ae73586d09c97392c36b4f659eca1b526dbcdb70dc532666488c98a107324436182089ddb3bdc77650818d2a38ea83fc6a51c7541f62848e389b431b946d08e32a0f71a84722507985ea3f8a83bca5f20553d1e7a38fe2a0eb173c3528604a0e70f8c7048e7e96fb402472e4d638822358a5e9c2ef05e230ea638c2d1055d31ce6398c710d95383e3668e0f0e0e2d72818d0312059417e82f8bd30ddd41ae8358dff0db53eae7d586d096f32de45be81709bc31b2c0388de09937324464d5071949641be8148a5b1af9328646e8ca111bd41b607884930d9935ee366804b1af52e1e5c28b8902e12e065c08b8702e1385e46e88df1d02385a835ca43053e2912834cb5516a6218442f8f9d01e21b2c80886cca0cf15bc36650658daa36a4831cddf0ec23a92830cd571b121b825e9c9f117a627ca82fc9f313e209b436c4bd384de1b6279acf3517a541764e485b1138d38b628084271c59416e5f480f701fa368a82cc6cf07c615a47284b839b4605b45c18172a0af1b4c48a8e011a3b247c49a500d8d9e0f8c8064f198d9620d478c4f87a04e3e1a699cd331a3a1bba6cbc1971b2d415613c838d06fd3b167628ba91cdd349e3698e2f18122fe27ebc35b1fad37e649d8df9122a247a6c8cab9157636fc6c84f1b9e36349a6a1cc091d86350c301503599f640d2820c33d068e1b8461f86572081414e8138aa0a0a30dac79c504f8dc20d9c762504d8dc20d9c737504b9c6a1c5c71b50499a22180a823c6db1d121c347464c0f8daa3d846074df78ade37da67ec04b1ae52da636c86d100860dac6978b6919f941160208d82a087157c20d8eac9eab01dc7aa50419896310281fc5971d7940f66338e66a077071c0b650158daa31ec0ee90151ec940e61eb8d4ea06f077464350358d421a3a7fbcc8d16f638d2615c6dd057209f46af4e959d2a2f946158c409b5f122c6d74b9182da2e440b84cab81d603b43774d778dca0e1c6bb4fab809a1b626a6c6e50d46353278dc21f0db13c6665f8cc91fea21227d4c6dd19be3e227e9c38d1d7d3a8630f86290de13fae36d8feb1d4137be36f8def1fa53b666f78ed91f5227ac7838d7f1e223c6478d8fab15422a4c6558a5f149e28ec5138a131fee2802819cdef1f553dfe6f78f7ea0633b6478c4bd39f523b645e94ca99bde32a26beced91af93bde6e98ef69bb33e946ec4dfb9ba63e946578dfb13cd33167d28cc49dc7374c6578ee31295330e7d28cc29e0b3e947824c759ba631d2665cdd319953be66e98ef89dbf32bc6e98fa51dbd33366e98caf19993b866e98caf1dc13bae6578fa51ba63baa645ccaf1ba63e946458a0ca05f32bc6e98ee3128931ae6e98caf18d533266e98caf199132fe6e98caf197d3b766e98caf1dba248277dcffb1df537566f78dd49a8f37bc6a34ef59bde3bd26edcdef1bb53c767d48f1ca05b3ea478d502b9db232aa634ced914ca31a2814cfa91521409e7d48a929acf11242258c3c992332446b386daa04b1b7c61f8da3040239d2811c6e1022e397a810c6db187a34d42c78d9aa03f352449c501d9d421d9c74d4d358baa175c61e4e6b9cd61cbc69a501b8dc60dac0978d8aa03324ac0d7892c9cb71b5c13080391cb5405e372850b0d4a390280ac50b0da5404e2108602a0232184249885e98ef207440f8c77088e1b2a807c6d50a161b546a8856f0ebe152a718c6d50256074c7184bed8c222fb4302500d8ace3942805ccaf1ba6232c635500984ba097c377500780ea01dc6cd4c6387d20f54631500593ba1b644ff8a012007380c4f289c713a140067d48ed915321b7c4ee86d913a627945008a13144e28ec5278a5f1956) (ReplayFast.packedGroup 6 0x40726b1c4251ac53e1678f8f84a307184475151819b224422669cccd1a92334a8a4ca25229145fe525907720de414c54e8ab1155e2b0455e8fbb9bb632a47dd4e0b9bb6382a8becc03183a4282894c9fd225145ee222856f22c945e663d8e3ea2e745cc49a4d7190c203cc42f515d90c2217c8ae8f9c9c17351c6548d531c16331c6b88cd89ba7374c8954efda1423bf2842c423210945de8558c88a2eb313c7ee51739c02245a6e2cab9157636241a483471b8945c60ee8e3497c32f84756516f8cb24102833c9e522c145268a48ddc9c4f389c05390669c4f35140578e26a2db1b7c1c783371ce945ae8878d49126945a646f8d2097a31b4c0e78bd09977293c5119077146e31a48388cbaa2cf2534870516589fe157c753516391ce44928b0c9fb2251457e0388cdaa2bb313c853515b82c6059461d5159921632228abd02919aa44228a1d14315754556690890aa2a73f3c88451519a423b928a7c9f113e6409c2e286f0a29b382c6b8514b9dca43e26e5c9f104d227ca79ecf3d2251443e485910e98a331446e5510f922a415c48f910ea2932a7451b9070a28f3e944e84fcf9292335278ed0771e3e414c5588ac11bb63bd25bec6d716fa3c747e74b7d96fa1b5a8a2cf1f20a63e167c28f7ea2870d1c1a48c3e9f5f398407a8faea2830744646513f987a44f621290849dbf3b7c6458cb92277380c4e34eb585823ad289ccee7197144de308901c9cff1b5c15e8e7ea097412c366507d8dca1a5483e4e9b9a4a360474d50e78dca09e487351359a6e13c46204e8f82123a3a899c3dd091a3b2a890c19b032a1b5c78e91209cf739ec36f51319dae37d2897c5951ab53e3e36a80b71f1d33de6d78ecaa02718448094be197c233da896d12d1b02366a88dc445223544b67f08d249e7f10442128f3e9f77351c7058fba9e7b277436c89d313ca3cf2721c62f1c8535f60ca8db898ef3e346ad50cb925644044965115839e06546378d111b713dde37282791eed43de76590f72206445467b4fdf87323f7a819c6530caa1bc26f7ca25146d3eee6a98d711f753c3621486ab16f1316e1c28c5aa18f2aa455790c69de73bcc6b8510b9a623a42884d10922163c3286dd10b21b532ee8858cbb1bde40cc86550c9a216442486450ffa21243fc63b8d7c991344248858c88a257442c6f74ddda216377276cd10922163b62800d10b22124002805d0ff18ee402a6fdd10b20653dfe8858f7e9973442465c50ada1fe31dc8568dfa9dc731dc87f8ee29e1f44247874d7fa21235fa76fcc7721fe3b7a666cc7721fe3332770cc7721fe3b82775d10921fe31dc8568eeaa05f31dc87f902e98d731dc87f8c6a997f31dc65f4d21a1fe348276ed0ff18ee3b7277dd0ff1df53fee87f8ffb11fe244a6a9d10b1aa535c68858d70a25344245085127a1fe23f2892d0ff11f5448e8848a12a24339746428baf1b2d3b1e3728ec70e6a38ca88fcead1a8a34b288ec4451b5e119288dc6cd05a234b288ccd5f0e3e3ac25becf1d16f9445e03e8e36a22b3f8473f4ffd9c3a34b2645d0ff221231dc4ee8c8a9deb442c77a8ffca227352448a51118366056c7a68e26a21f24dc4808ee4a21b43fc63b88bb18d52e5e0d386ee99a3334466a4bb197622e5c61f510ba2161b8458286ad160d442e582908d160d442636e8a072212281c2e98a08a2131b6c13e8a08a20f24946fc51058d9a368c7fb82cd05aa2fa267eccfd0db1440e67b874f19d93e4636e8d45088a3e446c05101835e06ac61f50ff91e243f4479501f8da6245c491901ea1fb058436a850d02ba1b4a6bbc6e504f235da73bc9f11e7627ca73dce7b0e4e39da87dd053156143e66698dd8a1ef382436750f58072092268ec9011a92242468e50f3814e2122718c15d0eca38c2878c6dd05a2029c69250ef8dc60b9c7ac4ca39ab6328c30150ed8db20dac72350eb8c06344471a4c478212311a639c6d906d6391a78ccfe11d61332663b8cc91e3131de40e881f18ee31cc36650cd9216247c86650e9a05227a2873c38705ce35dc39a8ec6a1cb14142838c3ca1c7336c0d290089927042c0b74cc9999232fc808884a99af1b6c6928d2d0c4a17746ae4ef1825204bc6784caf8dba0b2c15a8d2496c32d845b38df29e3b0acc78e4d0d8dbe30fc1008d0c9f4b335449a89489ba741bc54e4b859d7e2e147444d9b8db6106c6cd4d7da15a35f46e98fa5195e3bc452e4cd5a15a3352644d0ad1e02249464489391e0a25347858cd71afe40a478889e9206227fc78f8a1319263dfa6ecd0ad1bb143868568cd69e0742b478150dfa15a322276fd0ad1dbd322e8568c8a9b371b6c34a8d9aa1bb38441ae8354a1b732ec6f78a99153943665b68b731ba1435e08b8332a1ab1b2c31183e31d59434e37286950b9e39127c3c36b1b193c364e889eb21a23c1c5098f0d144e3c4451d9031149e3c7c83b8f871efd43464f590049ce71b7c085833b1ce53ed649c8df91c023ed276dcedb0dc538c636a8e310e32346a867c8dd09f6237a866cd491269432e54b8a9ca19342b45548ee9126a252466a89d113ca27ec5088a23146e292c8378cbb15623c8c7728cd31bb23b9c65c8cc11e6a2a7c5578ac31bb6351c6a98fbb1ae2382c65490c7957e2a6479b50c595722aec32c90aa9fbb27c44f98c7d1fb93b0676087511ca93de65e48bcd1ef1)))) (q (q (ReplayFast.packedGroup 6 0x422e0978129211547f685f8c671b1542fe87e815f1c49480636e86df05ce480414282831eb9392e21486ab0bfe15bc60491991c9642fa900c6df07120b9c36e91e9185a37d47638e3319ea3b5c16886d321fa15bc2148c091d862de490091990b2a165c8fe520186d60b9c6fa86d31dae10a45bc8f1b1bee31bc736830b1cb13e2e7c58e291cad392e36b83e117be38bc7258c1b214147fe30286d70dba349c6048d4519de357c1f08bdf0586394a8fed0a11c5e2fbc6204b8180e22e028fdcac9221247ec7e74ecd9cb23b3411d81391ae547ee68e88bb190147e6640890d203e34748ab4e2b9f56012c71551f79b6a0a326cfc6d3073e045c6e84f4da1fa056c7a68f649757402c7724ba5974a2eac6cf4c819dda32048924c838ade320a8f4d1e90db93a3e0948163022a3a3a8facba5175609628f8d1f10dc147ce0e18176a3e3044419d8c60a3c7065c8f151ef897e3e8a85bcba5175642da8f6c12f187547ae6338d8a9ebb0dac80d91e71b15479636981171cbe47946855187a30e2ae28f2c0431b2d462e366812f025230ec70e918aa3d347a417386dea3d30dac6c581291de247a47b691e50d9615841b58d8b18ce3bc488d8d4b1cb23d7436f51e98d9a0b446968e1d1736427a7fec2d11ff93d762b786d302b61b2c2b091331ade43bc7d9830b0dae3e9c6f6862307c6173c7098f5d181611bc84a50dd83f643748f3c1291875478e0858d40a3cb479436b836b23c61b7a8efc6d3085215bc69350079ed6357a7a0c0491e81478e173873b06aa04bc09481fb23c5476e36686d3213e33f478d8ba50b86404c6208c4f19d6383c6468d1118f630228f2c36b23ca0ddc7788d8aa3cb173c648836b1bea3b5c16886cd23ca476c17386dea3b7476c3388df505960b3c2e7836b1b16396480d81290dbe056c64883891fbe0d6c1ab83111fae42e47a881c302ee01b40389007187618940fb91df1abd479636986a50a1610a42b78c091f8630946938c411a8a0f845ef8d5f047e18947298d6f0dbe0b9c72c51df817e39840a4814d187d476e6fa82d10d9a476c7b1815b05960b3c1b586df0712477a6e1c4f91a6e2f9c5f58de31b85478e7b58cf2a3c30d6c1ab8311217235028efcd8b1cb2319c1ad8357062242e46a091dd8a12157471f51db85ce1b7a71cce3b0ee238e2817d1271476293c83b90531bba2ac454e8f2320de37545258d53146e3bcc5118ddb22c22b044f28ab91576274c1a383491f3a40ba71fcea50eba38fa870c93521c1476629890c32201464678891272321475e77290cd1f9e42444f489ff224e28ec527907720a637745588a9d1e4641bc6ea8a4b1aa628dc7798a231bb6458456089e52286274c80c90f8a3331b4c3559198a3ab232c66651d38d960f7c2468ea8a0871b2c2259042a3a303cc61f51cf99561bbc0e880e4a39b10a476151cb87be3aa28e4c9ff2245426e36e8f7702c6387484d4c4d9fba313485a51c79fba3ef482f50678db227747019066a38b1b9428190d299b3312c8654bf59c362fd26cdc6231b353ad61c88eb49aa7354c66c51c39a22412a82ac15b20a93a5670d8ce0a26f106489b4bf38da610843088bf31d852fd65fa8e951ab931c60538c70a38342444f451bf949a40aa8bad175216946f662986f0a307105c8c151bb9b3a394a65ec9dd0db2274c89489e5138e380c8b04ccf999e32f26e9ca4f20ee374a82bd0571f9d429e43090a710bd46e674b8fcea36f271c89c50438d96188c1ec9042a36b32fc77751b393fe449a8d8ca2f198132ee4f489ff22463c4465d4f6790c23d9c42f4cbb93ca449c8b08a3b197546be87c8a19200146b687c9000a3572a7c5578ac31bb6351c6a98cd9229a32a455e8abf1aae2a5c79b51a9938e44a274bc90112123ba48b54dc39b863a5a721c6a91c8544a66eb912913ba3b9a5cbc9011dc243e4889902e9d471d5c75150e3a1c6068c8044dcf925624b46e78b969e1f0a0c7f14cc393a227fc4f2912722c2376651d8dd8a223351487e9110a15f02b48574f039e06330a86fd0df19853c167818f04998f437c7824d539aa6331a667cd53199d448e8918f0e9ef3448c5145127a246289a63acc75224d3be677c9126a1c3253c870512591d244928cdd19b0da5335e6c08cd6a1ef43dc3654efd9dfa1b5288dcd45223546568ca86dca15342a436e5165a2ca1b52899d1330d952f3e5e78f78a34f42a436e51a59f0e1b8a5a4cb451691468e16886dc9ec705547b151a19db618e28cfcedb0c752ec67a381c8a2f745ec36a5119a2321b72881d1030d95421e1729086994b344c6524c9f9f56327a8b9d173221d2e265c48bb0a19b43348874dd9949e288c83b8a371ba7414c5258dd299a7334c6ec519da06240028a0c6cd19564504377519b922e407c8669157929a25248709156a08b1b340749044a333130c6fb519782ca01b40b64ed380da3b4a8cac2790572357a8c9c06d207537263658eab1ef237228a9cd1d22a5464651d8f1ca06740cc55d4df78da610a46fb518f871238ca8c6c2171d39462e03f8e34a05f40bc6ec518997ae30f28a1d1431571461e3298abaa22f11bc2b9846b1bc6340278ed031149e3c72836c6cd20da445a8b9d173219946165178a3699ab34446804ee39dc63352821d0430d952f4e1c48bd31c653cbe797857c97ab2f5461e4bf397e6) (q (ReplayFast.packedGroup 6 0x47840be818118b92ec648b901f22ce40a436f830b06ae2a645d886a11f8e157434a90d32136335a5d8c6dd0dc2420c6cd51579e0a455a793c28f1f11426e67d860f0c160f6c605909a9f8f0dac72c830b15722a647b68941138e32fc77b8ef91ff622ec640890f1e02331c80d8a570dba3a4c90686e50b9e37fc5178af123f62f3c55490838746077c62e515995720d5c37286a5197e3bdc77c8c81121e3fec4e386d70b9e37fc5178af106d61b84555811717ea31846ad839b0746183c7eb8f671a662774629900b229e45627f7cf6b1f512f3e72c830b15720d5c1ad8d3315320c4418789c7197e3bdc77c8ffb117632044878f01198e1b5c64c8ac91bfe240468e91e121723f3c6d689d1173607f486889eb1432449c78391fb147635fc5548f17149e435c81890770736414c7eb8f672256070c54e816b20de3d545258a37144644a487c8ee5201620d42b0862307c62f3c90ccc0b2239366e55c89c71eda250465f836b1b1622ec6408ef71df2243c80f91672052245c7fd8f01198e04a480d8ac914ae1b7436b85cf1bfe28bc64886e1155644b408b8b9b18c23dac1cd8fa91ece28648fd919b1b364862656c3e11b86395a842c6e50d4a173c8699085227e114467d4bf59e3644b437286a521ae191c0c1818121a63502896c6e1022e39b2749d20d0dca1b4c352850b1d26434c76d912d241a1b4c74986e50d4a142c8698edb06d6173c34a8d8b025239646b78f6d0dba15bc7d08df7227e489460186df21421b2c7ac830b183e488c5fa512da25a3d6436f512d8dba1b34168920d0dca1b4c352850b0b9e434c76d8c910dae44b436b836b0dba1b34168804b23ea362c0948e591ade406c64880a71f06386c7d48b9d1f7e3d741098b71195a383c7f78ceb1ca6313c1f08ea2a25b1b2c7b98d4522593a4e3698e932105476e8bc8e34a3ef47dc1444fef8d9a029c1b582d1009647d484f8c9d1fde476a841c36b0dba1b34168804b23ea420c36f81fb1eb20b841758305060e38747fe8d251b1a0af411c82bb0256479c12c8b6b16ee32c2841c36b0dba1b34168804b23ea483436f9083173e0bac18283071c3a3ff47e38d811a4a36347df812b23ce08545b58b771e4e05b45cc8bc11761420e90686e50b9e1a9436686df0dae1b741688c9106d6326460d8fc70d9615841f186232106302c7298cfd1e3643b2658cc9d02da2e641118cb117613f1e1b586dd0d9a0b4402591f50dca173c7c180a721e22e741478fbf1b6a0a34144806d16e22ddc7078ceb018a2e4260dc30f1cb13a4e36f86d3085215bc36e920d0dca1a9428585cf06d636340958129244a1b2c74981fb1b6e0af47b586e11a4a46648ec4e938dbe0dac90686e50da636340958941122a240445d8ccb1df22434491856f244a20d46648c81121237e48b3891f1df63c043658129025e2b2454c86a50a1610a47618a570dba37fc5178af1138e3a4c5cf82e106023dac5548ab91f52331c50c88cb1dde40a48848fcf1f624332749c36b19321b7c749920d0dca1b4c352850b0ade10a47618fa10dba173c72c8f6d06160c4418792231bea2e747ae806d16ee05bc81d8d4b183637dc637919917fa39b45f18fc69837428460d8b791ab62e948808ceea3b33b5c90f8d0321413ec649a8d2112563ec47e690cf23b1440662591009f8f3c6c7e34e938dbe1b4c214856f0dba483437286a50a16173c648836b1b1a04ac09492250d963a4c0fd8f591b6e0af47b58edb0dc2349481f91992142487a749d20d0dca1b4c2b786df06d6363409592250d9604bc214850b1f421b7435285cf19221b5c7498edb05c238443708c45207e466461e90a118c62fdc90f90929d270dac6c68129241a1b9436986a50a1615bc2148ec31f421b742e78e5919320c2c188830f24460dac64c86dd192237d45ce8f6b1eba386c0368b771d262f940b78c231f81424e6779093244f3c6c6ad52258ac211146a552238da6142c3528df718de173c76b82d11faa392c78d8e6ca443171c729521f9dae0b446934bf58dba32446fa8b9d051e3dac5fa521d987e336c90dc04304b1486641a900aa42f07746854c599e36341a608cbe31caa42546098c1109e2378c62c86f09d9b319c6c650eda026367285bcc67234932666b78e589d4733846778ea2a27f13fc2b78f5a99d333a489f51e7825e479a6e9cd6f1ccd3c4e7bc8a231e0e448c7898a3b146e40c46e94e939d261b5a900c1ad035230fa906d20d05ce0dac900873b1cb1426e9058ceea3d3460c6ce5201a41a0b9c90086cd009647a41b586dd05a247d48418b9b21363efc1098cad193a3a3c90782851eb9420e168804b06d6391a906d20d173a0a3c1b592010d9a012c84191f5193236d41468213195a42dc876828f1b622e7490086cd00960dac1798ecd05e62e741428f5c9d9b0a2c5ba8b711d9a38d2876cc9d21d9420e90086cd05a21b7285bd20d173a0dac90086cd216e0a3c8418213195a012c90b8e47193a0bcc36e82851eb9485e16886dca42b03a46cb521391763202908c14b1cd5483690086cd241a2e7c17e920f9ffa1b72906d20124121b32905cd371b6548261b586dd05a2427c6968b9b01663d72903cc3b1a2248160b28ed49f073e0c36e520186d647a490086cb0dbe480c36e8b9d05ce0a147ae520387120b9c22285611d8e38cc369856f23f9) (ReplayFast.packedGroup 6 0x375c85689c91092188c2388e12a13b3bd45258a3720ce288a77ad02b20a62ac47918ac11dea2b246ed4fb995722aec83086531f723f0a6dac12b06a93efe36584450ac2188c86a8e130bd211bc2358604a2b33c6c5bc50dda3ce30ec0248d0a985f11147ab83549f37052c61f4e319b7a20cc66491f71d26483437285cf06d61d9436e8a57159222ec64086df040607ec7ac8d8d1b6e286476d830102561b845548ab915321a8472290d31c62454e4198cc91dee3be44878901121224946fc8ffb1e0225048b38f030d9637fc5178af10dca34a491289c90ade40a448b91529a5f31ec0e992249c631b3402581dd05a2462a6ded1f71d26483437285cf06d636f43508e3121021b7c0ff873b03f634bc76d82eb060a0c041838dbb21fa478c6a081991b2e336c7cd8c2e9a5f47dc7ac86de985f0dac87e8d411b2e010c617806d02da071436e90fd23c6066466d819b1a5e0b2c1678bf4985f30ec7a086dca35b3c4477290312359425674090cf21293ade6ad8ebb1d6e30bc6f14e318dca1a841b58e310dba0af47a086df03fe1cec7ac90dd1db60bac1828301060e02ac86991591a4a357c1678b7716d62e648f18d4102da06640cd8d97038a336c7cd86ee973b32cc7284dbd8dc236f417086de9b7b47dc36f873b06d63962611c44514ae20d466491e897d706646a04d7d839e35f2726c6211c9931863708c6117a22fa26b0cf1b1ac134a636583e30c4615842e78e131a524894237846b0bd23402905c60b19de0f8490550818dca142484051838dae158431183e323062fac7298db318161d646118dbc97d71b5c31183e31ca636cc6058beb212947d67598b86a3d335244808ef71df22434491893922ce40a43708d5715563bec77f8cc7159222ec6408bbf9a3a3f3c78ec9d121a227ac8938f071476448c78b8f1ca2d3271c77b8ef9121a248c49c9167205227444f590a115921b5c6ff8a2f0c8e356c45d85e10bd217ac6f18eef1eea286461e83db2002394c87c8c3522d23b925cfc337066a0cec5f490b91ea205ac0388fcb9f9630fa8c8cd7f232148261cd904ca3ef47dc749920d06d61b749048b9f177e1b3402581dd05a2462c6c686dea4131b7436b91f70d96188c2b083e3241a1b942e78c9106d632647298c0b1b6630d45f58cef1c9a348c36682d1241233f414791e8977f1b5c36583e30c46158437285cf1c2611148e9848f09221b7c17086e10d42363409592250ae611bc2358fc51a02302c307865d0cb61bc2691c6d70d960f8c709848f092236bc6918c211ab5393635a86931c9947de749920d0dca173c1b586dd23ee1b74749920d0dca173c1b58bbf009607747c190f105a2029c8fa8b9d051e3efc6da828d051201fc5b58b7701ca33ac0628c4f213a3a8c76d86df05c20c1418386e102da1a8428490d29d471b5c31286e50b9e324464c8e590dbe0c44187816d0aba142434a8ea31c7e335c1f086b50d6e183c305920a977f295c36e89c71d26483437285cf1bfe28bc5788849197e3bdc77c8ffb177e353476d8b9f20fa405c48089171a923d8c4868eff1282248c663893922ce40a456486df05c20bac1808aa91ed62a6455c8f27117628646409152a3ef1b3402581dd1f060b448fa904b173a0a3c7df807f23ed35365df8849197e3bdc77c89c7241a1b946a689170dbe22ec640890f203e3db44a09167205247741b58d8b025245647b689412036295c36e8e93241a1b942e78a2f15e22f3c7e382cf14320a3c6fa51598dba0b2c6578df5173a3daa5fac6ef2172070c0b84d4d977e212452b86dd1d26483437285cf06d6142c352856f1c4e38ec6578f271a621a4c50c86df15323d8c45d8941201e48942278451106a35345648e590dc20d6c185831117ea45647ea8c391c852efe4248cbf1dee3be47fd8a570dba271c7498dff145e483457886e506d638c45648bbf1db62e7c8ab8b9f1db62b2477b8ef91ff6295c36e86e50b9e37fc5178af106d61a9484490d31c8a3dac4808d311a923d8c48686df153225046c682e106020c1c09791e715522ae47d48dad117601b450c816f190227740cc819712123f746445157922e1b7c6c682e105d60c04097812b0dc22aa47b58a9915723ea44a088bb0d42286464090d3121e407c68e8f0122ad2efe90686e50d6e1ad47498e31109232fc77b8ef90dba271c36b8af119220dac64c8f6d1b1639644a08129117632044878bbf241a1b947b68941138e212465f8ef71df23fec1b58d8b117632044878f01198e04a480d8e590dae326456486b70d6a3a4c7188a570dba173c6ff8a2f15e23b5c16582cf1b36212465f8ef71df24834372836b1b1622ec640890f1eda250480d8e5915921adc35a8e311ff6173c6ff8a2f15e210a47ea90751e36183c30986df18360c2c188912d13ba2fd45549085227a47847af8a18a27b0d6c1ab8d3306162ae454c89c70dae240485c91e11212060c6448d15229e314c7eb4d9b922e407c8b390290dbe0d6c185835715322ae46cd86a1179e1574869913d0c6a18dc67d90a107b63d3c6058db31f8a232c8678dc31dde183c6908d5b219a191c7e78aa9221228640fe8fee977f37d45ce828f1eba3dac50c8c4516ee2dac6578d25177e2ec45df8a191176250490686e515921adc35a8e3114ae1b742b79225106a1b7c187830b06222a648ac908502de))) (q (q (ReplayFast.packedGroup 6 0x3a4c1b591eb222a362c0948ef1241e3e0c88c8d2d1f1a1b2c6a285611fc21b7c7ac86d707c63b2c5f88c0b1b662f9c6208cef1852164475c8f3b19f93c3e78782e70dbd3c3e7878283050a3d72787c36b222a47ac6a386cd05a23e0c69686cb1a8a02cc2b08f0f1eba312436f90ef0dae3dcc1f18e5118162ffc6528f3123413c3e1b58d470d9a3c3c62c82d11a5a02d40598d451f061b2c88c8fe123d6012c36f8d07232e1b84365856123d61aac80990ef0dae0f8c7658c0b1b662f4c5f391fd188238646148ebaa32f1b4c1c48ec69e633cc431f51159ade396270ccc6f18f6146c735860319de0f7470c4c599e36427a683c6df0d96158487786cb0dae43541f185df082e36c68dd8d729e1f351c36682d11a5a02cc7498f0f1eb9351e6a382e70dbd351e6a386cb088a15846d8867b0cea1d94749836b23d63db472c8d8b1c4a35bc7788c7b0ade1b4c68386cb0ac2111489986df1eb237b436b4d078dc2341c787839f022e3b5c7ae90d91a5937b686a83e3082e302c7d74d479a8e0b9c36f4d479a8e36c4338867b0cea19e435b86b51d260dac8f58f6d1cb2362c7a78d6f02523bc46fa8ed705960b3c7e18ded1b620dac6c58ef11bea0b3c1658ed71f0639646b78f6d1a8e47ac7a7867b0cea19e43b286b70d6a3a4c7a3855d0a6a316436f8f5906ae0d6c1c4911507120dac6c58ef11cb235bc80d8e931e1e3d748ad91971fb20c3491151159c96056c7ef8d2717ea01b47ae8f8d1faa33fc88a8eb69bdb352c63d856f0da6341c36f8f5906ae0d6c36b8ded0da60dac6c5812920363964787839f1eba05a46f48d9f061238a26f6cded1f1a3d747b581691a4e05a40368ed5071242e40e18d1102ee1814689860b182137b67e18d5b1d6e183c305920b180a3042714cd1121ae3c6c67f4d078da61b846838f0f1e363d742ff81691a22367a725ce4b0da5349e7ef8fd698b30dac6c58ef10252406c3708f0f1eba3dac8ad8ed51a222de462c8d269a8f351c17386de9a8f35148ca8a190a92250429c85470a7a36c433d86750cf21d9435b86b514ae3a4c1b58e591b1635bc0948ef1185a0a947c18d5f0dae271c76b82cf10920b0436f8a991a8e0f846d984f91c5213d46f18d110852356c3698f8d1eba05a476a4d4786d639641ab8445106a332477b8ef91ff6362c45d8c81121e3c046638fc31de237fc5178ac91d2641846a38fc306d6362c77881291cb235bc80d8f0f1eba37b47d78fa1073e05a47d94ded9bda10a47ea90751e36183c9058d071f4137b6369839f02d237b41848de89a8f1b845548faf212a3e846a4815b1fbe3d9c805890b124a37e48b390291a8e10a426090991f4642826a3c917219a3f3c4e890d113d6449c7838a3b1afe3c5c527903120ee3c7c8298ab11582376c6a38ccf229a32a455e8aaf153a41bc5258a37144644a487c88cb199936c66d882e70dbd3ebe677912f188130b67a08cf2a3f3245c3698ccb1df215842ae8835120233248fc4db19b6243bc36f4cf78d9611142b08c0b19ed36c61b586df1b621b2c9018283050a3d726d8c6df06d632646d891eb071230b414182851eb93fc62a28bfda3324282616c6d71f0637d46168ec71c663b5c67a86d321fa37dc2b784291812487c8ff8605089e114429c858f19de30f45fe8be29b631b7c6d88e9306d6480c1c486cb1d8e38cc6fa86d302ca3b5c7f8842916f23e347ae4d059a0a04cc7d74fc7997e33244248f83106533de365856119ed2efe4e3894122ce40a45649213177d2f3e37285090d2a38e25c0cd97170230fa8e8c6cd20da47428ddc6d7181646ea751c311061e3502793cc431a9d40ae7408d20a0cf1a846dd4feb80e245ba623c157188d30be0388ec89b7b30ec6d68c469c631b9471086370c6a3db4850900e9d270dac749920d9d9a1b7a648c6a51b2a0774369507f8dca142c83f4d4d9a8205bc7aa90d4a3ef060c0c08d409d273a4c8fb86df1a9a3244749920d1c621b942e78d4d1db641f480b89171b7a1b7c17086e10d4238f454c830115722aa48fb820314321cec701836b213a04ac7324c918dba1b340ee804b05d607ec1688e1d231638d403f8e111cfa08f467e509d9a9220cc6648ef71df22404486892312723fec77f86e51bfe28bc57889411a52459c4e48f0320523c249098d7f1a3a3c447e789d121a2449c51d8a4f205a42726a6d1f70dbe3a4c6a6836b241a3a4c6de86cb1c621b7c54c91f70406286439d88331992158470186e50b9e28bc5788c91088a44cc61785090a2e142c48089171a9236d44a08ddf1196484c68e8fcf1fd60dac8fb86df0e7636f43658e311b6a48343728561185e1424749850b106611146ef85cf15e219b47df89c915320dac39d8db51bfe28bc1018a191a92245c6648ef71df22404486892312723fec77f894122ce3c0c70190291e1235fc78892131a3a3f3c4e890d1224e28ec527902d1592419c5118a37149640ac8298ddd153a295c8374feb9fd6184467790611d023c9c3508e3d19f60f5c45d8ecb215a11bc2358ea315513c9e4658d49122e380c5178af1155622ec8564d4d8dba1b340ee804b03f60b448c590509d47191c5bc50ad9bfe20cc6648ef71df2243449189391ff63bfc8b38f0321223c246bf8f110d9640447778d211dca43e44e990d1224e28ec527902d1dea292c51b8a2322c2) (ReplayFast.packedGroup 6 0x3be47fd8cc91902243c7808cc70dae2aac6ff8cdf143228bc5648af117da3c6c5d082191eba2ddc5b58c15210634548cd900b1f3a3d9c1cd91f097db1b846ab8ccb1df23fec6648c81121e3c046638aab1bfe28bc57886e51da2434c4808909124a37e48b3902922123f3c74b900b10c2217c834846908ce2fb424b80ff1b463094620912d1f413f8e1cd8dd0a4131b8408b886110be41a47b380ff1b4648228f9c42906b61b845bc8f1b225a413c184830d17d206048f94d6d93ba322268ac6e50d4a47147228d5b1a62184c85c8bf5066e0e6c68a4c158da63e84352920b1ab5465e6a386e50eca1adc35a9197182a35b47f18edb1f8e2b2474986df216e4694170874502562aa445d8c8120f61b2c372911b1e9e15848998a570b9e1a8454c90d31c8a41cc50c9152a0f71b5c3728d290b9e41ea7f1c6cd05a234b405a80b31c221b7a6b6cc150dc20b8436f51538dca1a4436592250ade1b4c7dc9152a0e71b2c2f985ef056e41cc69f4c15a32e1b2c88d85611a8e1b943b286b51d260dac8f591151eda362c71281290dbe3d6436b90d507c6188c20b8c0b1b663b2c60a8be7184e31042c88c212376394c2df85c11ada1b2c36b86231fc63ff436685cf1a4535b63708d6d23be1b341688cfca3bf11bc2358600a32f351c3728fc71dee3be47fd8ac914ae1d9435b86b515e2173c7c18df50d9a3b5c8cb8edb0dbe42dc8d282e905c20bac097812b23ce3dac3708aa9128222ec7c48d5f0d42320450c82bd15323f0c72290d3121e1b5c4e38d310d222404036890923be1b943b286a121a601b454c8dff145e2b2452b8af123fa35246d68da51f26478c6888fdd213242844ee91ef22ed47f635086d31fe210a484c51df9e9e453c8ef8dff145e35246d28d111a0227746f191871911465e6a386e51bea3b5c7c186cd0b9e3f1c77b8ef91ff62b2452b87650d6e1ad45788e9306d647ac88a8f6d1b16250409488bb1902243c78086df15323d6436b89c7198e465c7a791fd0c4a357c7b58f8d20f21b8435086090bc230347868e44a3fb351c3728f6d1f061b341b591eb232e3d3c36f8f59138e1b5c54c8d8b0252406c88a8dff1bea0b3c1658ed70b9e3f1c52b87650d6e1ad45788e9323fa19cc3378dd91c96311450c8fa91ed63e3483c8cff0c1210942f38de319f60f6c72985c7186630c461a8fc5180a325a622c5cf1f8642541b591eb1e9e3bdc77c8ffb117632044878f011282331c6ff8a2f15923a4c7868f5d188a33ec1ed8eb906d639641ad83570aba42e47db4eb99a96302c2b7920b11961824777909a9bb33f1c77b8ef91ff60dac6c588bb1902243c7808f6d12823d644e38cc70dae04a48f58f830d9a28bc5648a570dc22aac7f18d571eba3dac7c48a191bb23e2450c8aab1f8e3bdc77c8ffb117632044878f011eda25046638df51dae3e0c3668a2f1592295c3b2853523f23f54214806d1e363ae490f4dd99a9615bc3698917203e466c46591671dde40a469091fb1d02433c67051fd9a8e1b947b68f830d9a0dac8f591971e9e3f1c77b8ef91ff6362c45d8c81121e3c044a086df1eb2271c66386d71cb20d6c1ab8a990252406c88a8df5059e0b2c76b85cf14ae1d9435b86b515e23a4c8fe86a11c9639148698d330d2224048a790b9121224946fc916720523c246ec8a191f5217ac5e98f6a9bb3250477b8ef906d622ec640890f120224244928df922ce40a42e786a11f8642548f58f4f1ff63c046638dff145e2b246bf8f1120623edc6a5856f122e232c68e8eef1f9e34844e88ee521a243e489391291bb147f68cb8d470dca3f1c77b8ef91ff60dac6c588bb1902243c7808f6d12821b7c7ac89c7198e1b5c54c812923d637fc7c186cd145e173c5648a5715e23a4c3708aab1fc6355c7b58f89143247f46a386e506d6362c0948e930dc23f8c7b586df1eb22a647b68941222a37d416787650ac214d441a91a0a3fb352c2b786d3122e407c8cd88cb22ce3bbc8148d2123f63a048678f3a980b301472b509b8c8e19046908aa91576466a786c8bb1f1a3c3467f8609084a426a5e9cf8d0c113ede45d901b15923a4c7a38f0d1eba36b47db4f0d9bfe28bc7c690791e1a182455491f9230e378a79dc69519c1465e6a386e51f8e3bdc77c8ffb06d622ec640890f1e023db44a086df1eb2271c66386d71cb20d6c1ab8a99203644548f58dff1bea0b3c1658ed71f0621243668a2f0b9e2b2452b87650d6e1ad45788e931a8a113c29e844508a214e47c488351432465c67d86e115563f8c6ab8f5d1e763f5421490751e36482c7d08dad209e062c76a51979f061b3422288351a8a1b5c1b58e5906b60d5c80d91eb1bea3b5c37285cf1d2646843508e4b1c8a434c69890b9232e31247c690a10c1247bc90551979eba36b476a8cb31a222f8c84c8fc51a0f47bc85051a19f1228647e38ef71df23fec1b588bb1902243c78089c7198e39641ad83571bfe37d476b8f83109228bc37285cf1592295c5788e930dc22aac7f18d571eba3cec7c186cd0dca1a947ea84291c8a3c6c83a85e500da3ae48ff4f3b8da6466c08b900b1ece0cdc1cd8e6e9d7336940c5904ea41f1b4c0ee918aa417183c90552198aba106c1f192189e1f456c8c74d059f1a3a7410b8b791a2210a46828db89a8f351c3668f0f241e0bec17e83771ff9483e6a386cd05a2)) (q (ReplayFast.packedGroup 6 0x111441a8cc9190224244928df922ce40a47fd8f01198e2a646ff8cdf143228bc5648af11c561b9480d836b1b1604a435090d31a92111441a85dd1c8a1a446988e590dbe0d6c1ab8a991bfe337c50c8a2f11763db44a091eb15922bc474989dd22da10a41ad835715722aec18683450cb2194c8fb8f51241631746808fd70c5a46f28b6cc151552420c8b68d131cc6428462485971eba36b45b58d149c57402c48b8e971dca3f3c87c8f1393a244a486889eb1e25341e430885f08d2119c24b8fc51a06341a60acccb1df224044868cc9190224244928df922ce40a47fd8f01198e44246448fcf229e3a5c80588610932217a7f8c5390a7a1d9435b86b51fe2165c60a4bed9a8e1b941b58d8b1176332c77c8ffb2036465c0948dff19be28645178f6d1282396488a91eb0bba2b2452b87650d6e1ad457886e115562fb4366884b00960b4405390f11fea32fc65782bd0582320436b89c7121e3c046638e2b0ce619bc36f83571aae2a6474d86cd014e0b4402586e106d6450274dc6d3122a248c7da9167205244247e7910f201620d42b080c7191a31ec6a588bb19963be47fd8cbf1902243c7808cc71bfe295c369891512463ed48b3902922123f3c887900b106a115c1f18e9b1b1e482a715c6cd21e2029c657901b06d6362c0948cdf143228bc7b689411cb22b2452b86df057a271c16086cd014e0b440258aab0dc222ec1b583571aae47148a0d08303ba45048c58337174244b28e2cccb1df23fec4258cbf1902243c7808cc70d9a3fd46ff8af10dca1b4c48a86a5238a248c4808fb51212459c54c891f205244247e78e97126a402c6e7883503c2031c6464bed97da3d6436f4e6f8bba0dac73784291dae3f547158d609cdf34947b58ba11c912fb655586e11a8e1b941b58d8b1176332c77c8ffb2036465c0948dff19be28645178f6d1282396488a91eb0bba2b2452b87650d6e1ad457886d7138e2fb473786730cde1b7c1ab835b1aae31bc8419209153234cc0538f6b10922e8465f912d209e3204184830d121e3c04663919b227e47da8cdc9172336407c8fc900b22ce20d481483e30c4647ec605921917923382699ca9906d639641ab86e121060d6c9048d57138e1b5c5558d8b1176332c77c8ffb1bfe28645178f6d128247ac5648a57195e34cc74a83570dc2420c1ad9209022e355c55588bb19963be47fd894106d647ac89f856f120248946a5890d106a3d1c7808cc9198e320448489251bf2459c81491091f9e3a5c805884900960b445cf904d0736062c8e74e95922e3bfc66391f911963a5441a83e31ca2302c5ff920b1ab6407460e841b1e6131be36b901b06d6362c0948cdf11763db456486d31bee44fc2b78c0312023e84637858f233e18f47958ca69e63467c7988ca4973f0ce4184830d173d31be4e3894119963be47fd890d1e02331c1b591eb1e9e1b5c6ff8a19145e177452b86d3122a37dc2b78429124631bc9128fa117e6487c41a90b5199232044848fb5123e459c8148f0919ae3dac5d08e6d13ba31cc7248baf1976010c865914699af1b5c70d8cd71bc633bc1f092209cdf351c3728f6d06d647ac5f68f4f138e2aac3708d8b1176332c77c8ffb2036465c0948dff19be286451789410bba295c3b286b70d6a2bc474986df1aae39bc3708d57138e1b5c5558ccb1df23fec6ff8a2f0dca2b2452b87650d6e1ad457885610aba20d44808cc9121a2a646408f011212331c4928df923f2459c35290291c8a1a448a78f091afe3c448188dfb20a641dc5278a3b224e27fc4ee89e89cdf352c2b786d3122e232c54c8e6f014e3dac4248ba1197e3b4464090d3121e407c78091671e0a40a48fd4e6f8dca17741b58e590dc21b4c08b8a9906ae0d6c8419209122e355c4e386d71556362c45d8ccb1df23fec80d8129145e337c7b68941222a295c5788caf1a663bfc6638e95106a0f8c7288c0b1a26482c8b6866b1da2423480e8ba11cde3d5420d8f5d06120cdc5bb8bf4a2db0d6c8698e451a6245b473a8fd70672070c5cf4e95922e1b4c4e386d71bfe22ec6658ef914323db44a08ac919923204777890f203e466c8b3910d1a4240a44248e81219e47ec16886951d292fb636b86e11a8e1b9480d919706d6362c0948cdf1eda250472c911523d617745648a570eca1adc35a8af11a8a14f42228539195e20d45f686730cde1b7c54c835706b645f437086df1aae0d6c1ab8a991176332c77c8445106a3324640890f15563fec1b591eb0bba31245d090a118062ffc6368e55210634cc896904f06120c345f4814f11ba35b469088cb1ddd35b64e38f01198e1b5c6ff8a19145e242c8cd842923ee14a489b852b216a35b28becf5d16e22ddc5b5917d2106045c83d884900960b4423c81dd239e47cc7f1507b86ae0d6c9048d330dc2355c4e388bb19963be47fd8cc91902243c7808cc7155637fc50c8a2f20f6271c45d8ccb1df23fec6648c81121e3c0466386d71bfe286476b84691c362774430900b121624946fc8c8922ce27c44f990290b9644247e78e9722d6338474088cb1db941ee80591f3233545f6636917d18292fb665786d70dc20dac37285dd14ae1b7c5f6884908f211d484f8f1b174230547ea85ff1eba045c0ee807f211a2ddc6e84bed86d61b942ee8e592036362c0948a990dc2355c1ad8357138e3db44a088bb1996) (ReplayFast.packedGroup 6 0x1b7c7ac89c70dae39641ad8357153222ec6658ef91ff637fc66f8a19145e3db44a0911523d617745648a570d6e1ad457890a11e9e42147f885610aba14d47ce88351202029c38d82a31ed633246a4890d10922e846408f011212331c4928df922ce40a486b88bb19963be4480890d1992320448489251bf2459c8148ffb1e02331c3508dff145e04a42ee8a571cde27746398fb1008604dc4f99027119623742e58de31dde34846e28d5b1d2e191c7e79136a1af245c68e8fcf13a243444f591271e0e28ec6bf8f17149e40c483b905322562a748378a4b146e288c89490f91dca402c430885f20d203fc8a191f91552420c6d190d69f3b0dac8f591151a8e1b947b68d8b2036465c0948cdf14322fb43b286df1eb21b5c4e38f13210a18dc31a90a11e9e19bc72c835b06ae2a6445d89410bba2b2452b86b70d6a2bc47a3855d0a6a3e7442481dd05a2012c80d8c7319fa2e845d38f5d1b5a2dc45b580e5242a38127cecccb1df21574480890d0ac220d46648c81121224946fc916720523fec7808cc71a921a846ff8a19145e0dac7ce86a1143210a44ee8fb1204e453c6f18d5b20ea191476b85291c3614bc5fd90b49f3b245c68e8fcf13a243444f591271e0e28ec6bf8f17149e40c483b905322562a748378a4b146e288c89490f91dca402c430885f20d2125407f849722863ebc7ce91f8a0271b3402582d1014e43c462c8e1b195e404c0ee918b1742427a809c8bb19963be47fd884b197e32044878f01198e1b347fa86e50cde2a6436f86a11bfe28645178ac914ae1adc35a8af10da6245480989231f6a459c8149049109632fc64086d319963be4487891512463ed48b390291ff63c0466386cd1fea1b945648a5715e215842ae8535106a24048058e971dca3f3c4e890d113d6449c7838a3b1afe3c5c527903120ee414c8958a9d20de292c51b8a23225243e46e690191b9e42ac0f0910920962aa468886491a1d41268248835201643347e789d121a227ac8938f07147635fc78b8a4f206241dc829912b153a41bc5258a37144644a48a591c3120243e46708e8123a933869058ce1203a14645f15137955244227f8c6370c6a428435088bb19963be47fd8dff143228bc4a091eb1592352c2b789171196330c4248cbf19023bbc7f8890f203e44dc6748f011e0a0f6c605920b1f5e356c867909a9fe3352445d8ccb1df2240448689231272459c8148ffb1dfe331c6ff8a2f159232047778d1d1f9e274486889eb224e3c1c51d8d7f1e2e293c818907720a644ac54e906f149628dc511912921f23b946908fcd1d02433c9058dc51ab63fc48fd4cc398b2120c23e8cfe9fe3191c55450859a8e1b943b28a990d42465c2ee8af10da637dc21490850c8a180c480860f1fe13c4e6a386e52036465c1b58d8b02521d945f686df1eb2271c36b8e5906b60d5c54c86a11176332c77c8ffb1bfe337c50c8a2f1eda250488a91eb0bba2b2452b86b70d6a2bc48698e4512021a444868f01198e3c4c6a386e5232e177480d836b1b1604a45f686a10eca391434890d312021b7c7ac89c70dae39641ad8357153237fc66f8a19145e22ec6658f6d128244548f58ac914ae1adc35a8af122da3fc46618d45195e38aa661cf4f229e277466192251a9620d48de90f31f6146f66a386e50d6a1adc3b291970bba0dac8f5901b1b1604a466f8bed0dbe3d643508e45195e38ac7b68f4f13ba1b5c348914f138e250445d8ccb1df23fec8698901121a3c046638d311cb20d6c1ab8a991bfe28645178ac914ae2bc42b08535106a33246408909124a37e48b390291e1235fc78890311d863ec4424804b05a2077467e909f174e2e847ae8dad16e2478c7cf4f138d9a212c02582d1014e43c47fa8c59197e32bc6408909124a37e48b390291e260dac36682d1009607748c58ba1213d3c4e78985610ab620d48a7900b1e123a5c6bf8fcf1e22274481890d1224e28ec527907720a644ac54e906f149628dc511916113ba2792789c8bb109632fc6408909122a247c3698ccb1df224344928df922ce40a43668ff51ff63c046638dff145e41248e18835126a402c7e78f1322971b4c48a91c3229541261f180c71816383c9059048a3871b346e68dcf241607848e1860299873be47fd8901121a3c046638f0b1afe3c448188d490ade245c465892311a624e48b191671a3a40a47e789e919853fc635a86b70d4245b44a088bb19963be47fd890d1e02331c6ff8a2f1592295c3b286d3122a3fc42b7892311963d3c4ee922511a6453c785883522c635fc66489091f6a3c448b3903120523b0a8b6ce81219e32843168fc49f6335245178dff19963be47fd8901121a3c046638cc9190224244928df922ce40a47848d7f1e2240c41b589e913fe449c51d8a4f20ee414c8958a9d20de292c51b8a2322c227944e88fcf1d2e402c430885f20d2125407f849722863ebc6448f9d989e2aa47ce90831b46086486bcf670736435a761cc811bfe28bc36989150852247c46589dd1d863bbc4f489ff224e28ec527907720a644ac54e906f149628dc511916113ca27447e78fb1221d38ae6a386e5232e0dac3b28bed0dbe3d644e386d7222a47ac2ee8a570d6e1ad429c8ff11c56212462c847908ea33fa715c6e50bba0dac8f5901b1b1604a43508d0721a635247b689411176332c77c8901121a))))) (q (q (q (ReplayFast.packedGroup 6 0x444462d92009c3f05fc0b84e9d9d3a3e3470f8eb7084a301c7be8c3c99670e241738d1319663a440ca8d2699f334043048d111f1a48148f351938d9a1d746a291971d8e1b2c74986df0aba3c3c2e783891de204bc17390b71692479c8ad8ed523263f646888d131f4233e47c58cee976746348f3515f8256391471f86cca4031b5c6f592011a823814085915e9c8b1b747788ec71f061b2a5fece351c8e2dc45d091e69d8f3bc488d8f56a41f04bc09581291bd2403c7d386d29e1f0e24173812f1de23c3c9078e331d8e31243708bfd1e993c3e173812f1de23c3a908c10f242135467b68d509bc743f40aa8c0ea26b3f0c3028c250c1e182c89a8de2a2a741fc369836b02aa454c5a280491c89401e36e9079200d454e37290fd1b5a38ec10d8ed097db3d5c5f68f6496bb344c0b74b6b86b2097c6f54b4b968e2d2c5b5520184b609849004c2da2b6428a903cc491a063dac903511182c644446164bf99ed630b2717ce2f17f12dae17e8f5c9c8b41fc36986e521fa36b471d8f65025e31ec6ca520d9b2e09ac85c4f4d82be3d32726c5631c99351e7b58d5ea32f465c36e51938ac2464c36550e38c263402900d20121c52fb663d8c86997b458465e8dcb18fa432c87c4e078dae302c6ce8e06a41f1b945a48f0ea3d7077470a5197a32e47ac5d18edb241e2fb44198cc91dee3be47fd86cb0ac2351c37285dd1592295c3b286b70d6a2bc4749836b145e37fc35086df1532483472290d3234a0b8417587451a621a44480812f0256479c5548cdf121a250445d8b7516e22ddc5b58a191e02320448489251bf2459c7818b5d0dca1a843658561088a3d3c899915296bb1b34425804b05a22d746928e35176607740e881e1026a23744658eef1a42443c7e7909123022f0432d8d9310c22e5c4e990d113d6449c7838a3b1afe3c5c527903120ee414c86d8ab120de3c8c5258f7f146e2b045118d9122520aec4e34bc197660f8c7288d131cf205b40b78bc1177a1bbc5dc8cfca3031b5c4e482bb230147ae9078bed0d9615846a386e5232e17743b286b70d6a3a4c1b591eb222a3db472c8d8b02521a8436f8f5906b61b5c1f18c0b1ca2482c68990410d9a012c1688c590c0634448848ba11eba38745bb8b6b1c6a31ec5d48d4b0c6e18d46b34ba98dca1a8472290d31a6239d41918ba919614426168804b1c8d483e5f686cb0ac220cc6a386e5232e17745648a570eca1adc35a8e9306d61b8455586df216e46941708db7025e04ac09491150dae271c45d8cdf12820f8c3118a19145e302c728920b1a264104366884b00960b4490791090cde2ffc80e8d5d0836163c798510999923bdc77c8ffb1902243c7808cc71bfe355c5788e4521a634c44808e75153224244928df922ce40a48848fcf1d2e402c430885f20d203cc6d150418d961b5c31183e3244a384c67b846f08d630866108d1ea41f1b3476886a51742483a5f6cd470dca465c2ee8ac914ae1d941b58bed1db62e8c820919717da2e8c76d8d470dca17745648a570eca2bc47498f131e823c4c8cb8bed17463b6c6a386e50bba2b2452b87650d6e1ad457886df216e469417082eb025e04ac8f38aa91ed6337c4a088bb16ee2dac6578a2f1432332c6ff86a11df22a648698e451ff624046988691121a45b4780916b1a92396c6a386e50d6a1adc3b2919717da3c4c36f8edb05d6469409786a121a617747228d311746479c5bb8af114ae2b2485b82e1025622ec66f8a1915322404348916d22d6478c6658ef91ff624347808dff145e3dac6578b6b16e22504554856f13ba489441a8cc9190224244928df922ce3c0c60a8ab91b7e0c0c8fb816d02de07140be8c5d2171305660a89c71c060af478590f11afe212478890311e3e3dfc5608ab120a641dc5278a3b224e27fc4f490911f9e3a5c80590691a0e336c7374c159202332464089091a92332c77c890d1ff6305464488491b96012c16881dd1f3d396e48b89231272459c7818cd91a3a3f3c5cc90912212271c7018f091afe3c448188f1f1efe2b04558905320ee293c51d912713fe27744f44f418dae272470182bd1e8222ec8788e5b1996212477c8cbf1ff632044878f010dbe469417082eb0e8a38440958aa91ed6323c6f58b7716d625046578a19145e096c6638dff0d42277454c90d31c8a3c2c4808d311afe432c4848f11124a37e4644903122ce2e6481486d30ade3b0a820c6cd00960b4405390f11b0232bc15e82c11432271c82086e115521b7c8d287450256479c517894111762dc45bb8b6b0d42412c5ae90d31c8a07740e881e1026a039c07480c51a6236445c8816d238a30fc181826718ad410617086de97332ae455d8303068e19640b68b9902de07140cc8d971b22410402182cf0c22489c6394cd99996458c46588d2a2d7332c77c8ffb121a3c043508dff145e250455486d3122a37dc2b784291246232c4ee922511a620d48b18cc91f6a24247779167123e3484781916b1dca3f3c84889e91e0e40146bf91271e2228ec8188a4f20ee414c86d8ab120de3c8c5258f7f146e2b045118ab9157632f41a386570c8643e466c8d429e271b845f682e10dbd2fb66a386e5232e17741b591eb222a3db472c901b1b1625040948cdf17da1b7c7ac835706b61b5c4e38f132026351c3728bed1e2618d431b866f2036465c1b58d8b0252) (q (ReplayFast.packedGroup 6 0x1b4c48a8e31123e1b8455585cf126a355c8af8fcf1bfa2a6450c8ac9216d3b4e03d8ec8a0131b4c12e86e12106045c804839b18c13e864808445106a332477b8ef9121a22ec6408909124a37e477d8f01025625048b38f03025204bc52b84511a8a422c57886e5232e3e842858d4f0da6245c6a48d1d145e3f3c6ff90911da6337c50c8caf16c62a6456489dd1c2e27a47838d7f1e2240c480090f91dca34844658eee995f422c3728d4f1892479c5b886cb0a161b4c03690fd0dbe1b8484181171afa3acc0e286d30dc2045c1b58caf1cb2308c6304ed3825625044808445106a332477b8ef9121a22ec6408909124a37e48b3908b0dca3e8428586d3122e34747e790911d261b2c6ff8a2f08a2353c62491e71a92145469a90fd1df63c047818a57089e351457886df232e3b4c76a88491a222fe467d86a11a062d8c54c8ac91c7a277423485eb13d2218450c8f07201635fc8d64bf98d961b4c1b586e118da420c0e181c517f21b4c37081171dae0b2c6308be9211a45647364c2387363f5a759c6d30dc2045c84186cb06d63814759819b056a3f5c72c4eb38dc2381475981991b2e368c10c8e6c9f4304ac4a08c67025204bc222844f08a2351484586df232e3a4c71f8f471f4228bc6ff8c2321161b9422286cb1f42173c8cb8129025e295c6a28af10dbe38c483f8d3118060dac76b8fd51e3644b482791f7061a3962601cdfd1432300c424804b08f23f5478d8c7298071b2c3709083153220d49044c23a0ce31b466f8a190dc2245c5788db7138e2a6461150f58676336c87a8da298db1b8408b9083025e1b2c1b5907923ce36b40368ed51c0a05e40bf8de71d660ad41608c60a0cf1b9467d9066a4132b243708d57155624046648ef71df2243445d8c81121224946fc8efb1e0204ac4a091671e060dac72c8db706ae0d6c4e392092052402c8dc90b69f43465c0958c671c7e156c2b1875d21161b9436985cf202e41fc7d08c6d0d4a1a446018efd183a356c7ea860b19de18bc23b84690de20f842e38e9897f337d436550b7945e37fc78e515f8da61b9476b8fd5202e31b460e8c031df9422e36e908b0d9a457c85b84ff0da607740258bf90d961b7c173836b05a2439488d8ef1234943967b986d706ba0d54778918b189243941eb8f711bd33f8488c50b78dba1b7c8d286df05ce422c36682d1216e0e240258bf90d9615848af90fd232e3a4c1b5812f025604a47788de9223638cc83190150da6462c624918d1a9e0f5c7659203193236cc72892111a2647446a6817f1c6d480e87786d6a1171b7436f91a517f21b7c17390b707121b2c2b0844522be43f48cb836b025e04ac094908b20c637a490186d319ea0e7c34086e11b8244cc3658c991bd9370687786d69f8f1b346468ec719d52fe636f91a502521b7c1738e930dba3bc46fa8bf90dba3bc47c186cd0256319c8af90fd0dbe0b9c8cb8fc723ba0e247194bf98dae0d745fc8dc1049637aa7e3cfc706d61b7c17386dd19323bc46fa82cf05963b5c6338129025e457c87e8e9307123ecc7198cf50a161a0428a85170da63f643709207187a0f6c6598e509f8f0dac36f82e70dba32647788df5059e0b2c76b8f830d9a319c094812f22be43f47498f470aba0e247d98e3319ea142c34085150a2e19fc7e186d31fb2478c3709207187a0f6c7e38f6b1f1a46345c08c4b1f5e32cc72b8c0718263aea7e3cdff145e04ac4a088bb19963be436e8ef11f8e3204487855d120224244928df922ce457c36f82e721fa0e24719850b0da6245c68e8fcf21223fec7808f031f061b343408fd90dc227744f48f07200a448c788812f02523ecc67a8df51dae3f0c84a91e31fbe35247a382cf14ae469c6798d5f1432271c1609127238e28ec527907718d2232c7778d21159243225c9cb931d21476e07580ed19d6042c7488e7506863f5a617d20d1a812ef6366904b1c1e074407680e919d6042c7488e75177a3f5a763cec719f92e3e5ca8b8f028d2ef61a18bbd17760d046758c2f187d3e5e7cb91daa2bf1b7c1b5915f1b1935ee366804b1af645e46464ec7974e391a67fcc5919fd457e36e86df216e465c749915f1d8e39147788f470aba1b2c3668df5059e0e248888e93232e1b7c36e90b722be157472286cd1d8e1b2c7788f0f071237d416782cb1dae3d1c09582e706d6326490786771e9a3a4c8cb86df0d9a3c3c228844f232635d27a6cf651e9a403c63d8fb30da60e6472c835706b6349c5fa90b900da34148f3520f86d61b7c17386dd1932465c76386cb1d2642dc8af855d1c8a1b347788f0f0b9e0e246fa82cf05963b5c2ad85631e8e04a4095812f241e0dac36f82e70dba32648cb8ec70d963a4c85b915f1c8a1b347788f0f0b9e37d476b8129025e3514228844f23261b84350903519f2481c2f290a10dba465c76386cb1de235146af82c3025e04a46798e450d9a1d741b586df05ce326474990b722be157478785cf071237d476b8f471c961b7409791971d8e1b2c0948d4519e63914366875d1d261b7c7788f0f0b9e0e246fa8ed705ce2d248f3915b1daa3ecc7ec8d1119ea47fa725c6e10d42392c8f78fc502b6478c62583e11702394c5ef8d11240a2eca907cf651e9a403c2b9920f1f661b4c3478fc31fb21a443709207196632b47d791ef1d3a3dac8f3806d1c3e3b52888c6d706ba) (ReplayFast.packedGroup 6 0x43448918f1123d243746d6806d1bce0e6c5fa8c551942348477290f922523de451d8a4f205a3c7c6ea8d531de6376c5608ab120a6295c83b51e98dc228bc8438a1914ae47a26bec12f0dc20b8408b8c471ed643746d68c6d00da2dc46be8eb297db1b7c75a8d67232e422c3728b591ec6403c37082e1022e420c1b58ed705962fb487e8c61211a0e6c7a8912d1e36092c10c8b791a2235f43778fd718ae05446cb8ce7026a399a5f6c2cb0dbe3ad45ac8f6321161b9437082e10b9e420c6b3919706d63d945f68c7b008609348968ed1066a2fa46d18e412172070c07a8b9f1cc204dc6724bed9d261b8436f82e116b2311c5f682a320f23daa5f6cf63022e359c8cb836b1eca31ec5f68d0b16b23d8c6b3919721161b9480782d11092319c69c812f106a1b7c37082e12106311c5788e9318da337c52b8a19153248227a8c33506720cec5f490b91ea2070c7de8fca9d6b0d6c0e28eb496b31b7c37082e11ace422c37291970da63db48074d67a1161b9436f91971d260dac6a28d671db60ba417087450dc238843698b591ace422c36f82e10dc21b941b59099109211e423a8cfea133465c6b38edb21161b7c17086e11c421b4c6a489171202111441a8cc91dee3be4486892312723bec77f86cb1ec625048b38f0314ae113c2288aa905d22bc43729099008601246d68a2f1bfe173c3509067153238f42a085371a9e34c45b185970c2218342f285eb1d7a2fac50c8ac91176320468e8fcf212242dc4e489c720ba380c2d789dd1e12302c6bf90a71e22402c81891d696b31b3402582d103ba3fdc71a918b0b9e1a8403f8e3d1c2234c45ac8ec7187e2e3e0858b8f1cf1426684c91971ace3b6c84586df05c21b8471086d3122e111441a86cb1ec6250452b844f08a22aa46a28af10dca173c3509067153238f487e8d4f1a622d8c30885eb14322fac564916f057a34928b7cd491202332477b8ef9121a248c49c8efb1dfe459c78189c7205242dc7e792131a392fae55c8abb06062fac8b75099a32e359c76d908b0dbe0b843708e210da6352448b8901088a20d46648ef71df2243449189391df63bfc3658f631282459c7818a57089e114457886e51dae0b2c5178dff0b9e1a848338fc3153238f487e85410a6e353c698909916c6119c2f588611432484c68e8fcf212242ec17086e115722aec7f58b98a17742ec12589f113ba3c244f48d7f15923c44818900121f222ec5d550bb9db6422c37285cf232e1b7c17086e10d4238f45b185eb1432165c2f28ebd21fa38843698d3123c62a645548af1159242dc4e489c720ba16bc85d81991739359e6b38d451f421b340258e0f06d63b4c62c908b0dca173c16881dd1c6a344435086031b061b7c8cb8d6f06ba1b5c6e4836b232e422c7d086cd0dca35140258e0f0b9e3b4c35082d103ba38d46888c590c0635bc36f835d213e271c4808efb109632fc77b8ef9121a3c0445d8c81121224946fc8f0506b60d5c52b8a991bfe3fdc5178d83188e2bc47498ff51ec641144a0914322ce40a46558aa915922ffc2858517122e34747e78f1d143217ac6fe91db1c792ffe4e38901197e3bdc77c890d1176320448489251bf2459c8148efb1e023c145788dbb1c762ffc2f588351432402c8dc8f1c9b931b2c2b0844908962ffc1f1862320ce38f42a085e90bd6302c6e44d6786d639628edcc4319f532ae841821919560e3c8ed4ed38d9a0b4402581dd1c6a01fc7fb8d830dbe311c1b586e11da6086c86e4ed38dc244b412c8b671b45383e707908b0dca3b4c8cb86d31c423db44a089011f42212c65f8ef71df2243448a892306d61b7c45d8c811f6a459c31b86351ace20d436686cb1fea402c74b8fcf21220d7477d8f011e06295c54c86a30a160b446a28af1145e37fc62c8cb71b562aa46848b97084e3d841ae89c714ae2b24366804b1f0636045d08a191eba3c740368b7116ee2ae47cb830d207534261b5909f0d99383e1b58e58972f1b4c54c8901197e3bdc77c890d122a248c6408fb522ce402c74b8fcf2122271c4e890d11df63c0478189eb1e0e448c5178dff1e2240c437285cf20fe2b243518af10c06232c70b85eb172e28648004daba1161b9436986a3232e142c36f8cb70d9a388431b86351ace1b2c168804b1a8a3a4c3248dab04320c8c73a810b19d632347078c7b1a2234226d5c6cd06d6427a769cfa10da60dac76986df234a35145b5836b0dc21b341688dab043608648f3908b0da6465c83f8d310d9a012c36f8e9306d63e0c5b88bbd17f936ae84f86cc9da71b2c72c908b0dca142c36f91971ade0d745ff86a51b752ffe36b862307c62ffc2c7900897ff11242b08f611ace2ffc7285009983e393a5dec1e117792dae84585cf0dc93e867d091a50dbd3e8622286cb089e114484586e50dbe465c7498fa10dae0d7415e8deb190a096c5b590fd0a1614546a786d31a6a31246cb91e700da38140e181c52182402467d86a116c638f43098d311da636aa5b5cfa10dae3a4c22286cb0dbe0d7415e8b6b18ce04ac22784511a8a422c8cb8e3f1e8e457c83386e1210639ec19b90f51bc203d45be515fa32e04ac63386df1f421b5c1ae8e93088a1b2c15e8c851bd6096c8658941120220d46648ef71df2243445d8c81121224946fc9167139240a477d8f011e0604a40978a570eba35148458af10dca))) (q (q (ReplayFast.packedGroup 6 0x10c1358fbea0f325048459197208238c43698d4912023bec48b8eff0dbe311c6b38af10dca3a4c1b590fd02b23d9463d856d0ae6232c86e90791742421c5178cc30bba3b4450c8dff22a6212454c86930d2232fc564916d229e22ec63a8c811dde243480f8d1d1a42459c7e78ee51e06424487c8a571e12274c6bf89eb1e224672820c6df06d61b8417090411dea410484586e51ace2d648078c550a1643f436585610dbe1b84170811706d643547aa8d571f4e3b148268d8517a2479419b908306b60c241868fd702de0b2c6cb920d008634628f2d03d1a5e47926abd0410dbe1b84170836b1cce1b7c37082e116b2422c3728d67201e31548cb8a570d96158486a8f5506d641046e983e31a9224044198cc91dee3be4486850b122e248c49c90fd1df63c042e78dff145e420c6ab8aab15e20d741ab835b138e2a64782912d1e36356c30685ed19ee28642a18bbea25b1b84896833906120c340b78d97217248346a74ef59e721b5a6a7c0431f7f0b2c12c5041a1161b946b38b59201e315428590fd0d96158489986df0dc20b8408b9083232e3a4c1b5812b18ce34bc8208fbf1a9e3e9c7688def2099353e1b591970dbe422c6b386e105c22d648078c550256319c7df86e50d96158489990411a5e142c87e811721063a4c6a78def1cf5353e6a786df0dc20b845ac8dff145e3524480900f1066332477b8ef9121a422c3728d6718aa142c48b8923127204ac4a091671176320468e8fcf21220dac8cb8c671f7e27244e890d11df63c0478186d71c063c248918f110d96158489990411196352c69790fd2022420c7498ed705a221248868ee521f2375c8b08ef51e36092c5bc8e5d1be611ac7f08e091d51353e36f86e105c22d646ff8a2f1a922404807883319923bdc77c890d21161b946b38c550a16245c4918939025625048b388bb190234747e7909106d6465c6338fbf139227448688efb1e023c0c36b8e031e12448c78886cb0ac244cc82088cb1a9634bc87e901121063a4c896833506720cec890921d19ce01ec03e91e7109231248868d4f1dca0f5c87c8ecb1bae11bc8b08ef49bdf0cd4890831f1cbd3bd66ff8a2f1a9224046648ef71df2243448b8923127225048b388bb190234747e79091139227448688f791476293c37288cb2022173c37082e11aae2aac578912d066a44846738d11153218148168ef51c2e292c6458dee9f7f2504372850b122e20cc66488bb190234747e786cb119615846a58d2f21fa173c51786e1022e35246ab8aab12022bc486a83e30c4635a4237846b1f7e3e9c7688de71e363f3463e86070bda286454c90ac9f7f1b2c2b086e51a96188c1f18d6908d611b42378a5721aa3524480883319923bdc77c890d0a16245c49189391df63c044a091671e06173c6ff8a2f15e23efc2ff8605184a38f460e85ed19ee3da450c85af15322efa820c6cb0ac235bc1ae86d720820f8c6058cee98ab1b2c2b0908b0dca1b7c37082e10b9e311c8cb836b1eae3cfc7a98c5502b2378c62490dc98ab342c0218c5523f61b2c2b090d51eaa1b942e78f3f204638147208e3b0bd23efc6ad8c1d1b5147ee79c86d698ab1b840cc8d971b460864896500f8dc22d6408b90830dbe359c8cb908b0dca3d8c80782e11d6a315487e91fb1f4e318415a8c4706d63b4410d8f6b17da34928fdc6df0dc20b841b591fb1cce47ec84586e518aa43f45f686df1d6a2d646a489011df6359c8cb8f63201e245c77f89410dc20b842e79083188e355c5558af11d260dac6b7835d06ae271c45d8cc71996295c77c890d124624e48b390291532486c1ab90fd0dc20b841b59079174244b419c8309061a30bc724521b9ed6486c78d8d5b1c2e336468e8fcf159242dc50c8c0d0bd6179c6fe8e3d1886012473e8d4f1c12402290dc6e1225a0ce4184830d1a82365c906921aa3f7422c3728c5521fa2fb436f8eb51ace465c5ac8f63201e245c4a086e105c2173c6ff81172106311c5788e9306d604bc8fd8a991cf60cdc7a88bc3056a416c75786e106d641e45d090b31c92212412e8cbf138e47a2757cf6b18763abc0368b711d0e0ce419a920d176a09ac7648da29d0f3a1c30991f9008604e45c48db8a3f3356c78d8258a3f72d646a48d67232e422c3728f63201e245c48088bb19963be4486892312723bec77f894122ce3c0c6338f4f025e2fb436f86e105c2173c6ff8a2f188e355c5558af11ade0d7436b89c7159239348148a571bea337c50c8a9923f647e465f8cc91a96212441a8573090611f41f191351b6531566b3919721161b945ac8f63201e1b7c37082e1022e311c749836b1eca31ec62a8fa71da23b1410d8f6b21ba05646e891e516e2319c7ab8d3918d9315636f86e105c20dac72c908b0dca465c36f86e105c22d642e78e3b15321a443498cb71a92359c7b1900f122e24041b588bb19963be4486892312723bec77f894122ce3c0c5648f65119615cc2b68c7b1d6a37fc51781172106311c6ab8aab15e20d741ab86d7138e453c8148f0918aa2d647b189411a92359c8cb908b0dca403c48b89010dbe1b8445d8ccb1df22434491893922ce0d744e3902915323bec77f8f0315923d9463d8dff145e2bc47498c671eae34e441a8cc9190234747e789d11afa421c50c8a571db131566858043009601244248cbf19023bbc68e8fcf13a2) (ReplayFast.packedGroup 6 0x42b46068a190bda3ab2607ca192159397e36b835d0da6420c08b83350642448472f4f3f8dca1a842e78dbb1e7e18d47b68c0e9c9b410484586e50d42422c37291971c9a3b6c6dd851721fa410471086d31ec625046a489011df6245c77f86df05c22aa46b38af106d628bc6ff85cf1c7a2a6452b8d310d261a444ee8ac91176332c66c8ef9121e407c68e91671f9e46442e790fd0bd62d8c79382eb05d23dac7088dfd1b8e3b5c66a5191943246442e78beb1f8618447a78b631ec13f0e5f58bc51f8618bc7dc51919e0642444f48f07200a4642726ce4d0dae1b7c1ae836b1cb139361b58e592116410437286a121161b94726851720ce1b7c1ae89c7232e410471886d31ec625046a48917120222ec6658ef9121a248c49c916720523bec77f8cc7235e2aa46b38af106d628bc6ff85cf1532295c4ee89e91e0e2b2485b8ab915760c2418683470cb235046cb8c4b008633bc84b8fc4a16f336468e8fcf13a2401485b8dcb13ca448c50c8cc31e220e4c46588492062478c65f8f1f1dde37546a98ef31bb62b04558905320ee293c51d8f79197a4584772902b189933662e78c8119b232fc70b884918b2356a6e5c9dd13d23c1c54c86e50b9e37fc5178af113a2401485b89e52246286478883932062478c78f8dd51aa63bcc6ed8ac11562414c83b8a4f14763de48b08dcb18fa2e047a38d4b09be3d8467d8b630bd638f284bcd5b1dae425a726c6df06ba271c8459197208238c43698f631282245c45d86e51ade39346b3836b1eca1b945648a99119615cc2b68d491202332c77c890d124624e48b390291df63bfc6638a2f198637fc2e788491c7232fc3488c811dde45b48a78d1d1a423c247e78ee513a243e4868912922463de47888a3b149e40b46ff8af114ae277483b8ee720a632e48a45067a116410437286a120cd3c7652b8f1ca0cf465c6b3908b208238c43698f6321fa3d9436f835d138e250445d86e51ade39348d78aa91d260dac37290fd15922a6446585730ada38c43698d49122e24046658ef9121a248c49c916720523bec77f8cc715e228bc6618dff0b9e212471c8cbf0d223204777916d229e34746908f091f9e3b944e890f921a227ac89491231ef23c4451d8a4f205a419c6b18f75106a17cc4ee8a1914ae40ba833d0fd0dca173c71c8dff145e2b2457890671886295c6d69001143209dc2f58c76a35f1b7c1b591af2116410437286a1211641048cb8e930dbe38c43698f6320f2045c8418eb506d63d4436f835d138e422c8cb90411c621b4c7b189411a92245c48088bb19963be448689231272459c8148efb1dfe331c1ab86e51a72145c83c9083188e3ad46b3836b145e37fc2e78a9914ae27744f48f0723062e7c6ee84df1ec233ec6858b631c7a012c70b85eb1092336450c8cbf1a3a35fc7e78f1120622e0a6eec36b232e1b7c8458d6720823ad471886d3188e3d8c84190790dca34e428b8d6f06ba0d5c45d85cf173e460c72681171e9e2b246ee856107c6188c9128de51b66302c27d84fd1f5e445c7b34ddd94ae422c82091970dca173c6ff8a2f0dbe22ec1ae89c706ae38c436990831ec625046238eb515e23a4c1b588351bba28641c990871ed601d415c8d0b21ba01246e3827b1bfa344414d8ed721c53d4673d8323066a0ce419083371ea20b2c7238e491cce04e49068e5ea35f1b5c1ae8e589ecf105c2324b9f938e250471886d31a92245c4808ccb1df22434491893922ce40a477d8eff198e27744f48f070dca295c54c8dff145e07744248cbf190234747e7900522463c448188b831a5e20d454c86e514ae37fc51789c7128238c43698d49122e24046658ef9121a248c49c916720523bec77f8cc713ba27a478381dd109232fc6408d1d1f9e40148918f11206231ec2e78af11bbe3d1c5648b9f197e320468e8fcf1a9224041cd817b1ece38148058075235d2e7e5cf8f1b043608646ad8f6b0c1a45748058ee521f247d48004b9f822e2e7c1994b838dca173c6ff8a2f15e2137c7b08cfb1592232c5b18e3d1dde385c2f58d21235d47d650c82b9072601d48f191f4a35f3b948d74b9f973e2e0c16580431c8d460e84586e52082173c4ee919714ae2a646ff8a2f0dbe22ec1ae89c71ade39341ab8e310da63d8c83c90831282311c75a8af11d260dac0978c671592460c15c8cdf200d460e50c9183211641048cb8a990dca173c36f88bb06ba271c1ab8e310da63d8c4a08eb51ace2bc463d81dd039e34bc6ef8849106a3d1c7d88dcb18fa417c1c79168a307377441a856123060f8c31192250b22302c2b9911d0be23fc471e4ddd95321b4c6a489171202332c77c890d124624e48b390291df63bfc66389dd13d23c1c6bf8f112062045c6648c811a3a3f3c4e890052002279489390f914763b94527907720a6377454e906f149628dc511916113e2372c73b920d22ba397c8058327213e21228b4d1e3170134e68459197208238c43698f6320f2420c4a086df122e3ad46b386e51d260dac7b288bb1a7235244808ccb1df22434491893922ce1b7c1ae89c72052422c3728d6f1c9a3bec77f8f032082465c6dd8a991196191c31a86370ae615b4578836b145e330c6ff85cf109238e46ad8cbf0d2217ac2f28c81229e286468e8f091f9e35fc52b8f11206245a269cccb7207a39ec7398d3906460ce419b8b811ea2)) (q (ReplayFast.packedGroup 6 0x30045ea4f81948a41ac7c04cb5996a3f3275fc1f91d7d427e36c836b213d444e36784b720193b8e039816e9dc33dec6204e7583fa39d2676c6e306ba0b9c7345185a30a2942765cecb19da3aa47aa8fff1d7d348630a86190de1458e8b18fcea2e729348374e0b84ca42e2863caa9153e2abc8638ac31c1547ae368836b009647aa7dac909203e24947da4edda32e1b3a8b1ccc91dee234c8b1890b1dba45cc6904c71857231c27cdc56d1a9540ce8198ab8a2e31b3403f91709b7b38446de4fff85863ffa741cb4119ba01bc7414fcd91ba237c3688fcd1f35351e6a386dc9d2f054c6d94d2199923bdc46991631dde348474b89011dc23b8c8898cd0a32f465c84586e51ace3a4c76d85cf20f93a4e84586e51ace465c74985cf179d3a4e84586e51ace142436f919706d63a4c6f88f391d261b8484586e51ace1b7c8cb836b1ee640546b38e9321161b948cb90810aba3542840c6df0dc2422c6b391970dca3a4c2e79081211a14246f8855d06d61b4c7a98117209e342c10d8043009236b46f350158d9a012c80a91a30b9e420484691f1191a029c36e4f399e721b5a646c6cd0dc23fdc64680e919d6368c10c8e709d271b8484586e51ace14242ae86df232e3a4c1b58d4516d61b2c222841b0d9a1b7402582d1207a2dac36584450d9a1b741688d452116359c36f919706d641fa81eceab0dae0d7481e8d7b1f2e2d845bd8da31cf53aae365862307c63aaa83fc6cd00961b8437286950b9e41fc84086d3211a045c0ee8d8323e23b148e84b6b9a8a1b846b3908b0dca1b7c8cb836b16d61b4c08b85cf21023e9c76891f11d8a086c6c3836b21161b946b391970dbe3db476691dc9b0f1b340258ceb1b0e01fc8f38c9096d7422c3728d670d2a465c5b5907e9acf1b746b38d29220a1b34025919721161b9480a8c6705a21b7c890919721161b9436690150096319c6ca84dd09be34d43af82d10dbe0dac86a86cd0096319c84591970dca40541b58b8d05a2029c7e350d58d9643541f184111d963d846e98c591c79374e2c7862307c61b34025908b0dbe465c1b58f391ba6393c60f8b69202e41b436951218dae414417482eb1c3a3fdc5b451059a521b348cb908b0dca359c80a86df1d264414365856122424414365856121161b9469486cd05a2465c6b3901500961b7c1b590d507c6188c20b8ecb1da61a8462c8db11c7a3962890c6d72242465c84586cb0ac21b8471086d306d61b3462c86e50d421b7c1ae85cf05a240540258e9319fa3b1c1308db51db60ba41758e3d1b76387487b9039191a38d461f84a51a22313c6bc4db58d96158436690151b6a39ec6238ea5207230fc0878b951cd540e636585610d9a3fdc8368e1d1d96312481c51218dae0d74168836b05c236d473d90631d4a0cd419c833b0da643f48418117224237bc673807d243938f637285cf0d9a3b6c17482eb1c7a38742f490ea9c4338848318edb1ed936c66b7835d181636cc5f38c410b2236c2769c62307c6158436682d1232e012c36f836b0dc20b847698d6f06ba302c6d98ff917ce34aa769cdb520c61b4c7698c471c3a086c85951059a521b34168919721161b946b3901500961b7c74980a7191a3fdc88286a11bd634a48cb908b0dca359c366901505a2012c82591050d42173c1b580a70dbe3a4c7e3910b06d6465c84586e51a52359c366901505a2012c8258d11220a173c3508c590c061b7c1ae909f06ae1d1430880a7191a03a40768ff71d6a3a4c7e38cfd1d8e313c0858d9d04e609d47928d551eda32546558c9d174237d264ac6d3192a142c832806d16de32dc0b6510b8216442c369807f032e396476d82e91c2236ec71e918b215e43f469881729bd71b5c1ae8deb1cfe430466d80c10216442c36981971c0a05ac87e8cb6a2171b942e78e2120fe3b6c88551058dbe1b34025919721161b9480a82d1014e323407480eb1d6a3a4c1b586e105c2441476986d30a161a9465b8e7502163f1a694d08b0dca34a48cb90411c623b6c71086d31a922404726883319923bdc77c890d122e248c49c8efb1e022d8c4e48f051d261b7c6b386cb0ac244cc3a28dc50dae0b845548af1145e37fc2e786a1153238f48398a191cca150c564894122ce484c8148d1d1f9e3c72732ce931c9a1b7c718874516c61b5c76d908b0dca173c8cb90410d4238f48398a191532380c6b386cb0ac244cc6e28e210da6245c1708aa906d6399484e4d29a32e41048458e311db61b943508dba96c7465c820908b1c623b6c72686df0e8a359c365856106d6435436584110dca173c3508e3d0bd22d8c7b08d291ccb04ac7324dc58dae37148308ce3190938c68459197208238c43698d49122e39344198cc91ace1b2c2b091332022240457886e50dbe3a4c1b58a2f0b9e1a8454c8f3f21fa145c661908b0dca465c6b390411c9a1b2c79f851715321a842e78dff145e38c43698d49120220cc6648ef71df2243448b892312723bec7808561226643541f184171d96295c4ee8faf091e3db445d89411902459c68e8f031f9e42444f48f07200a448c78890311706302c6ef865b0cba445a661c6d71c060d7481e8db51cf63d3c6978ddf1282330c4658849221a484c74b8fcf1cbe2aa445d8cfb0ae61a842e78a2f0d261a448398fb922da303a67dce3d19f60f5c765848b08de11ac6c490951a02) (ReplayFast.packedGroup 6 0x1b6c8f686cd186e1b942af8fab1f221b74168827918e23c646b98bf117b6327c8e58f290b5a1b7c36c86e30d9e0f8c1b5855f05ce3b3488a8e0723762f5c60c85aa9c2b3dac8ca4c3798f63eac37186d906d630dc2b786d31c2a11b436e91ed0d9e465c36f86db1b1a04bc66f8e2d23da1b646f886e3186e11b436791970db631ec7d5836b0ade1b4c70a86dd0abe14ec36f8d8d025e337c7c48c7f07c60b3c1508c4923da1b646f886e30a7a30dc23686cf232e1b6c63d8fab06d615bc3698e150dba157c29d86df1b1a04bc66f853f128243644658ceb1fce437c78391672276286c6bf8a99117646d41f1891708f611fc8088a5713ba28bc350910305ce19ec64c85ff184a2f746058f1b18823d246a38c50a2072bc488186e30d9e465c36d855f0dbe0f8c1b582e903fa32647c68bdd1816347c5b28e84a207351c4198c51220641a4632891f1f0a47048c28cd31d02433c5b28c1718813126370908705c2045c72c8c49190e39ac1ab835b1fb5312688a8db29c5b37d45b34c178b2a18027c4cd0b1f12384a61bcdf10dba47b437186d90a7a30dc29d8fab0d9a0b446b98c171c5a1b7416886e306d6157c36783e3232e1b7c36d8d8d1b0204a409780a7016638747498cdf1c22312478c8c9917e2444c8c48e06982f1b4c36c86dd0d9a0b44371836b18f6157c7d586cf07c6465c36f86db1b1a36048c580a704ee3c645ed8ea9182e3cba6f8c6d90dc60dac36791970dbe1b6c7c88df11b193f6e0a78fda9bd31b7488d8de89a4334847114bd9a382400a738c9d11ce137a66f48eaca0d345548348eec97bb2f745ec8db29d77146c75d4d2189e234828f6c6df0dc61b5c8f686dd21de2f547ac86e523ce3b6c17086e10d42434c36d82b7040609ec5ad51ed8dbe3e1c36c50d9909612044244e71a12239c28e9cab91576461c830865523a53a8632a8ea0a39733b436f4bdb97b6472a840d0811281321e36886d31c2a321c86c91ec9fef3fdc5af50b1a16241842519032a00746cc8019126a30b277436c8a1b1592274c79e89e51446449c51e9185146e3c5c816907720a644ac54e906f149646c45218a4520d6186c86291751b6e46da7c2cd491f4936de5648db71f0939ce7398d0c9fa701d47e94e899d12411c74686cb1eaa3f842af8eac9e773cec36d4c8d991a24047da4f459e8a1b6a6a8cd510d9545962b89164a14b15bc852507f98ce1b3a701c3651cb142d685a86d71c061b627eecfdd0db140f60558fa896d746d48a84c93832e324a738d127224b27744f24f8595523e12664ccc9224a232c7774f4585723d127f3c8bb197d3ffe15c8fff1fcd483645d8ee49c17382c9064f079b46407a696c6dd23ce3bc40598d2ca1c31b4c48b8d49123e438265fccbf224a232c8da50df9dd2368c780901f21bd449e50091269ef328047bc5091a12227aa814d0291e0d3f3e49b8fce9997332c4874ffb99963fea77ccef91219368e77c890e9dd33be47fd500ba0163ba2772d00b1dc93bb6805890a999333247764ef799923bda65fccbf1dd9369e76b8da6a09f413c36e4e0d9c1a1b8a628cc510d953e1e7c386e29fdb3fb43654e2d8bb638b286fd16721bd3bfe36989171a923bfa675ccbf1ded423636989171a924232646c6d3122a38048464d83873a42e276ed1970d9d2d7e5af8c3e9d833b0436751718d9a0b448b850a9a1521b62741cb471d0542a685486cb1f221b6c76e86d0a1531b8c36c8d450da2458c85486daa3c7056c8f151718d9a012c8b84e759cea1b7a5c9cb93187d3a466d98d131ade3a428d8ca1b1e6646c26b5c6d5014a35aa5f8c6cb07c62fc25b3c6cb1e32384a706c3671c192d7e5af8b671b053afe36d8ebf22b540de368804b06de40da752c6d51f22157c75251f18daa465c3684da7885218025adc6db00de2d6a7f6cfed1b4d44ee4ee86d91e0e3c2c89d90289d7f0b1475f4d3b9a761b528e6c6a5239942ce36c82d12165379e13b86da974f1b6484f82d100962e9c6b94d0b8dba3ffc6af4c4f989e3e02690cd211485413e15c8d469e0f3c1c4ee89e89ea71b8c1b58d8a9ddf332477750378da2045c81b4dbd8db636f47a2508d924624e26a8cdaf18a1474e75091d2a103405436f4c518abe3142859c6d9043642ca79ccf390d9d3eb637183651b153026369856f085230226ffcdff1f593afe36d8075071a3afa690cd211489405680a80bb0db9405680a86dd017a38443714d3f87c634fa628c415220541a68348e8118a23f326fbc6d30a1637da80ac6d91eda1b42889c6cf09ba444a79cc3e31ca13e667cc8d8a9c1b0b8470652178da204bc0229216979f288c8ba9160a0fb1b8c09591a49e8709e47a14e939c223d626b3c6cb1ee6159c20d875b1d5534ee0af8d3a9897388c6258f80a3a321848e8885ea36346c45264dbd83fa36f2845d0b12065431e3719163a32e1b3a638c27918e13b8e1c98ee2a31f463c3724ccb9df222ec66551d18926474286ed0dd0da131ae63591629dbb3b743714cbd997a1b627aecf5d0dc5485e90b86d09d0705947414b4b96961b8a908d2110da1320e64186cca44b489436a4e8f85f23a3a8d5d1ab218d311e1758c46a0c7418c36a4f819f02290a5a8cb51169a3f32668cb5716a63f325eac6e305d23d6275fcebf0db5313e6278e229eef1b948ad8f769e5f3b3c7978c9e9803)))) (q (q (ReplayFast.packedGroup 6 0x1b4483e86d49edf1b8c1b582e71edd420637186d121021b4c5db8cc50dbe311c1ae86d90d9a077402586cf232e1b6c101839320a204bc36e82d1056e462c5d38cdf1ae60ba45c282611725414636f86d90da242043698bb7198a1b3c8cb86db0726080c623836b06ba1b340ee804b20a20ba45c786dd05a22e9c70e8ff71ae52e3e5c786de998b1b3466286dc976f1b3c5db8c6713ba271c84088331dee240477c908d109622ec65f890921c243a47e88f052052245c48f86cb223e158436b83e31ea61b4436686d303ba352436c804b15522a6436f86e31592311c76e812b025e1b6c50d8941072635fc7d291b313a2279436e82d12316337c17481fd145e3a4478a906d0db62aa43708a990dbe1b2c35b86b51f22295c7658be721163752836cf910d9a2e9c36c82d113ba212c45d8cbf1212247c4a08fa513a2279436586cf07c6077402588331d9641b446592111f9a3f745b591d11dbe288c7758f331e0e43fc81691bf1e412ede36886d9234a1b7a88fc6d90daa1b4483e86de9ea7420436986df0dae1b4436691a31ea61b628d1c6cb0d9e15841f1815b0dbe0e2436886d900961b8c1b582e7188e465c80d86db19ba36641ce91a3234a319c7348d731e32447c64c8bb706b6382c7aa8b5d1e713d4e36a86e302560b9c7a950818d9a1b6436886df0d9e420485486dd1d261b8c8cb8ced0db53a4e05980b51d261b8a854c6d90da21b5483e86dea103420436790a90da21b6436686e3232e1b6c36e82d11b0133b636e82d11b0142064ee89c710663bdc4808ef9109622ec65f8fb50db242048b390e91fa23c1481486cb0d9e42a42858d450dbe1b5c67686d10d9a2a6437191970db6286c1c98d7f20c61b6436786e3232e286c36d836b159240546a286cb0ac2142c1f18aa90dc21adc35a86dd14ae0b448d280b3016a427c0948c6723ce384488a8cdf1c4a302c5cd8db3145e3c642b58ecb17ce2fc48198e23216a3ca2831cf57234942a636886d50db241f436f4ced8dbe1b4467686cf0db21b4436f86cb21521b7c1c486cd0da23c6c36c86d120fa1b7a854d0a90da21b6483e86dea1531b54854856120c6319c8d24f1b8cf219f433d86cf0d961b5c1f186e10d461b6436a90a90ac21b8c36e836b05ce427c1688b4b234a3e6480d8f1b1a5a32646788c0b1b6638945cd8f191d9637a45f88be7184e31043018c291d753f4677c8ee89e4343ec54e8f211fa230da750cea117e130866138c209ef30adc5ad5077953241dc87d90310dbe327c7bc8bcb21893a467488ec0a24b44946ff500385a238746c04dff9e2a327c80f8dff1f2946ce8d9900316ae2d3c8658fa4a2e72a6436f8f15198240c48b98f21153a46ac7e88aaf1e6a3eec5218a4520d62af430d90c4978f20cc36586cd10922f1a838ca990dbe41c454e8fd1155e3eec55e8f3722863cd45a88c8b1981472e8d991caa39347248d991449dc706647714bc7a022322a6b8cd71178e313a819c6cb2066422c30f8ea896b71b6c13d8b5a9bab3c5450d901f193e288c7ca9161169e313a8d5cf212355407e5178f15146e3c1c64f50d38dca1a948694ccb9996407a7bccf211ef2375455c8abb199e0d246258ef2a36b22ec8da86d91e7a2dac8a890f89e5346cc7944c379baa30da74fc8bb199134f669e8e9ea017290c835900a989b33447ee4b6b9e7a458487c8b6b1899312e6258e069aa712dc76050c3a0d6430a61bcc371aa540f645d8cbea01739c44e88f1513ca40c478f900b199e40f46ed8ac121f641dc7ca8f01148a28dc30d8bcea37746ec6a886d8a28b3c447ca9031228946ee36f86dd0db21b8c36d91bb04ee09ec8f391a4a3771b6437186dd0db60ae436f91bb234a04bc6af80ab1b793de67908f78a3771b4c27f86e30dbe46ec2b786d91aa2469436d812f02523d6c6a28fa8a37746ec6a886d8a3771b7436686db057243c436c4e07a0e2376c54e8fd09e533c448e5cf95193f40c483b8f1f21f63de66ea8ac1199e30de6ed8ef2a1ff3bac52690fe9e6f3cdc55f4f07947a294278aca3b1e293c0651d8a509dd33ba47804dd595e23752779caf11de5402e5798dd4a07b2bcc77951d3a3a61b2a70ace150db930b661686e4968f2d1c81e4ea79d4e1b527cdcf9b0da945968b286d49c1b38343715069997e41a27e9cfd30db5380e70186e29ddb3bb48054bd997b21b62776ccc91dd934de5218a451c46186469b50b1978a4582690ce2309de34827cdc5591f353a9e35b85731d4d422e845849d2161454666891509dff0d746b7900d0dad3fee7fd8efe9c1b0d747064bdb97b63c1c61b51658d6e4592861ce81219e430a5e6c6cb088a2f2c5e65125a24a3de25e3c861094a217a5abcb5716aa3f725e2cbc5178e42d25a7cb4d169e3f725edc8bb1991430e8618fcc9d7f1b6c0b18cdd1d7d451683b8af32289429685286cc9f570e641bf4b6b8d9e22ec7408b6a9aa33b7437151ed8db21b8c8f691970d9d47b636e86db0dbe47b487e85091aee1b8a5e6cbcd1aa147b636f86db23da1b8c36c8f911eb64692783c8bb1dd933ae6758f0711763bb487051ed8dc61b648f691970d9d47b68f684ff0db61b8c28486d30dba439c36f4c37923e3e128b8c6cd1c3a45c461d4f3b8db6173c79d51ed8db21b8c36e91ed0ade1b4c61b86cf232e1b6c87386dea3db1b6437186cf232e) (q (ReplayFast.packedGroup 6 0x334c4e88e711e3e46a48bf4ead85ce1b441b58f990dae1b2c36783e30abe44546d98765208646947ad8f3b0cea19ec35b8bf11d5a3fb42078be71f6a31046d78c271d9e16546518f2d0af53cee36586db1e76106c3118be0a0871b2c2248f910a8e410a7dac6cb070e09e4173907d16961b3c7da86cd20063f9478d4d77a0161b7c3718d770db61b448b186d89dc32f34770500b8db21b7c36a907d0da14186830900a9a37346c36c50438d9e1b2c2af86db1e76106c31190430d2a3aac8108be71aa53cee36d86231e75346e68d86e31ace458c3684d67985a1b7436b86cf1ace1b347c786d09a371b7437186db185a1b2c3688d1b225e346c37186d122f630b48478f6f0dbd423e36586d1211e1b542848f570dbd44be3668f8f1f2214247ab86de9f570e0c7d54d1b8dc61b6c6bb86dea11f423c2228d1aa2f71b8c36d917b185a44bc36686d30a061b2c3688f8f1f223d5c36f517b8dc630b436986cb22f61b4409591a50dbd44be37186db1aee1b7a8a2ca2f1e29402e4e386d71ce2402c8a24daf9b5e309c89751cb9e2242d654c86df20c242d48e54f798db6080c7bc51cda39a1b4a5a9d08721b935a636583e322323f846b48471244a469436c5225825641fc9124c2d985a1b545a986d10db21b3c8cb86e2985b1b7c368907d0db12d4e5a986d10db20dbc61680432166098462f86db0dbe080c36e82b716b6383262fc6d90436317a859c6d921661b4436f8b531d1e1b6a859c6cf185a1b2c36f86d116a642cc6d685610dae0f8c36c80430dc60b847d6907f02522d547da92250da631ec08b8e6b1d2e35bc7014b558db21b745a986db0dbe421c80186cc9f5b1b7c5a986d90dc60b847d64dada0fa1b62859c6df0da21b5483e86d8985b2d4c36d8c2d0dbe080c36c86d10dba421c15b8b5b1c1b1b8c8f38e0c985b1b7c36886d916a61b6c6168e8f8dca3a3c3714c2d8d961b7c36886d916a60dbc36d86d70dba421c61686e305c242cc3678fb50da6445480d8f991b5a2d52616c6cb21661b3c61685610dbe2d4c36d86d90dba421c36886d71f6a1b4c36f83930dc60b847398d6f06de406c7cc8f5d1b5a3ce40378d1319264092616c6d50dbe1b4483e86d8a1671b6436e86e316a61b7c36686d121661b6c6168129200530b636c86e305c23eb2747ce8f05c6406c1718c2d19ba3f925a9c6df0da21b643678b530dc641f48f84b538dba2d4c36f86db04060adc5ad86d90da23d6437191a5025e38427dad1a520fa41fc36a856f24492d4e5a990fd1f6a420436c86d10dbe1b2c83b84451ead41de36c86d10dbe41f436a4b538db21b4436f8b5320ed34fe69f86caa0ef41f483b86d51aa21b6a5a9c6d90da22d4c6a886d90da21b7c83e86d496a71b6c50d8b531fa242fa892d125216237527e8c6cb2102111436b8fb50dba271c8088aa90dc2277436c86d115321b7c4198ef712023f4477c86e3159241f48d28f57128241fc09781290a16331c36788bb244a3d3c66f8917211a1584664857316ce459c4848849227643a448f920d1afe46cc7e78a2314ae407c55c8abb230e3a848e950bf8db21b4436f907d0da92d9e168847116cd2d4e36c90810dae3ed436d8b53217e35243658445145e286c4e3901115521b844ee86d115321b7c4198ef712023f4477c86e3159241f48d28f5723460dac1738941117641fc28588491932331c5aa8917211a3bb490688cb22ce3e9487c8fcf22762f6489c8a231afe3ccc6608f07237e43ec52b9172a17f1b2c22286df0da21b4c2858f578dc63d5c8d24b538db21b4436f907d0da93ed67da86d50db21b443678b53232e1b8a5a9c6df0da21b648408b530dca3ed436586d5088a1b3c2b090bf0db62d4c83b86dea17f1b540ad86d30ade1b8c85f836b05ce3e6283bc6e31aee1b727dac6df0da241f436c4b53945e271c36b908115521b844ee86d90da22a6436f88331dee24047e88ef90d962d4c36a8941088a1adc35a8cc714ae1b8c56486cf117646946a8836b07c61584664907f0db6286c4848fb5244a3d3c8b3856f206644ec87486d3122e35fc48f91b31e2a41dc8358f95193e056c173911516a941de36f86e10dae1b2c36886d916a61b5436783e32102111435a85610d6e1b8c36e91a520fe3d3c8198aa91532295c6a88a1b10663bdc4808fd1138e25046638ef9117633247da9167227635fc51789dd21d22424912856f122e247c8d98f1520623c7c3698d491f4a27444f286db025204bc66f8c7f0726232c1b58ac9202241dc8d1815b05ce36644248e59222a3b948da835706b6302c6d98e5121f2288c6c18d13227228dc85e8cc11e0e187c8df8d3720e12d4e36c86d120fa1b7a5aacb5516a62d341c98ee3170e344c82c5077943628bc55489dd0db22a6436f91b31f4a3c544e8907713ca45845115071a1f641c28b0d161169e2f148a18dd49f9f27747e78fc9197941de5178aa90dc228dc7839076a2ff288c7ca8a3722fd44e689c8c4d178d420684086e50dbe1b4487788331dee24047e889c70dbe1b4436c86cd21021b9436e8bb720fa250466386d705a20e244258aa90dc2277454c8ef90d961b8c56491a51aa20dac173909f222a41fc0978ef10db6286c36788bb1eee446c78c8b9b0ac20f8c65f8bf11d523a446058fb5145e42d45f391671e16388c6c48a5721d247225dbc6d90dbe) (ReplayFast.packedGroup 6 0x469436f4de78dc62dd48cb8de71eb935ae6b5918f0dbd431e6b5918e9edb1a9437251cda39a1b92851cd6b214536866b58da0a31f463c3724d6b8dc61b646b586db1eda431c3684d6ba0161b646b586cd23c61b4c7b6856f0a161a9436e9195057209e46a28df51bee30247588c790cf6176c2ec8c011c4d3db67b686d49ad7402c36c86d11ad62d1436d91970d9d2d1636c8c710db92eb65d68e8a96872d0c5a2904ea3c71b448f1900b0dbe056c0cc86dd0db22d1c1c482e722c6469473486db1de23a8c15c8b84a3c71b7436886d9168e1b7c805838923c6311c75a815b05ce458c36d905504f201d41cc839d23763d141008f6b187e3fcc0218fe9059630ec5fa8e8302a2061c0c48e6a99bf337c7a24fe9815a3fa25d6cbad1fa53db67b686e29a773db43715163a2c634ea7b6c6d10dbe0b9c7b686d89d631a942148eb0968f2d1c8054eb19d62446476b8e2ea333466436e82b91a4a30ac8ec508785c2421c7ae4f458db607f47a24fe9825e3fa28ddc6db05723f4a5a3cb4723761b528c7c2e7231d402e36c86df20161b5483e86d0a0171b7c36886e320161b748638f8717aa3de48f34b478da22d1c36c4b6596ca369a5a3d07d0dbd2d0636e8b41168d402e36c900b0d9e30b437191970da130b661691eb02be1b52616d00b185a437c3714c2da3d630b40aa86d4985b402c37190df185a47ac87e86d32016434c76d86d11eda1b52805c6e30dba402c36d827917161b7c36a8a990d963e441c382e70dae1b3c1f18c2d23d643f4368836b20fe406c5a591a51eae39a47668f5b1dfe31ec6898c990e6a05a48738b531e9631740fe8e7523da2eec7444c998d9630b43688b8b0daa47ac87e86db1f22402c36f86dd234a3d6c36b86cf07c6157c1b58ecd05ce32646d988bb1066232c7778f5704f2295c5648a991282271c77b8cc91b463ba46638a1b0da632342b791670d9a212c81482d11bd235948348d7f1e3228bc20a8aa920ae3fb47da8be713ba41825c5d00b02be47aa805d00b0db935968438d651716400a805c6d70d961b3c1f1900b0da20dac61686d50abe1b7c36d91eb1d9a46945c5812f19be38048018de905d2396428c8efe9c031b6c37286df20161b5470086cf185a1b2c7c8855f0da20dac7668d4b21ba2aa43708ac923d643f475286b7119620cc45d8941138e3bdc74f8da31dd2331c52b8a9914361b5c366884920222f346658f9b19d6245c8e9902917b635fc4e88e712122407c511912919a62d446688e81219e3e0451791caa1bb1b448d2812f23d62e2c66f8c7b0d963e4436b83e306d630b4170908721ba41fc64c917116e636046af8d0b1dae3ffc7098f7b1dc211ac6104e019436402c4a089c710663bdc36888cb1d3e368c7748cc7191a459c8148d7f0d961b5436f8c2d0da6332c36682d11096380448a855f14ae2a6437286db23d643f436b8f911b02459436788bb16e62b248d28f5707c63bbc7ad91e70d6a41a42b5908720ae28bc3708aa913a239c48198f14a0171b7c83e86d0a3d71b8c36c88331dee1b444658e9f1b463ba44e391eb0dba0b4436b900b1bfe30b4365855f21be1b6c9128941198e1b7c8418ccb1096286c1b586cf11760f8c7779069220e459c8148d7f19da3e4476691a5016602d409491e71c22337c8438a2f20fe326478c8aa91b663fb45f389dd1c4643a478891149d4b3b3475251eb8d96402c6ff86df185a420c36686d11997111437285090ade3d6c8d250839bfe420c86fc6d1232e1b3a841c6cb0dae402c3728dff0dba30b436990830db60b449128a1b10663bdc4a086d111963a7c86f89c71996459c8148d7f23d6245c36f86cf11763bbc81b8aa91f0a1b74372900304ee35a27c2c84b20d2247c7c289d11ce242448a291158d961b3c1f18ac906d6286c36d86dd05a21b94284855f0dbe295c7c890031eae3b3413b82e90d6e1ad478c8a2f222a41fc5f88fed1b662f9c69090b4a06f47ac3689037210e485c8b850839bfe30b436586d70d9a11148418f730d9d420e8418aa90dc2232c3688c2d06d62a6436f8a570d9e22ec5178a1b138e3fec42488330d961b34808903d19963c1467590291afe1b4c48b907d12822f6c738914513a2424480586e51bfe1424222855f1d4e2b2436b83e3179a3b347ab8f9b0d6a40cc8928c9f1bae3e548618cd2a1071b4461686cb0d9a1b4c36786df0dba402c3728dff0dae420c36d908705c20dac7348ecd1eba0d6c1ab8eff1a5e09ec63f86d30a3242e469f8ce716da342a912c6dd016e360281bc6d10d9647ac81b9217244a337c5b34dff8db21b4436f907d0da93c5678a88330d9637fc64f91a91f2a43e45218a4520d635c465a8ccca0171b7c80586cb185a1b5c3688d1b0db241fe37191a506d641fc3678c990972403268dc6df05ce1b8a805c6dd0db2402c68d8d770dae30b437186df15320b9c365855f1f32410c79d8279070e3d0c7d58fd9073a47b27ccc6e31a3635dc36f86d31f323ed43684f998dc6402c36d91630da147b655486e1145e1b5c365855f20863cec13c8c7f14ae2b2435a86b705ce271c4198ef70da2232c8b1836b20fa39a48f68e9f14361b3c45d8f99222a25047eb8da307c63bbc6d98c53029e3ba481988dd198e45548839167205235fc7568fe10c3e3c6488c8d371dae1b344248f11190640446359031122e))) (q (q (ReplayFast.packedGroup 3 0x1b7437186d90da235ac69d86d51dba1b6c0ad8b429ad7402c3688d6b0db61b641b58b4b1b161b446b586db04f2402c0978ebf22b63d1436f4ebf9d7e35ac36d86d918e21b445a5838d04f2402c15c80751d1646ec5d690a3218e368417d80ab1daa326c5bf8d3d0425362e6c582fb1c293afe6b586db04f23afc8054d6b8da234ec36a86d9232e1b3a75fcebf1ad52eb6368900b175a34ec36a86d9232e1b3a8e6c6d30ade47325d6c6db00ea0e3413c82b917592d0e8058b41201609e41c68b431b4131c6638900aa37746ec80551a5a34a1b545ba8ba30d9e1b646f386d0a34b02bc8054b7596ea1b8c36c86d123ce) (ReplayFast.packedGroup 2 0x473680586d50da6473436c86e31a2e3db460490870dc210a436891970dba01d46b582b90ade46648788d45234a44c46fa8bef214a31042ca86df16ca3562843c6d920161b448e686e30dba2d0484386de9ad71b543698d171ad5473636c86db0daa1b8c8cb86d09ad735ac8e64f6d9ad63db268bcd171ad7)) (q (ReplayFast.packedGroup 1 0x402c36e8c470db62d046c6812f19be479a8e6c6d9239a1b4483e86dea39b1b3c36a91cd0db61b8c36c91970da147368e6900b0dba1b3436c82b921e1) (ReplayFast.packedGroup 0 0xdb21b4436e91cd20161b8c3678f630daa465c36f836b239a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x41004804000000040000000000004000000004004000020100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x41004804000000040000000000004000000004004000020100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x41004804000000040000000000004000000004004000020100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 74, 86, 122, 174, 206, 215, 218, 228, 234] 0x41004804000000040000000000004000000004004000020100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
