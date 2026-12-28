import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x670ae13c24045086)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x14b866))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xf45e1258)) (leaf 0x1822f450841))) (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0xc7d8830e)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x11de34270)) (leaf 0x1de39c718c7)))) (.fork (.fork (.fork (.fork (leaf 0x2182302602c0380400680a) (leaf 0x119882)) (leaf 0x16a2644a885)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1328b4)) (leaf 0x1ba354698c5))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0xdedb624c)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xe21bc36851) (leaf 0x133e6027c)) (leaf 0x1f23dc5b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x18e23c43883) (leaf 0x153876))) (.fork (.fork (leaf 0x9a12422805) (leaf 0xfcdf225c)) (leaf 0x3a0680c918c31044048))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xd45a1246)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x12964b276)) (leaf 0x1e23bc7586f)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0xbb56f2dc)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x111e1c268)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xe95cb252)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x144858)) (leaf 0x4007f8fa1ec3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 19 4 (by decide))⟩,(up h 96 [94, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(prev h 6 6 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(inc h 31 3 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 6 [5, 8, 14, 22, 38, 70] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 74 [76, 66, 90] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(inc h 13 3 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 56 [55, 54, 40] (by decide)),(inc h 37 5 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 21 7 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 10 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 34 5 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(prev h 3 2 (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 27 7 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 16 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1a02402803) (leaf 0x13e23c0f80f)) (.fork (leaf 0x14621c42883) (leaf 0x14f86e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xf85e93d0)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xced96242)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x13a8c4)) (leaf 0x1da3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0xb65652c8)) (leaf 0x1b22644b895)) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x10c611420)) (leaf 0x1b235464899))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xe3dc024e)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x2003886e0d81a028030) (leaf 0x13b66f280)) (leaf 0x4007c8f61e83605c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x1722dc4c897)) (.fork (leaf 0x13a2344280d) (leaf 0x188f0a612))) (.fork (.fork (leaf 0x19216424845) (leaf 0x1035ff260)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x12581a)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1da1f43682d) (leaf 0x12de544a6)) (leaf 0x1e23a468871)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xc157b2f4)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x11662526c)) (leaf 0x1ca38c51863))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x12b826)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x1478de)) (leaf 0x5602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 6] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 20 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 8 6 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(prev h 1 6 (by decide))⟩,(up h 76 [75, 74, 108] (by decide))⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(prev h 26 3 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(inc h 14 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(inc h 39 6 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(prev h 61 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 100] (by decide)),(inc h 23 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 54 [62, 22, 118] (by decide)),(prev h 35 7 (by decide))⟩,(up h 120 [116, 104, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(prev h 4 7 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 29 2 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 46 1 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x9211404805)) (.fork (leaf 0xfe1bc2f83f) (leaf 0x14d86a))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x12d82a)) (leaf 0x19a32462885))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xcb58f240)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x139842)) (leaf 0x1f23c4748e5)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x11a804)) (leaf 0x13225c43817)) (.fork (.fork (leaf 0xea15429845) (leaf 0x10a60d264)) (leaf 0x1ee35c698c7))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xe0dba24c)) (leaf 0x16e2cc4b837)) (.fork (.fork (leaf 0x1e21c436831) (leaf 0x136e6627e)) (leaf 0x2023e47b8e9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x1ce38c33863)) (.fork (leaf 0x15623c45883) (leaf 0x15587a))) (.fork (.fork (leaf 0x18a15422805) (leaf 0xffdf825e)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xd65a5348)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x12be50278)) (leaf 0x114a27)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x11d80a)) (leaf 0x1822844c821)) (.fork (.fork (leaf 0x1ba1f43085d) (leaf 0x11462126a)) (leaf 0x1fe37c6b8cf))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xecdd2254)) (leaf 0x1822f45a89d)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x14ce9228a)) (leaf 0x2023e4788e1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 7 6 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 75 [76, 67, 11] (by decide))⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 25 6 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(inc h 13 7 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨⟨(up h 56 [54, 24, 120] (by decide)),(inc h 38 4 (by decide))⟩,(up h 124 [123, 128, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 2, 98] (by decide)),(inc h 22 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(prev h 10 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 35 3 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 80 [76, 96, 16] (by decide))⟩,⟨⟨(up h 46 [48, 62, 110] (by decide)),(inc h 28 5 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(inc h 17 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 44 6 (by decide))⟩,(up h 128 [124, 120, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09406805) (leaf 0x1422741081d)) (.fork (leaf 0x3105209411821441004) (leaf 0x173ee05be))) (.fork (.fork (leaf 0x10ca17) (leaf 0xfadee25c)) (leaf 0x1131c7))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xd1d9c336)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x126e46274)) (leaf 0x1e23b4758cd)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b807) (leaf 0xb8d6a2d2)) (leaf 0x17626c4981b)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x10e615428)) (leaf 0x1f23644c859))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xe6dc6250)) (leaf 0x1f23045c899)) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0x141e7c284)) (leaf 0x1fe3ec7b8bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x1f23d45c8b5)) (.fork (leaf 0x1a625c49883) (leaf 0x2b3))) (.fork (.fork (leaf 0xc214426849) (leaf 0x105e04406)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0xdc5b1360)) (leaf 0x17a2d452895)) (.fork (.fork (leaf 0xfe1c43784f) (leaf 0x130e5a27a)) (leaf 0x1111f5)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0xc3d802fe)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0x119e2c26e)) (leaf 0x1da394718a5))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xf15db3b4)) (leaf 0x2023045f8b1)) (.fork (.fork (leaf 0x10817b) (leaf 0x1576a7290)) (leaf 0x6604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 34] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(prev h 55 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 21 3 (by decide))⟩,(bitC h 34 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(prev h 9 5 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 33 7 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 75] (by decide)),(prev h 2 4 (by decide))⟩,(up h 77 [73, 93, 13] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [124, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 15 5 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(inc h 41 5 (by decide))⟩,(up h 127 [125, 123, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(cycle h [90, 92, 122, 124] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(prev h 12 5 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨⟨(up h 55 [56, 63, 39] (by decide)),(inc h 36 6 (by decide))⟩,(bitC h 57 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(prev h 5 5 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(inc h 30 2 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(prev h 18 5 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩,⟨⟨(bitC h 60 0 3 (by decide)),(inc h 47 6 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0xfe1ec3b83f) (leaf 0x14c868))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xf55e3258)) (leaf 0x20230450841))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xc958b240)) (leaf 0x15a2ac5188b)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x11f637270)) (leaf 0x1ce38c638a7)))) (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0xb1d5c2b6)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0xb215429845) (leaf 0x10960b264)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xdfdb824c)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xe21b434851) (leaf 0x134e6227c)) (leaf 0x1ee39c6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x1aa34c2a853)) (.fork (leaf 0x19226444885) (leaf 0x154878))) (.fork (.fork (leaf 0x18a19424845) (leaf 0xfddf425e)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0xd55a3344)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x12a64d276)) (leaf 0x1fe3c4778af)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0xbc5712e0)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x11361f26a)) (leaf 0x3b83f0700dd1b43504e05c))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xeb5cf252)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0x149e8c288)) (leaf 0x2023fc7c8f1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 19 6 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(inc h 7 2 (by decide))⟩,(up h 85 [86, 81, 69] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 31 6 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(prev h 0 4 (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 25 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 13 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 56 [54, 52, 40] (by decide)),(inc h 37 7 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 98] (by decide)),(inc h 22 2 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(prev h 10 5 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 34 7 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(prev h 3 4 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 28 3 (by decide))⟩,(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(inc h 16 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(inc h 43 7 (by decide))⟩,(up h 128 [127, 124, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1a624c29813)) (.fork (leaf 0x113183) (leaf 0x1706d95b0))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xf95eb3d4)) (leaf 0x1ce32463887))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0xd0599244)) (leaf 0x1da2c4568a5)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x125643274)) (leaf 0x1f63ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0xb7567236)) (leaf 0x1b22844c895)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x10d613424)) (leaf 0x1c23644c859))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0xe5dc4250)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x13ee764ea)) (leaf 0x1fe3ec758bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x17a2ec568ab)) (.fork (leaf 0x15a2744680d) (leaf 0x18c711620))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x104e02262)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0xdb5af35c)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0xfe1c437867) (leaf 0x12fe5827a)) (leaf 0x1f23d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xc257d23c)) (leaf 0x16a29451885)) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0x11862926c)) (leaf 0x1ea3a4728e3))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xf05d93b0)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x1546a128e)) (leaf 0x60040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(bitC h 0 1 3 (by decide)),(prev h 54 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(prev h 20 7 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(inc h 9 2 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 33 4 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(inc h 2 1 (by decide))⟩,(up h 76 [74, 80, 108] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(inc h 15 3 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(prev h 40 6 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 62 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 24 2 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(prev h 12 3 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(inc h 36 4 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 5 2 (by decide))⟩,(up h 82 [81, 90, 66] (by decide))⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(inc h 29 6 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 18 3 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 46 7 (by decide))⟩,(filled h 31 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x11e21c07807)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x14e86c))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xf75e73cc)) (leaf 0x1aa33462885))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0xccd92242)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xea19431845) (leaf 0x12263d272)) (leaf 0x1f23a464869)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0xb45612c0)) (leaf 0x32c3585b09e12e24843016)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x133836)) (leaf 0x1f23646b8c9))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xe1dbc24e)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x140850)) (leaf 0x1f23d46c879))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x19a31446885)) (.fork (leaf 0x19a2b44688b) (leaf 0x15687c))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x1015fb260)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xd85a9248)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1da1f43886d) (leaf 0x12ce524a2)) (leaf 0x2023c4768e9)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xbf57723a)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x11562326a)) (leaf 0x10d1df))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xeddd4254)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x14fe9828c)) (leaf 0x42004))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(prev h 20 3 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(inc h 8 2 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 32 5 (by decide))⟩,(up h 116 [124, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(prev h 1 2 (by decide))⟩,(low h 75 [73, 79, 67, 91, 107, 11] (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 14 2 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 124 [122, 108, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(inc h 23 2 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 11 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 54 [56, 62, 118] (by decide)),(prev h 35 5 (by decide))⟩,(up h 120 [118, 116, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 4 3 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 28 7 (by decide))⟩,(bitC h 46 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 17 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(inc h 45 5 (by decide))⟩,(filled h 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0xe21a418829)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x152874))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0xfbdf025c)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xd2d9e33a)) (leaf 0x1da2f45682d)) (.fork (.fork (leaf 0xe21a424829) (leaf 0x128649276)) (leaf 0x1e23b45686d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x11c808)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x10fe18268)) (leaf 0x1ba36c6989b))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xe7dc838e)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x1438d6)) (leaf 0x1fe3dc6f8bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x1f23a46c8c9)) (.fork (leaf 0x16a2644a893) (leaf 0x2bb))) (.fork (.fork (leaf 0xc214424811) (leaf 0x106e0640a)) (leaf 0x1aa34c49853))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0xdd5b3364)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0x10716f) (leaf 0x13e84c)) (leaf 0x1fe3e47b877)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xc5d84306)) (leaf 0x10f1a5)) (.fork (.fork (leaf 0xc217c2e859) (leaf 0x11be3026e)) (leaf 0x1ee3a4738e3))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x12c8a8)) (leaf 0x2023045f841)) (.fork (.fork (leaf 0xfa1d43685d) (leaf 0x14a864)) (leaf 0x7c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(inc h 21 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 9 7 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(inc h 34 3 (by decide))⟩,(up h 118 [120, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(inc h 27 3 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 15 7 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 127 [123, 111, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(prev h 24 6 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(prev h 12 7 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(bitC h 54 0 3 (by decide)),(pinD h 37 0 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(prev h 6 2 (by decide))⟩,(bitC h 17 1 1 (by decide))⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(inc h 30 6 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩,⟨⟨(up h 62 [58, 54, 46] (by decide)),(pinD h 49 0 (by decide))⟩,(filled h 59 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x790da1ac35061092)) (.fork (leaf 0xfe1ec3b86f) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xf4de2258)) (leaf 0x1822c450841))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x120810)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x11e635270)) (leaf 0x1ee39c718c7)))) (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0xb0d5a2b2)) (leaf 0x13225442815)) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x108e0a264)) (leaf 0x1ba35469895))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xdf5b724c)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xe21bc28831) (leaf 0x13466127c)) (leaf 0x1fe3dc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0xc216428849)) (.fork (leaf 0x3185309611021c41006) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x12f82e)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0xd4da2246)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x129e4c276)) (leaf 0x1e23bc7386f)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0xbbd702de)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1358ba)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0xea5cd252)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0xf21dc3a859) (leaf 0x148e8a288)) (leaf 0x4007f8fa1ec3b86f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 19 5 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(inc h 31 4 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(prev h 0 2 (by decide))⟩,(up h 74 [76, 66, 10] (by decide))⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 25 3 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 13 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 56 [55, 40, 24] (by decide)),(inc h 37 6 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(low h 67 [68, 65, 75, 83, 99, 3] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(inc h 10 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 34 6 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(prev h 3 3 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(inc h 16 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 60 [59, 58, 44] (by decide)),(inc h 43 5 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a03402803) (leaf 0x19e23c2780f)) (.fork (leaf 0x3043085109211421841802) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xf8dea3d2)) (leaf 0x1ae32463887))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x122814)) (leaf 0x17a2b45588d)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x124e42274)) (leaf 0x1de3ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x11b806)) (leaf 0x1b22844c897)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x10ce12422)) (leaf 0x1f23846c899))) (.fork (.fork (.fork (leaf 0xe21041882d) (leaf 0x128820)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x13be704de)) (leaf 0x4007c8f61e83a06c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1822f45089d)) (.fork (leaf 0x15a2344280d) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x131832)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xdadae24a)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x13d8ca)) (leaf 0x1e234458871)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x11e88c)) (leaf 0x15a29451885)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x11762726c)) (leaf 0x1ce38c51863))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xefdd8256)) (leaf 0x1fe3045f89f)) (.fork (.fork (leaf 0x1f61f43d83b) (leaf 0x153ea028e)) (leaf 0x5b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 66] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(low h 65 [67, 69, 73, 81, 97, 1] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 20 6 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 33 3 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 76 [75, 80, 108] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 56] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(prev h 39 7 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(cycle h [78, 80, 94, 96] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 12 2 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 120 [104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 29 4 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 18 2 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨⟨(up h 61 [62, 29, 125] (by decide)),(inc h 46 6 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x3a05406805)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0xf6de625a)) (leaf 0x1ca32462885))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x121812)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x12163b272)) (leaf 0x1f23c4748c9)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0xb3d60234)) (leaf 0x16e2644b817)) (.fork (.fork (leaf 0xea15429815) (leaf 0x10ae0e264)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x12781e)) (leaf 0x1ee2fc5b897)) (.fork (.fork (leaf 0x1e21c428831) (leaf 0x137e6827e)) (leaf 0x2023e47a879))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x19231444885)) (.fork (leaf 0x1962ac4788b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xce12423807) (leaf 0x130830)) (leaf 0x19a32c4584b))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xd75a7248)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xfa1c43684d) (leaf 0x12c6514a0)) (leaf 0x1e23bc748b1)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xbe57523a)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x114e2226a)) (leaf 0x1fe37c6785f))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xed5d3254)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x14685c)) (leaf 0x2023e4708c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 20 2 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 32 3 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(inc h 1 1 (by decide))⟩,(up h 75 [76, 91, 11] (by decide))⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 25 7 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨⟨(up h 56 [40, 24, 120] (by decide)),(inc h 38 6 (by decide))⟩,(up h 124 [122, 128, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 11 2 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 54 [56, 62, 38] (by decide)),(prev h 35 4 (by decide))⟩,(up h 120 [119, 116, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 4 1 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 28 6 (by decide))⟩,(up h 111 [103, 127, 47] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 17 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 128 [124, 112, 96] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1c628c31823)) (.fork (leaf 0x3105208c11021441004) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0xfb5ef25c)) (leaf 0x1d2324638c5))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0xd259d338)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0xf21c434829) (leaf 0x13b846)) (leaf 0x1e23b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0xb9d6c2d6)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xf21842c849) (leaf 0x1348b8)) (leaf 0x1ba36c698cb))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xe75c738c)) (leaf 0x17e2ec5583b)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x142e7e284)) (leaf 0x1fe3dc778bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x2023e4608b9)) (.fork (leaf 0x1a62cc49883) (leaf 0x2b7))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x106605408)) (leaf 0x1c234464851))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0xdcdb2362)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0x1de1fc3886f) (leaf 0x13165b27a)) (leaf 0x1fe3e47b8d7)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0xc4581300)) (leaf 0x1ca2d452885)) (.fork (.fork (leaf 0x10915f) (leaf 0x11ae2e26e)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xf1ddc3b6)) (leaf 0x2023045f8a1)) (.fork (.fork (leaf 0x10c17b) (leaf 0x15aeae55a)) (leaf 0x73))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(inc h 21 4 (by decide))⟩,(up h 100 [99, 98, 116] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(prev h 9 6 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(prev h 2 6 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 15 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(inc h 41 7 (by decide))⟩,(up h 127 [123, 119, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(cycle h [92, 96, 124, 128] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 24 5 (by decide))⟩,(up h 104 [100, 112, 40] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(prev h 12 6 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 55 [56, 63, 119] (by decide)),(inc h 36 7 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(prev h 5 6 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 30 4 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(prev h 18 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨⟨(bitC h 60 0 5 (by decide)),(prev h 48 6 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x10a20c02803)) (.fork (leaf 0xfe1ec3783f) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xf5de4258)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xca58d240)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x11fe38270)) (leaf 0x1e23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0xb2d5e2ba)) (leaf 0x16e2644b887)) (.fork (.fork (leaf 0xb215429815) (leaf 0x109e0c264)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xe05b924c)) (leaf 0x16e2cc53897)) (.fork (.fork (leaf 0xe21b428831) (leaf 0x13f84e)) (leaf 0x2023e47b8f5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1b634c2d853)) (.fork (leaf 0x19222442809) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xaa13422805) (leaf 0xfedf625e)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0xd5da4346)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xfa1c43686b) (leaf 0x13c848)) (leaf 0x1fe3bc7586f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xbd5732e4)) (leaf 0x1822844c891)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x113e2026a)) (leaf 0x1121dd))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x12a8a4)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x1458da)) (leaf 0x2023fc788c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 19 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(inc h 7 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(inc h 31 7 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(prev h 0 6 (by decide))⟩,(up h 75 [76, 67, 91] (by decide))⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 25 5 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 13 6 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨⟨(up h 56 [54, 40, 24] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 124 [123, 122, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 68 [66, 100, 4] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 22 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(prev h 10 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 56, 62] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(prev h 3 6 (by decide))⟩,(up h 80 [76, 72, 96] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 28 4 (by decide))⟩,(bitC h 45 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 128 [127, 120, 96] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03404805) (leaf 0x13a26c0e81b)) (.fork (leaf 0x18a29444885) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x10113f) (leaf 0x12e8ac)) (leaf 0x19231c43847))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0xd159b244)) (leaf 0x1622b44682d)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x126645274)) (leaf 0x1d638c658ab)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0xb8569236)) (leaf 0x3605c09912c25044018)) (.fork (.fork (leaf 0xf21842c857) (leaf 0x10de14426)) (leaf 0x1f236464859))) (.fork (.fork (.fork (leaf 0x1621c418829) (leaf 0xe65c5250)) (leaf 0x1f23045c8b5)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x142854)) (leaf 0x1fe3ec5d87b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x2023c4608b1)) (.fork (leaf 0x1a625c4a893) (leaf 0x158900))) (.fork (.fork (leaf 0xc214427849) (leaf 0x105603404)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xdbdb035e)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x13065927a)) (leaf 0x1f23d45a875)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0xc357f2fc)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x13783e)) (leaf 0x1d2394718a5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xf0dda3b2)) (leaf 0x1822fc5e8a1)) (.fork (.fork (leaf 0x10317b) (leaf 0x1488e0)) (leaf 0xc3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 34] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 66 [68, 82, 98] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 0 (by decide)),(pinD h 21 1 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(inc h 9 4 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(inc h 33 6 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(inc h 2 3 (by decide))⟩,(low h 76 [75, 74, 68, 92, 108, 12] (by decide))⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 56, 88] (by decide)),(inc h 15 4 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(cycle h [88, 96, 120, 128] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(pinD h 63 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 24 3 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(prev h 12 4 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 36 5 (by decide))⟩,(up h 122 [124, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(prev h 5 4 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 18 4 (by decide))⟩,(up h 96 [95, 94, 80] (by decide))⟩,⟨⟨(bitC h 60 0 1 (by decide)),(pinD h 47 1 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x11e22c0780b)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xf7de83ce)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0xcdd94242)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x12363f272)) (leaf 0x1101e9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xb55632c4)) (leaf 0x1422644b895)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x10be10266)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xe2dbe24e)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x13a66d280)) (leaf 0x4007c8f61d03605c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002403004) (leaf 0x1da3345688d)) (.fork (leaf 0x15a27446885) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1025fd260)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xd95ab248)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x12d6534a4)) (leaf 0x1e23b474871)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xc057923a)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x13683c)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xee5d53a8)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x150e9a28c)) (leaf 0x4e01c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 20 4 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(inc h 8 4 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 32 7 (by decide))⟩,(bitC h 51 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(prev h 1 4 (by decide))⟩,(up h 76 [75, 74, 80] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 26 2 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 14 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(inc h 39 4 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 12, 36, 68] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(inc h 23 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 35 6 (by decide))⟩,(up h 120 [118, 116, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 4 5 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(prev h 17 6 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(inc h 45 7 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x16a2cc1a833)) (.fork (leaf 0x12e23c44887) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xfc5f125c)) (leaf 0x3a06c0d019231844048))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x123896)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x128e4a276)) (leaf 0x1da3345686d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xbad6e238)) (leaf 0x1422744d81d)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x110e1a268)) (leaf 0x1f636c698cb))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1298a2)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xfe1dc33857) (leaf 0x145e84286)) (leaf 0x4007f8f61dc3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x2023fc7c8f7)) (.fork (leaf 0x16a2744c895) (leaf 0x2bf))) (.fork (.fork (leaf 0xe218428811) (leaf 0x10760740c)) (leaf 0x1ba3646a8d3))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x12689c)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x10a16f) (leaf 0x13365f27c)) (leaf 0x1f23dc738b7)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xc6d8630a)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0xc21742c851) (leaf 0x138840)) (leaf 0x1d239c718a7))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xf3de0258)) (leaf 0x1822f4588a1)) (.fork (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x15e6b5294)) (leaf 0x7f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(cycle h [25, 26, 89, 90] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(inc h 21 6 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 34 4 (by decide))⟩,(up h 118 [102, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 3 1 (by decide))⟩,(up h 78 [77, 80, 14] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 27 5 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 59 [63, 51, 43] (by decide)),(inc h 42 6 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(prev h 24 7 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(bitC h 54 0 4 (by decide)),(inc h 37 4 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(prev h 6 4 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 48 [46, 44, 40] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(inc h 19 3 (by decide))⟩,(up h 96 [94, 88, 80] (by decide))⟩,⟨⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(inc h 49 6 (by decide))⟩,(filled h 62 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xf45e13c0)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0xc8589310)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x11de34466)) (leaf 0x1de39c718a7)))) (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0xb0559232)) (leaf 0x1aa2644a885)) (.fork (.fork (leaf 0x1a615429813) (leaf 0x108609264)) (leaf 0x1ea3746a8d3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xdedb636a)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xe21bc36831) (leaf 0x133e604be)) (leaf 0x1fe3dc738b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x19231c24847)) (.fork (leaf 0x18e25c47887) (leaf 0x1538f6))) (.fork (.fork (leaf 0x18a13424845) (leaf 0xfcdf23e2)) (leaf 0x360680c918c31044048))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0xd45a1340)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x12964b494)) (leaf 0x1fe3c4778e7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xbbd70238)) (leaf 0x1be2844f88f)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x13583a)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xe9dcc252)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x1448d8)) (leaf 0x4007f8fa1ec3b85f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 19 4 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(prev h 6 7 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(prev h 31 3 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(inc h 0 1 (by decide))⟩,(up h 74 [76, 66, 106] (by decide))⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 25 2 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 13 3 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 56 [55, 54, 24] (by decide)),(prev h 37 5 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 67 [71, 75, 99] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(prev h 21 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(prev h 10 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(prev h 34 5 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 3 3 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 16 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a02402803) (leaf 0x15e23c1780f)) (.fork (leaf 0x14622c42883) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xf8dea25a)) (leaf 0x19e32463847))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0xcf597242)) (leaf 0x15a2ac5282d)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x124641274)) (leaf 0x1f63bc758e3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0xb6d662ca)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x10ce12266)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xe45c124e)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x13be70280)) (leaf 0x4007c8f61e83a05c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1822e450899)) (.fork (leaf 0x19a2b446885) (leaf 0x15787e))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x103e00260)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x1560bc15823) (leaf 0x12589a)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0x13d84a)) (leaf 0x1e23a458871)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x11e80c)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x116e2626c)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x12b8a6)) (leaf 0x1fe3045f8af)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x15369f28e)) (leaf 0x5a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 10] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 20 6 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(inc h 8 7 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 33 2 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(prev h 1 7 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 14 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(inc h 39 7 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 23 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 85] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 120 [116, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 29 3 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(inc h 46 5 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x11221404805)) (.fork (leaf 0x1fe1fc2f83f) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x12d8aa)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xcbd90240)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x1c619431823) (leaf 0x120e3a272)) (leaf 0x1f23a4728c9)))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x11a884)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x10a60d418)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0xe0dba372)) (leaf 0x1ee2dc59837)) (.fork (.fork (leaf 0xe21a428831) (leaf 0x13766727e)) (leaf 0x1f23dc74879))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x1d638c35863)) (.fork (leaf 0x19623c45883) (leaf 0x1558fa))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x1005f925e)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x124818)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0xfa1c436865) (leaf 0x12c651278)) (leaf 0x1e23bc768b1)))) (.fork (.fork (.fork (.fork (leaf 0x10111b) (leaf 0x11d88a)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x114621440)) (leaf 0x1fe37c6b85f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xecdd23a2)) (leaf 0x1822f45689d)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x14d69328a)) (leaf 0x2023e4788c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 63 [47, 31, 127] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 7 7 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(inc h 32 2 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 25 6 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(prev h 13 7 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨⟨(up h 56 [52, 40, 24] (by decide)),(inc h 38 5 (by decide))⟩,(up h 124 [123, 116, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(inc h 22 7 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 54 [56, 50, 62] (by decide)),(inc h 35 4 (by decide))⟩,(up h 120 [119, 118, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 0 (by decide)),(pinD h 4 1 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(prev h 28 5 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 17 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 44 7 (by decide))⟩,(up h 128 [124, 120, 96] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a09406805) (leaf 0x1c228430821)) (.fork (leaf 0x3105209411021441004) (leaf 0x151872))) (.fork (.fork (leaf 0x1821041f831) (leaf 0xfadee3da)) (leaf 0x1151c7))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xd259d244)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0xd219424829) (leaf 0x126e4648a)) (leaf 0x1da3ac668ad)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xb956b2d4)) (leaf 0x17626c4581b)) (.fork (.fork (leaf 0xf21842c855) (leaf 0x134838)) (leaf 0x1be3746d8d3))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xe75c7250)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x14267d284)) (leaf 0x1fe3ec7b87f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x1a62cc4b893) (leaf 0x2b5))) (.fork (.fork (leaf 0xe21842884d) (leaf 0x106605262)) (leaf 0x1e2384688c9))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0xdcdb224a)) (leaf 0x1ea2f45a8a5)) (.fork (.fork (leaf 0xfe1c43782f) (leaf 0x130e5a4b2)) (leaf 0x1fe3e47b8e7)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0xc458123c)) (leaf 0x15a29442825)) (.fork (.fork (leaf 0x10615f) (leaf 0x11a62d26e)) (leaf 0x1ca38c628a5))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xf1ddc256)) (leaf 0x1822fc58841)) (.fork (.fork (leaf 0x10a17b) (leaf 0x157ea8290)) (leaf 0x70060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 66] (by decide)),(cycle h [16, 48, 80, 112] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(prev h 21 3 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 9 6 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(prev h 33 7 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(prev h 2 5 (by decide))⟩,(up h 77 [69, 93, 13] (by decide))⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 15 6 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 41 6 (by decide))⟩,(up h 127 [125, 123, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(inc h 12 6 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨⟨(up h 55 [56, 63, 23] (by decide)),(prev h 36 6 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(inc h 5 6 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨⟨(bitC h 46 0 2 (by decide)),(inc h 30 3 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 18 6 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩,⟨⟨(bitC h 60 0 4 (by decide)),(inc h 47 7 (by decide))⟩,(filled h 47 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1201c02803)) (.fork (leaf 0xfe1ec3785f) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xf55e33c4)) (leaf 0x400608be1782e058040))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0xc9d8c240)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x11f63746c)) (leaf 0x1f23c4748e7)))) (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0xb255d2b8)) (leaf 0x13225c49817)) (.fork (.fork (leaf 0xea1642a853) (leaf 0x10960b414)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xdfdb836e)) (leaf 0x17e2dc59837)) (.fork (.fork (leaf 0x1e21c436869) (leaf 0x134e624c2)) (leaf 0x112a23))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x1ae34c2b853)) (.fork (leaf 0x13222442809) (leaf 0x1548f8))) (.fork (.fork (leaf 0x18a12422805) (leaf 0xfe5f525e)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0xd5da4246)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x12a64d498)) (leaf 0x1fe3bc758af)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xbcd722e2)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x11361f43c)) (leaf 0x10e1dd))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x12a824)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x1f21e43a859) (leaf 0x14585a)) (leaf 0x2023fc7c8c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 19 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(inc h 7 3 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(prev h 31 6 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(prev h 0 5 (by decide))⟩,(up h 75 [76, 73, 11] (by decide))⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(prev h 25 4 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 13 5 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨⟨(up h 56 [54, 52, 120] (by decide)),(prev h 37 7 (by decide))⟩,(conC h 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 22 3 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(inc h 10 6 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(prev h 34 7 (by decide))⟩,(up h 119 [117, 127, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(prev h 3 5 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(prev h 28 3 (by decide))⟩,(bitC h 45 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 60 [58, 44, 124] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 128 [127, 124, 96] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a03404805) (leaf 0x13a2540e815)) (.fork (leaf 0x115183) (leaf 0x1508f0))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x12e82c)) (leaf 0x1ce32463847))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xd0d9a244)) (leaf 0x1622b45282d)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x125e44274)) (leaf 0x1f63ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0xb7d68236)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x10de14266)) (leaf 0x1f236464899))) (.fork (.fork (.fork (leaf 0xe20c414811) (leaf 0xe5dc4386)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x13f6774ec)) (leaf 0x1fe3ec6d8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1822f4588ad)) (.fork (leaf 0x19e23c4580f) (leaf 0x158880))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x105603262)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0xdbdb024a)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x12fe584ae)) (leaf 0x1f23d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0xc2d7e23c)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x118e2a26c)) (leaf 0x1d2394718c5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xf0dda256)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0x102a03) (leaf 0x1546a1540)) (leaf 0x43))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 18] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(bitC h 0 1 4 (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 9 3 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 33 5 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(inc h 2 2 (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 8, 56] (by decide)),(prev h 15 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(prev h 40 7 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(cycle h [86, 88, 94, 96] (by decide))⟩,⟨(up h 71 [69, 103, 7] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(inc h 12 4 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(prev h 36 4 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(inc h 5 3 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(inc h 29 7 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 18 4 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(prev h 46 7 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0xd212414809)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xf7de825a)) (leaf 0x1ca33462885))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xcd593242)) (leaf 0x1622b4558a5)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x122e3e272)) (leaf 0x3d03e0780e91cc39054068)))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0xb4d622c2)) (leaf 0x114197)) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1338b6)) (leaf 0x1b235c64899))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xe25bd24e)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x1408d0)) (leaf 0x4007c8f41d03605c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x16a2944a885)) (.fork (leaf 0x19a2b44888d) (leaf 0x1568fc))) (.fork (.fork (leaf 0xce15c23807) (leaf 0x101dfc260)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0xd8daa248)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x12d653278)) (leaf 0x1e23b4748b1)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0xbfd7823a)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x115623444)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xee5d5254)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x15069928c)) (leaf 0x4c018))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 20 4 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 8 3 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 32 6 (by decide))⟩,(low h 116 [115, 114, 120, 124, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(prev h 1 3 (by decide))⟩,(bitC h 10 1 3 (by decide))⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 14 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 3] (by decide)),(inc h 23 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(inc h 11 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 35 6 (by decide))⟩,(up h 120 [118, 116, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(inc h 4 4 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 28 7 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 17 6 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(inc h 45 6 (by decide))⟩,(filled h 11 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0xe21b41882d)) (.fork (leaf 0x3105209411822042882) (leaf 0x1528f4))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xfbdf03de)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x123816)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1d21c434849) (leaf 0x128649490)) (leaf 0x1da394668ad)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x11c888)) (leaf 0x1ba2844e89b)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x110619268)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x129822)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x145683286)) (leaf 0x1fe3dc5f87f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x2023e4788e9)) (.fork (leaf 0x13a2644a885) (leaf 0x2bd))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x107607262)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x12681c)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0x108a0f) (leaf 0x13e8cc)) (leaf 0x1f23dc738d7)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xc6585308)) (leaf 0x16e29c51887)) (.fork (.fork (leaf 0xc217c2c851) (leaf 0x11c63126e)) (leaf 0x1d239c718c7))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xf35df258)) (leaf 0x1822f45c8a1)) (.fork (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x14a8e4)) (leaf 0x7e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 98] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(prev h 21 5 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(prev h 34 3 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 78 [77, 80, 110] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 27 4 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(inc h 42 5 (by decide))⟩,(up h 127 [123, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(pinD h 37 1 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(prev h 6 3 (by decide))⟩,(up h 83 [81, 91, 67] (by decide))⟩,⟨⟨(up h 48 [47, 44, 40] (by decide)),(inc h 30 7 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(inc h 19 2 (by decide))⟩,(up h 96 [94, 92, 80] (by decide))⟩,⟨⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(pinD h 49 1 (by decide))⟩,(filled h 61 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x3906a0cc19021022)) (.fork (leaf 0xfe1ec3b85f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xf4de23c2)) (leaf 0x20230458841))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x120890)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x11ee36270)) (leaf 0x1ee39c718a7)))) (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0xb155b2b4)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x108e0a412)) (leaf 0x1ea354698c5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xdf5b736c)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x1e21c437851) (leaf 0x1346614c0)) (leaf 0x1fe3dc5b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x19a32c2684b)) (.fork (leaf 0x19226444887) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xca12422805) (leaf 0x12f8ae)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xd4da2342)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x129e4c496)) (leaf 0x1fe3c4778cf)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xbc571238)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x112e1e26a)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0xeadce252)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0x1f21e43b875) (leaf 0x14968b288)) (leaf 0x4007f8fa1ec3b86f0be))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 19 5 (by decide))⟩,(up h 96 [88, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 31 5 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(prev h 0 3 (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(prev h 25 3 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 13 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 56 [55, 40, 120] (by decide)),(prev h 37 6 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(prev h 10 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(prev h 34 6 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 3 4 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 28 2 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(inc h 16 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(up h 60 [59, 58, 124] (by decide)),(inc h 43 6 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a05402803) (leaf 0x3a06c0a813)) (.fork (leaf 0x10ea1b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xf95eb25a)) (leaf 0x1ae32463847))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x122894)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0xf21c434867) (leaf 0x124e42482)) (leaf 0x1de3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x11b886)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x10d613266)) (leaf 0x1f23846c859))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xe55c3250)) (leaf 0x1f23045c8b7)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x13e6754e8)) (leaf 0x4007c8f61e83a06c0b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x17a2d4568a5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1318b2)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0x760ac1180b) (leaf 0xdb5af24a)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0x12f65727a)) (leaf 0x400788ee1d83a0680b0)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xc1d7c23c)) (leaf 0x15a29451825)) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x117e2826c)) (leaf 0x1da3a4728e3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xf05d9256)) (leaf 0x1fe3045f83f)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x153ea053e)) (leaf 0x5d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 10, 18] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(conC h 6 (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 20 7 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(prev h 33 3 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(inc h 15 2 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(prev h 40 5 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 5] (by decide)),(inc h 12 3 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(inc h 36 3 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 5 1 (by decide))⟩,(up h 82 [81, 86, 18] (by decide))⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(inc h 29 5 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 18 3 (by decide))⟩,(up h 95 [96, 127, 31] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(prev h 46 6 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x5a09406805)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0xf75e725a)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x121892)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x121e3c272)) (leaf 0x1f23c474869)))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xb4561234)) (leaf 0x1ae2644b817)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x10ae0e41a)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x12789e)) (leaf 0x1ee2dc53897)) (.fork (.fork (leaf 0x3c0400710d81a028030) (leaf 0x13866927e)) (leaf 0x1f23d474879))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x15a29446885)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x1308b0)) (leaf 0x1ba3346588d))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xd7da8248)) (leaf 0x1e230458831)) (.fork (.fork (leaf 0xfa1c43682d) (leaf 0x12ce52278)) (leaf 0x1e23bc74871)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xbed7623a)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x114e22442)) (leaf 0x3bc3f8700df1b43584f05e))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xed5d33a4)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x1468dc)) (leaf 0x2023c4708c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 20 3 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 32 4 (by decide))⟩,(up h 116 [120, 124, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 1 2 (by decide))⟩,(up h 75 [76, 107, 11] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 25 7 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(inc h 38 7 (by decide))⟩,(up h 124 [122, 116, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 11 3 (by decide))⟩,(up h 88 [96, 120, 24] (by decide))⟩,⟨⟨(up h 54 [56, 62, 22] (by decide)),(inc h 35 5 (by decide))⟩,(up h 120 [119, 116, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 4 2 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(prev h 28 6 (by decide))⟩,(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 17 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 128 [120, 112, 96] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x620b414825)) (.fork (leaf 0x3104a08c11021441004) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0xfb5ef3dc)) (leaf 0x1d2364648c5))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0xd2d9e244)) (leaf 0x1da2f45688d)) (.fork (.fork (leaf 0x1d21e438869) (leaf 0x13b8c6)) (leaf 0x1e23b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0xba56d2d8)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x10f617268)) (leaf 0x1f63746d8d3))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xe7dc8250)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x143856)) (leaf 0x1fe3dc7787f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1a2334648c5)) (.fork (leaf 0x13225449885) (leaf 0x2b9))) (.fork (.fork (leaf 0xe218428849) (leaf 0x106e06262)) (leaf 0x1e238468851))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0xdd5b324a)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x13165b4b4)) (leaf 0x1fe3e47b8b7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xc4d82302)) (leaf 0x3483905a0ac15029451024)) (.fork (.fork (leaf 0x10aa13) (leaf 0x11b62f26e)) (leaf 0x1de3a4738e3))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xf25dd3b8)) (leaf 0x1822fc50841)) (.fork (.fork (leaf 0xfa1ec3a86d) (leaf 0x15b6af55c)) (leaf 0xf3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(cycle h [18, 20, 22, 24] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(prev h 21 4 (by decide))⟩,(up h 100 [98, 108, 116] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(inc h 9 7 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(prev h 2 7 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(inc h 27 2 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 15 7 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 127 [123, 119, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(inc h 12 7 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(prev h 36 7 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(prev h 5 7 (by decide))⟩,(low h 82 [81, 84, 86, 90, 114, 18] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 30 5 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(prev h 18 7 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨⟨(up h 62 [61, 58, 54] (by decide)),(prev h 48 7 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x5209404805)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xf5de43c6)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0xcad8e240)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x11fe3846e)) (leaf 0x1f23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0xb355f2bc)) (leaf 0x1ae2644b887)) (.fork (.fork (leaf 0xba15429815) (leaf 0x109e0c416)) (leaf 0x1ee37c6b8d3))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0xe05b9370)) (leaf 0x1ee2dc59897)) (.fork (.fork (leaf 0x1e21c436851) (leaf 0x13f8ce)) (leaf 0x1f23dc7a879))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x1ca38c32863)) (.fork (leaf 0x19226444809) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x18a13422805) (leaf 0xff5f725e)) (leaf 0x1b63346584b))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0xd65a5246)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x13c8c8)) (leaf 0x1fe3bc7386f)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xbdd742e6)) (leaf 0x1c230450899)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x113e2043e)) (leaf 0x1fe37c6d85f))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xec5d1254)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x14c69128a)) (leaf 0x2023fc708c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(prev h 19 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(inc h 7 5 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(prev h 31 7 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(prev h 0 7 (by decide))⟩,(up h 75 [76, 67, 107] (by decide))⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(prev h 25 5 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(prev h 13 6 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨⟨(up h 56 [54, 40, 120] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 124 [123, 122, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 22 5 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(inc h 10 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(prev h 3 7 (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(prev h 28 4 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(inc h 17 2 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 44 5 (by decide))⟩,(up h 128 [127, 112, 96] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a03404805) (leaf 0xc21741081d)) (.fork (leaf 0x3105209411822042804) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x10413f) (leaf 0xfa5ed25c)) (leaf 0x38c3986b0ce18e30843046))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0xd1d9c244)) (leaf 0x17a2b45282d)) (.fork (.fork (leaf 0xf21c434865) (leaf 0x126645488)) (leaf 0x3e8770ec1d63285506a)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0xb85692d0)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x10e615266)) (leaf 0x1b23244c859))) (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0xe65c5388)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x1428d4)) (leaf 0x110a1f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1a626c4b893) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0xe21842884f) (leaf 0x105e04262)) (leaf 0x1e2384688cd))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0xdc5b124a)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0x1de1c437867) (leaf 0x1306594b0)) (leaf 0x3e83f07c0f51e43906a074)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xc3d8023c)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0x1378be)) (leaf 0x1ea3b4728e3))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xf15db256)) (leaf 0x1822fc588a1)) (.fork (.fork (leaf 0x104a07) (leaf 0x156ea6290)) (leaf 0x64048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 66] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(inc h 21 2 (by decide))⟩,(low h 99 [97, 103, 107, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(inc h 9 5 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(prev h 33 6 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(prev h 2 3 (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(prev h 15 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 41 1 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(inc h 12 5 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(prev h 36 5 (by decide))⟩,(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 5 5 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 18 5 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(inc h 47 5 (by decide))⟩,(filled h 35 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x12223c0880f)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xf85e925a)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0xce595242)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x13a844)) (leaf 0x1161e9)))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0xb5d642c6)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x10c611266)) (leaf 0x1f23646a8c9))) (.fork (.fork (.fork (leaf 0x620b414811) (leaf 0xe35bf24e)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x13ae6e280)) (leaf 0x3e47b0f41d03605c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109109) (leaf 0x1722d44c895)) (.fork (leaf 0x19a27446885) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x104147) (leaf 0x102dfe260)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xd9dac248)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x1da1f43684d) (leaf 0x12de54278)) (leaf 0x1e23b4688b1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xc0d7a2f2)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x1368bc)) (leaf 0x1d639471863))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xeedd63aa)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x14785e)) (leaf 0x54028))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 20 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(inc h 8 5 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 33 0 (by decide))⟩,(bitC h 51 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(prev h 1 5 (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 8] (by decide)),(inc h 14 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 39 5 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 4 (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(inc h 23 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 11 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 54 [62, 38, 118] (by decide)),(inc h 35 7 (by decide))⟩,(up h 120 [118, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(prev h 4 6 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(prev h 17 7 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(pinD h 46 0 (by decide))⟩,(filled h 19 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e02403803) (leaf 0xfe1dc1f837)) (.fork (leaf 0x12e23c43883) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0xfc5f13e0)) (leaf 0x3a06c0c918c31044048))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xd3da0246)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1d21e434829) (leaf 0x128e4a492)) (leaf 0x1fe3c4778eb)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xbb56f238)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x11161b268)) (leaf 0x1b634c6589b))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xe8dca252)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x146685286)) (leaf 0x4007f8fa1dc3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x119802)) (.fork (leaf 0x13a2644a815) (leaf 0x63e))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0x132834)) (leaf 0x1b2354698c5))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xde5b524c)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xe21bc36869) (leaf 0x13365f4bc)) (leaf 0x1f23dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xc758730c)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xc216428821) (leaf 0x11d633270)) (leaf 0x1ee3bc738e3))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xf3de03be)) (leaf 0x2023045e8a1)) (.fork (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x15eeb6294)) (leaf 0x2702e03c04005006))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 1, 7] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(prev h 21 6 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 10 2 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [60, 20, 116] (by decide)),(prev h 34 4 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 3 2 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 27 6 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 16 2 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 42 7 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(finish h)⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(inc h 13 2 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 56 [55, 54, 52] (by decide)),(prev h 37 4 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(prev h 6 5 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 48 [44, 40, 16] (by decide)),(inc h 31 2 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 19 3 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(inc h 49 7 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x238c4728e019c021f7423084690fb201ec3f04e0180f201fc3ec84650fc138166478e051391323e4dd8dd5137938167018dff12a638144ae894b129a24f44978927093a1f6a702cdcd1c0a37dc6fd8dcb1bfe32544db895313722684703898d12e6323c47588fd1c02243448e89309c0f26944bd883112f938066fb8dfb1b9632544d2897312ea25844b1895b1292323c47588fd121a24744968925124e035425b87dc991f258c4b089a511c6239406b84b90fb938166e68e05134537364ca8dcd132d38167028dff1c0626444c9897b12fa323c497894d1bf225cc6fec961105a258a6fcc95312b9323e4be897b124a20ac4934e039bfe380c49a4dff9bfe325448f4dff9bfe372c4874dff9bf637fc47f4e059bee38126fdcdf71bf623b26fbcdf71bea23626fbcdf71a4a37cc46188c5117222ec45588971122204c4494e059c0a37ec6ff8e03192a372c4bc895312ba25dc4b1896111da23fc487891f126a25344978931124a249c48e890d11fa23ac47188e501b212fc3ee4e039c0632544904e039c06372c4884e039bfe380c4804dff9bf637fc4784dfb9bf637d446d4dfb9bee37ec4644df79a4a37dc4564d25914a371c4534e059c0a254c4af4e059c0a37fc7018c951b9637d46fb894f12a224ec49e8d2511b623c44808911124224cc49a8927123e243c47f88ed11b2323c45688c31176127c3ed4c8f914a323c4534d259bf637dc46388c9117622b469288a69c0b381464a8dcb1c0637fc6fa8dfb1bee37cc49b8939124a2484488890111de23c447188db118e232445c88af0052224444b4dff9bea37fc46e4df591a237244694e05992a38144914c95922a374c48b4e059b9638144894dcb920a372c4834e059c0638144814e039c0637fc47988f511c623744688c9511a538167028e0311ed38167028df511c138167028df9119d38167028dfd116d38167028e011145381663e8c7b111d380e6fa8dff11bd37d66fc8df5119937e66fe8df9116937f67008dfd1141380663d8c79111937fe6fa8dfb119537d66fc8df5116537e66fe8df9113d37f663c8c77111537ee6fa8df7116137d66fc8df5113937e663b8c75111137de6fa8df3113537d663a8c73110d37ce6398c71110937be6f78c369be330d46f7c7f51865378e6f18b1c9bdb378c58d4deb9bc62c626f4cde3162d379e6f18b149bcb2c4c6f1c7eb1621378600488530015377e004885100153776004884f0015376e002884d000d3766002884b000d375e0028849000d375600488350015374e0028829000d374600088250005373e00088230005373600088210005372e000881f00053726000881d0005371e0008819000537163fb87ed1011370e3fa87eb100d37063f687f7100936fe3f587f5100536f6396800a9b771cac0054db98e52002a6dbc727001536d6392800a9b671c8c0054db18e42002a6d7c709001536b6383800a9b571c140054da98e06002a6d3c7010015369637f800a9b471bf40054da18df6002a6cfc6f90015367637b800a9b371bcc0054d998de2002a6cbc6ef00153656376800a9b271bac0054d918dd2002a6c7c6e70015363600586e50011362e00586e30011362600586e10011361e00586df0011361600586dd0011360e36080069b031afc0034d7f8d7a001a6bec6bb000d35ee35c80069af31adc0034d778d6a001a6bac6b3000d35ce34a80069ae31a4c0034d6f8d22001a6b6c68f000d35ae34680069ad31a2c0034d678d0e001a6b2c685000d358e34180069ac31a040034d5f8cfe001a6aec67d000d356e003867b0009356600386790009355e33380029aab19940014d538a96000a6a8c5490005353e270800a9a9b137c0054d4b89ba002a6a4c4db0015351e26c800a9a8b135c0054d4389aa002a6a0c4d3001534fe26180029a7b11d40034d3b88e6001a69cc471000d34de23780069a6b11b40034d33800611ac0004d3188aa000a697c453000534b622880029a57110c0014d298882000a693c43f0005349621e80029a470d2c0044d218692002268fc347001134761a280089a370d0c0044d198682002268bc3230011345619080089a270c7c0044d11863a0022687c3190011343618b80089a17002418a800a9a130024189800a9a0f0024188800a9a0b0024187800a9a070b040024d01857e001267fc2bd000933f615d800499f70a9c0024cf9854a001267bc2a3000933d6150800499e70a7c0024cf1853a0012677c29b000933b614c800499d70a540024ce985260012673c29100093396147800499c70a340024ce18516001266fc289000933760028287000d336e0028285000d33660028283000d335e0028281000d3356135800099a709a40004cd184ce0002667c195000133360c98000999706440004cc9831e0002663c10d001133160858008998704240044cc1820e002265fc105001132f60818008997703d40004cb981e6000265bc0f1000132d60778000996703b40004cb181d60002657c099000932b604b8004995702540024ca981260012653c091000932960478004994702340024ca18116001264fc089000132760438000993701ac0004c9980d2000264bc0670001325603280009927018c0004c9180c20002647c04d000132360258000991701240004c89808e0002643c045000132160218000990701040004c81807e) (q (ReplayFast.packedGroup 6 0x1fa407d82349f93045c71b4fc7827204f43ff4fc58fb210e442a84309f6b3ed43c387e49f871f7403b80de9f831f940e181ec9f7f131c26787dd0fe601d416780dc9f7b0bac3ff4fbb9f760f9c3fe4fbb8f5a1fec1f287e69f730c1c3f94fb78f461fe27dacea307761fe27d9c0e70fb93ec63f28fab0aca070c3f34faf8f361fe27bdcf8b1ef63a427d6c6710fe13eae0f587e49f5338ac3f34fa7879e1fe27d2c1a90fbd3e8e3f28ca7194207aa7d0c1a90fbd3e7e2ac855f1f3b08143f34ebf9d7e1fea7cdc11903053e6670080771ed21fc27cbc7fd0f961ddc2ef87c29f2b0b3c1fd4e7d875239f43fc4f938202131c11a4f918ff21c543cd4f8f81ba1f726c2c4e90ac216226c6cd8d1b0a0dd47c287fc9f1b098c3f74f8b8e861cfc6e24f89874e0ea42be4f8783d21f927c2c74d0e9e3712788c4ef1e213e0e2aa8f818fbe0cd40a54f7f8a9e15444004f7d8c2210ba7bdc7450e8237127bcc7e504523d7a7bbc11d0fbd3dd628785c09ee73a8c3bb85e71ebd3dc610c820f1e3e3dbe2ac87e69edb052c3ef4f6b9e4a0e727b4c7e10e6e3d9e2a9853a9ecb04540928f249ec71f84399850f0a793d860e7876d0af93d7e0f387e49de73bcc3ef4f5d8ff21f2470e4f5b88021fea7acc0390fb13d467a88bba9e9f3d3c6024f579ea22ef27aacf51177d3d4e7a78c069ea32edc6ec8bb89e9f30046ef8c029e933d243ef4f4d8fc20d4c1ac8dc30a7a377c7a5c50f1da13d26711883902993d1e1c68389029d3d163fd82c307fe33fc1834f43842a1f9410a820f04321f9c2ac859c9bb7376c5e74f419bb62f4279fcddb17a53cf65ef82ed17c13cee610837518453ce62ea85db0bba1f943fe83b503cd3cde76a8e229e6b074c3f14f338ff61f2c3fe835707b60ff2798c7df033a388a785cea30eee3c2c3fe4f2f8ff61f8c0ea81fb07fd3cb66ee831a9e570d5c1fd4f298ff60a5c1ff8f279a0636fa792c36906c6370a791c3571e053c862ed860a9e3f16fc3f34f1d8e321f7c0d0814e9e3707bc3f24f198d8e1fec16b87f09e2f375c1d282969e2b1f8429d85451b623b42789c7e3074e074a788c7df066a0532785cdd91e153b7e3fe84151dbe0da46e14f0f8e323c360a687de9e170b841544f09873e20e41cd4f078eda3c161fd87fa9e071f2c3fd87fd1e030f741fe4eff8fe609cc1824efd89623bee25a8dc09df31f8429d85451b621cec6e24ef784ca1fba77ac5c70baa182a779c71702993bc61d887fa9ddf39fc3cd8d9f0e223712776c7e90f96177c3054eeb8ff21e7c3b68ee987fe1fea773c7e10a82219c29f4ee58fc214442e4853e9bb72f2c6ed8bcc9d1f145c7474ee3842a08fa770c7e11a36348c0c44edf882a347c20c4edd867e1f7a76dc7a10ff13b6674a81cf0af93b5e36186c51b813b560d187de9da71f043fe4ed18a0e3712767c6a51d893b36706848108fa3b2e06e8ec980ea1f62763c79f10fa1e6a762c6ab0d621fbc761c27706013b06038806d0ffd33963fd8ce51d7f0e941fd4eb59bba1cd475a4d7d8ffa1ef46be87c29d7b37741ac83550dea186c3f84cbd8fbe05240a58cbd1d7734546e14eb98d3e1a646e04eb78d9e1f0275ac61b0de93ace0d487de9a3b3474690839c9d6303f426487dc9a6b34d46e04eaf8fca156c27e859e9d5b08341108e2e9d570d5c0d083969d5314242898dc49d4f10dc3ec4ea58cea09fc3f94ea38f021de43f283c30ff93a8619a87de9d3f0b3c16587dd08ce1fc274ec4ed09c6371274dc7f3059a0c1274cc3df0f5a1ff274bc7e1031205640ae8dc29d2b047427787e09d2701f43f84e9188361ff2747c51902b63a366e28e8b9bbe370a744c2b3055a36fa743c1d70fc53a1620c87fc9d070d8439c87e09d0338c43f44e7f8ff21e8443d879e9cfb1db41d887e29cf71fa40d4823c9cf331bc63f4e139c262e5a73bce13172939d67098b929ce7384c5c84e119c22294a738ce1114a139be7088a4e9cdb38445264e6b9c22292a734ce111491381670289de991f323c4e34e67991e2712732cc8f1385398e64789c09cc3323c4df4dcd9b9a268272fcdcd133d39766e6899c9cb737344cd4e599b9a2662701ce03131d395e701898c9bff37fc4b84e559bfe25ba6fdcdfb128d394e6fd89449c1f383c4954e519c1e24a264acc951235393e64a89189b97372c4854e4d9b9624226fbcdf711f5382670488e89c9738244734df59bea235a724cdf511a9349669288aa9c8f34944544df39be62262722cdf3112d390e63888829c831fdc3b74e3f8fda18ba71ec7ed084938ee3fa83e89c731fac12e4e3783b61f8a71ac7d9006a202c01b4e338fe61ff41708419082e33c41c0830a9c6313443ed4e2f8c161fa2716c03d0fb138ae2ac8e29076a1f92714c5590aca389e0f687e49c4b09dc1ab81a5072d388e0a987de9c43111c24786250889387e22487d89c3b1fe42d487770f39386e11d87e89c330c0467683049c2f06740c14e1586ce0dbc6e14e13971a37445c74e11948a373c5234e0b86061fca6fcca65037a299a701cdff12ea380c6fc4dff9bf637fc7054e039bfe380c4a64dfb9c1e37ec4964dff9bf637fc4984e0f924a249c706ce0d0fba11fc3ed4e0d814a1f6424287da9c1725244a9895a9bf737ec64a891c9bf737ec6e5890c9bf737dc6fd88fc9bef38246fb88ea9c13) (ReplayFast.packedGroup 6 0x1f743f88dd7074a028c14b8f8f04a238043304e7b8a1e1f9c6db8dbb05ca0b8467c8cf72036401c3fe88730fca08843ef88730fca0cd473d8fc71ee60f3a859d0b30fb542de3f886630982198284dc7e70baa426a7fec7e120263ff285ac7f108be184433050b3a132131c85887dea15f0bfc3ed90af098e1f7c858c7e90352422a857cdb11b7a1f7485787e70a1e14643f087df034241c43fd50af85fe1f7415982fd055a09dc3f7827304fe36c46de8fef209542b62af81c30fc942ae62083b7188542a63f09013034a3ff61ab8ffca14f12e425d900ca0971f743f880e101c6380440a904aa14b161c3f150a398ca319a850c3b507a5427e312861f1efd427606280cf1d11426e2ac8f1ea133040426587e8a12f31047518c42a12b30e473e8c3a9f271f6c2638f930fd1424e83f87dea0b31ff47cb90590fd217ac11c5091840e1f9a847ccaf1b7d423625687daa11708d43f45089826a04c43ff50878fbe05240a880551fd61f947cb82eb0ffe04ec0988dc2a0db41b43fc50858fce087c0e18206a10741fc3f250818fbe045c1d6907f9fd60542765c5830b0a383442d8ecaa0fb04dc0a28dc29f5b09d47d650718fc20d5c13f8277030e41343f75033a06641c42e287e90b961f7407f850f0fc2069411a507ba0a60adc7d75071a066146428790710fc541de3f182df20f2029c83b50798fc6074c71b83af036a36fa83bc09d204e36fc16f9006a0eb1fec3ee87e307fe33fc6df9073813a038c65781d4a0e31f843fd83570fbe41be3f081a1022e0622836c3a70799416682c87fca0d724ec24a893c9a230e6c6888396a0d302a414b4ffd8fc23ff40c4504d80fa4132833c33706761fe438c87eea0cb3a241805033a0661804080823503521f7a831c81501c141863f8865f10ee197282fc2c5059236fa82ec42f0fb1416e107820d04221ff43f290598eee415269fc7fd1f6a4152819c7e910ca40cc69f4edd8e2e3b743fc50319bea3822819c7dd059e1fea69fc7e91a7e21943ee80ff0bf640cc80590310ff5415e3ee8075203d41563e187fca0a70ad41804ef198723bc461d4fc98fc606c47e450458fc6045c7fa50318fc2404c6de8db1206241141ab83faa0a31ffc02a814e9ac32c7c30e8b20a09f2cd459b825304b21ffa822ce7d0fc21f743f39045209e1fbc13b901d056a0adc07087f91db6380403e80750f3635b43ec87f11ac240b419d830507ba0f8c3fe8dbf0d9e374c6e086190cc21d8475587dea09f1f843ee8357209e380403e80750fe241343ec887704fe38647f780e31c1a1f6c224842f1eee1f7c0d08188a09f1f848108187106e1f7a826c7f11c0201d4825c661209318443ec50458fba1f9c82287ef205a0c0418383dd07c609fc13982e50ffa36fc3f88fef0d9e1b4c6e980e11b823804823c60d0cc1411613b8300a0631f843f38db11b7a40c413f9040a08706643ff5041860233841ab83faa0630d5c8188ceb07f534fe43285fb0fce40cc8058db11b7a14942e78d3ea07b1f743f38fef20120f8c1004d6185ca0aac1844d3f8fba1fec16787e301fe34fc81d827f04ee1fbc13987f1201a19846ba8d610c221b243ec86cb0142109c07186d9207a3fbc6ec82e50dae0c1c15782ad0ff21f7c08f8f2f1cfa3b6c3bb87e5207f06c471b503d8fc61fec1d78f2f023e1f7a81dc7dd0ff60b3c3f183051c320b7c80480a7075e038c1ff81fb03ad40263ee8fef201140e63ee82b1203a40266df809d01c540ce3f38db71b7640cc3f48101201208ea81bc7dd0fce3fbc071820304120f8c6538dbea0470aac7055035860a0c041588ff8a0671f9c8058db71b7621942fd85ed0fba401c07f9033206a1f8428a85cf0ff61f8c1ee82070362408c3f250359b7636dc80387e7206a0f743fd5017a02e403281ad02d0fb940ce6dd8db7200e1f743f3821f10821f9481187e30b9e40b43f050238fba408c81687e0a0631f7406e80e31c0201f403a87f10fb2198430887ef205f09dc80e8300a05b1fec167835707f9408e6dd8db7200e14543fd82cf07fe0ff473e83af074e40ac3fc8305060e408c1c08277083a1fbc75186ad0f4140a63f38fef205236fa815c7e705c23fe47f7902983760802813c09d014e3fe2812c48909263702811c7770f8d40860c2883b0315407e0508f8ea03b0aac1588feea0371f143fe500ba016133c3ed500ba0161f7a80cc7e1034e0d5c0c350178fe2216433150158b66161a809c51902be1f9a808c7fd0f7e21cc3e2500f8ffa1ddc3e2500d8cbe1fc2805c7e9106606a411a5009841e0844803c7bf0ff940167c780a10fb1400e38c8eab0fbd3bf63ee8dd719c63bf407150018fba027406280e29fff1fcc3fd83fd081e0c127e9c8650c153f767ee8fd29ffb1f8440b81869ff7176c2ef87e703621f927fcc2dd05c236fa7fbc7e50b3e21842cc4ff583b21f8a7f9c60b01fa08fa7f8ce7d07923b1a718ce31099e3f5c0714fef8186032c6df4fed8cda1c343b34feb827e04cc6e14fe98a7e14ec6db8e9c9fcf1ce47f2c3fd0ff53f8e71887e89ab3374c6ac80d901960a5c6df4fe18fc606c40ec4fdf8c9219444004fdd844217743f34fdb898e1fa27ecc4c7099e3e3c7ebc2cf0fe53f5610c82290fd23f4e2f087e49fa31ff42dc850f0b661f0c3b98dc49f9f1a6c3508dc09f9b1abc35583ce9f97))) (q (q (ReplayFast.packedGroup 6 0xbfc17e90b30ff209dc3f7827f206636c46de87dd209a415c3f187fb06ae405c83880dd0a463834853857ca15306843ef50179cfa426417e83faa13342646de8db104fe09cc13b87ef202e42d43ec87fb21521fa426387daa133405c84c90b30ff2143c3f387df1ab2131c3ed501784ee1fbc139827f1b6236f43fd90bb2172405c3ec50bba1761f7280bc2770fde09cc3f88dbd04fe36c481990b30ff21f7407f90171d721f8c3b68dbb0ff60b3c66b86612096143c3f380c30a0a361c6c58ea920160c1c65c826f1b6e1f7c6ac8cdb214e1f947cb83dd05da3fe467580dd0fb603fc3fc8ecf099a13143cd8edb0c6a3a8c3bb86691002371c760837304463a4266dd0b30ff236ec8198db1202e1f8c3fd850f0fce1f7407f82731d721db41678cd70fbe35646de827f201a09dc3f7904b0186145480583071b6e336c2d28f9707ba087c7fc8207210a0eac0df81df0b063c943ed84a91d223dce3bb8eda99af1f8c3ee8e010a3e03743ed8e0d0b5e15f266dcdbd1b6209fc13982770fde1f746dd903321661fe480b87e30ff60b3c07f904b0a1e1f9c06385150a0a361c6c58ea920160c1c65c8eb90eda1fc413e826f1b6e336c66b8dd7075633ac06e8e010cc21f7c8538d591f8e1f6c76784c5099a3dcc3cd83dd05da087c31a82070cd206fc4008f251b8e3b040cd81969ee71fe476d80c3197234043fe8ec70c6a3a8c3f18f730afa160c28d8ead1f813dce3fe87750fb613342628479093a37046ba900705e219a47b982f31002007c6e380b70169336e6de8db104fe09cc13b87ef0fba36ec85987f9202e1f8c3fd82cf01fe412c28787e7018e030c80583071a023ae43b68db71ff236fc3fe82e5200e08843ed8cf719ea32e43f187f904fa09bc6f08d8b1d9e16bc76390670fbe3f1c86281bf03f60ff41a98381064a370a80bc7dd01fe3ae485987f904ee1fbc139827f201636c46db8dbd1b76405c3fd8cdb05a6412c1d79021060e34047fc8dbf0fb20b9467c8cf720ae401c80787e10fca143c3f381b104423eaa75cd0b30ff209dc3f782730fe209fc8058db11b6e36f46dd8eb90fc6431c80b90b70fba03fc16983072096340481087d90142415c06e87e11c02143c33087e70c26433430690690fca3fe46df82e5201d43363f180a10362075a810c7ef0fe236c46de8611217219843f08e012026408408b87dea16f3ae43f1901704e61fc436290b6a02f09cc3f8827f1b6236f480690170ff638043ec90cd08ce3a7c3ee80ff203d42de8638eb90fc642cc3fc82770fde09cc3f8827f201636c46db8dbd1b7642643fd90b5216e3c6418387d90c263d141ff83fb071a3ff428787e707ba41643f281b120d236fc1728cf919ee401c1108faaa18f3ae43f190b30ff209dc3f782730fe209fc8058db11b7a374c8638cdb21321fec85a8f191dae0c1c3ec8db71b760ffc1fd838d1ffa143c3f38f5b07ba406c36987fc99b736c46de87dd01fe0b4c04e8cdd0fce143c3f0904d01b9337666e8cdb19b24022863c2730fe209fc6d88dbd201a405c3fd8e010fb2027c86684671d3e1f7407f80dca19b1f8480983570252061275cc2770fde09cc13f8db11b7a1fec75c90b50fb243343f3850f21521fa426387daa19b433475c4f6d9fd63db275cd0b30ff23ae46dd8db10ff609dc3f7827304fe402c6db8dbd1bc21f7407f82cf1e0e412c1ab87e10a1e42e43f387d9218e3e3c86487dea18f0b3c0518fef218e1f7a75cc7fb1d72432c3f3850f0fc20d5c80c87dd059e0fea80cd03321661fe46d887fb0a1e146413b87ef04e609fc6de90b50fb242a43f485ad0fd21f8480c90211fa63ddc09485b30b09432e75c90b30ff21fec86590cda13242cc3fc87df219a3562865c2770fde09cc13f900b1b6236dc6de8dbb1bc21f7407f82cf1e56412c7c787e121721f640518fef218e1f7a75ccdb10ff609dc3f7827304fe36f4700900d05a23ae486590cf0fba03fc82550cfa1661fe475c87df21323564866c4c70fb53ae61398dbd04fe36c470087fb201a0b443f3850f0fc20d5c1fd50cb9b7642cc3fc8db10ff636f4139827f1c02403416882770fde1fc48058db71bc21f7c86590a721921f743618ed71d723d6c76d50c984e61fc413b87ef1b7a09fc6d88e010cc218443ec86130c1a4034168900b1b6e36ec6f088150186431c79450a78b5e1f6a7adcea30efe1dd43f287fd07ba087c7ad83811d2135666db8dbb0fd206a486050cb84e609fc700900d05a23cac64882770fde1fc4330861304fa374c8658d590fba020484c90a7010a0c1c00e8d012191432e139827f1c02403416890c6a19332e406980d0a18f0ffc1fd83dd03ee07ec1c6835321863e5c3f28feb218a0c1c26887daa18b1f9467c8cf703c9430e3f481010471430682d8238a17f1f947e38f5ea17b11e42c150bb9b6236f43f0901320e206843ef50b3a1661fea80ac59d0fc939ee3f384b10ac63c7a85cc7f10c22118c33050af9b7e33dc1eb50b384ee1fbc13987f104fe36c46de90b30fb218443308e0108c61f848098357030e06843ef50b38fb636f46d8827f04e609dc3f790b30fba0b3c07f904b215e402c183827d04de40cc85c8e7b0fce143c28c87e121523ff482690570fd23b547ec90210fc6218c3058e0d025a405273dccb90fba031c7f78e7b0fc23ff40d087dea173) (ReplayFast.packedGroup 6 0x2c3452f897f1406378c5398e5914362cc454689a7146a2d245568e611cda2d7c55f89cf14ba2dd456a89e514de2e2457489ff1512384c57c8a1715522e8c5848a31157a37b47358ad1165a296c5738b4514d62bdc5ad8a85160e2dc45528deb170a2aec5958e77159a2d045d08ae516ae2eac57a8b6d176a2c145c08f551bd239d45e48b29173e3cfc59e8ba917ba2d4c5d98be916d23d5c5f98b7d178e39cc7a08b9d17b62e9c5f28bb117e23d445fb8bc517fe376c7a98bd9181e2f8c60b8bef183e2fd46138bfd185e3d3c6f78c0d187e30546238c1d189e309462b8c2d1be230f46228c4d18aa31846338c6918c6319462e87bb18b2405c3d050a983521f7a82dd0b30ff2426417f90710fc2143c3f38db71b761fa482d823a9ab31f6c2d88eb30fd13d1683887e10a1e1f9c85987f921320bfc3ef8f451ab1430e859909920e21f8428787e721861fec6db87f91b7642a43f28f9707ba430413b87ef0d5a0bec17e83ff07fa39f41c08edb1d461ddc20e501f8076205401c50a9a0e21f8428787e7218642cc3fc90a92182407c3ef909904ee1fbc35682ff05fa09f4137827304fe36c46de821b20d208743ee904b018e424c3ff8fc70f360144833814ea183218c3ed501fa13241c43f0850f0fce430c17f82fd04ee1fbc139827f1b6236f480f904b098e1f6a80fd0b3213241c43f0850f0fce430c3fd87f904ee1fbc35682fb05fa36dc6dd901f1f2e0f7486087a11cfa0ffa7a2c4c70fb5407e3f290b3213241c43f090a90a1e1f9c86187f904ee1fbc356827d04de424c3cd90670fbe41a43ee80bb018e3f1c0a85069898e1f6a849d0a90ff6378480b83530712424a866c0510ffd42de85987f904ee1fbc84c86ad05f636dc6dd8f970bbe0f7420b90c10702405c3d050c19d461ddc74250c3a1661fe46db8dbb0fd2416c86150a98ff642a43ee8a5520e21f8428787e721320bfc85987f9206636dc6dd90c10fb616c48638f930bee181482d8ff2a18f047c3ef4f93a06642cc3fc90710fc21f6c2d887e309de3e4c3b584870af93e4e83887e10a1e1f9c3ee8dbd1b6209fc13982770fde426417e82ff2096031c05d827d04de37843ef8125022a370c7c98cdb828604ec3ff4f9395fa402c5f6903304fe09cc137827d04ee1fbc5a690b321320bf43fc86ad05f62f7c17f89a520e21f84515897d0fba36f46d8904b0a1e1f9c05d80c7019a258c3ed89531f262bb456f8ac50b622ad453f85151422395c6e689b3191e381472a89891cbe26c473389dd13ee1f8c27789cd13b227d45078a271482384453189f91412288c51e8e7114c229f454a90b91126391469287df101e22e445f8df51c1237dc6e58c951c1e37ec4ac896b130a39744d68e6513aa27c45028a1f147239bc52f8a7915222ac45608ad915d62bec5868de3024a378408a8dc30652429c6158d871b163aa428284cd098a3d843f88eb917862f546248b79173636dc6118b651b7627844f58a01143628d47368a5d14ea2a345568abf15aa2ba457c8b091bda2ccc66d87a1202e39f41c083ff07ba41542f7853b1c0203740518fef19e233bc1924cdb824a378408a8dc3065230245d78aed156a42545ef909715be31b473c8c1b18a630446c38bfb1d463b7c3bb8a9b154e2af45688ae715ee2c1c6f58b2f16962d7c5ba8b891c262e8c5a28b5b16e22e1473b8ba117562ed47aa8bc91e7e2f745f48bf316562d045ab8b6d170239d45cf8ba917663d5c5e38f4117b62f945f88bf717fe3d4c6078c17183e309c6178def187e311c6278c5719b6318c6338c5b18bd403e23c8dc099b70f747b2841e9d732c7c3098b20a14f42cc3fc82770fde4264356838f202e3e427b0cb35166e18b431188009f272bf43fc85b1212a36f46d890b91126391469285151422143c56287e717aa2de43f88b9b15be306c5b28db71b7637847ee81f703e2182c532851b0aa614743ef89f9139a30ac8068661023e203c09281150c1a184c3f18a7f1172370c5d78b1f117e0ca46fa8c091c1237dc6e58c951c1e3e4c10f87fd200e41543ba8d751b8211e47b083fe9f273f7457787f90b622ad472b8dcd1366323c7028e551312397c4d88e6713ba27dc5068a27148238445318a7b152a27644fa8a09144628f47388a6114ee2a445588ac115b22bac57d8b0d1bc62cc46fd895912d6261472e89ad1cca27544f88a05143e28e47378a5f14e62a345568abf15aa2ba457c8b091bda2cb45a58b5f16ea2e247098ba31786425c6248c6d1cf2308c6298de11822361c5fd87e515323e5c8358aa70446250455e87ff12ae2b440a1896715ce27844c08af713d6396c5838a01135237ac50d8e63165628d44e88b471cda279c5ad8a5d13fa2dc45378a17170a2a245188e77154639ac5d08abb14b62eac5668a6b176a2b945428f5515ea2a7c5e48b0515723cfc6f48ac917ba2ca45718be916862bcc5f98b5716022db46f38b81164a39d459f8b9f16a62ea45b48bb316fa3d5c7398bc7173a3d045d38bdb17622f947a88bf1178a2fdc6ed8bff17b23d4c5f18c0f17de305c5fa8c1f17fa309c7a78c2f181a37bc60a8c3f183a311c6128c4f185a315c6f88c3d188a313462a8c6118d2316c62e50a9a0e21f8428787e721661fe484c82ff215243066db8dbb21821fa2854c4c70fb541c683890a91f2541c685490132132)) (q (ReplayFast.packedGroup 6 0x46ee0eb87e2a373371c02751b784121f9a8dacdd5021d46ce0f287e4a36310543fe51af8b861f9a8d6cdcf0a9946ae2a187e0a35315043f051a78a7a1f828d2c53f0fc1468e2de87e6a34306143f0519f879a1fe28cec7bd0ff9466e01b87d8a33305443ef5197829e1f7a8cac1490fbd464e2cd87e4a3231e743fc518f8f4a1fe28c6c5c10fcd462e2c087e2a31316843f251878b3e1f928c2c5850fc5460e2c187e2a30337443344dc99b92115a8bfc65d0fe145f66f0872e9c43371c710517b9bb21a5a8bcc63f0fdd45de20b87fca2eb08043f35173883a1ff28b8c6610fe145be32287eea2db377437a516b83121f828b4c2370fd1459e0c587e0a2cb060c3f05163847a1fa28b0c3d50ff1457e1e987f89d8f3b1c3fc515d8f3e1fe28adc2350fd1456611d87e8a2af0c2c3f951558a8a1f828a9c4390fb1454621a87d89c3338643f9514f81c21f728a6c57f0fc5452e2be87e2a293038c3ee514781ca1f728a2c3010fe5450e06f87dca28300d43ec513f8c861fba89ec63d0fdd44ee32087eea27318ec3f74da99b6e36a2747c1611d1d44de0db85670fc944d61398396a267112c3ed4e998cb61fc27ddcfbb1d321f9a7dacdd70d113b5e85681b10afd36a66d48ed69d473a8c7da51318fbe0cd40a4512f9bbe0c92896cddf06520efc192512b9b9e065a894c7f3059609cc18051278a1e1ccc2a351258ab23ec2891cf090fbd349669288c0a243349445f4df99bf2296288fcdf914b544766fc8a5ca2372acc55c511995662aea88bcab3156d445656e8ae2a2272b74572511195ba2b82778cef115e5443e7788af4a21b3bc4578500ba0162ec285fd0bf17b132266448bfc9f273e4c60650b7a16e305284ad0951879425e84b8c44a15742ac62a510b9bf2297a884cdf914c1441e5598abca20b2acc55f510395662b02880cadd15cd43fe56e8ae8a1fb2b7457550fb9de22bda87ccef115f143de8058bb2a1eb402c5da50f3a17e2f6a878d0bf17b943be6448bfea1db3e4c60750eba16e305a874cdf914c5439e7788afaa1cb42ac62b4c8f991e276a871d095187d438684b8c469c0b38144fb50df8aa615541cb50dd8a2a142c6e250dba0aa0bb43e350d9865604fc0a850d7822604846e14ea3876e3a8c3fc4f679ece1f8286ac42308422002869c7e100fa0d740c150d19fde0812867ce7d074e1e6a7e9c7dd058e032c0714f138fc6074c7898e7d0f3535ae3f180a71d0d35a63fe8d691ad61f0280cc3d10ff1432e27a84e91b89432635787da99b3054440d8f30a1271f84722853f1a86424a802c7dd1c02118c802501b830e1f827adc7df0292048465e4ed79a923712761c7f301f63b0a7fec0750fc1424e6db8dc4a0d31ff41ee87e6a17b1f8c2ae90bc9a6f34dc69d8f1ea18302746df501784821fc2645c4330fb142a610b85eb0fc9395e18287f29c071f8c2c388710afd391629d87e09be71f8428385429dbb3b743ef819d0291381e18387f29beb1f7480080e31c13033c6df4dcd92a62562702ce05191f323c6e68dfb1c1e32546e58df71c1237d469288bf11761f7c70387d900b622e2703cdcd1bf6383c64a8dcb1bee38246fa8d25117e22ec3ed844b117137366e68dff12a625626e6cdcd136a397c4d98e07131134966928df31c86220443f8e45112220344494dcd9b9a380c72a896312c2395c4bd882d12f937e63ef8a55035a295a778cef10fce37e43f48aef04222bb2778cef10ffa2bbc2f48aec9bf32bbc7ee8aec9de32bbc7ea8aeca0172eb46eb8baea17f1fec85f87dd17aa0b645eb50bf97ae3c645ea4c8997f237745fd4f939816419c60450b79822378460950aba1561f9c3fd8c531d323142855cc531f76314284ad0950ff5425e6208c43212e3ed67da87fca12f425c85587f89b0f06c40eb4d59859e1fea7a2cdc31e4a0ca41cc50998f3a35bc31f50b388ee370282dcf251d2141c673e83faa16b1f7407080dd104e430e18083051c32338c6808dbe9b6336c46de827f04e609dc3f790c30fb242d485c90bb0ff5430e86190710fc2416c2aa8a5704fe09cc13b87ef21661fe484c82fd05fe143c3f38f451ab21f741c68dbd1b6242e435687f104fa09bc819904b018e02ec3ed89531b0e1fec783879b1db63a8c3ef81a90336182c3ff8fdd216e01443f28fc71b163e4c66b86610c26407c64490be9b17431c7874d87a1320bfc4d28f4512fa395c6e689b3191e381483887e10a1e1f9c3ee8dbd1b6209fc13982770fde0bf482580cd12c639544c48e5f1362399c4ee89f71b0e362c754850520b613342628f610176031c861855514ae42cc3fc8d59156a0e54615839318120e3485c88931c8a349428a8a11158a28ac3f88eb90d5a2f0c17d8bdf17aa425c6248b4d16f22e6c13e826f20662b7c6368e7920162fb460d8db718462d946dd8c531bc230445fd87e315023bc40508df9218e03744e58e0113b219844fa860d0c26283c5d78a27148238445318a7b152a42a457e860b1fba2bb43ef819b0ffe014445c901f117e322c64480111bea278449d88811c1227bc7298e431bee282c4ac88951b96288c4b58e47192a28f44c288bd1c1e39c472e8e49128229844d68e4b12ae29dc73288f912ce2a444ea8e4d13022ac44f58e4f1cb62b045038e5113522b6450f893f1cc62bac51c895513a22bec737896513ce) (ReplayFast.packedGroup 6 0x163c3f3920d0f4d483e3f987e51c1a0b3c7fb91830eee027405387fd07b6480a906c3dd0eaa3e5a79bced50fbe3cdc40d9198a4171f948c491930ab21ddc83452098ffa3e5c3aa8e1ca267016c89987d8a40f1b3c80352058136028c6df52038fe63fe4900ce891f7147fe19c9194a3fb34a46978f7ea3f70ae435387f8a3f309ec3f74d1d8fc234741a7916aa3ef2d445b54df796a22d9a8eccb25167137965928b3ea1cf439c6f2510da21a379288cca852231445e54291169e9f3d3c5354df99bf229aa875cf4f14e143b66fc8a709e8327f450b4f939f2628726edc9fd143939364e889e69ccb27444f64e599cb23992730ce591cc143a68748e4d1de33bc4873d0e71bb63d0479fcf3f1e9f3d3c7a9cf531f2742dc7c94cd788ce335a765cecb0fb942de85b90ec9e9b0d5c7a650b7a16e438e87190eaa187430c3f94e31898e38c2762c6a51d89438e6e690e29a4b34948ec5121a24237da8ead12123a937ee8908dfaa3eb44848ec50e9a24243a2726d1211c993bc68908ef0a1cf44848734ddba242376a7a0d1211e813cfe8908f3e9e9f44847a74f53a2423d4a7c9d1211f2543b689090eca16f448485b50eba24243aa871d12121c540c689090309b9b44846e651d7a242475a8f9c6db0c6547c636d842aa3df1d4431851ed8ea210a28f5c78b0ee147a63d784f8a3cf08c41fa51e585ee0bd28f1c2f700bd47861bd8174a3bf0dec1bc51dd87de0fb28edc3ef02e537fe1f5822c9bf737ec6ff51d99bf625aa729ce531bfd475e6fd91d6a3ab394c8ea5031a062259a6fbcdf712cd475e818896ca3ab37dc4b64dcd9bee3732872d0e518bd37be6148dee9c1f30a47074e4f984e383a877d0ef183d43d687a8e4e9cd339a472751d3a1ea2fa2709cb771c25447e5bb911ea3a32dd488f51cf96962d7a8e6cb4916bd472e5a58b60a22344445994de39bc62cc287ed1111661440e88190fca21f440c8874f519ea2443a8e4ca7d1529390e53d8a949c9329f454b4e4b94f62a5a708ca271c2142565148e10a17f28a485f4e059c0a283a72fce051419395672a8e5e9bff37fc84a4dcb9caa4252818d03112ad37de6fb89569ca3318c6334e479126391a870c89321c132266448c1ca1ef43dc7284e4fa1ee2faa64ad0f717c9402e8058be29ca3402c5f34df79bee25026fdcdf71bf540c66fb9030a1cb313c87250ab989a42aa6f7cc311bdd383e6178dee9be330b46f850ef97e643ba87acba521e939a65d190f49c272e2c709511f9712384a73bcb871ced44765c28e769ceb2e0c73a510b970239d2739cb7f1ce544265be8e72a1d343a459d4e4d9c9a2c9a874ce4d1645378e5878de2a2232c346f14ded961637b26f3cb091bd937ae5838dea9bd32c146f44ef19de2379a6f2cb011bcd39367268de49de3393458150fd95b643f2887cad921f943fe56b90fea1f72b5487f510195a6440287ccad12201444e5679112a22b2b3488950e7a1ce4452886cac922293936726910ca1cf393456551039562440a7a8caaf2205441655691049eaf2aac88251079552441a7aacaa7220d44665529118a2372a8c88c4ddb9bb6446a88bca9f2235393672691169bb72a84726ce4d15053d065438e4d9c9a29a279fce4d14d938465208e10a17f290c7084e71947e39c2879ca3d1ce139be51d8e6ea1e328e47374e6d946e39b2735ca351cd93d3e7a78e6a9bf328c47354e4d9c9a37e27a7ca331c9b393450a4f539432393672689fa9f2727fc726ce4d13c943b64f48e4d9c9a273a85bce4d13a5399e4d88e669ccb26bc7324e63935a3992875d0eb1cc539864d48e629c9b393473050eb9c9a26aa72fc98b1cbd42564c48e5e9cbb261c72e4e5b930a3972871d0e31cb539664c08e5a9c9b393472c50e39306393672689649b9b39344b44dfb9bf63732729ce531b9939364aa8e4d127d40c672689429a4b34948185121a24240c273ccc6b1cf1425e6368e789c8f21fc72350e19102391a6f7cdef21c137c66f890969bdf37bc8714df19be24252877d0ef21d5322664490b6a1df43bc8764c8999123e4a877d0ef1ea532266448f4ea1df2fdc8774c8997ea322287ad0f521e143de87b90f2a017402c85f50f5a1ea3cfa87bd0f71e81402e8058ddaa1eb43d45e450f7a1ee2f1a805d00b178943d687a8f54a1ef43dc7ab500ba0163d4287acbab21e943de5d490f6a0172e9c8054de595fe379287ed0fd21cd43fe87f90f8a203440487d5113a226443a88ad1151de144368868ac72221445e54e91169c2338448744e719ce24422737ce6f221539b6736911c9cd739ac88f4df99bf228bc7344e61934e398272cc97f1cb137de6fb8e0e9c9b39347284df79bee3252726ce4d1c9d37de6fb8dca9c9b393447c8e4b117a3922723ce471c8622528e3c2b721921fba8e2ce7d0ff5458e6348c6b1cf141de172907699af401466b4ecb9d961f8a7f9cff322c540e615590389e9b0d347a64fd18a0e3f4285ad0b50fe5430e65190c29f7f13447df4fd989a23f62718ce310fb93fa67f487e0a06b40d43f94eef9dde1fe2762cec50fe5436686c87dea00b119c8024f2b9e561fea6c3cd870fc53e567ca87faa0071c548014f9980ea3e627f8d0671fe13f8e07d8fe2a387414c3f94f479e8e1f7a77acef50fd14706833871aa37f3804041501fa03e1f628dec3cd0ff1)))) (q (q (ReplayFast.packedGroup 6 0x13448f687d31e0e3e4473f8faf0fde367c3ad91ef22ca38f40ce92450ff947be03a807d23dd38f63f9914f216a328c4228fb91ff233ac78251ef8fe21f6439890caa48b1f4c1b085350fba3bb471787e52462176c3f38ead246a1fc439891b7210e459474b80751bbe49128dbc7e7234201d406c87d9236e432c0df8e8aa46b1f7403e90d3210e46828f6c7f9245e0d8429a87df1d2a133c3f984c70fba0b3c43184d1034235448b28ee11e0e01d469787d923da419c19c8ec70fde1ff42249234a3db1f7c74a9198990f01746418c871902126424d91ed23de38f46998e3ea45f134426787f3098e1f74167922f2452471c8a28ecf094a1f7c74a886306ae068419a91f11a7a44a413f8d51248e41b43f787e524461a6c2ac855d0fce35740fe8e01229d48a626787f3245e131c3ee82cf09a23b3c3fc521f896a468a90ec7dd0e7e3e2c8658d450fb20284765519f968e2d04825cb5b16ae2dc45b691f3a23a48968858ba1173e474c64a8bf121dd48be3ef922f0ff20cd491252398fe648e43ee5225898e1f749128d3d0fc948de3fc87e507b60f641da8feb1f4e48dc7444d3d8fbe3a541ab81a11aa2348c6a95225899e134426387dd244a48bc92387f91c1a1f7c74a87f3059e133443184c51f7634f48f98d130f9a1ff41ed83dd0fce426c2ac918d2442148c15682b51d12427486992050fde374c04e914f0fe21f6433691831c021124825913f1d32485c6c08d711ac63702689c7f90fbe3a543ee82cf1f763fcc8cc919503c2484c2468d131aa2346c1fb835d20fa467c8af87f1243a0ad42048d3f0ab21fbc3fe87e70cda1d243a183e3243d344e0f08d2303ea41f43f38559243947ce3f987f91c1a1f741678fbb033a38bc3e687fd07b60f743f3909b0ab24884744909d013a453c8c1817f1cfa3c12910cfb920da101c91091829a7b1fcc3fc87df1d2a0b3c7dd8eab06ae06848f8827f04e635441ce87ef209a348c69e84a3091a124c89c913f1b2a36846aa91c10e3e47cc71f8d131b86056c0ac9228a48f1f7c74a923120d21f940d08d52a48b432c3ec50698baa177c8344d539aa61f7a83fd07f0fc9490e6f08e9d1dc149062b5858f1cfd48fe6d29190a47b05546e1523b9fbe45f291ccfad0cda3a4c85a5237994e32847c3523187b20f843fe85db0fcd421e0bd81fd229d48be3ef8e95099e1fcc26387dd059e218c268835703423c1c6a88d23245e0cd48f887ef210e1f4c38a87a71aa6483e3ef84c70fba218c26884cf0fca1ddc3fe83dd0fce15642ea920f20fa4662843c7df066a06841ab8d2f233148be26387dd0fbe3a541ab81a11aa2348c26787f3059e3c1c43184d11f7648bc3e98faf1f22419c3ab87ef04ee0e8485a8e5719aa01cc0379086a45f131c3ee87df1d2a0d5c0d08d511a46133c3f982cf1e0e218c2688d2f245e419c19c8ec70fde1ff491884a3246b44e475292338736102c72b52318fbe484c711522f8fbe0d5c0d08d231a5e4662826d171209a48b62999164a457178c2eb90689edf133c3f984c70fba0b3c1ab8f070fbe218c7b7906706523ebc6e185f51e46056c914c7e7244f15648c64f6f8fbe06848cc4d2f9986370c1948d15073935468b5818d09d63b2269ec7df2426485c8cb84491a2a1f646e1881519860632912ce0d0fbe3a5426787f3098e1f74167886309a214ac76a90d306ae45947008075244a3b3c8e384ab0ff24514753833523e209fc83687ef0d3641c46ae8d3d1d95489626387dd0a563b543ef8e9506ae459403a87d909ea13a4700916b099e1fcc77090d3059e218c26892250ff20cd48f887ef089235446978d530fc935463b18765227147c63f9905384ee414a697c7df0ff20cd43ec8e0d072e0e7413b827f0fde45c42248ea7227e44e46948d2f1b4235548e0871f23e247cc90b8d39092638f471f8cc71a26370a90bce0d211948963ef8e950a563b547709225066a485c6a9cfeb2331485e3ef9225066a131c3ee852b1daa3a541ab916500ea1f6470084cf0fe6434c2f786031c1a13342628fbb0fca485c1cb827704fe1fbc8b884491d4e44fc89c8d291a5e35543c988011aa6354482a8ff707ba3dba912c4cf0fe6131c3ee82cf06ae3c1c2958ed50fbe3a548b280750fb238048b590d30fe23b842f786031c1a133443184c51f5e3b6c83387631b3e3aac865827704fe404c3f79171089219446da86491d4e44fc69488011aa248947f59198a44b3eec3f2920b1f2e163c1ee918c9f530f742078fa8a4371fe43ee82cf076a409c90d90189abb3a648b88d5d1aee3702911d0151d963a8c910ce7d22c133263fc8e951dc23fac83e87e52312464c6a285591d461f9c664832b20320fdc74b521f856a1fbc15687f10fba3a249028ca30fb2412c7ef90caa43b3fdc751915f03a2486e73e8ecaa0233a547708feb0fca41f43f987f91c1a46248c98d450ab23a8c3f383e3211a332415682b5240a387c3f74cc987ba1ff474a8ee11fd61f943f982cf1f7645847dc914507ee33448b591651d2e324c664807500e6050c3ff87d905de13d47c59010a433112489c5217898e1f743ef8e950a563b5486987f11dc2483483e8e2322663b548cc8f3720ce1fbc90ac66d2271484e7069211a2664232906c5ef241a15ac3c78ff6a41b218c2f7920b0fca180c26387dd09a2133c7dd920f0ab2) (q (ReplayFast.packedGroup 6 0x3a4e26384cf09a248bc7b78e3d24821ff43e687f31b361f7c74a87dd059e218c74984a5238e45147d692390fde1aac31b91b70ece3e2c90e874303420cd46a285792486354c9239222a473133c3f98f6f09a2131c3ee82cf23e13a4e26384cf09a2218c9178d9b0fe63dbc71e92410ffa1f3474987ef0fba0b3c8db92390fbe133426281a1066a34f49238d130fc948e63f987dd059e48e438a83570ece3c1c90e51b78f9a1f7c74a87dd0a6a0d848db8e2f033a434c8b287f100ea4122749c7f30fba0b3c8f8524187b6131c26784d1245e3dbc3f987dd059e49043f78e932406028c3ec86110fe20d746724e938fba026c65187d9229e18447495241898e133c2688f6f0fe61f7416791f09c7b1fcc3ef8e950fba0b3c1ab81a1066a34cc6a88397073a13ac6918d2f02fa09f41378ccd0fb2388c8a7809b014601446818c9b1d1236fc3ff82e31c0d3dbe26787f3098e1f7416784d10ff23b3c7b7521d8e8648727b7c7f91ede1f4c26784c710c638f43f792411f2148263f38e8f231949063fc87f30fba0b3c1ab8f069c7b38f43fc8f6f0fa61f7c9178d9b1d2a133c263886309a23eec920852b1daa482477087e51fd63cda66cc7df1d2a37542748dc30fb20cb4798c059232d48a66ba900ca4831ff43fc87d30fbe3a543f987dd059e3eec9208e2f033a48a42b58f071a363cc43f28feb19b13cc63fe87df1d2a3e5c3bb8f8b1baa35042748dc3230e1f6409f80591e6148a63fc87df1d2a39fc7d792290eee419c921907ea4831fe43e987df0fe61f74167923120d2176c3f287e71fd60f8c75692411cfa3caa920c7f31cfe3a8c13b8ca7228a38646718dbe9a6f0ba417787fe9c7b0d5c71e4ef796ca193c5b1504b968e2d0c8e8904a99d33fe47dc4e3d87ba1f9c1ec87f90fbe133c3f984c70fba0b3c43184d11e0e38f48e38fb9080e103c8138ecb0ab21f947f58ca71ff233ac7824e3d899e1fcc26387dd059e1fe478383db1ede1f4c43184d11f221fbc71e84eb0fb2026c05192051ff20aac7dc4e3d8ff23dbc43187d3099e1fcc26387dd059e3c1c7d7870b20ce39fc7518f9107ba1f9c3ef922f1c7a366c74a84d11f7633a46a8916521a63a3c03a87f10fb210b48658619242e35cc77b85ef0eaa34dc8be864d1b813bde43187f91ede1f4c7d7906707ba1f7c74a84d11f763bdc8c68e2f24823b8c3f24ef787b21f7c83487e51fd64662674c7ef07ba1f9c1ec8e0d1d2a1fcc3ee82cf033a067c76a81991c5e41a47ea87e51fd633a403a806f0fb210b4653903504da21147dc82eb204e1ffc765908d0aca02c48d94ce98fde1fcc3ee914f216a46846518c9b04da21147dc82eb204e3fe43ff8ecb19d201542b28ef7191a46ca7b7c7f9245e1f7c74a84cf0fe6131c3ee82cf10c613447dd835703423b3c6998d511e0e13ac291817d1a4634bc3ec914f216a3dbc04d80a10146340c0fe827704e61f946df8ecb0fce1fbc3f88dd90ac615943068dc1096a468c2fa85db1f5e3b6c3fe86391d463f5490b80b3236538f63fc8d9b1d2a133c3f984c70fba0b3c43184d10a6a0d8471e87fd0f9634cc7838e17238e1aac8a287ef04e21fc43988f0503a23b2c6a28dc5248b1c2c3b98fb69c2f1fe43e583610a6a3a543ee8faf24521d6c8f78e17248938f61b085350ff23a5426787f3098e1f74167886309a20f641ee87e71e0e34cc3e98e3d238e3ee4203840f204e3b2c2ac85650fca3c147f58ceb236632847fc4e3d8ff23c1c3ee8f911f5e1fbc38591ef1c7934ce0d0916521a601d43f887d90c221fbc8f6c27706720e5a917c7df1d2a133c3f984c70fba0b3c43184d11f7648bc29a836123da34cc71f9221094a471c2558fb9228a3eb489287fd0f9a38ac2f78ed50eb61d4c8b28ee120aa47bc3c18dab0fca44ec19e8d529c571ff43e687f30fba0b3c29a87df1d2a46dc717819d19920cd48cc512599fe1fcc1b087dd059e0f74203840f204e1f9c6728f05240639f465091251d95488671f8d3323da48bc1b085350fbe3a5426387dd1f7648843fe87cd1c5617bc3af8ed50ea6387c8b28ee120aa0cf48f787831aa61f92715cd330fbe48bc8f68e3f24421ff43e684cf0fe60d8429a8e95098e1f74167886309a238ac3f79239236e38bc0ce916500ea47bc3ec870d243146de3e683610a6a1f7c74a87dd246241a42ed87e50fce3ab491a87f10e6246dc84390d91d2d38ae3f987dd059e47c2910c4cf0fe60d8429a8d991d2a131c3ee82cf10c613447dd83db07ba48843f792391c56486c70f8e2f0eb2339489c92030892026c3ec4e1f8fde3b543ad9165227201d470f521b8fce3a540ce8ee31aa21f9474792269c570f743f383d907b61fcc3ee82cf20d23f543f28feb076a38ac7d18e8924363ee2910c3dd0fce38343f982b5067a48842ac92369c7f133c3f984c70fba0b3c2688ecf1a661f4c26787f3098e1f74167922f06c247b478385350fbe3a5443184d11c7e1ff491491ef22ca067476a9244a4531c2c3b987a69c7f133c3f984c70fba0b3c26883db1c7e1fbc38a9239227211243ec809b0146480a71fc7f30fba0b3c8f84d33a3da48bc1b085350fbe3a5426387dd03420cd46a88ee11a5e46628f6c4cf0fe6131c3ee82cf09a21fe476791ec994f329c65091b2a3db1fe491783610a6a1f7c74a84cf0fe6131c3ee82cf10c6) (ReplayFast.packedGroup 6 0xe143f78f070e1e45747518dab227a45bc89986131eb249041758cb723614876399850f1dcd357e3f387f9244e143c74e90ed8e1e1df48ae4e6d8fce3fac83e87e50ab2489c7fb850f0efa3a72676c07119221fcc72b8ced05ce0bac84487ff0286370a77ac3d909a2133c3f984c70fba0b3c3fc8ecf0fbe48bc74a87e11f7e0d5c0d087d91a6645ac697923304ee09fc3f784492272419c8cc4f0b87ba1f9c1ec84d1099e1fcc26387dd059e1fe476787df245e3e3c70091491d2a218c7858fbf00ee1f843f88ef5241a09dc13f87ef1c7a3b9c2878e9d0e1e3ebc8c88f070efa36ac1c487e5227a3fac72cd133232d483603b87f10fc201c46488e010fe6395c7a282e70816103c1759089073633b439e912b02c63b9a77ac7e109da138c03b87f107ba1f9c1ec87f91c021fcc1678fa503363bd43f28feb19da09dc1c687ef1e0e38f476d8faf1dce367c6bac50f1b8933b63f084eb00ee1fc40388e011d2a1fcc8a28e5705ce102c1758ec11e12014439e8ee71dca143c74e8ddf1b86490480f91b519be32bc7fc4f0b87b2134426787f3098e1f7416787f91d9e1f7c74a88630fb213ac3f0835703423c1c8b58faf1a5e419c8cc520f816636fa913c7e71f7641a49135097848a36fa7f4c6cf1b8148be3ef8e95099e1fcc26387dd059e13447dd922f0fc213ac27184ed0fb2026c0518815229e340c9028fe90c0617bc2a98555212e3a2490183351f721ff467b82e51da6401c7c28da5073a490c1fb8d5322c21e3c9075097898e133c26887dd245e1f8427587d9102a3fa42a98d9b0fde1fcc16790b504e61fc475c827f17362de45a6851b1426180c84b860515fa14a460d85550a4e17bc8a78d03240a254c0508a7f0146026c27684e3145638343ef8e9512fa218c7dd87f918923b3c7b78bc30ffa39446ab8f0b19da33bc6798bdf166a24ec6ba87e51536483426387dd09d61f640508a7f13f21f7c74a89cb191e397c28d8a131c2213444d2897d1ca6399c4ec89f51412288c87991c910c6133c3f982cf0aa61fe47678815216a355c5e18c491b361fbc13987f11d7209fc5cd8b79169a30ac3028afd0a52306c2a785550c06453c68192051bb2254c27684e31c1a2fb426684c51f7627848cb89ef2266008c9098a051176391c50f91d51b9a43c472d8e611cb229e44eb8e651c9a2a445008f411bb63d5c73690ed220629d45478a8921fa3d5488d91cd21fe44046f38deb165a2cac5a28b4116b62d5c88f8b73223a2e848e98d5f0702316c61090e51c9e43bc5f88c95173e442c5b68b6516c6195432586531efe3a74314870f2279357e3fc87ef1e0e0e747d791831f0a1c3c69d8dc522fa19347ef8dc11a56183489f4d758ffa1fe470e87771f2e1c3c76d8ed31b8a1dac6da9171201a18e46ba9025242d3c2e84b8e510ffa27e43ef8e951396323c72f8e110fe630ac3ec89a517da3eec7dc82e519f233d45f08ed3200e24ec59a8f0b0ee63e1472987e5153637149218c211cce36d47f589d916ca27848cb8c5b13ea27bc899802321ca282450288bb1c8e393c5118a1f23aa373487990f11cb6398472c91c914f2275c7328e4d152228047a08ddb1eae39b4876910314ea2a3c54490fd1eaa446c8e690ff220247446f3919f9bd62cb4595919e9fd3131c3ee922f0fc213ac3ec84cf0fe60b3c2688815229e340c90280a3013613b427187df10c63eec7f48e8924063ee43fe82e51abe1f347c58e93200d357e3ef84d1098e1f746819205099e1fcc167809b1d123ee467b80a324061ff443183351abe1f2c7d34d69a1123aea6afc3350fe63ee41728cf70ffa3eec7498e2f200e3e947c283d707ee0e727f4c4c70fba48bc3f084eb0fb2133c3f982cf09a2205443187f91b361fbc3558fe90fa63e4485a838f1e0d3fa63fc84c7099e13443ef922f0fc2138c27684eb0fb21f7404d80a3102a1fcc167914f1a0648146cd87ef0d5602847068e95099a218c2628fbb216a09cc3f88f6f0ffa1f2c71e8e931c5e3e947f487e51aae4664906cfeb069a436e68f839c9aaf1fe47f883891e093fa63fe87f90d561f8470e90590eee1c3c7f48ed31b8a11646ab874b1002123422392169d2748c483485db0fca1f9c7f58ead03f643147dc8cf119e646ca7b7c7f304fa09bc6ec8fbb07b20f747fc8ce90fce33c46778cf31ede39ec74991831e3e1dac77d4e938ab215943f28feb2366089c2068cb7225a370c92091b519361ffc02891b8a483325c00787fe9edf0f743f385db1edd38f63fc83590e663c1c74e870f1f5d3dbe1ee87e707b241a47ea87e523623fac1c091b31e0e15948c14ce999d21fca6cdc7f30fba0b3c13b90b4a45f1f7c74a84cf0fe6131c3ee82cf10c613447dd922f1b363dbc71e92410ffa1f34749852b0bde3b548698ee10fe2436c3f782b5067a48347dc8d53094a357c6b487e5243a41b4664922319b215747c58d67a40e370290ec7fd0f32487482c50db8fba184430687d9102a453c8b38d0303fa48143f38e7b1bb23a3c90f8dc0a41b1f7c74a8e930a563b5477085ef098e133c268922f1ede38f492087fd0f9a1fcc6cd87dd059e218c7dd82b5067a3ee46a987e5241a41b480884890926436c73e8d6722c237047518eb6a1b74874765858f21b540463ef8e9524264044711520d8fca1ff43e684d11f76483482c8d411f15))) (q (q (ReplayFast.packedGroup 6 0x1fcc6ab8feb19a21f947dc909d2135477639b85530fe6340c74a82cf1f760e547d291451c3247741598e89213a3fbc6578cad21361f9c3f2921d1dca3fac74e91b51d1547761ec92310ffa1f347174f1b899e134426387dd0fe60b3c91791491a0633249008f8f0fbe3a5419a8f1b04de09f474784eb0fb2477490692432331342e6d48ff6a4873a547dd8d57214e490a8eec4eb0fb23efc26787f304e61fc426884c70fba0b3c13e826f2292340c9008f8f192238040d6819b23ba1ffc3f38051243a3a7478890a799223eec6ab8fc707b248c43f290a70ff948063f98cb901724802853c7e72136156427f8783017e3f1c7fb4d57992237247f580bf21361f928eec19b09d61f643f9827d04de32441f080bb0ffe37240288f1099db0f6491887fd1e731f2c7174e8f8fbe332419a84cf0fe6131c3ee82cf09a248bc8a48e950fc23efc1ab81a11a7a1f648b587e509ea07f49138e8f0fcd3c6e3ef83350fe6340c74a82cf1f763aac8a28e571c321f841598e89213a32e42758fef195e32a484d87d90fce1f948288d531fd606b47d2819b1e363ce46768e3b045647741175051869a347c1cf4cc989a2131c26787f30fba0b3c9178f8f1c02452443187f919921f4c82884eb0aa61f647df80770fe21cdc7738d57228a09dc85387ef1d3a48fe38a86ab247e3fb26abc73709d61f6427187f90fbe3a548e38d571d3a3bbc6858ddf0e163c1c8c88d1b07161df46d28dc30fca3fb40998f310fdd355e39b8ee7243a36dc3f3901d1ba31fbc38a866d0ecd342e27187f91dde0e44783505199921f7c91784cf0fe6131c3ee82cf09a245247c78c911d2a1f847df80730fb213a482852158fde1aac3f786110e2a112490a4ef5818a426c77a4cdba112336c6e14ef5995e32a48d950518fc21fe43e987df099e1fcc26387dd059e218c2688ecf06ae0684783916b1dc23e447d78eef03fa1fbc8339013244e09dc3f28e5707423fac65c8cd5199a4142664c7df245e1fe426787f3098e1f7416784d122923e3c6488e9510c63eec7678cc90c0617bc0d68ef50ffa342c275851b0fb201c46e8826f1aae483491391a30fca02fc7e39198a41b01c464887df07c207ec0fe80bb03ee35a41ce8dc91e8e48e48664dc980e242246e1814302763b026b4c0710fbe35a48cb805100423b048da836d1b85374628d85ef0c061fe468184c70fba218c26884cf228a395c70c90df1ba21f9c8c691a30ad6031476d8dbf0eea3bf26e8cd1b1972131c3ee84eb0fb201dc3f880710a3613b427187df035a180c3fc8c911c023a5426787f310c613140fd81fd019a07dc80e87ef1cda419c1948faf232238746e185751d461f947f59239236a46cc920801b1ba23c2c3b98f7f1b8a19446e44f0b888e12448464e6d8fbe0e6466a8d69247243348cb50df8ff23c1c86f90671f5d342e3fe84d1099e1fcc26387dd059e1fe476791491f1e32446818e9510c63eec3f08ee11f7e0d5c6a887d91e0e07f427484f51f5e1f9c71d90671d1e0fc4755839d23be47841378f85199a05bc68583769deb1f7c66481ad0bde180c26884cf0fe6131c3ee82cf0ff23b3c74a88631f760f641ee8ef50a3639b48c6856b1f5e419c8cc4cc989a2133c3f984c70fba0b3c3fc8ecf18561f7c9178e79189245247c78c911c023a544be84cd10c613147dd8cc90f963c2c728920d09d6138c27687d91f7e01dc03887f116f244446a083f70e7a316c77390e51b3a1f9c72482771b621fbc75b8e9c9c932fb43f98b99228a392472b4d9d8ff21f2c2ed921d1d3a1dcc8c88d9d20a9392665c80770fe21cf468d8b7900e22f0c3fc8c91139626940ff81fb03fa03340fb901d158a258c3f78b4d1b963ae473389d91d6e28ac50889f91396323c4fa8a09144643cc72f8e1114ca29dc7248c1b1c021f7c6e290931d5214146de8c2320b23d845b28e4f0fca2a6c7f581dd1ea2278453f89ef152228147ab8a1f21f643c46f18a73239a2a348e88f5521f237b45968b4516b648e466c8b2b1bd608fc57e5239a2560dfc1b691971b8600848da4d418ff23c1c76d8faf0ee6419c6e283970e6636c4773511194561fcc16787df1d2a483427684e30ff21f2c5e18c2b189227e44e58c8f1cbe26945f68fa503362bf47178eed245648c42ed8e930fca2a6c3f38ac51fde3fac11081fb03fa02ec06689e114ca28444b189f31c22372c5048e671446276487989ef14ee28147248a1f1ea243c45398a931eae43ec6f3911124460fdc1c1873d071a316c0ee8c2118363b9c5cc91451cae439453f901d19be393c54687ef169a2c7c7aa8b2d21f2473c6f58b2b168e2d6c88f8cd91d6f1dcc387919099b337147548dbd1ec22d945a08b7116ae44745b68ba122162e7c87a90ef17e232545f086d505d220046e387fea4471fe47838edb1d46389a906c7f90f961f7c3f0835703423c1c770916b1f5e34bc83391989993134426787f3098e1f7416787f91d9e1f7c9178f8f1c02452474a84cd10c613143fe83d907ba1f9c78585f51dea13ac3ec8fbf00ee1fc4736921d1d3a3324906827704fe1fbc38792230e7a3d1c77391330a1a140c89e86290c422002911c7f90fde1c3c26387dd099e1fcc16787df1d2a218c783915d1b5644f48998e229993377c6e187d900ee1fc403887fd0ff23a543f9819b19da09dc137827f071a) (ReplayFast.packedGroup 6 0x131c3ee8f1b206e34fe26384d1099e1fcc3ee82cf1d2a219c3f08f770b8a1f9c91a87f10fbe0f743fe83e30bda17f42ff8fbb09d213d490a8f8b1c7a3e5c80390551a7e0ba417282ef0fca1dcc86587311ba209dc718914f208201cc0378dbf1f8e329c0fa81a122d53c6e26787f3098e1f7416787f91d2a3c143ef85c50fce0f743fe83e307c2219c3f08f770ae617fc43184d11d9e068476d8faf1fe20e5c1ce916522d63a8c3bb8d9504ee09bc13e807503fa07d40fc87e50fde1f64718844909d233ac90b8f1b1a2a46cc653920ea45f1fcc16780c3245e3a240518f16a06f1f646b8d06300ea07f48d0522f8fe6030c7f78e8922c33ee467b91609d2b133c3f984c70fba0b3c74a922f07460d4c7824e95a45e37743ef8e95099e1fcc26387dd059e218c26887f91ae21f4c81b84eb09c6154c3ec90631a06354470080770fe21cdc6e880751dce1f9c2878e9d247e1fbc02c8333048e09dc80f8f8d1c3232b47d1c2b11b7d48fe91f87f89ba31fcc16783dd0ffa3e2c6e88d9d8fe640746ce4d518ff21f4c26787f3098e1f74167886309a242d41c78ecf04ee3c1c7c887eea06f134443184cf0fe6131c3ee82cf245e35c43fc87d3206e1f843ef8e9506b635447839165192601d43ec84e921a61fc490a83331c7a3e8c67f835b0ff234246838fbb1d9e09dc77783a12026102c6668e3b02de47841f84fa3899e13443f984c70fba0b3c3fc8d710fbe3a5481b90d30fe21f84917835b22ca01d43ec92151c7a33fc2748d511e0e1f4c6ee88631f760f740fe81f50ffa38c47c58f971f4538f63f98fb9108a395a7d1c7f90fe61f741678ecf04ee3b6c8a28e191d460ac47d18dbe9b3b09dc8a25063899e1fcc26387dd059e13448318e30a06f35c42ab87f90fa648bc6ee87df099e1fcc26387dd059e218c26883531d9e06841ca8fa51e0e3b6c7d787e1228a386485a8e2f1f22367c3ae84e31c0241a43f78dc51dce1f9415890dd0a1e40dc11087e69ae31fe49178ddd0fbe3a5426787f3098e1f74167886309a23eec1a983311d9e3c1c6b88d9d226a0e5c1ce87f104de09f413b87ef1c7a42ec6af87e51d9634147c78e011922488c2f7851b234602fc7e391989a0b218c26884cf0fe6131c3ee82cf0ff23b3c91783531e0e37743ef83311ae236741cb839d226a1fc471e82770fde42ec6af84eb0fb2138c3f3826f1a06341c6828e951f7638340509205230615948cc87e50fbe04e48ca92130166479c3fe8e3b1f0a477e1f891df06ed479e202840d1f553b2e27587d90fce340c9178d091a0e1f7c74a84cf0fe6131c3ee82cf10c613447dd85231aa23efc82b8c9b199a328c05192051d9605bc2b2817923ce38ec202840d19d233cc7d550bb899e1fcc3ef922f06620d4c1cb82770fde09fc13e839d098e1f7416784d11d9e34246838ddd1d2a1f848b28d3322d601d40378ccd0fb213a422491390e1e371485d922702de1f940bb91e31992466271ec4cf0fe609dc3f7827d04de131c3ee82cf0ff23c1c2688ecf0fbe3a542668863098a3eec1ee81fb018e07f405d81f71e061ff48b58edb1c7a13ac2718ea30ee61ddc3ba87d91f0a37143f28db122fa3f1c3269197236601443ff8dcf1fbe3c2c243900e9b3b35c468184d1099e1fcc26387dd059e1fe47678bc31cf248bc1a98f0718321f7c1988c2b189237744fc8e951396323c72f89a517da25f42668863098a3eec0d081ad03563e940cd87e114562bf427584e30fb23674137827304ee09fc1c287f116f21fbc5a68b9b18423ae49118e010a62401428f8fd914fe284c7068ca30146481470891831bb248ec3f38ac31abe15942b187e5153629947218f5121fa3ce43fe90a31e7a33a47fc83c119de33cc8d88b35127632dc7ea91cd1ca6468c73384b50192276462d8dc11f8e27d4872860d1f6a27845048e4f0cae27bc5118b65140a43cc8e88a1f14ee43c45488a731eae2a3487d8f551bce43e48cf4f398bb63ce291dc7f91f760f7406380bb1e061ff43ff8edb1c5e371c3b987b5245648ec6e25223899e1fcc13b87ef04e61fc413f87e1098e1f7416787f91e0e134476784cd10c613147dd92230fce487474e870f1f5e45742fa877b1b4a36ac73d913d22de111c3068dc1096a468c290850d0a06200432392292301488e13b87ef04e61fc43f084e30ff23c1c1ee8f030ffa3b6c71e87731dce36c46e24d9d83421f8427587d91f4a06ac0d687f90fba395c85a839f1972102c7008c9100ee33543fe87f11b3a1f2c77687e70fca07ec0fb8fc7244535c626787f3098e1f7416787f9245e0d4c78384d11d9e1f7c1988d091a0e34146ee8e9510c61314718914f1c1a380440a87d909d213ac3f08d3300e606846a88eab00de0e74137827704fe33343f78449242e44fc89c8ea71ae234e46938da11b8a42ec78d816f244e05dc3f291e31992321c8cb4f1b999a1fe41ee81f51e0607e43fe8edb1f0a3a8c3bb83770fca0df48f18cc9232e46cc641805c99931f7c09e805d232948be3ef8e95099e1fcc26387dd059e218c268922f22923e3c6818e011992480478d8e8f09d61f647df807700e21fc419a91dd213a09bc1c38d41248646626a0c07119221f7c1f081fd03ee336c711912b22230144760509d8fbe0cd43f982cf1f76451470c82b3213a3fbc84d87e51aa60d3468f83a09e63)) (q (ReplayFast.packedGroup 6 0x1fbc3ef90eb1f1e380403b91551c8a1fc428385111df2377c6cf870f0c121f2c8ae8ced0ffa3a8c6d5877d1ffe452c253913d0cb245e27ffc7e50fe60b3c78283ad039e07246e18feb1f0e46d47138cb5001e089c7ff826f1d813ec675987d920c6340c26384d110c6133c3f987dd059e3a543fc8f071b961f9c2e28ca51d9e38947dd8e3d1b3609dc7008077228a38648aa87f1056236fc2838ef9018a32a484d8d9f0bea1f2c78f87fd081e101c7d84d9f9f5e367c76d4eb389a2133c3f984c70fba0b3c3fc8ecf1c4a3c1c6e587e70b8a3a5443184811b0a452c2c491370ab21f9475987ef0fbe11248e486090f9633b43fe8f051db207441d68f8f1fd6380466591550a223a6c3f886111df241746ef8025236a370a74dc7f304e63a6c20591229997380422484810fba329403e8ff3a0ba18443f851c990c61fe43ef84cf0fe6131c3ee82cf1e0e1714240914b1b0a13447678faf1db6367c3898dc51bc2143c8e491551c023f640e88f04a393419c3ee82cf1e0e400c0d08273073a3d6c3f84eb38fce1fe43f98e3d04ee448c20587fd1e723b1c8338eb3072d389626787f3098e1f7416787f91e0e372c3f385c51d2a218c2688fbb0fc23b34652914b0b121f6489b85610ac6156471287d30fbe3b5c08b87ef1c7a47243fe85db1e720674869916522d63fcc3f8807300de332c81b8f8b200e41546b686cf1a6e370402a86a31dba3eba8e4c7e507b2409c207840723923492712c86322961f843fc84cf0fe6131c3ee82cf09a23b3c69987ef1c7a09dc712912320ce102c76387fc9a671f643f087df0892045c0d08d331a7e4592712c4cf0fe6131c3ee82cf10c6134471e82771c4a448c79c923588161ff2796c7dd0aa61f8476685570fbe171476b8ca5229616243f781170ab2459477087e51c023cdc7f583331e5a4654124913320b9372e3fc8e95099e1fcc26387dd059e218c26883e107ba3c0c3fe8f071b9617f491a85530aaa1f7c7678faf1db6437c8338ea30eee09dc137827d04e60e743f287ef0fe23d6c3ec906303f6031c0fb80bb1f8e389a7adc7dd090211242318611229641740508f8f005e3d6a91acdcb0bfa133c3f984c70fba0b3c3fc8f071e060f8c1ee8e9510c613447dd87e11d9a329476a914b0b121f640de92351dae1f7c3f78f1b022e38f481c807300de01f48b591450fe207f40fa826d206e38c465080a7194e402291ac7d907c61fe43f987dd059e3b3c6b88faf0fde419c22491350fbe1fc478d86111a7f380482e51f38fb23e648f94ed78ff21aac7c84dcb9b96173c26787f3098e1f7416787f91e0e0f743fe8f0307c60f8474a886309a23b3c7d78edb1b3e3a8c3bb87e51d5a3b5c3ec906303f61f7c6528f3f23e73f64875ce0d0142452a79fc7e51c0201dc8aa87f11df23c146a5918523930eb47f58e26994b1f747669057229540be81787f29daf1f943f987dd059e3b3c240914b0b123b5c6b887ef08921f7c7e08fb11fd604841d681dd014e423405990089ae31fcc13b90392289372e3f08dcb0fb235c408c87de9b97372c26884cf0fe6131c3ee82cf0fc23b343fc8f071e060f8c1ee8e9510c63eec3ef8f1b00e601bc03e87f1242a40dc71e8ca52296162408b9039037a32848a287e504da3ab46539009075e029c0ee4ca78fca0b8c7e390c4994b133c26887f3098e1f7416787f90fc23a547668f070bda3292650c7fd1f2e156c7c54ca5899e13443f984c70fba0b3c3fc87e110c61f7c78d807d0fe2485471e806f00e601d470083dd0ffa3c0c1f183e11f763b3c0d0827706723ebc76d91451c320e843ab8ea30eea1ddc158901d19aa401c3f28dbf1c621b3c1778dd3194a32847e38dc1194e18640fa821b20ba45ac69b9133023604448dc82551b85372e3f084cf0fe6131c3ee82cf0ff23c1c781886309a23b3c7d790671b961f646b881190fbd372e26884cf0fe6131c3ee82cf0fc23b3474a87df1e363aac700807500fa09dc3f887ef1efb11247be50e388c63da27f4c6d31fd1349608b81dca16f42dc6928e5b1cc627548718e651402376c7358dcb1cce27644f78a07191e397c4fa8a09212a288c87991c91e7e287c8788a7914ea43ac5488a8d1512443c8829107223243f487d90f9222a47348f950378ed21c4475a51f39bce37ac6f48b2d16562ca45a28b41167a2d6c5ab8b53223e2dcc5b791f29e371f848a781fd234220dc80d4e959d2a219c3f083571e35470e8e187ee9e37133c3f98f1b1d2a17143f383dd0ffa0f8c43387e11eee17b42ff84c70fba0b3c2688fbb1d7e3c146b887d909d213d481b8f8b200e374406184cf09a21fcc26387dd059e3a542e287e707c63c6c75f8fbb0bda0f742ff88670fc23ddc6b887d909d213d43fe8f051a7e40dc7c590071ba2374c91a83a30bfa133443184c51c62453c7008fbb07ba13a427a87fd1f1641548038d6d0fe21f7c3f08f770fe60b3c8f881a1066a34f43f7916b1d2e1f9433684490c22057c6ef90cb23de41346ae9011227e34ac2cb9041a35a3f7a6e8c7f31b7e3a241728fb8a06f0e8c3ef83e10fc23ddc19a8d2e9a7f3a5443385c50fce1f847bb8d710fb23c6c26787f3098e1f741678f0507460f841e48d3f1a5d35c63f084c71ae21f72697c7df0fc206848b58d2f23313c6e74a88670fc20d5c3fc8e9510ce1f847bb85c50fce) (ReplayFast.packedGroup 6 0x184421d8d4d1a5a3dbc82e8033005e2054831854f07ee13342628e571d1a3ea43f38e031ec63f4275ec7690e263af27e8c7ef1fa237146d3870f22f13ea665c806d00e21fbc68d81fd03f607dc7369067211a44e48bc8d2b0cd62002701c7ef0ff2162470187690ed63efc3f38e7b1e3e3d8c25a8dc51b821c3c84c4fbf83f60772746c7df1f760f741738d571c45374e3fc87f30fba38f413b833919fe451470c8399056240642058dbf1ba63a3404e90391bea452484d8f1f195e32a43f2856f1fd63b6c7518f869d1b1ff48a590a50ed21dac6a58dc11f0a481a7b7c7f108c6133c3f984c70fba0b3c26884c5216a366c13f87ef089242e4308913f1a6210ec6aa8d291efd335e1ab8dcaa037406c3f087f91e62372c68d8e95099e1fcc26387dd059e218c268835506a60d6476787f1235639147008463200a335c7ec914f216a366c3ec87691c1a340c65187ef0146429490287df1a963e243e587fd07ba3dbc3f381150a1e3a327c4c7f90fe636c46e28ddf0e1e370c8c881150ee63dbc3fe501b86ae372a798cdcb0b9e0d5c3f04dcb899e1fcc26387dd059e372c79885fd10c63a54268901b0aa61f847668f891e09334e26787f3098e1f7416784d1056a1fbc2248ff31fb2453c6818ca31d11406e79885fd099e1fcc6e58e95098e1f74167886309a2406c3f085550fbe0cd41ce839719a6347c7df87d920c6340c9008fa91f120e8c7068f8f192237247595129822a38548034eb38fbe3acc65e4fa9898e1f7426787f3059e3c12759c80f233141c63f28fc71f0d406620587fd0eea1b4c7694fbf89023e247824ca5a2961624875811f107a077280dcf310bde180c2fe84cf0fe6372c74a84c70fba0b3c43184d11f763b347c4901b0fb2418c6528fbf0146026c6818f071ba2480c7448ed31d46406280dcf310bfa372c4318e9509a2133c3f984c70fba0b3c7668f891daa47c43f784491fe63f648a790b51946340c1398e890fe2184480d852d20ba41c4652501ba2ca406c0e68cbf1a46452c78391bd064e0cbc6e14f31899e1fcc6e58e95098e1f7416788631e623acc7d487d91f323f647068f891e093ea675984cf0fe6372c74a84c70fba0b3c43184811f123c12798c4cf0fe6131c3ee82cf1e6239f47824f31899e134426387dd0fe60b3c2628863099a3a546e58eb31e623ea43ec90631a06480451587e12252312c8f88b4d0fde3a846158e791832273464789a517da25f48758f8f1c0201dc03891551c8a1fc45bc873b1d72316c7828ebf1f120e9c1d184a9090e1274253847914fe46145e18953127a22ec6a58e5323aa3be47338e5b1bbe276473189f513aa38144f88a0b212a1f7c665860915fa477c3f38ac30ab21444281850d0aca16dc3f28a9b14223d8453289631446390c89090f31ea2398453b90fd1cca2a448e68a071eae287c87d90f11bce29cc5968a8d168a3d545ad90f9223e37ac5958b4116ae2dcc88e8ed90ffa3944872905104fe09bc5cd90a7174227847268a03143639ac5378a89223644546f48b29167a2d4c5b7910b173e43d47968e4f21de2fc464a90df97be3fa45f04f2d98463e1461050519a061fcc8a290511e5a3a2276ccd0307b2480c796cdc31fd632b408a91b4a3bf1fcc1678fef055a3ee467b8fa69997377c6818fbb19961f9c2ac85b30fca38bc0d4823f073a0e5c771821319a6347c6c691df1c75332e3f982cf1fde0ab47dc8cf71f4d3ea63f987dd059e12047c48f049e63133c3f984c70fba0b3c6e58eb310c63a542688ecd1f123c12759c4cf09a21fcc26387dd059e372c74a85cf0b8a1f843f38ecd1d661f6403a8f1b0fbd3ace3f084cf09a21fcc26387dd059e47c43f784491fe63c6c3ef4ff39c0201f403a8ff2a253133c26887f3098e1f741678dcb23e21fbc74a88631f763c1c76787df22523acc3ec9063194a43ac7c78e0100ee45543f88f051f120e9c1d183cb094e46147dc91451a9609fc77c870f227a36ac3d386091e061f2c6768f311f521ff2759c4c710c6133c3f98e950fba0b3c6e587df225212047c48f04a253133c26887f3098e1f741678dcb23e21fbc74a85cf0b8a3c143f087e707963b3478d91291c0201d43f88f7d9efa1f626e5ce95099e1fcc26387dd059e218c26887f91b961f9c2e28f071d66180c66585530aae3b5c3ef8f2d0fc21fbc766914b0b123b641d685591dc23cdc7f587e499973acc2f78603099e1fcc26387dd059e1fe47838dcb0fce171474a886309a23eec7678faf1b3e332c3ec8ca521d61f847c790df1c0201dc13b87f10fde3d8c3898dc50ac2141c8c64ccb90c6133c3f984c70fba0b3c3fc8f071d66180c2688ecf1f5e419c6e587e70b8a3a54665855521be44d41ce82770fe2347c7ad87ee99973c1c240914b20ce1f8476a839704ee1fbc66587df022e4592759c4cf0fe6131c3ee82cf0ff23c1c6e587e70b8a3a544318eb323e6218c3fc8eb30fa6133c3f984c70fba0b3c7838ed70fde38946e587e70b8a3a542688fff21c61fc41389145216a471c83d8e011b3e1c4478a4fff9b961f9c26787f3098e1f7416787f91e0e3a542e2886309023acc6c284d10fa638947d8ced70fde1fe43f987dd059e3b3c6cd8eef1c0201f489387f09d67389426787f3098e1f7416787f91e0e372c3f385c51d2a218c2688ecf1d661f648318ca51f62))))) (q (q (q (ReplayFast.packedGroup 6 0x1124308903b04fe42e489c913f1d32355469887131aee37142808d4d1a92200421d8e21216540ee3fe87e30fe6451470c903b20123b4c67187771b0e1f9268ece830bfa17fc26884cf0fe6131c3ee82cf1d9e372c3f188631a3a09fc13982770fe21fbc2248611232244e489f87131e0a39f476d8d6f1a663e3c70091711d3235dc8598ff3087646a48198d4d1b8942ce24190b29a6718442248e0d014241742318d329a3b1f7c26884cf0fe6131c3ee82cf1d9e372c3f188632246395c20587fd1a363fc47824d1b8fe61f7416791451a3633847824e838bfe134426787f3098e1f741678ecf1b961f8c43183591e0a39f476d8e830fb2418c82b80a10fc2171c3f381fb218e38da741cea310c6134426787f3098e1f741678ecf0bfe372c3f183591e0a433c83383af075a1f7c68d827d04e609bc13b87f10fde11243088e8322923e3c6488d1d0fc2171c3f383e107ba07ec0fb80bb0ffa336c3bb8e269a3b045c29c81a11a3a34ba741c3591c1a0284699853720b9346e3f987dd059e395c70c8eab19fe40243f085c70fcd372e6e58d1b071e3a0a857c0a7215d3a0e6e58d1b1d06406c7988e95099e1fcc26387dd059e13448a290b51c023e643ec848119a63d9a68dd01b1e62372c1fb8d1b1d2a133c3f984c70fba0b3c268835706a60d643f08cbd04de0e241c68d630fb2418c68192010fbe3d348b092051f1e38040368dc91c8a46640158f82a2c31fcc15691609e9b3a546e583f71e62406c26784d10fe6131c3ee82cf197a0e246b187d920c6340c3ef9201071a09bc1a98d1b10c63d3465287950f1e37447c7806d1b9247ac8cc4dd19a061fcc1678fbb240a026c0518dd124061ff476985ef1d253d3674a84cf09a21fcc26387dd059e406c8f887ef1b960d543f883591da23cc41ab8cbd0712358c3ec90631a061f7c900838d04de0d4c68d88631f76383424e8f8f1c0201b46e48e45234e17bc7a691eb1aa61f949058da91f2d47ae1ab83591c0239143f0802b1f053d361ac8e0100da1fcc1678d0324020d4c1378d1b1b9247c43f783550fe23b441c6838907ba1f9c7a681152331358e6e58cbd0712133c3f9827f06aa1fc41ab87e109a2131c3ee82cf203647c43f783591e620fdc74a88630902118c22486112172417474c87df194a35dc6b186c90d9a47ac66b91bd1c82471c6c8913899af3b3c3cb9138997b372c1ab87e1099e13443f984c70fba0b3c80d835906a63cc468d8e95216a380472285550fbe0cd41cc8cbd1b960d5c798835909a2131c26787f30fba0b3c85a8e010fbe1f8474a8e450aaa0d543f8901b23e21fbc1a9913319ae1f64831880f2139335e70084810c2200bc82e501b9e62372c68d8e95099e1fcc26387dd059e218c2688fbb0ff2406c30185ef06aa1fc466b87e10aa6155439e83531d9e3dbc3ec9063218609fc137838904ee1fbc76890b721d63e3c70091a71b62355c1ee920d0ffa431c75b90a51a9637126abce0106a61f7c3f38d571e9a141c08a8dc5232e44cc8c850eb87120e043f9826f04fa340c1a987df0ff2346c16792050136028487580a3214a1dac73d81fd018e07dc05d8cdb22561ffc0288f47022a009c6e1825b225e33ec8dc4e7b9bb21fcc13b87ef1f761f9c73d85611b823e2490f50b79d2a1fe4431901b0bde372c30283550fe2335c3f0873d0aa6133c3f990c304ee1fbc7688eb9169a0e04610827f17360e241378f6f0fb2418c26884c70fba0b3c7678bc306a6306c4fc87df1856153c2aa8a2b16f22bf43018c491e6239e462d8d1b139a26945f6897d099a1314706849d094e3e3c4a9893d117638048d38db12322371475490dd0a0e35346a48f6114221f9c56290e113c6482c1ee80cd03ee02ec9068feb0ffa39444b1912b218e43947608a7f1c9e371c85b880117be1b545f051918fde1fe438791911b5644f2861cf6f0fb2418c26884cf0fe6131c3ee82cf0ff2406c66b87e10aa63b3c6e583530fbe218c2f783550fe21cf42a785550c063cc41fb8d1b1d2a13342628fbb228a395c70c90b5218632e470091a71dea38ec6e987ef24823efc768c7690e26183c8b64fbf8ffa3adc3f0873d1c02469c7df87e71ec63b4275bceb70ff13efe3fe806d00e232e43fc8d1b03fa07ec0fb8fef1f7e39b46eb90a520ce352c8c892070ee634ec6e28ea9211a36dc22390070daa2002920c7fd0fbe154c2aa85ef0c06131c3ee8863098a04548638dc3229642946ef83290ed2352c1cc8f851d5233541b690071d821b546e38f7e9c771ff472b87f9090e11e471d87ef2482375490390670e260e647c290191acd481e3fe87f91f5e46443b487730eea37146e08db7240d49063fe8dc306520e6480c8e151acd3bd63ec807119723eec1ee840f08160b9c7a284070fce355c08a851122563bd476092411ff2014466f8f589c77395c65c8e191a060ce4817839919aa40642058dc10ffa38ec36783f323ca0bc27b7c4d1099e1fcc26387dd059e1fe480d8cd70fc2154c7678dcb06a61f7c43185ef06aa1fc439e85550c063cc468d8e951f76120423191a71ede374c3f784490c224174831802f00663af413783891e8e48346ab4ebd9d2a372c3fc901b19ae1f842a98fbb098e133c26888630fe61f741678d1b1e62180c2f785550fbe0d4c767848106aa1fc439e8463234e374c3f78ebd0892) (q (ReplayFast.packedGroup 6 0x362e71b9199198a3aea676c4d1098e133c3f987dd059e372c3f180a11f1e418c431819b035233b471790690fca3fac6c58e3700a23fec76087fd196a3de2810c7e10fe21fbc272901920421ccc8d25213899e1fcc26387dd059e3c12916cd1b1a06133c3f982730fe209bc13e827f098e13444318dcb0fc61f7c68e87ef2246048c3ee82cf1d9e13342628fbb20ae06843ec84490c22426489f9067073a347c91692131cfa0eb41d78f390a4614d427290b9203236d46b585f51e061f2c3f3918d23461ff489b90011e4a0dcc6748c811e6636fc679921723ce34ac2c6904099031f748a48f8f192205f405f87ff19b646d46408f1c9ad736d432687d91db635bc8598ea71a523f7c91591ad20fa466279ccdcb0fc60eb4891812303420e7468f8d2ea427131c26787f30fba0b3c782522d9c0248b2681c4c7099e13444318dcb0fc61f7c89181230fe61f741678ecf0bfe340c3f085c71e0a1f9c73e83ad075e0f841ee83e320123b6c3fe8ea30eee1f940d88feb1c6e3d247c380b32425340e6e587e322461f7c09184c7099e134443187f30fba0b3c7678d0320ce14bc0d08ee11e0a0eb46974d1b8fbe133c3f98dcb0fc6131c3ee82cf10c613448a28e571c323c2467f840b0ffa1f2c68888390352346c7178f391ff61f9c8048ce11ad534763f987dd059e38f413b833919fe346c1cb81ad1a39340e2ff90cf1e09448e89187df099e13443f984c70fba0b3c3fc91f10fde372c3f183a7066a34cc8b0906d1d063c9c74482731c02340c3f88e3120c61f6422486111fe53c9e6e587e3099e1fcc26387dd059e13447ec914f013a029c7935123899e1fcc6e587e3098e1f7416784d11d9e448c1d391f10fde42041ab835506b21f843f890050fbe0cd46998e8304fe42bc3f385c71ec6469c2839019218e42663f784490c2244e2857c7f30fba0b3c3f183a71a660f8c7448fb9215e46468a4920d83f646ea840c4cf0fe6131c3ee82cf2246372c3f183a71e09431e3ec80a1218e3cd291ad0051c893a0e3f991451cae33fc7445123898e1f746e587e322461f640508e8307ee1f7c08f8f349d07131c3ee91230fb2134426787f3059e372c3f180a11f1e01dc3f88e0120ae1f848318e831d9e218c3ef811f246a180c2aa8d1104ee1fbc7828e7d075a433c76d8d9f20ce1c4c1ce8d1f21021ff4841c777210540663879018a46b1f8c08f87dd0fe60b3c0508f8f00ee1fc470090570fc2340c722873b1e0a39f41d683af1a3a1fbc91a826f241a18247818ced0fce3c546ef870f1b8645743be8efd8fca3cfe0d98e36a41b01dc3f887e11c02391478283ad1cfa1cec08f90cf1db6367c8338ea31e2a1f9c1f083dd03ee07ec90687fd1e7e06a477652359a3a1fbc72b8e191e12402420587e70ffa3c543e58eb69a3b1fcc71e8277228a3c2468e9234a2473a0c26884cf0fe6131c3ee82cf1d9e372c3f188631f76448c1fb835706aa0d643f087f108c639148d386030bde15546998fa30fde11243088ff3229246ec68181fb0fce3d8c28391371e3e3bf413f9191227240663898dc49dfb3e8c3f791451cae38646df8efd2032426483383989f471fcc71e827719fe451470c8fa29a671f8c3ee809d229232bc8dd51239d06134426787f3098e1f741678ecf1b961f8c43187df2246181430185ef035a344413f827d04e609dc3f887ef0c22112489c919120ce1c4c1ce8d1f1a6639f41d68edb1d4648cc3f084631fe645247c78c9121021ff43bb87e51fd63acc8cc91bf038a435c0428e2706da37fc0fb8cb7045542061ee8f250fce37547b18dc49fe73834050905ca467133c3f9827709a2131c3ee82cf1d9e09fc3f7844904e61fc4308913f1ade372c3f181ad1a660eb468f91390e26419c2f7860320ae045c9198ff31c1a42cc8a490811f760f7479287e71baa12d46e28db1234534ce26787f3098e1f741678f04a467131c3ee8fd922ca3834296905c9a231fcc76787e31e120e5c68892331a3e419c19890d71b861ff48678e1d0fca06cc7fa51238fbe3a0c26884cf0fe6131c3ee82cf1d9e372c3f18fbb224609fc13982770fe21fbc3088d33089244e48a48f8f20ce1c3c3898e01200617d478187cb0fce1ff47828f15075a0ebc0d08ff3073a3c946ea8dc52042468c25a8df51bb242ca801c4d1098e133c3f987dd059e218c6e587e3224609dc3f782730fe234cc7c78e011d9e112413f861122721c4c38791490fbe3a0c8018e7d1db63a8c89391551e2a3be43f38d4d07c20f740fb81fb22a21ff43bb8f3ea24f133c3f9827709a2131c3ee82cf1d9e09fc3f7844904e61fc43088dcb0fc634cc8a491390e1e1c4c7c78e0120060eb4833811703420e7468f912721031ff43bb90810fc9449e68f82730fe20f7479287e71baa37148938d2ea0071f8c8dd81fb0fce3c5408b8f34a2471f7c74184d1099e1fcc26387dd059e3b3c6e587e310c6448c8a28e571c3242d42058cff1c021ff43e58d1d0fde3adc78283af219e4024389900320673c543f34d1d867240e41cb87e703523ce2741c4d1099e1fcc26387dd059e372c3f18e830fb2418c82b80a10fc2171c3f381fb218e38da741ce830bda17f42ff84d1099e1fcc26387dd059e3b3c6e587e3099a218c2628fbb1a3a0fdc1ab83550fc21fc42e384630fce46a41ee83e31ae240cc3fe87ef1d6e) (ReplayFast.packedGroup 6 0xe3c81d4ce9a2463c9c2a987f90fa6372c3f184cf0fe6131c3ee82cf10c613446748e7d1dae1fbc82187f1200a1cdc8d087e70b8e151c2838fb0a343448c26384cf09a21fcc3ee82cf19d2218c3fc87d31cfa3b5c3f78e3d19fe372c6b887e2a133031c8a74f5d8e2a3d72793d1230ff21f4c6e587e3099e1fcc26387dd059e218c2688fbb0fc2415c3ef81171e4e0fdc73e83af1dae1fbc71e8cff20861fc484c8d2304da09e48d0809d038e409c6df87fd19f20b8c67b8f1b00de3bcc7db877720e13c6e3f08f1b22ca1f9c2ab819d1e41468626787f310c6448c3fc87d31e4e39f476b87ef098e13446e587dd059e1f8c3f090570fb21f7c691827904da410c3f890991c7a33fc1d781171f7645247c78c91197246843fe8ef3219e3edc75a84ab09521ddc64587e51f9238dc83c87e71ff644dc172918d200e35347c54ef38ffa218c3fc87d31dae1fbc3ec87df099a13143888ef30fca1ddc7cb8e7f0e921d1c86a8f8aa3431f7416791490fc61f8408b8ff9195e38da691c7f30fba0b3c3f187e120ae1f6408b87f922c202748a48caf1c6d410e3f987dd00fa09c485a50998bda133c26887f3098e1f741678f2710c6448c3fc87d31cfa3b5c3f78e3d19fe372c3f183af075a0fdc3f090570fb21f7c08b8fbb21321ff4821809d038e45846df826d04f233e41718cf705ca3b4c3bb87e51f0e3fac7e38d2300de4682821c4cf09a21fcc26387dd059e3c9c43191230ff21f4c73e8ed70fde372c3f087df04ee368286ac4ab095243546454ef3a0ce045c7e38ef3233201548214da1a2921f8c08b90570fb21fe48b08caf1c6d426626884cf0fe6131c3ee82cf1b961f8c3f08f2710c6448c3fc87d31cfa3b5c3f78e3d075e1f7c08b90271ff245246578e369e4f33a43f050af8fba1f8c8138f3499d3131c2678ce8a2c31fcc3ee91451cae386485a8cff1b7e01f41588cf1a42a1fc2674c7f30fba0b3c1ab8f04a08b131c26884cf0fe61f741678dcb1a661f8c08b9123208a3cd43fe80a707b63f548138ce91b7e395c6788387236141163f18ffb20893d7e7f58f5e99171f64645885922a534763bb9014a247372c3f184cf0fe6131c3ee82cf09a23eec8918d1d0ff20e9c8f887ef0fbe0cd40918d3322c241b48578f351fea3a0c79391c71d121f9c70680a104fe09cc70083db226e1f643f887fd089242643088ffb1b2a44fc7538da11a8e37148e0871d23d213dc2e38f74a0e71f8c83987dc9a3b448c26787f31b961f8c26387dd059e133443184d1098a3eec7678d1d074e47c43f787df066a048c8578f351fea338c3f38e0d014209fc13991370fb21fc422486112132423489f8d2b1a5e171c2728ced231a406491587331fbe42e2697c1230fc20d5c0d08ee11a5d346e13f82731a35338e3f18e83013a3cd268dd0990fe1347626884cf0fe6131c3ee82cf1d9e448c6e587e3099a218c2628fbb1a3a0fdc1ab835506b21f843f890050fbe048c6998fa30fde346c67185ef0a36153c8dd8e0d0142029c3ec84490c2213948468ea71a4e41d413f909921723f7c80c50759cae386483a51bb8fc646ec79787e7226e4632671c4c7099e13444318dcb22461fcc3ee82cf1d9e34741fb835506b20d5c3f087df1a3634cc7d187ef0fc6048c3f89005234a338c13f8d030fce33b484c87d901423cd2681cd430fc61f7416783dd1e5e1ff405087cb1d6e1f646d884f11b89338e26384d1099e1fcc3ee82cf1b9634cc8a28e571c3233fc6df8ce31e693446812877f2029346e3f987dd059e34cc7d187ef0fc6048c7dd85ff0b8e1f9c1ee83e30ffa3adc79780a1014e1f6480484e51fc213c470c8dc50fca09fc7cb8db521713cbe79791489a3b134426787f3098e1f741678ecf2246372c3f188630fbe048c68e8d1b0c0606b4688827f04e61fc468190990fb202847894d039a36131c2688863099e1fcc6e591230fbe1f8c68e85fd0c0617bc3ee82cf035a344413f82731a061f842a7851b0a5209bc3f781231d9e13342628fbb20ce0e7468f92170fce46348d18d45226e40647828e7d075a3b6c85987d920c6028405f80c91f1e37246b49197199a4442859c7f10fde112430890b9227e19347ef8d6f216634ac84652179a3e419c6e587e30246218c1ee87fd242e39f41d690831db5485e1ee8dcb0fc6131c3ee84cd10c613147dd92170fb2418c050920ca42f1ff46ca87f10fde112430884e5217244fc80c8f851fbe3e5c69587e5242e361a681c7f1035a1f8c09187dd059e3b3c29590571dc21f6484c8d2fa0ce3c141d68d2e9a37131c26784d110c6372c3f187df1a3a448c09187f30fba0b3c76784cd098a3eec68d827f04e61fc4681922d0fc240149098e7d075a408476390cf213245743fe85f51e061f641ec80a11ef2377c3be8efd1b853de63f887e71ef21f8489c91a5231a36646a28dc4a2731fc43f78d430a4214342818dc50c1e44e48b79171088e35544004f798fc21ccc28791a4a043133c3f984c70fba0b3c2688dcb0fc6346c13987f1245a1f848028d0310c61f7c68e87ef22463eec81085f51e061f9c67691a5231a1ccc6a2901899db350c2879018a043134426384cf0fe61f741678dcb0fc6448c43187df1a3a346c13f82731a0648b43f887e1200a40843ec80a10fde419c90983ad1cfa09bc0918ecf1db63a8c676839d1a3e))) (q (q (ReplayFast.packedGroup 6 0x41e487a4e4d9e5e3932877cfc921dd32267e48c88992b41e464a500ba0f2402a873d1331e5e439a7a7d1331e5e3d3a915cf2f13a934be79789d8991f323c4fa4d2b823e1f7a671cfd50ffa177c2ed87e51d5a1f9a7bace7d1f763ba28b4c5e90bb645a28ffc7df00b247fa8f4c07705aa3e3a8d0ce0108c646847c74ebb9d461ddc748519d8ffa1ddc8ce4d219a423aea8e0c36906520e728fdd0251b821dfc7a1523d82ae48f286acb650ca62d8a72ac3d91b8532668cd8e3519321ffa6fed1091ce637de83a8df6a26f06f489b87e69cbf323c4fc8e5e9bf744cc6fd897d12f637f472a507596f241d45bd5079978241e43f78bc321aa47ec3f950d59782471c5e15079978243245e14fc99836322c60c4c8f991e3cbe79787d90fbe273409389ca9e5f3cbc3f089cd09e6272a797c9cb1eee2732899d1330fbd39568fa8e54a00f401c79787ee9fe7139c2718e369a8f38346a38ff29c47466440d8e229f0b24ec7c2893ca0e341c40d487de99170d643fd4eb5963e092c59050d1a1a21f9a770c7e11e2a3b848aa4c919f1e32448a4505ba0b61ff28b2cf411bf1475e4a991d6a0e31f6c3fd907122b645941678dcb1fc9459626787f2a0e30d643fd4ef38d4a3f5c7624f1b8ff60e9c7ca4fb184ee0e5a819c9630962258281cc7e71e96463283dcfb710f23b6a79fc1131e7d468616a87f0a1533f548544d979b1e365a6eacc231baa30828e9cb4716b62dc488e911f1742474c82590ef16522fc46f48c95222a2e7c88d910b15122db45378b571cd62d0450d8b37166a18ac8b04e1597363a945cc4dd59baa38527b4cb3710862cd281dcb1f049e2c82918d1151436446c9188a88a0eb2d944238b629f8b3f146a691a69e5f2c7c30b8b20a2db18548b650af967a2d4a79bcf8f105a03a26eec66d0fe60b343f852259bca2d645b9911d23b22d545b792249a9f353c6e24d4589d61f628c8c70b0efa3eda869d0190fdd3b8686e87e7036242427d1ce01030239128c7c773231d42a685487fc9fc313fc7f04cf199ee3eaa822c77b1b8933764f1907d13c13fd65ef8be105be0b946df4fe189fa37126d0c6111d3143163f481a522b540261b583651b8548c67358a6ea00f2c7c1218b209f83284c0af8a109ec73d8c2b090189dab155476a87e09c5338a47e087e6a0ef08847e04cff8fba3fbc8a44ecd9d9a11f43ee5043835208fa6cbcd971f5d3e5e3fe8fd5236145f674e85290a3619348be5161942643745084ea988b23aa48d34f6d901e04947b6521587ee0e72755c33904ee3aaa764c47d09023b243ee5133917244cc45d507394ca42b45334d23984638546104ce996ca2d8c891864b100135d64f1814113c13e1605980ab1b7d37566ea8f849a3709dc68d4df3a35637cc6ba4d3392c603344b0512396ca19545b14f27966e095c59a4dcb899e13442638dcb1e4e448c3f987dd059e1f8c1d38d331d060e3c7824f27a246372c3f184cf0fe6131c3ee82cf10c613443fc87d31e4e33a469185530fbe048c8398e7d075a0ebc76b87ef1c7a48543fe91611f2e1cfc82187d901423e3c70080770fe21cdc8d28d431d9e3bba7cbc7fd0fc61f741678fbb1f2e1f9467f9077200d33fe3f28cff2462176c7fd8feb0fce402475690c4a2c33b5c3f787f90fc61fcc3ee90570fb209dc8b0809d1b4148563f187dd059e3fe48139149195e38da839cdcb0fc63c9c3ef81232246348c67487f90fa6133c3f984c70fba0b3c2688fbb20e63cd405080a70fb2139427892150ffa3e2c7cb87e51fc21f9c7fa85db226e41548c687731ae948563fc87f31ff238f490a8cdc9a47448c3fc87d31b96133c3f984c710c613443ef8d23208a39f476b82770fdd411626384cf09a2218c6e591230ff21f4c3f087df0fe61f7416787e320ae1f64793812b19d23eec839904519e21ff47d185571dc2434c3f892151c7a33fc8c88d451e6a029c6df82e51da6401c3bb8f8b0fca37747f58f36a32333fc3fe90730fc61f748c88fe1014e1f946df877705ca3b4a7d1c7f30fc61f8409582cf1c5e067486987f11f464852678c4c7099e13446e591230ff21f843f987dd059e1f8c82b87d91e4e04ac678855721a61fc490a90af1c7933c63f087df208a134426787f3098e1f741678dcb0fc6415c3ec8f27025633a489187f90fa6218c79a8e2f204e067471e90d319e1337677f87f09a8b35146a1918c99d33c9c89187f90fa6372c3f184cf0fe6131c3ee82cf10c6134467485c70fce33743ef8f2f1cfa3b5c7d187ee9e5f1f8c09187dd1e0a3cbc053838f20e9410e27284f11f1533a689187f90fa6372c3f184cf0fe6131c3ee82cf10c613443f08ce90fe20d7482187ef0d561c548678f0499d3372c3f187e109a2133c3f984c70fba0b3c82b87d922461fe490a87df04ee348a6a3cd471d4d3c9e89187f90fa6372c3f184cf0fe6131c3ee82cf10c61344793855319d240ec7b487f1234239f476b87ef1c7a09c467f9145216a471c83d90391c02367c3889032a343372c3f1912309a2133c3f984c70fba0b3c7b487f10aa646847228e0104e642d28d0c35f1e093da68028f68a0773c9c89187f90fa6372c3f184cf0fe6131c3ee82cf10c613442e387e719ba40ec73e8ed71f461fba81dcf270b8e1f9c1ee83e30bda448c3fc87d31b96133c3f984c70fba0b3c2688fbb1e0a) (ReplayFast.packedGroup 6 0x133c26383711c5e1fcc3ee8ed505d60be48448fd89e730e9c3fc8e7d0b5a459c3f7907b0eee1ff47518eb11f0632f40e781d1075a1f6c35587df244a3ce47428ebb20b6410c26784c706e238bc3f987dd1daa0bac7ec82cf211346548cc8c9d1922422279ccf31232a46646428ccf1c46133c26387dd1fb20b3c64e8fb92292324465c8f389c47133c3f9507ba0f61fe26c1cd83235d41c68b387ef074e1fe42d68e7d1dae1f6a671cc8b1fc9459e8b387dd098e1f6a8b3d1671d623e0c65e83a70ff216b40e481cf03a20eb43ef8ce320e23b5471187db1a42133c3f98ca920421f82838c7df22d61fe42d68e2f035241c471187db1a42133c7ec87f31c020b3c6549149205e3b943f34ce3a2d617bc2ea8ce30fce3e743ed8fd3099e3f6406d8d70a2d7131c3ed51679d6232f41d387f90b5a07240e783af03a239f48b3916b0fba1f6c2678fd90fe609dc1678ef3229240bc70c903d1bea3ebc6cf85590baa46bc78f8dbb0fbe3aac3f08f4b1d3a363c2c48fa3090247fc3ec4d8599f245228b5c4c70fb5459e8b384c70fb5459e7c18cbd074e1fe42d681c90fba459c8b58d851c5d45ae75883a70ff216b40e781d1075a3b543ed84cf22d5459e8b387db203a133c7eb8ec2a2cf06a43ef4d858baa338c848501d9d6239f41d387db098e074426787f30fba0b3c8a48cbd0ff216b40e481cf075e4804155901d244a40f46fa91950fbe15642ea91af1e3e01646dd87d91dde12046c2516b8fba1fcc73e85530fbe388c3f0916b22ce0d441fc8e3d2292324465c807319b609b417391450ffa48048e150c7859e431a654c33904ee0d5c1d0502184ee408267ccd0119f232a2652c7df1fd6388a7c1cdcb0fb532f665e8dcb0fb53d363f28fc71c4e3e1c10d80af0ffd358e3f982e11f7132f63ed85cf0fc217443ee902d099e1fca7b3c7d5205a1fca8e1c7f90eee1f2c76d4fad9f5a19bc33691c299a745cc7f28e958702395a7f0cfe120f93cc61198ed519c638ba80dc7fb07b60b0c7744e21a0ce0cd47d74d318d561f6a8b4c7e71d6e45a481c51f98896113c3ec80590fdd484e90991989d4b3a948fc4ef98ff20cf47d351278ff61f6c26784c71b961fcc3ee82cf1fc948068e386a90fe5483690687e89e333c6490087dca2631f7c0d491309fc337847f051879fd641f48c35003876a405268bcd17233137fe5a78f69169946fe2a987e09afb0b6c3ff4eaf8ffa1f9480a8eaf204a3e2c6be4eb19d621f6a759cc8b06ae3912769c7fb099e131c3f987dd059e372c7744db39b663b4a8d0c45d234134be0d4915aa46b48d43f04def8ff63dd47748e8b87ba40e272ac2cf1dd146c68d89177077e39528e9ceb923a5325e1758c96a45f48bc3fc4ca399463a2a644cc891bdd383e6448e0e991f323c5044dfb9bf634ba919c4f30fb204bc27787e2a4030b643fd4eb189a23ac43f44f6390de3d8a6e4c06d1b9146868d087dc9d533aa43f04f6d9eda1f7a658ccb1240137ce6f987e0a18f131c3ee4d879b0e1fe2810c553204147f626387da9e7f3cfc3f151e9a3d21f726a3c0a11a8d41de2c590769aab35548fe521da43a1f82896c369225948968e292249c47388c3ef4fa39daa3e8a840c7e7041e0f748484e319c8e00548704f3396a62d547998b4e9e3b45dc41f9172a0832d4c5b98c809d7340ec75c87f0a3cf32bc7444ed59daa06bc3f451898ffa3f547424d3594ca44dc5334f5f9ebe1f926b9cd731a6a4622679d0190f4d3cce5a68f6923b132065b78e771ef238526b5cfbd04de1ffa64bc2e70fbe1f6464b80572272339c7fc52138fca3f8490951398fba1ffc76091389f7b1fcc1cc8e5706e60dc47de4f3985ce1ffa705ce0b0fe6417c8a28e5705ba3a2264bc7dd0fb2325c03680711d823f1c0288f48992f38d48a35179a2f221dc89e4e358fb238d48a0919b00ae325c3ff4e159a3e38548b7cb9f21e936667008075234d38260628e08a27303048a34efd9cee43d45cf8f79a21639d483a8b68a0433b541cc83390fbd484e3f285d5204a4622916c169242d361e3ba869d1db5347668e87e499e333e46784ca9995236fa6b9d1871ae64622906c19d22b545963f9827f22893a2e3ec80c1195a02e43ff80531c59485e8b092171d15444e88a9113158a445c8319164a1072fbc888cc89184948ae3ec8e4700324382731ce63245535a64f58a00a0c7284c2888a10a1eb2e8487a8c9520c5401e59b862b166940ee81d90070fb1418e5f890eea167278c7f089e0a31f1c3c8c7507394ca299c83985650fcd468e2ad9184a42f284c508851102da1f9a655ccab1c4d347e6158f3b1c9d3c4e59b86271669340e3f285592311349e106823e9c171fcc15682e11c1546ee7008f8e9d3f3a7c8025029a1ba40a2733c40b1fc937763398ddca12b17542ed87e5076a1ff2874cc8b072d34866618d209f5b3eb433b87f2a26b0d5489a51338b8a173c3f387fb0fc20f748164ffd8ba2173c7fe87dca44b419c1e48faea0f33eb433791449f933f2483c9224a0973f2483c904aa3a741e47e491d2a1ef41e487b4f2f9e5e44cc8744ef19e5e44cc7784f53a2663cbc7a94e5f9cbe425285fce5f217d44868999120a3ab44cc8ea5031a26640c26e6d1331b99475e89991d69f2744cc7978f929ccb3cbc7324dfb9bf6399a8fad13323e939a683c8e68a1eb)) (q (ReplayFast.packedGroup 6 0x3c8e5cd8ea517313e0e75187771f4d399e733839e9b373b8c3f252338ff2169c8e14f779eee48cc3f052099daa154c8ad5057967a442c5ac8b6ca1b71fec1a690db1fc948c63f38ac320c648c28c5d18310ce462a698ceb11a613fde6d18ff6a3f708548fd87e49b071f9c7a58d83207134c63ef8d311a5e1fa273ecfbb07ba3c7a745cfbb1d1534c690087dd098e1f6a900c3a70ff248043ea87f3059e34c47f28dcb0fb534c61d387f924021f543f987cb0ffa34c473e82eb059e03dc77f87f11c7a1fbc72b81cf19160d5c1fb838d07020e243f0917322ee465441f822520ae1f92698c3a70ff248043ea87f3059e1f2c3fe826f05ce3ac472b4e7d9cfa0e9c3fc85ad075a07441d781cf0392480469892091e92366c3f787cb0faa3e0c3f982cf1e463c0c91c87e521da0d543f887fd07ba1f6c8378fd91e06322c3f08f490fbe1f2c3fe87d50fe632f470092351da2469c7d190dd233240ac8ba838901ae395a91ace010fc213ac27692350fb24374028909104463b02837ce7d074e1fe42d681d1240234c46cd87ef21da1f543f982cf1e060d543f88c8b1e461f848378e01246a143c74e90caa46b180c773506f9fb21f6a91cc3550fe2322c3f087fd07ba1fcc1678cbd043e38cc7f7820b1f3a144491c91a71c02119c8a14f83839e0e9c3fc920124123d241d681d103921f9c7c187e50fb641bc6e59234a0df1f543f982cf0f961ff465e87db20de372c7b39238a0df1f543f982cf0c063f646e58e011d663f9291cd0e90fbe13ac3ec860300a21f6c7ec8dcb1c023b047f2819b044e322c77292389b370e9c3fc92010fbe1f543f987d31d563ac402c87e11a8a366a7c1c1cf074e1fe490092091e920eb43ea87f3059e1f7c3e587fd1f0641bc6c787ef04ee3ac481a916b200141be3e587fd0fa61f543f982cf21d232f43f083571ece068483792272382056c6e14d8f9cfa0e9c3fc85ad039e480469890ed0fa648247a487e70ab217543ea87f3059e1f7c3e587fd197a363c82b8c8b0e763f947dd9038a1db43b43fc4d8f8fe60b3c3f8835504e63f94784840b1d62395a82bcf830fce39f41d387f9240234c43ea87f3059e1f2c3fe8cbd20ae432c9138f670c0646aa865c50f2195415e3fc85ad09d613b43ec8eb10c0612f482b90051dce33b46c74f838fce15642ea83a70ff2480469887d50fe60b3c3ef87cb0ffa32f42d6909b1f0646bc7dd8f671fca1f8464583550a0e1fc486584eb1b121f643be805921a63baa865ce7d074e1fe49008d310b5a432c3f78eb11b35432e28387f920323b446c7d15d0efa3d2a904c1d124123f643ed4d898f961ff43ea87f3197a426c7c18fbb1d3a48d67b387e0a4131f7c1d387f924021f2c3fe87d50fe60b3c87483ad1fd639f465e8e011b921f649048c8b06ae1f8427586031c8948263f287d50fe60b3c3e587fd197a16b47f28f031f7641a43f385592412162424087daa41313ac27a87e1241241ba874c3d9069a3f926cdc7d30fbe0ce43ea87f31d5609dc16787cb0ffa32f46cd90e9226a1fc430192349b371f4c3ef87d50fe61f2c3fe82cf0fb63aac3f08cbd098e366c7d18dcb19163f926cac7fd06e20b9c8bb83f71e11328e65191429a631f543f982cf238e34c43f782771d62451264ec3db05863f9265ec5d122661f727c1c7e70baa156484d8dbb235d459e39d8ed09c5b38b4408919aa40339f41d387f90b5a480476d8ea31b3e3ebc8b387e51f0632f40e481d1075a1f7c64e8ed51e62389c7f58de11b2a1fbc38981a10fc23a747708e011b121f747ec87da9b13131c3ed4d959b2a131c3ed50179c02468423387d9202e45026cace7d074e07440e787f90b5a32f49008eb10fbe32740e491671db63a8c7988e27028e1f941d68feb1bc236546c48ed51b3e3e0c6c790cb224e1f848d08ee0a24f0d448934d8f8fba39f41d381d1039e1fe42d68cbd24023ac43ef8c9d0392459c76d8ea31e62389c0a387e5075a3fac6f08d951b123b546cf8f830fb2363c70080751dc23fcc3f04d8f8fba3ac40e88f8f059e1fcc26787da9b2b3b546cf8faf1b8a36546c781a10fc239147d191a122821f6412087f11d3e1fcc26787da993b1f7c1d387f90b5a39f49008d9f244a3ebc8b387e5197a073c0e883ad232a46647f58de1193a1fbc02c87db0fb247e424084c7219616243ee8fd91c0241748a98d931a9d32763ef91670fca0eb41d387f90b5a480491281cf233246547588e7d1db63ebc0e481d10e2a32747d54cb5992232d48a44c9d9fd60d343ed84c7099e1f743f98fd9059e32741cb8c91229209bc65accb71f8d3eae3ef87e523323fac1a691951d463eac3ed84cf098e1fcc3ee82cf1fb20e5c6489149193a09bc65a8fc6a3630b9c8d85201874e1fe43ed86ab24021a943f787f304ee3ac43f990c7228941c61949198a2cf3e0c1d387f90b5a07240e783ad1cfa459c3f7907b1d461ddc3fe90710baa3f548c485950fce42447ce8ebb20b63484666816719720dc478786ab0fb53c3e3fc85ad1f5e489478791990fbe06ac3ff80510fb21f6c2268481211941c683883a70ff239f42d691670fde41ec7588f83197a073c0e883ad1e72432491287db0eee1ff42d690891e6246548cc8c85199e388c26784c70fba3f641678c9d2292324465b8d6aa1131f7c3bb87fd1d463a1475d905b2086) (ReplayFast.packedGroup 6 0x3a943f7824b20460164656901e9f5b08543f2820f0fce1f8439b8e0d08fa3e3c70084810fb247a4854885f1f5a4824722921d1df63a743c484931e8542c610787e7042a1f942ac87e10e6e383423e8f8f1c02452424087d923d242a442f848708f242c43fc91fb096a3dc48d78f751af236ec6bf85071dde40348e39078a1631f9c3f285590fc21cdc706847d1f1e38043ef84810fb247a442f84871f5a4824722921d1eee13b477d90b103520cd46ad9212a11746fc79480fb0fbe1ff484587cd2161422e3fe91bf1e521fec8ba87e11c1a11f407d82cf1f1e380424087d910be422c3f38f991eee15d427684e31f161f8439b87df24123b9c90e8f4b1fda1fbc02c91310ff23b3c7774f999e6646fc79487fb22ea1f8439b8e0d08fa03ec1678f8f09021f647cc8fa322b5422e3fe8f33237e3ca43fd91750fc21cdc706847d01f60b3c7c787df2292400485484810fb2217c243820d1fa6030c3f2908b1eee15a42ba84ed1a3a3a2419a81a91f063abc8cc508b8fc203ec7cc8fa3211548c66e09025246146fe7998f29200211f424087d910be38343f48fdd0ff60b3c8df87d30fae1f3443687f90ffa3ac425484a7093a3f646e591e91d9a3eb47008f9919c634347748fe50fc23b9c7bb856909da0e9473f87e71e963bec73187890b46368c6d7913d072247fa731c7e5072243a41c58d529df715a423e848708f2370477d8d7f1af2403273fd1491fa6030c90151bf8fd23f7442f8eb11c5e3b348df4f339e5212043ec847d1c1a3ccc07d87fb059e3e3c7fe90b10fbd34763f287f91a3a1ddc2508e7e9e671f643f48ffd1fb21fea794c7f31e523ac42678d2f0fbd48c63c29014a0e741cc9184eb99d723cca75aceb51cc5444e83991129e473ae47918fc8a0973c8c82551d3a0e63c8c8e94f2fa0e63ad475c8f2e9de341cc75a8ef09ea73ad47a94f939d6a3e4a730ceb51cc1378e75c8de2a3b33ae48ec4e699e4639a26f2ceb91bc9439e8398eb521cd43f675c90fc9e9f3ad48398f4e9bf341cc6fc50bfa17e41cc7214e4ba0e642fc7255127a0e629ba869ceb916513dee7918b9c991f323c5114dfb9bf627c2705cc8f144936768398a729d0341cc53b50039d722caa6c4ceb916593b267918b9ea44f3c8c5d051599bf627ba800d00122b21fea81dcb7320753e863f283a3074a3d7c7f58cab1b7d45667588dcb22b13ca626787e8a12f425c794516b822a04946e14ed192c634cc7685001a0021fcc8b580fb1f4208fa8b5d0010fe61fec167916b09021f6442f847d1c1a338c91387cd10da1f4c3fe8fe51dd234343fc83a51fb238047fe8ec91f323b9c3f08f7709da15a43ef8eb1093a17d48a48cbd0fce3b947a58ddf1b123a8c8014d898ffa3a447428cd51a320bac7fc8dc91b86005c65791b4a44f40043f987fb059e45ac24087d910be11f470692271b1238047fe8ec91f321f8427185750aa63b5c74084a90fde4524777921d1b3a1f9a6c4c7fb22d638347ec5227a0021fcc3fd82cf19c645ac24087d910be11f470692271c023ff47648f990fc213b427185531d0238bc7738d891c161f9c84a8f4b1ef63fb48f887ee9c171ff43f982cf2292030c65e8e0b074a0e3c2014d898fe60b3c8a4855309c613b42ed8f8b0fce47c47e980c30fde3a247f691451b623a72913c7fb22d638347ec4cbd8ffa030c65e5001899e45aa84dc7e70b8a426a8b5ceb122b1415e5a391cb21e934367748d0d1fc933062da8fef1dce38048a14cbf997e33048484fc385aa3f0a8a6cf77023e453442f9184a1eb3c8c5a38b4316ba2dc488e8e1321ea412c5cf8dff20ad363e07c80f70ffd3d9e7518eda9ac32cf481dcb531dfb3c8c77e4dfda3ee37f282fcdfb1d6a41cc75c8f2313de281450f90f114e62a347aa91d51cb6398c4f58a01143639ac5378a89223644046f58b2b0fce2b146999115224237a47308b291c9a2d0c7a08b571bf22dcc88b8e13221a37945a98efd96de3bf2811d02320be40d2811c2e1204534d68358f850fc945be6fd90bf191e41cc75c8f23144643cc53b8a911c96443c87e89f913e2281450f90f114e62a3488290fb1bce2cb48e78e651402286c7358a6f1512441c87c8deb16562d1c5ad87df1f8244546f48b2916862d5c5b98e131cbe2cf483a8b5322dd3f068398fc09cbf37ec64790bf1e463ae48398e43144643cc53b8a91221e43f48e689f913e2281450f90f114e62a3488290fb1bce2cb45a28b5b223e1f7c7328a01143639ac5378a89220e43e46f58b2b16822d5c5b9911d21ea2e7c8858b6f16a62cf45948de9222a3f0688d9119153237e46ba8e4d1e8142fe64790bf1f821f9c72f906314593f0664790bf1cbe3f045154c8f9bf627e46475073a0e634d43f14eb99d721fbc81d8d610fe142fe51190bea1971fcc7fc8e3c9e033c043fd4cf38d5633ca6fdcdfb1d6b3ac44d24d619ac23ad43ec50459dee43548228dc09df71f9c706857108f2121c8a48efb1e3d32065ab8b3d16e62d4c7098c809a3f347c8724db99b7236d482a517581f60b3c766502b9c8e006c8704ed1896a1f9a91ad0f11cde28ac7e08a1a9ed32d1c5ad8b5d169a3da45a05083992a402c5f89082997b032c7fc8dbf07663a1272ace550ff541be04d8ff8a183029c860516f96da2da473b8e7522dd48e61a683531b85350e7228d432349)))) (q (q (q (ReplayFast.packedGroup 6 0x2d343f787e7158a34cc87d91211bce39846c4922d20ad409683587ef0d562d3483187e90aa2153c4fc87df15fa2a2488390f91bd6400c6bc8f6921a6447c6f491151f823984655896312c23b4425984af1b8240947b0877f213e2d042d18b5716e6447470a910b16da4354674844709f640648bc50e195fa0d5c51589f90fbe0d4c66e9159140a382c8798e810fc2418c50f90f11b3a2a4c7258ac3221e43f45a68ed521160d545bc8f3d0fd21f643f28a9b1fd63d5c87d8de71b12473c8708e5b1d6a27ac5008a1b1cd6449c5478f5521f237ac8018d7921a637a48398a7f1a560542870c3531fd61fbc76a83570fc21f648fa91d712c6258476890e11c8e40ac25980bf019212bc6e0801124723d147928dd9213e44b413e8e391c0e097c113912b23b614440b84d8f8ffa0f741aa8b790fbe0d4c66e835714561f844fc87e51536087c88d91011bd6400c6bc90d31bd2444c7268e6112a640c4815905ba4720efc82d522f9daa422c1aa8b7906ae28ac3f083530fbe0b3c8748f3d17da25f43ec87e7158a34cc1ee8ee9240229fc9178277204201647a283731eca363c8cb8e2d026a330c6628dc9207632cc848522f93f21f7c66e9159140a382c8798e81152247d472d8eb513d6280451092351b3a2a3488290fb1bce3624725910f21fa1fbc5a691cf242e286c73591271512441c87c8deb200635e48698de9222a446c7e08a9b1cc241ac65552179426284428d816922ce485a6c7c017001e004c6c790349c63381c4b180bf12c13f1e1b8826f073d381e3ec90e11c8e004400a87fea02b1f9c80a8d111b5a1e346c184ed2309479e6f28b591d722dcc8f3502ba0561f628d8c7fd0fb247d48eb896312c2438472380bf0192004400d87ff1e4a46c27afce5b1d6a27aa688c7e51a223702655c953224135e63f78f6918563cec7278b4321ea3c4c6bc4c8d9daa32343ef506d8ff61fa424087d920da3ff42e787e106ae3e6c3ef51e79c263bf2836c7fb0fd212043ec8e0d20da1f8403a8fd8a0db1fec16787e909021f6442f847d1c1a1f7c758849d099e3f646e586030bea3b348a48e011a1a3f94645834d1dce39147bb856909da41b47728f4b1bbe48e46d68e0f1fd60e3478891451cae008468091e7236941b63fd82cf1dd20e947f287e908fa121c23c8e0d0fce2b1467f8eef1c32437c3e5838d20d9406e3f290e91e0a406c1eb83531d123fac6558f5ea0db1fec800913516f20b3c86d8bed189627e423e897d1a6647d472d8eb51bf6281470587df1cf2316c57e84810fb2121c23c8e0d1d9a3e3c64891491fa6414c5158e0100e202ec06187ef169a43cc7448e8120da381c8a291651c9629fc1378a911f8e443c3f28a9921fa41ac7ab8e3121f639846f38e651b1228048e78a21246a36745468f5521f237ac8018f69223e39fc72890e5245e0e8c1d28cdb19fe27846ec8cf51c9a370459a8ddb1dee2d047358b7116ae449c5448e770e76183c74c8d7722e148be13780bb00e21f7c1678f05245e0d4c66d8f469cff0f7473f83a51dd13bbe3fe8cff055a0ecc170830d1b770e048b94fa185c20b747d04f298ad23ca2830c3831d213ca62b685b31e5221748aa516f9da23702918d2310fc9415e85f8c8f21e63a04548910f21fa415c8b78d799dee37026bfc7e70baa156425a909b235e35fc6bc851d20c13f1e3ef8f81027204f481d80f71f8e3b040639142a0773e3c8a480bb1d813d1e018802d1e8d37f66618cc521213e6e3f081a11f35458666d8f809c1f3db46a951b39d62133c73f50cd8fbe453484590cd1fc60d341a987df059e452405d8dc9233143367ec87e89937326c8664c8d80b240847b291949b1b1fa42dd8d991fb13e76845834d06a61fe41ee87df059e1f6410f8feb210a3e7405d8d8d1b32035c0b281691d9e3b0491c8f251db60efc8968c8d1d7646ca6c6cfd90fd1340e8848f7a9b5b40546d68d029cef30ac88d91151bd2434c59e8b5316de3de477e8e771d92393c9138c95184630845f88d8d1c1e45845f78f41201637e47bd91171bfa44348ec4d1f9a3e428a8e9d0f923a632066f590029ac31fbc5a68f611ac13c4e3f78b4d1e2632026ffc9631c1225826b0cb571ac1415e4fc87df143639ac8938a89220e3f0487c91151bd637a480190d320ad3c8e7918de51bfe2d6481d516fa3ea396c75a900d1e2645ba858ca13142205ac8584f439cd6449a77dc4e31b32352c8c25209a242398280fca13245b48b4508502386e644aa8b7d1211cc245ba806c93b092e24f27b8c3c522e532c605e8cb0a3f737a48695157870a102c8ab4fad908245ca858c1650ffd422e1b8826f073138c64a99120a2873ecc41791429f031f7c8cc880f1f01413e8ac8a051c1643cc7408a911eae475472d8eb513d6280451090f11b3a2a347aa90ff1bce362450d8e6b224e2a2488d91011bd6400c5a38b5b217e440c87e91cf0fb244847308e4d222637a48698b4316ae2dcc7098efd16a62cf46f2904f1c62439a8dfced112c13cce7a08df89c5b38b43ec4f29a35616cc8c24ef98ff20ad477c4c8997e2402c5f78c891e764442800c4810fb2217c23e848708f238348008f291e6646fc07d87fb059e45d48f48f8f22921f8470087370fbe422c10782150fce1f942ac90b11f5a1fe48fd87d1096a3dc47ba8d791afe4534806906122fe) (ReplayFast.packedGroup 6 0x393c8158d229b5b3b543f385db0b9e383c82987e50fde15646d692310f5646326c0c7e70ad23a743d49038a31b360c84d918d0c1e36046bd851d22fd35e657e8ac313f21f7c66e9159140a382c8798e811c962a4488790fd0fce418c50f90f11b3a2a3488290fb1bce36245a691cf0fd238bc24e84cf1daa24f45f68e0f23aa2a6472d8f551d6a43e44f58deb1402400c83991fb1af141b662d906d189240043fd8e790fd21fe43e590a321ca30ac3fe8f3b1c9e3cf489987d517da0b3c57e847d12fa12043ec8e0d0fbe27e480a8fdd0be232fc7f28f051e0e3c0c64e8fc720d248043f387e5153629fc6ba8f9b20c6343c13b8fb11d5601641cf8e67033606ac51589531eca455c71e82ab056203dc6df8dff1a6a328c8278ec1169e00341308f589f371f8403a8f9a9a1f29fc3f387df09021f6442f8d0f02323ca48a64d0f8ffa343c80087fb1f8e1f7c16784810fb211f424384791c1a35a451580751d9a06840c6914301f203dc8e09195247a326a6b4cac3217e3d4487e8b4d13f21f7c6ba9159140a382c3f39063143e39c47408a911eae43ec6f38d89239e1fbc3fe8fc718563cec7278f3d12fa1f648788d9d151a3d5487c8deb20063da46b4819b035646c472d8eb513d628048398de921a635e45a18b791e26479c8f48fc3195a370407b8ed1049a254c7038d3521cd35a67e387df12fa1f641ce91951ad20dcc028893b127a34d40568ce71d8238d48a14d0fa0021fec7e387df059e12043ec847d090e11e470681250756343c69a8e31145601d476681a1031a03e407b839d06e63262718cac3217e3d4487e8b4d13f21f7c6ba9159140a382c3f39063143e39c47408a911eae43ec6f38d89239e3cf44be90f11b3a2a347aa90f91bd6400c6b4819b035632b45bc8d7921a637a48398a0113d63ad472d91f51c62475a656c7d923d201dc6568fc29ad32b0c4fc87df1aea456450287e720c6287c8788d9d151a3d5487c8deb200642fc7a890fd169a382c7388e8115223d5c87d8de71b12473c79e913516f235e44a990d323aa37a472d90731d6a35a265fc7e9202a17c47ee89f90fbe40043fd82cf20da1fe43e587fd21d2316c6248e79214643946158f3b1c9e3cf43ea8bed15fa11f44be84810fb2121c23c8e0d06ae0d4c1aa87e1145633745bc91a304ee01644a98cbf0baa418c6c787e51536396c7f58eb513d62804660914107ee0f6c6ec8a7f023e3d226ecd159140a382c8798e81143e43c46ce8a931c963d5c88190fd143639ac8938a8f1eaa43fc6f38d89158643e46f59003168e472c3ec90731bd2434c5a190f516ba3bdc8f38dc1221a376480691171bf23d047268e61224237344b08dff24560ac484b51418fbe0b3c3fe90e906a63fac3ec805920b604547a44cc18fb201641ab8c8b0ffa0b3c1ee85b51c66416c7738cc1022a38041229140997f0d5c51589f90fbe0b3c3fe90e906a633748ac8a051c1643cc7408e4b1e7a2fb43f38ac51a660f748fa8ee91c6632fc72d92011b2a331c1c1819b03563ad453f87e5153245dc4f58a9120d63d441758a011eae43f47038a21246a43ec7c98f531b3a379c7358df9151a3624893911715163d54886911b21f244546f58de92006434c5a38b4323962d748f34cbf8fbe3d1465f8dfd232d468e80087fb06ae28ac4fc87df059e1ff4874835319ba45645028e0b21e63a04725835516f21f8464587e91fba316c6248e79214643946158f3b1c9e3cf48998bed0ff22bf423e897d09021f6442f848708f238343f78b4d0d56459c8d185d520c61f9454d8a1f21e236745498f57220643f48e68ac321f6379c6c491cf1b1e396c75a89eb1402286c7359127151e3d5487c8deb200635e48698de920e629fc6988577023e07746f981b31bbe48e26c7d1f512c23b446e0900d12a647528e6c357145627e43ef82cf0ffa43a41a98cdd22b2281470590f31d021f848318a1f21e236745498e4b0baa2a6c7ab910321fa175c2ec8b4d0fde322c79e8bed12fa34cc1ee85b523ea3ba47738e5b2402116422d8eb514fe3d844f58a8d239a28047aa8a1b21fe39ac6f391271b122a246c751a38ff20d5c3f09167145645645028e0b21e63a04725835516f21ff479e913317da0b3c3f38ac51a660f748fa8ee91c66396c8e292011d6a29fc4f58a911402443c510923521fa3674546910521f6379c6c491cf198e1f9454c90ed1eaa474c86a8dc51d3a468a663c7fd0fce0f741ab8c8b20b632fc0df909121a205a46638ce71dce38048cd516789da459a82dc35320b61ff280ac7fb059e1fa480a8dcb1fc9409657e8ac3217e1f9c8318c8f13f21f7c66e9159140a287c7388e811522443c87e8b4d143639bc6ce8a8d220a43ec6f38d89239e39ac8938a89220e43e46f590031af2434c6f49073153615648124cad81ee38d280ac9f90fbe40043fd82cf0fd241b43fc87cb0ffa43a462d8c491cf2428c8728c2b1e76393c79e91330faa2fb423e897d10be121c23c8e0d19160d5c1a983550fc228ac66e8b7922b2281470590f31d023ac425484a7093a3f646e586032292254c49e8e011dd2475472291a52402396c7bb856909da29fc75a8a9113d6280451090f11b3a2a34882922d04ee40bc81a87e7202a32bc6568ee51e963fac6ef91b5247148b627687f915fa1fbc9168ced1e963bac6d59178a45b)) (q (ReplayFast.packedGroup 6 0x1f8403a8fd8a2671fa42fa87e910be41b475087f90faa44cc3fd82cf20ce11f424384791c1a3ac425484a71fb2372c30191490fbe38047f28ee91dd60ce475983890fde15a42768e19228a45e46708dab1ade3fbc6c14efb8f6640e2812c7f90fce1564876877f1b07360c6e0506d8fd241b426787f2a0db41b43fd82cf0fd2372c7f24f01859e3c02836c7e9099e316c80087fb1cf211f442f84810fb241b41a9834d06ae1f843f485cf204a3bec8d98e511c1a176c3f385df0fca3f4c62490e50ff22a6c51589f90fbe33748ac8a051c1643cc740897d1a6647d472d8eb513d6280451092351b3a2a4c7ab848708f2437c1aa8b7919160b3c6158bed1d6e03fc25484a7093a3f646e5909512a624f47008ee90fde39146a191a52402459c7968a7f1c9e2a349164eb797da316c80087fb1cf211f442f84810fb241b41a9834d06ae1f843f485cf204a3bec8d98e511c1a176c3f385df0fca3f4c62490e515fa2b1454d8a2b13f21f7c66e9159140a382c8798e8112fa34cc8fa8e5b1d6a27ac5008a21246a36745498f5721f6379c6c48e4b1ea243f42f185e51fba121c23c90df06aa2de464582cf18563b542a88eb700b240848ca8953023e04548b58a7f1a4640241b68f27151a393c5a28f55239643e46f5900316822d7484a80f901ee381c8188e611c9a376c73591271512446c88a8de921a643d48f38ef719d244346e08dc7222e40348588f4e9d6f1fe454d8a2b13f21f7c66e9159140a382c8798e8108fa25f48fa8e5b1d6a27ac5008a21246a36745498f5721f6379c6c48e4b1ea243f43f28feb090e11e486f87e110be1fbc5a686ab22ce3adc90b91cf143639ac8938a8f1eaa37547278ea91b0e3b6c8328dc10f621ed485681b122fa4612754c47d12fa47d472d8eb514561f8424384790af615d453f8ea923a63d8477b8e5f1b8239848068caaa0cb1fe43558edb1d46389a7e9c34d06a60b3c7078eb1071a45247e984cf018641928d9c7e90bb61f9c1678e0d0f760f7477491c5236612a476d51b3874a46ca77dd0250fbe1fa480087fb06ae1f842e7834d06aa0d4c645906d1cf20b3c62d8afd185612043ec885f08fa121c23c8e0d1fc638bc254849d099e3f646e58ed512a624f40388ee9238a480453f8efb1cfe394474487e71b5a31246c390e51b8236043d580591c7a40848ca8fe922513a261ab8a2b13f20d4c1a687df19ba45645028e0b21e63a049008a7f1522392c4be91d51cb63ad44f58a01144243c46ce8a8d220a440c87e91c517da3b54167914921be0d545bc87e11a6640bc89087ef169a39847268ddb1cd6449c544910721fe379c6c491cf1d121fe462491c31db6459c90b90e515363cb48228fc11c9e44048898deb1bd2400c869904a9d130b3c8a480c31fa632441a683531d1245141378cb09cff1fec16787e910be0d5c3f085cf20da372c77491c51c1a3f64700847d1fc64524267849d095238bc812834d06aa0d4c64584810fb2121c23c8e7f0fce36b43fc8d871d8e367c76d8dc10f6e1ecc64684b522fa3c7c7b187ee9cff40043fd82cf0fd2217c1ab87e10b9e41b46e58ee9238a38bc76a84cf09523f8c8128c8b09021f6423e8e0d1cfe43346c691c30ad242b47ce87e4a04b1fa426787e9204a414c3f385d50fca316c80087fb1cf2428c706848108f2121c23e8eef189243947ee87fd12fa2fb487091a31b964502870c7e706ae1f841a687e90fb2323487050539c1a11f43fd8357204a1ff464582cf07ba3ba48e290531b1a16d476a8eb123763b9a829c7e9099e316c80087fb1cf2428c706848108f2121c23e87e915fa40947778c4921ca414c3fe82cf245e03fc8d19095a05e4522777cfdd0ffa1f7c1a68353059e3bbc3ec5025a0a61ff479e90010ff639e48518353069a1f7c66e89f90fd20d5c3f085cf06aa2de4515906d059e316c57e847d12fa12043ec885f090e11e47068fe31c5e12742678fd91b9632448a48ed512a624f45f680711dd2422c8ea91c52402396c53f8eb513d628046588c4921ca48bc6c6902504ee01648108f451f7a3d948b0c135232d36363f490010ff60d5c3f085cf191612043ec847d1c1a43342b48d8c99631f7c6589160a0a71fec73c90a30ffa1f7c3f4834d06a60b3c62d84810fb211f470687f9189643948298fdd1ddf3bbc3f385d5212a1f9480d8e0f07ee4182777c7fd059e0f7477483a51d623bba829cf3d0fd240043fd83570fc2173c1aa8b7914560d341a9906d059e11f44be84810fb2217c24384791c1a3f8c2678dcb1cfe414c4a98ee91af20e9c53f4d818ff22bf456190010ff60d5c51589f906a60d343ef8cdd22b2281470590f31d02392c548910f21fa1f843f39063143e43c46ce8a8d220a43ec6f38d8908fa25f442f8953093a24f48ea8e5b1d6a27ac5008a1b1cd6449c544910721f237ac8018b4723961fa42e785db1c5e153c2678bed098a13342548eb1090e11e486f835516f2322c24087d91c1a1fbc8b38f691d6e3d2c6c0911f1d5236648a38e77153615643bb8d7f2072168c6e087a9213e37148bd84fb0da23dfa73bcac322b228143f39063143e43c46ce8a8d23aa396c75a89eb1402286c73591271512441c87c8deb2006382c8798e811522441487d8de71b121fbc7b48b4d1ec22d045ab8b73185641cc73b8de91c9a434c7308d611b9a) (ReplayFast.packedGroup 6 0xebc7fc8e571df61f2c1d391c522ba3a8c6e58dbb1fc93cfe71b87e31e7e06d47928ff91b963c7277dc7e30ff638dc87b87f3241a0e9c1d783ad238a3b6c7518efb037640fc7098ff90fca48cc7d64efba38a1f8c3fd83a7241a3b6c75190cf0e26367c9128e37226e43dc3f9908f075e0eb43f385c71df63e5c3f28e090baa0b847458e8522e63cc46c54f978fc644dc1d783ad1e7e06d47928ff91f2d3bee3dd8efa9f2f3e5c7458f1c9c130b3c3f385c71e9617548d784bd1c113e463e98f90a41b3f2c2d887daa11f3ac43f0908f241a1f7a847d08f1cf21f82847d08f0fb539e687b902d0fe5423e6e587fa99fb38dc8a48cfd211d347e68f8e78a147428c73c4e519ca239e2820cb3d2081351e87b87f30fc609dc6a38d1aa0e33cfc7f590711b85351e3f790190c2211246a34fcba1ee1fcc3f481a91f9533c667890d09b170d8c6c54e75a3ee39d287bc7df1d621f6c267919c9ebf47d47af51a98fc2391443491a8a46747141d392329ed7169c8e283a7244a48cc7b587fc9cd31f848d3916d1e953ae66f28eb89a3f347c3fe4edfa3ea47544b18961019e3e127d6c7fd1e4a3eb476f4e759cea39a45f890f71a0637dc73950ef87724342734ce6921dd39ce7398f7a9c17382c7384c8f991e43ca732ce0b21e537ee6fd8a04a2b345645024e619cc2399273ace751d9137b66f68d889ce339c474050f3a1e63a02878d0f11b39397672e8eb49c131f7470491489c27384c3f1503fa07e1f8a697cd2f0fd137ae6f587e89e033c043fd5143a2861f7278ecf1d0ff9462e8c587e2a33b34bc3f44db38ffa1ddc6d9919ca0073cb46e290031c9d447688e92269bcf379c6c451938fbe464c8468fe11cb137066eb893b127a40342458dc0a0672584819916ea0eb0f847f54f738b4a3dca709c113037238da88fd11f1c2641d45b84f5d8ff21aac7ae4f799bca3ae45ac8b6f16d23de48848ec91ef6420a8c7d18f0ff146963f091a510ae46aa644cc951911400e86a90f49e6739847994cfd99fa34048a44deb90c638ba72dce5b1d6945b6389916c9cdf1fbc5619159140a382c3f39063143e39c47408a911eae43ec6f38d8923aa396c75a89eb1402286c7378d9d151a3d5487c8deb20063da485f8f5121fa2d348e790731bd2434c5a191e716ae44345b991171c2637e47a08e4d1cc244844b18961096612bc6b05209a4123932799ce4d1e66445a885d10b1d9141b67308e4c996f12043ec8cb70fe201dc23e8e0d0ff60b547588f8ea2bf457c6708fa6a10b05a48424eb38fce3acc8684cb7996e1fcc8368eb1099e34bc3ef4ffd99163f926dfcdbf195e3e1a759c1c11b7d32de3ef8cb720da03ec6974cb78fbe41b43fd82cf01f632dc3fc8ec51d66383423e8f8f09021f647fe8e0122ea1f848a4885f090e11e40d4900120ce489419c8faf1f2a3ba43f785750ada1da47ba8c8b1c8a3b8c3fe8d991a4e45a2771cee307ba3442800c7fb20da0b3c80081a921b603ec65b87f91d8a12043ec8e0d08fa3e3c038885f211638747838397238609bc3f2823f1eda32d48cc4e1da0da1fec80082cf01f645d43f08eb3196e1fe476281a92116387486d84810fb2322c1a98d991fd63db48cc4d99a0da1fec16780fb196e1fe47628eb31c1a11f47c784810fb23ff442f87e523861ddc2ba856d0ed23dd46cc85df1a16415270ec7f91c1a11f47c784810fb23ff442f8ee30fca177c70e91c30eee47142b687691fee37ba845c7fb20da0b3c80081a921b603ec65b87f91d8a3acc706847d1f1e12043ec8ffd1c0245d43f0914910be121c23c87fd211645847718c8b06a63d943f38d111c8a48742ba8d9f1d3934463f287e70ab217cc68884b5213639f48d78f751dd2146c90091849ecb1ff407d82cf07ba3ba47b291c51ecd3d963fe81a922923e3c10780bb1d2237241b98f65232e014481d4cb78fbe40043fd906d1d42383423e82cf01f63e3c24087d9229206a411f8cb71dd6436c7c08dc904de0e6466a84cf1cad3ace3ef885f0ff641b48ba87e11d663a843fc87cb0ffa0b3c07d8ec50faa419c2fc86071c1a11f47c784810fb23ff4243847903520ce43f7916720463c1c781915d204a366a811c7f90ff641b48ba87e122ce06a43fe82cf01f63b14706847d1f1e38048a4885f090e11e46458e450aea408a759c7df1d661fe43e587fd0faa41b42fc86071c1a11f43fd82cf01f63e3c24087d91ffa40040d4913319da458607d82cf1fca0e74206823e99db400483681a90ff60b3c3fe90e901f61fe476284810fb2383423e8f8f00e238048ba87e11922217c243847919160d4c7228ee71eee15a42ba8ced0fde09dc02c8fbd22c23d12676c4ed06a606a43fe90e90ff245246769023a2ba3a8c81190251dc61f92811c7fd041e0f747198e911dd23fbc1c08ce1228933b67bb81a90f221c3c676918721ba1f9c8cb820f00a2408c81d4eb38fbe40043fd906d1dd6383423e82cf01f63e3c24087d9229206a482190db196e44cc6e48f80a26709bc84583990ffa33543e78e569dd70e8c1a98f94a0db1fa483684cf0fe541b63ef885f0fd241b475087f91dd61fec16783390fde1aac9128dcb1dd13bae77587fd20da1fa43e58ea10ff13bae3fd82cf1dd644cc3ef885f0fd241b475087f90ff60ce43f786ab244a372c7744eeb8ff61fa424087d91c1a))) (q (q (ReplayFast.packedGroup 6 0x3d5487c8c81168e472c3f987fd1e7a2de43f88bed12a61f6c8918e6f23f640347c290731bae28048198f5e997b43dc65e8f9ea15f401c85750b58fe609cc03b90b4a29f3fbc8a4d149102a453a891cbed0fe61ff468f8f3d22453d463f3901f19ba3d427d2c0fb1f4a083c11f4f51a17e2b147a887e71a6647d48908e5d1bf639945488f5721f6378c6f391cf1cc2280451090f1151a3d5487c8c811ed2417a8f3cc8f15223d5c87d8dfb143e43c45468f5521f237b485f8f511bc632045a391cb1cc2280450d8f431512446c88a91fb168643d45ae91e721aa44348598f32a29f453c8a182c5240944e69029138a48b49143fc4cd19f7245146688cbb0ffd3ede7ee820f1bd541e63f990f709d61f642768e0100ea36c477391c71b3e3d2a8c8d1910ff136c687b84eb0fb201dc3f880751c023b9c3f980ff0ff236c483c8e9d0e163edc6d2876699ff3fbc87b8cff1f66380440a8d451c893ece7d9914f1e32377416682c51b4248143ec4db18fe636c46ac9144a1df078c87751838ab2460a87bc7e321ee1fcc7e587f91ac21fa407d915b1ea6431404e87fb1caa3c6c167838d1d05431686287e11f2a37943f18d610fd23d4c74391371e6a3ddc87b87f301f6386c854915b1daa1fec72a8fbb03e61f9c8d48e011f1e3cdc2e68f1e9f2b3d4c87b87f319163e526f2d0f70fe60b3c3fd50c59ac21fa487b87f301f643127a9cfcb0ff21f8c1d387fa9f2747d472d89eb14023e4c7a18a891ea637e488c911523f6445c8868eb91bf628848788a8d1eaa43e46408b431bca2d645b78e0b15223d5c87d8de7217e3d4487e8b4723962d6c88f901f1ba936863f884631b4135866b08ed30fb535867e587f90fc60e9c3fd51238fde3da488f8b4d168643d45ab912316e635827d3c7f91f4e1fca7b8ce571f720e1c7b84fa7855a3e9c67b8fb89cab43dc72a87f29f973ac47e587fb1de61f6a7e5cfcb0fbd37566ea8f2f1cea393a7e5cfcb241a3b4c3ed520d9f963ac4906508f8ffa0f7410f905aa41b1f8c90681cb0ff60ebc8e2811f0fb2044c09081171eee423c87b87f3059e468486788750f961f4c3fe8f2521d2435c6ef83291f5a3c0c76a85f1242a408489a8399073a1fbc3f88ea51916184485c91a722da3a646de8dc51aee35247e28d4b1aca35ca7d6c7fd0ba6171c3f38cff077a0b847d64f038fa639146458f031e121f9c1398f150e761fc2867c7e30ff6423c90681cb023e1f648d083a7075e47140898121022e3ddc87b87f3059e1f6c2d890cf1b3e3b6c7518ead1daa154c43591ed24663dac3fe8c8b07ee3c948d38cd320420b8416e87ef0e2639a481451ed8fb616c491287fb21ee1fcc8478ead0aa63b5489a87f110d647143f183a71db63a8c6cf90cf241a47b43f78dcb1ff947b63f287e3038a072c1d7812121ee1fcc1678e3d23da0d347f58f8723fa36127fec7e3022e1fec0e5811f0fb246847bb90f70fe60b3c7fe91a7038a0ebc8e284491efa1c4c3088e6908f643748a8903d1a9a38646d88dc4a42b154c4358ed5238a1ff47929021073a48543f78c8b20b639a410f87e69d5b47143f187fb074e1f6c2d88edb1d46367c847920d0396047c3ec91a1038a0ebc0898121022e3ddc87b87f3059e3ab491987fd22aa174c2e391490fce3fbc1ee82e11e4a45ca8aace4522aa365c7a590dd0fce42041ee8e2f1fba4242756d1c50fc61fec1d387db0b623b6c7518d9f211e48340e5811f0fb246840e283af0242045c7bb90f70fe60b3c75685d30b8e3e3c8a48c910fce02ec7f78e19193e09bc7a64ead8fca39148aa8d971e961f9c7568ee120ea389a906d0f70fe648343f480fb233948369068ed30fb548367e58eb1238a1f8c3fd83a7241a409c3fe87cb1db63a8c91987e51fe23bec0e383af075a423c7068f91200a06a476a8f21033606ac3f287e30fb643dc3f982cf1b96131c6788cbb1fca0d341c68feb1c3242d47c38f49218240f46498c831af940163f180a10fb21f6c84790f70fe61fec167913523321fc47f590051bc20d346a383969f2347143f187fb074e48347c887ef204e1ff491987e50fb60eb46e590cb194a43dc3f982cf069a3f92865d0f70fe60b3c1c88fe49e43171c7904e0d8fc61fec81387fd24661f949068efb0fb63fc405087d9075a423c87b87f3059e395c6e582730fe240146a38de11fd646641c68fe4a04f3f2c75887e321ee1fcc77d902701421f643ed809d1c1a1fec1d783ad211e0b3c8658e570fde3a9422484c5099a372c77f8d1b0fe2419c8028ffd0c22351c75390b9227e37846948db51b7a35547ef8fe5205a0e348d291990bda41f48d64efb9d6246743f187fb075e43dc3f982cf0fb63bec3f78e3d04ee38642638cfc9df743dc3fd87e30fe60b3c847920d074e0eb48e28efb0ffa1f2c9198ec7231e1f94389903f1c6e1f9c89b8ffb0b8e3d2c81c91af1f761ea479b902d1fca40647008c8b069a350c76a90709df743dc3fd87e30fe60b3c1d783ad1c6e3bec3e590e91e7e3c0c0dd8e131ff2370c72b8fad06520e3468b4f3f8ff643dc3f982cf0fb638dc79f8caf098e452279fc7e721ee1fcc3fd87e3075a0ebc90687db059e423c77d87cb21d2171c79f87e50baa0e9c8e290ed1c6e44dc7fc8e5722ba419c38987911d16461c7f2838d2331457687b87fb0fc61fcc167920d0fb6) (ReplayFast.packedGroup 6 0x38ba714c7e50fbe3fac75083b51c1e38a41c684131cad347e6e587da99a71fcc3fd8d1921ee3c1427689f9059e2fb43ed85ab196e254c62d87fd1e7a334c6248d1f214641ac78091d506ae0d4c1aa8a2b0fe22de48378ee9238a34c48c18a7f23161f9c5628d33203e448472e8e3315fa322c3fc8eb1098e180c767897d1db6479c2c98a989c67428c87b87db0b563c143f987fb059e41bc77491c5196e34c48c5855f23061f9c3fe8f0119a61fe407d820f1c663e7c868902f19c21fbc8a283811d76182483d4c8ba1ee1fec3ed8cb70b56428c3f98d19059e41bc7749183158a1ff47808357145627e41a98d3114fe3c1427687e7203e254c83591d51a66448472e91c523160d545bc87f118b6334c6248d1f1e7a2fb457e8c8b1532479c263897c991743dc2af87fb196e16ac3f982cf1dd2460c3f387fd1e020d5c645821f210a38cc8688ee71d62131c67591baa0df1fec6e587daa1471ff43ef87f30fca428c57e80fb042a410a851d0f70ff61fcc68c82cf21463ba46988a7f238a3f941aa8f0520de14ac5158ed515361f946698c490ff21ff427587d91eee1f7c3ed85ab1d62131c26286031d9e3a5482d8edb244a0b8416e821f1d4646549028e9100ae014464883811f79428e3fd8dcb0fb541be87b87fb0fe63464167906f1dd234c453f87db0b563c1465b91c523163f941aa8b790fe21f943fe90e90fbe34347f58c8b205a28ac8fa8d7518b6428c6698c4921ca347c3fc84eb0fb213b44fc8eb1098e3b3c74a897d05c20b7472d920513d63f645008e011dce42143f38f4b20c6367c3048afca0c72a6c4fc87df0fca35d48ac8e6515223d5c51090f1151a3d5487f87f31e7a43dc27587d91eee2fb46f3906300b23d22842c7fd0b764214847506f8ff6372c3ed4cd38ff634643ed87f30ffa334c3f28f0106ae28ac8358a99059e48248748f3d21ee3c1427587d909da27e43ef8bed0b5632dc4a98c5b20de3ba469883a5230629fc3f38fa515fa3ac426391f112fa1fbc5a68f511a3e312c1e58d63229d41be3ed8dcb0ff5334e3f987fb059e482478290f70fb63a843fe90e909d61f647bb87df076a383c7f5819b1e22014475884c71b963ba466983a520de325a904c7fb06a6482268cd0f70ff61fcc16787db1a321f3407f911f0ff23f743f28dcb1eba3ba43f791c504ee3dcc8e391449fbb447c3fc8f0521ee1f6c2d587f31a321f3407f84eb0fb23ddc3ef87fb059e3f746868ee9238a3b5c92287ef1d3a016413b8de1228a3fac8e392251e193f763ed8dcb0ff5447e782855321ee173c3ed85ab0fe603fc88f87fb059e32dc7ee8dcb098e3f947748fe7074a460c3f3838f23e2386467f4fdd8fe63ddc3ef87fb059e1f947ee8fe51a1a0cd41c8834d1aa53f763ed8dcb0ff5346688f90f71e0a154c2e787fb0fe60b3c3ed85ab196e1ff468c87d30ff23f747808c8b1d0a3ba41d291830fce3ac42638f7123e20b8467fccff0fdd3a163ed8dcb0ff53f7662d90a31a321f4c62590e50ff21fcc3fe911f145643dc78284eb13f21f7c3fd82cf0fb61f9454d83b51fba3ba47428d31074a087c10a8a7f15fa3ac4263920305ba334a901c7f30ff21ff44be87d9059e480c04d91e916f23be27eecdcb0fb534663fe911f1e0a154c87b84eb0fb213b42e78f770fbe1fec3f982cf0fb616ac65b80ff1a323f746e58ee91fce471469891831dae46448c587e70fde157c7db8e3d00b2424417082dd21ba481480b8ee69fbb3c142a990f70b9e1f6c2d587f301fe1fec16787e51fba32f47748fe7238a3b5c3f78e3d05c20b7483c50179c02405c7c75079a1ee13ac3ec9205238a154c3fd87f3059e16ac7ec90791b6233847594cbd8fb6372c3fd4d198ffa154c87b85cf0ff61fcc16785ab196e34646e58ee9238a34c41d2918323161f9c7db8cbc9a33154c87b85cf0fe61ff43fd82cf0fca3f746e58e858ffa1f941da87fb1fca3ba47488e851a323e827eecfdd042a37aa88fc7db0fe61fec6e5902c9e0b1fec3f987db0fc2372c8164f018ff60b3c87b85ab196e3c0478287e72307471469885c5230548263fd83a31e0944664a987db2236446454d8df920d648247a05063958642fc3f39063191e2a4488790fd21f232045a391cb0fde3da488f8b4d09da41cc8e991fb21aa2d0c74e8b57200e41028fac9530fb647d476f91d5237e3702727cf2d1c9e3da45a18b5716e6447c80190af1df932566f88c951ef22fc486a91111d3a2fbc803900b23b247dc6814ef98ff21ff41da87f31df22d3456190bf0fce418c6478a91221e43f46ba9159143e43c4546910521f6379c8e787ef1eaa43e46408f69223e3cf45f689530fb60cd48508fa722be3dc476f8ff91bfe0b7472d922b1a6a27ac7788f2f140241cc8fd8b431d722d5c79191f716e62dbc681911d2216322282dc7fd0fe61fec1678e9505ba1f7c6ba897d0aa2153c5bc87f113f2316c82d8411204239ba74ace951e39416e62d8d1f15861f9c8318c8f15223d5c87d8de7217e443c87e89f90fbe35d48ac8a1f21e22a347aa90f919022d1c8e587f30ffa3cf44be87d90ff60b3c5f6905b1c6640ac8eb8e5b13d6280483991fb224643d402c8e3d04ee0ce4674919505ba0b9c17590351b8e066c0d591389cdf347c56187e720c6323c5488f5721f6379c85f910f21fa456450f90f1151a)) (q (ReplayFast.packedGroup 5 0x3ba48e28d3123060e9485e8a7f0fce2b146998c8e9ac71fcc1678d6308264342647ca99191e27e48ac8a1f21e22a4c7ab90fb1bce2a347aa90f919022d1c4a987db20d647548908e5d13d6280450d8f431512446c88a91fb16862d7475085df09c613b479684eb1eee2fb43f985ab1d62131c26291f112fa1fbc5a6906d217e2d5c7a090e516e637e48b18e51223a445c62e8f3d221a42ac6f88f7921aa3bdc6748e9d1f9e12343c191929fcb1fec6e587daa3eb334c6ba87f30ff643dc78284eb0fb23ddc3ef82cf0fb616ac65b91f51fca3434774834d238a460c3f38e6501f606a47d387cb1d8a38847b984c7079644c47dc91452086466402b8051197609bc6678cd11b9242627d3c7f31cca03ec87b87fb0fb632dc2d58d75059e47d477491830fce3c1427587d90ff23a841d28fa71fde131c8a44e65a1ee1fec3ed8cb70b5635d43f98d19059e47d47749183158a40b451589f90fbe3f941a68d0d19ba45647328d3114fe2a4478284ed0fce407c50f90f1151a441487d895320d6475469991211cba27ac5008a1b1e862a2488390f91bda47148c5835516f21fc42718cd31e5a30ac27585cf17da316c57e8eed1d6232043fc8c4b098e3a848f883a512fa1fbc5a6906d22323da47a091151bf247ec5a18b5716e644747f58a99222e443475c8b6f221642fc87291631ca2317479e8c95215542fe8ac8e651522407c50f90f1151a441487d91d5224239744f58a0114363d0c544910721f237b46408f6916862d5c5b9911d217e443c6f18b472396393c7c9922b1fe93fae87b855f0fb632dc7f5859121de3c447e69210a3eb1fec6e587da9aeb1f947828d7521ee1fec3f982cf0fb6334c8fa8ee90b563f941a68d0d1daa13ac3ec8f771d62131c7078ecf1fe2354a8fac7db1b961fea6bac7e519a61fcc3fd8f770fbe0b3c87b87db0b5635d407d81a923ea3f946868ee9069a3fac8e2919920ce3a843fc8ecf1d8d47d66e587fa9aeb27e43ef87e51aea45648fa8a9b19a61fcc3fd8d19185643dc78284eb0fb2138c27685cf059e2fb43ed85ab196e316c57e8eb121d239442638dcb12fa42d48168fe51a1a3ba472d87f116f228ac1a68feb238a34c44f58e6514fe462c5008e4b152228847ab90f122062a3487e8f5521fe379c70787cb1d9e38bc79087e7158a407c87c8a1b19023d0c5a38a892396446c88a91fb20ee312476d8d9f21ca1ee45f09002a0ef0f1c83b4e0f8fca1fec1a687df1fd61fcc16787f91d420e947078fa7071a452472b91451a0233e41e28dbea1d31fec3ed85ab21d2347c7f28d0d1dd24714698918b0fe6173c2d58e290ff21f2c7678edb0f76) (ReplayFast.packedGroup 3 0x10f70fbe3ac48ce50f78fb6131c3ee90f70fbe3ac469750f78fb6133c87b87fb0fb632dc2d591f5205a173c8e287f3059e372c77451c5a38a34c48a5502d8ff61f6c3f087f31b9640b28fad1f50c0a3c148fa85270a52334c6ba85df0fe61fec87b84eb0fb2138c2e782cf0fb616ac65b8ed50f961ddc7f18fdb1b963b3c85a8ee90fe247146989183217a462c7b9855f079647c41d28fb922ca1fbc6b18cf31b6636e48238fe89dab2bf478291f50a36284c2958a2b0aa2153c76a87db1aea334c3f987fb1a3230ac87b85cf1eee1f7c16785ab196e316c3fc8c4b1d42482486d91351aa633743f88b791fca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x1000000000000000000001020000000100020000000000001100000001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000000000000000001020000000100020000000000001100000001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x1000000000000000000001020000000100020000000000001100000001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 56, 60, 113, 128, 161, 168, 252] 0x1000000000000000000001020000000100020000000000001100000001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 80 ≠ false
    have hv : Q7.OrbitH7.ext p d 80 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 15) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 84 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 61 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
