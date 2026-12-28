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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x151872)) (leaf 0x1fe3045f8b7)) (.fork (leaf 0xf21c434829) (leaf 0xc3d8023c))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x17626c4981b) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ce39471863)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xe218428811) (leaf 0x19a31446885)) (.fork (leaf 0x17a2b4558a5) (leaf 0x1306594b0))))) (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x16a2a452885) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1922a444885) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x11b806)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x14d69328a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(pinD h 56 0 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(inc h 5 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(pinD h 2 0 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x18c7112ae)) (leaf 0x19a32462845)) (.fork (leaf 0x1de1c43786b) (leaf 0xcbd90240))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x5602c)) (.fork (leaf 0x1c629c528a3) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xf21842c857) (leaf 0xb0559232)) (.fork (leaf 0x1822c454831) (leaf 0x13ee764ea))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1f23644c859)) (.fork (leaf 0xfe1dc33837) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x13a2540e815)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x16a2744c895) (leaf 0x12e82c))) (.fork (.fork (leaf 0xc21742c851) (leaf 0xbcd722e2)) (.fork (leaf 0x17e2ec598ab) (leaf 0x14b866))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(inc h 62 7 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(inc h 0 1 (by decide))⟩,⟨(up h 88 [84, 96, 24] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 108 [124, 76, 44] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 40] (by decide)),(prev h 3 5 (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a03402803) (leaf 0x1548f8)) (leaf 0x2023045e8a1)) (.fork (leaf 0xfa1c436865) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1822844f899) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ca38c628a5)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1f23a45c8a9)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ae34c63897)) (.fork (leaf 0x1ea1f43a835) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x11e21c07807)) (.fork (leaf 0x1ce2dc53827) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x15a2344280d) (leaf 0xf4de23c2))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0xba56d2d8)) (.fork (leaf 0x1f23045c8b5) (leaf 0x1546a1540))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 66] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [84, 92, 116, 124] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(prev h 19 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(prev h 2 7 (by decide))⟩,⟨(up h 92 [90, 96, 124] (by decide)),(prev h 46 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x2bd)) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0xe21bc36851) (leaf 0x122814))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x70060)) (.fork (leaf 0x16a2a4528a3) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x1f23c4748a9)) (.fork (leaf 0x3105209411822042882) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x11a884)) (.fork (leaf 0x1762dc59833) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x10e1dd)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x1762b45582b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xe21041882d) (leaf 0x1101f7)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc057923a)) (.fork (leaf 0x1822f45d8ad) (leaf 0x1696cb29a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(start h 6 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(filled h 47 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 98] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(pinD h 1 1 (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 56] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 4 5 (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x17aeee2a4)) (leaf 0x1822fc588a1)) (.fork (leaf 0xf61b435863) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x13a26c4a88d) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1da3a4728e3)) (.fork (leaf 0xfa1ec3a86d) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x1822e450899)) (.fork (leaf 0x17a2b45588d) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1ea3746a8d3)) (.fork (leaf 0xfa1e43a835) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x10a20c02803)) (.fork (leaf 0x16a2b452825) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1da3345686d)) (.fork (leaf 0x15a27446885) (leaf 0xf15db3b4))) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0xb85692d0)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x150e9a28c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(inc h 57 7 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(prev h 18 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(prev h 2 3 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x2b5)) (leaf 0x1ae32463887)) (.fork (leaf 0x1de1fc3886f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x43)) (.fork (leaf 0x1c629c51883) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x1f23a4728c9)) (.fork (leaf 0x110a1f) (leaf 0x129822))) (.fork (.fork (leaf 0xf21842c849) (leaf 0xb255d2b8)) (.fork (leaf 0x16e2d459833) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xce12423807) (leaf 0x620b414825)) (.fork (leaf 0x1762b4558a3) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f23dc5b877)) (.fork (leaf 0x13225442815) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x11d88a)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x14c8e8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(start h 2 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(conC h 7 (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(cycle h [18, 20, 22, 24] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(pinD h 4 1 (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1857032aa)) (leaf 0x400608be1782e058040)) (.fork (leaf 0xfa1b42682d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x2023e4708c1)) (.fork (leaf 0x1c230450899) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x1ee39c718c7)) (.fork (leaf 0xfe1ec3783f) (leaf 0x128820))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x2023e4788e9)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x1c23644c859)) (.fork (leaf 0xf21dc33837) (leaf 0x124818))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x15e23c1780f)) (.fork (leaf 0x1d22a452829) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1a625c49883) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0xbbd70238)) (.fork (leaf 0x1f23045c8a9) (leaf 0x15b6af55c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(inc h 60 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 84 [82, 116, 20] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(inc h 3 3 (by decide))⟩,⟨(up h 92 [96, 84, 124] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ba3346288d)) (.fork (leaf 0xe21a428831) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x7e07c)) (.fork (leaf 0x16a2b4548a5) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1da3ac718ab)) (.fork (leaf 0x19226444887) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0xb55632c4)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1fe37c6785f)) (.fork (leaf 0xfa1ec3583b) (leaf 0x12681c))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1b634c2d853)) (.fork (leaf 0x1d62ec5588b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1621c418829) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x1422644a889) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x11e88c)) (.fork (leaf 0x1822f45689d) (leaf 0x14f8ee))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 56 [52, 40, 24] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(filled h 61 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(prev h 1 4 (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 111 [103, 127, 47] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [20, 56, 88] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 5 1 (by decide))⟩,⟨(up h 94 [96, 86, 78] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x152874)) (leaf 0x1fe3045f83f)) (.fork (leaf 0xe21a424829) (leaf 0xc458123c))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1422744d895) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1ce38c51863)) (.fork (leaf 0x104a07) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x1da3345688d)) (.fork (leaf 0x1da2b4558a5) (leaf 0x13165b4b4))))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1e2344668c9)) (.fork (leaf 0xfa1e43a865) (leaf 0x123816))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x16a2a452825) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e23b4668ad)) (.fork (leaf 0x15226444809) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0xb7d68236)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x1468dc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(pinD h 57 0 (by decide))⟩,(up h 95 [96, 127, 31] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(inc h 5 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(inc h 2 2 (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x18ff182b0)) (leaf 0x1ca33462885)) (.fork (leaf 0xe21bc3384f) (leaf 0x121892))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x5b036)) (.fork (leaf 0x1c62cc528a3) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1d239c648a9)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xb155b2b4)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1f21e43a869) (leaf 0x12581a))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x1422741081d)) (.fork (leaf 0x15e2b4558a3) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16a2644a885) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0xbdd742e6)) (.fork (leaf 0x1762cc5589b) (leaf 0x1626bd296))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 63 7 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(prev h 3 7 (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x15587a)) (leaf 0x202304588a1)) (.fork (leaf 0xfa1c43682d) (leaf 0x120810))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x1822844e821) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1ee3a4738e3)) (.fork (leaf 0xfe1ec3b85f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1e43b837) (leaf 0xd65a5246))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x12223c0880f)) (.fork (leaf 0x1d22c4548a5) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x15a2744680d) (leaf 0xf5de43c6))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x11c888)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1576a7290))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 54 [56, 62, 22] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 84 [82, 88, 116] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 19 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(pinD h 3 1 (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x63e)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe21b428831) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xf3)) (.fork (leaf 0x15a29451885) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f23a464869)) (.fork (leaf 0x14e23c43883) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xb45612c0)) (.fork (leaf 0x10f1b3) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fe37c6d85f)) (.fork (leaf 0xfe1f43d83b) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1d62ec578ab) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x2023e47a879)) (.fork (leaf 0x1422644b895) (leaf 0x1005f925e))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xc157b2f4)) (.fork (leaf 0x1822f45a8ad) (leaf 0x16ced229c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(finish h)⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 56 [54, 40, 24] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 1 2 (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 124 [122, 128, 60] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 4 7 (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x1538f6)) (leaf 0x1822f45c8a1)) (.fork (leaf 0xf61ac3182b) (leaf 0xc6d8630a))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1ba2844e88d) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x12789e))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1622b4548a5)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1be35c69897)) (.fork (leaf 0xfa1d432835) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x3a05406805)) (.fork (leaf 0x15a29442825) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x13a2344280d) (leaf 0xf25dd3b8))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0xb956b2d4)) (.fork (leaf 0x1f22e45b899) (leaf 0x1478de))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 96 [94, 92, 80] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(prev h 18 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(prev h 2 5 (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x2b9)) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0x10716f) (leaf 0xced96242))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x64048)) (.fork (leaf 0x1c62ac51883) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1d2394648a9)) (.fork (leaf 0x3105209411021441004) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1b21e430859) (leaf 0xb355f2bc)) (.fork (leaf 0x1762d459893) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xe21b41882d)) (.fork (leaf 0x1762b45588b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x13225c49817) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xbf57723a)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x14d86a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(start h 4 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 108] (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 4 3 (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x188f0a2ac)) (leaf 0x1ca334648c5)) (.fork (leaf 0xfe1c43786b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x4c018)) (.fork (leaf 0x3403805089e13826048020) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1ce38c638a7)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x119802)) (.fork (leaf 0x1e2304588ad) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1f236464859)) (.fork (leaf 0x1ee1e43b837) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x3a06c0a813)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x13225449885) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0xbc571238)) (.fork (leaf 0x1f22e454899) (leaf 0x14a8e4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(inc h 61 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(filled h 11 (by decide))⟩,⟨(low h 80 [79, 78, 76, 72, 112, 16] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(inc h 3 4 (by decide))⟩,⟨(up h 92 [84, 76, 124] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x620440780d) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0xd259d244))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f63ac718ab)) (.fork (leaf 0x19226444885) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0xb65652c8)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3bc3806f8da1ac3384f05e)) (.fork (leaf 0x1f61f43d83b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xe218428849) (leaf 0x1ce38c33863)) (.fork (leaf 0x1622b45588d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1b22844c889) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xe21a432829) (leaf 0xc2d7e23c)) (.fork (leaf 0x1fe3045f8bb) (leaf 0x1508f0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨(up h 8 [7, 6, 24] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(prev h 1 6 (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 111 [112, 109, 107, 103, 79, 47] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 5 3 (by decide))⟩,⟨(up h 95 [96, 93, 127] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1776e72a2)) (leaf 0x1822fc5b83f)) (.fork (leaf 0x1d21e438869) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1d639c71863)) (.fork (leaf 0x10317b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0x16a2944a885)) (.fork (leaf 0x15a2ac5288d) (leaf 0x130e5a4b2))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x19e32c6388f)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1922a44c889) (leaf 0x12b826))) (.fork (.fork (leaf 0x1ba1f43085d) (leaf 0x11b886)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14685c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(inc h 56 7 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 110] (by decide)),(pinD h 2 1 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x158880)) (leaf 0x1aa33462885)) (.fork (leaf 0xfe1c437867) (leaf 0x121812))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x5a034)) (.fork (leaf 0x1c62ac528a3) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1e230458831) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x13a26c0e81b)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fe3e47b877)) (.fork (leaf 0x13a2644a815) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xc216428821) (leaf 0xbd5732e4)) (.fork (leaf 0x17e2ec5583b) (leaf 0x14b8e6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(pinD h 63 0 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 88 [96, 120, 24] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 16] (by decide)),(prev h 3 6 (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x181efc2a8)) (leaf 0x1822f450841)) (.fork (leaf 0xfa1c43684d) (leaf 0xc8589310))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x1822844e899) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1f23d45c8b5)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x1ee35c69897)) (.fork (leaf 0xfe1e43b867) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x11e22c0780b)) (.fork (leaf 0x1d22a4538a5) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1e23bc74871)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf55e33c4))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x11c808)) (.fork (leaf 0x1722d454899) (leaf 0x1488e0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(inc h 59 7 (by decide))⟩,(up h 96 [94, 80, 32] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [90, 92, 122, 124] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 120 [119, 116, 56] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 19 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 3 0 (by decide))⟩,⟨(up h 92 [90, 84, 76] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x2bf)) (leaf 0x360680c918c31044048)) (.fork (leaf 0xe21b434851) (leaf 0x122894))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x73)) (.fork (leaf 0x15229451885) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1f23a4648a9)) (.fork (leaf 0x12e23c44887) (leaf 0xeadce252))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xb4561234)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x10f1dd)) (.fork (leaf 0xfe1f43d86b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xc214427849) (leaf 0xc216428849)) (.fork (leaf 0x1d62b45582b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23dc7a879)) (.fork (leaf 0x110197) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xf21c434867) (leaf 0xc0d7a2f2)) (.fork (leaf 0x1822f45d89d) (leaf 0x14e86c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(start h 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 56 [54, 52, 40] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 1 2 (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(bitC h 45 1 1 (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(prev h 4 6 (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x153876)) (leaf 0x2023045f8a1)) (.fork (leaf 0xf61bc35863) (leaf 0xc6585308))) (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1422744a88d) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1d2394718a5)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x12781e))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1822f45089d)) (.fork (leaf 0x1622b44682d) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1ea1f43c875) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x11221404805)) (.fork (leaf 0x1ca2b452885) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x19a27446885) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0xb8d6a2d2)) (.fork (leaf 0x1f23045c8b7) (leaf 0x14785e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(pinD h 58 0 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 9] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [78, 80, 94, 96] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(prev h 2 4 (by decide))⟩,⟨(up h 92 [91, 96, 124] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x2b7)) (leaf 0x19231c43847)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xce595242))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xc3)) (.fork (leaf 0x1c62cc558a3) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3105209411822042804) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0xb2d5e2ba)) (.fork (leaf 0x1762d4598a3) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1ba3546689d)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe21a418829)) (.fork (leaf 0x15a2ac5182b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xe21041882f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xbed7623a)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x165ec4298))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(start h 3 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 56] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 4 2 (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x1568fc)) (leaf 0x1aa334648c5)) (.fork (leaf 0x1da1f43684d) (leaf 0xca58d240))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x42004)) (.fork (leaf 0x1822844c821) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee39c718a7)) (.fork (leaf 0xfe1ec2f83f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x2023fc7c8f7)) (.fork (leaf 0x1822c4568a9) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1f236464899)) (.fork (leaf 0x1ee1e43b867) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x19e23c2780f)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1f23d45a875)) (.fork (leaf 0x1a62cc49883) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0xbbd702de)) (.fork (leaf 0x1f23045c899) (leaf 0x14a864))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 54 [62, 38, 118] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 59 [60, 51, 123] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(prev h 3 3 (by decide))⟩,⟨(up h 92 [96, 76, 124] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x7f07e)) (.fork (leaf 0x15a2a452885) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1de3ac718ab)) (.fork (leaf 0x15226444885) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0xb5d642c6)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x12689c))) (.fork (.fork (leaf 0xe21842884d) (leaf 0x1ca38c32863)) (.fork (leaf 0x1d62ec5582b) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xe210418811) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b22844c895) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xf21c434865) (leaf 0xc257d23c)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x1706d929e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(prev h 1 5 (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [32, 8, 56] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(inc h 5 2 (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1528f4)) (leaf 0x1822fc5e8a1)) (.fork (leaf 0x1d21c434849) (leaf 0xc4581300))) (.fork (.fork (leaf 0x760d419813) (leaf 0x110a1f)) (.fork (leaf 0x1422744d88d) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x1d638c51863)) (.fork (leaf 0x10817b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x1722dc4c897)) (.fork (leaf 0x15a2ac5282d) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1ba354698c5)) (.fork (leaf 0xfa1e43a855) (leaf 0x123896))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x15229442825) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x1da394668ad)) (.fork (leaf 0x1962ac4788b) (leaf 0xf0dda3b2))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xb8569236)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x15069928c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(pinD h 57 1 (by decide))⟩,(up h 96 [95, 94, 80] (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 82 [84, 66, 18] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(prev h 18 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 2 3 (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x2b3)) (leaf 0x19e32463847)) (.fork (leaf 0x1de1c437867) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x5d03a)) (.fork (leaf 0x1c62ac538a3) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x1f23c4748e5)) (.fork (leaf 0x10ea1b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xf21842c855) (leaf 0xb1d5c2b6)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1f21e43a859) (leaf 0x12589a))) (.fork (.fork (leaf 0x18a15422805) (leaf 0x1c628c31823)) (.fork (leaf 0x1762bc568ab) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1aa2644a885) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x11d80a)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x14c868))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(start h 1 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(conC h 6 (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 2, 98] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(pinD h 4 0 (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x1558fa)) (leaf 0x20230450841)) (.fork (leaf 0x1da1f43886d) (leaf 0x120890))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x2023e4788c1)) (.fork (leaf 0x1822844c891) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ee3bc738e3)) (.fork (leaf 0xfe1ec3785f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1a2334648c5)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1f23846c899)) (.fork (leaf 0x1ee1fc3c877) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1622a452829) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x19e2444780f) (leaf 0x12d82a))) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0xbb56f238)) (.fork (leaf 0x1f22e45a899) (leaf 0x157ea8290))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩,⟨(up h 54 [56, 62, 118] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 80 [76, 72, 96] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 84 [82, 88, 20] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 71 [72, 103, 7] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(inc h 3 2 (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x1da344668c5)) (.fork (leaf 0x1e21c436851) (leaf 0xd159b244))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x7c078)) (.fork (leaf 0x16a29451885) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f23a454869)) (.fork (leaf 0x3185309611021c41006) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xb4d622c2)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xe21842884f) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1762ac5182b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x13225c4a889) (leaf 0x130830))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x11e80c)) (.fork (leaf 0x1822f45a89d) (leaf 0x14f86e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 56 [54, 40, 120] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(low h 67 [68, 65, 75, 83, 99, 3] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 1 3 (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 5 0 (by decide))⟩,⟨(up h 94 [96, 90, 78] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x17e6f52a6)) (leaf 0x1822f4588a1)) (.fork (leaf 0xfa1c43686b) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1be2844f88f) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x1da394718a5)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xea15429815) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1ee35c698c7)) (.fork (leaf 0xfa1d42a835) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x5a09406805)) (.fork (leaf 0x16e2a453827) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x19a2b446885) (leaf 0xf45e13c0))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0xb9d6c2d6)) (.fork (leaf 0x1822e45a8a9) (leaf 0x153ea028e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(inc h 58 7 (by decide))⟩,(up h 96 [94, 88, 80] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(prev h 19 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(prev h 2 6 (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x2bb)) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0x108a0f) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x6604c)) (.fork (leaf 0x15a2a4528a3) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1f23c4748c9)) (.fork (leaf 0x2904a08c11021441004) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x11a804)) (.fork (leaf 0x1762d459833) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x16a2cc1a833)) (.fork (leaf 0x1d62ec568ab) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x3ec3e07b8f21cc3585b076)) (.fork (leaf 0x1ae2644b887) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xde19c31827) (leaf 0xbfd7823a)) (.fork (leaf 0x1822f45d8b5) (leaf 0x14d8ea))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(start h 5 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [25, 26, 89, 90] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 123 [124, 121, 115, 107, 91, 59] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 4 4 (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x15787e)) (leaf 0x19a32462885)) (.fork (leaf 0xe21bc3584f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x4e01c)) (.fork (leaf 0x1101a1) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x119882)) (.fork (leaf 0x1e2304588a9) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x1b23244c859)) (.fork (leaf 0xfe1dc33857) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x10413f) (leaf 0x1a624c29813)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x16a2644a893) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0xc217c2c851) (leaf 0xbc5712e0)) (.fork (leaf 0x17e2f45d8ab) (leaf 0x15eeb6294))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(filled h 13 (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 0 1 (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(up h 108 [100, 76, 44] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 40] (by decide)),(prev h 3 4 (by decide))⟩,⟨(up h 93 [94, 95, 85] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x670ae13c24045086)) (.fork (leaf 0x15a2a452825) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x1d638c658ab)) (.fork (leaf 0x13222442809) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xb6d662ca)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x10d1df)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xc214424811) (leaf 0x1d638c35863)) (.fork (leaf 0x1622b45582d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xf21c434849) (leaf 0xc357f2fc)) (.fork (leaf 0x1822fc5d83f) (leaf 0x173ee02a0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 1 7 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(prev h 5 4 (by decide))⟩,⟨(up h 95 [96, 93, 31] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x13ea4b5c4db04a2148a4b4c825106923de47b879692cf23dc3ca496591ee1e4a47ac8f50de9258e47a86f292c323d4378495f91ea1bba492c9250d8120e641c86b292bb20e4358495b90721aba4acc8390d5923ce479869492af23cc349495591e61a424a9c8f30d1d248e491868492a3248c341491f923e19ba4a7c91f0cd9246e48d864c929b246c325492b925618d241ec83d0c4d23c64788618922f245c3054921924217ea477c8ef0bd5224644885c49227244c2da494b922616ca4a4c8270b41251e29a84ee928b14d41d949438a660a024a0c53b0446097c151493f824e148a49ec31b0a3924ee15d82c5002a146a49cc3a5127209542924939874a0ebc49bc1330a4924d619c83b6926705f410a80f1047524c60a48132925f0ae41778429056d24b629b83cd09c213e2438c1e510e2079a493c4b109ed2456110822711d123de3c788f70f2123d637588f50dd9248e48f86731246245248fc91b123e249a491c91f1246194a48dc92b123618da48fc91b123e18ea495c6310c6624a6494851f05c61472494c0590a360ba428e49278c9e196432f491b923620f4314491b923623c430d491b922e246c30649179242245c2fe49218bee17e448cc9190a3e0b3416a851b006e148248cc0350076146c1688520924b20e449286b490731aa447d86aa924b248c48f8659124a198432886530c8e18e431982f50a3924964798925122e246c478891f107a1a9432c86a70d2a24743418671107217f430689190c3618a431d491d8d3219e42b2867a9233245c48d88f1107a1a6433886730cca199c32f864f107217f4306861b0c5218dc318863300ea0c1428f48398cce199434c85f70bf201dc183851e924b23cc492869691e71a2c479868c924b249448f89230d0e1a2433c867b107218e432989150ce219942b18666922b196433048398cf619e431885610c65248e48f89230c7d247e48f883d0c55247e48f88f10c39247e48d891f0c1d249648b89249237245c48d85fe922f245c47785ec922f245c44889130bb2176c2e985d50b8a16cc2d7854b0b612496492891b123e248c41e88f10cee196433086750cce19942ff860f0c3a18ac31f86530c7218ec31886330c52186c30685fd0bee17e403c83090a3d248e491883d0c59248e49188f10c3d248e48f89230c21247e48d891f0c05246e48d88ef0bdd246e48b891b0bbd245e44889170b8d22462e088ed0b85249649286590cc52496492891f124620f447888ef122e195432b86450c8e22442f786030c22187c316863d0c7e18cc315861d0c1e17fc2f688390b8e17642ea82f70a3920e62e088390b85224648d89170bba177c2ea85c71122170a492c925107a23c4491891f11de246c48b89130c82190c318862d0c3e184430086030bee17bc2ee85df0ba6172400985af0b65247e477891f0be123be2f388ef0bd1249641e89250c5d20f631188f90c49249647889250c4123c630a88f10c2d249649189250c25248e491891f0c0a181c2fb85f10bce20f42f44925924a248c3044925924a24542fa4925924a24642f24925924a24742e84925924a24842df4925906620c42d64923922a247c2f94915923224542f14919923a24642e7491d924224742de4921906220bc2d5491f922a246c2f04915923224542e64919923a24642dd491d905e20b42d4491b922a245c2e54915923224542dc4919905a20ac2d34917922a244c2db4915905620a42d249139052209c2d14911900614cc400490992121d72487c9090eb52436484875892171d5c484c5290ea9241e004857f00152416004857d0015240e004857b001524060028579000d23fe0028577000d23f60028575000d23ee0048567001523e6002855f000d23de000855b000523d60008559000523ce0008557000523c60008555000523be0008553000523b60008551000523ae29a852b0a8d23a629985290a89239e29585350a85239629485330a81238e25f800a91c312f400548df8976002a46ec4b90015236e24e800a91b3126c00548d78932002a46ac4970015234e24a800a91a3124400548cf891e002a466c48d0015232e245800a9193122400548c78016121c00448c58016121400448c38016120c00448c18016120400448bf88ca001a45ec463000d22ee22980069173114400348b7889e001a45ac44d000d22ce22580069163112400348af888e001a456c443000522ae196800a91530cac00548a78652002a452c3270015228e192800a91430c8c005489f8642002a44ec30f0005226e16d800691330b64003489780060b5c0004895858e000a449c2b5000522461598002911f0834004488d84160022445c209001122260f78008910f07b40044885836e0012441c1b5000922060d9800490ff06c4002487d835e001243dc19d000921e60cd800490ef06640024875832e0012439c195000921c60c9800490df063c002486d831a0012435c18b000921a60028189000d219e0028187000d21960028185000d218e0b8800090c305bc000485f82da000242ec0e70001216e046800890b3021400048578106000242ac0810001214e026800490a3012c002484f80920012426c0470009212e02280049093010c002484780820012422c03f0001210e01e80009083009c000483f804a000241ec023000120ee0108000907300640004837802e) (q (ReplayFast.packedGroup 6 0x29c2545c50f0a75278e0d481e4945b148c07f8a2c90df148453188e311ba21bc4f182150515278e290851f0a4e278c2918a8b03aa22f429681e7030605ec53f8a85022e29ca45ec17d11792a2e28f8527148222bc089807e93c725ac290851f0a4e278c545852d02fa29bc0d481ab00fe01f428e89af1252246401c80311166146c29788bd14ea079c13a827b0a76239423a88f911ce108c15d834105552a2e290851f14ea09d413d853b1516246401c80310a5e2a1428d8597030621c4520807f1252147415e834105552a2e28f807d00d229044b981a30a6e12cc4cf4a858a5e24640188897887e107c28d49e38a3e149c4f1852d14ea07940f4827504f6060c0bd81d50a7623942978a4108ea11dc47c807d11ce246420d843e93c705f40f2486f8a42149c46e88e310de060c0f2886b042a0a2a437c21514fe21bc145489d8b1610342078527150229ac46e88e307120e041fa889c915f147c2938a41150609ec09f48bd83aa067c0f5489d8a3e14e40e0852301162274544818302fa14b40bd852f14be10fc45e88af083e1084237851b08e211cc02a82a7055201fc23f831f00d201bc4f18a4111fe075423d847d03d2225c0d181a1063a14dc52180a313be25ac4d784e10a4a03fc49f49e38a4614e412789e313be25cc0518a849513147c29c81c10a46079c43881cf1506016c127807f051e04e40914a838a3e29045414a878a3e06945378a8391ca014403f4a7b8a3e07040f2887114f614b454181a7150b14dc521851c9507147c2938a41150529ee28f81c10a4e06945378a8380fe05040a3827b109a2392540c52714d6237c470858b081a101c28f8a5d01162a04541852106e60fd429c852304ea051407f8a7b0a492a0e47088df14ba149c54182750a71299e5338a5e950729d428f4a8191c2237c52e851f0a4e05542b8852514f6148c1fa8a750a4129ee28f8a7b14ea148253fc51f00f601fc48c8039006214bc28d843f083e14b453ec17d14de079253ac539038208541464a7b91c2237c52e83730a720704147828d12d6093c1248a7b0a6e079c0f48a75046205f4152852d131a117427e4a798a4e290453c88e494f7149c0e88a4d148229e6083813e94ef014402d8a4c94eb13842894a7381be15b40724a7180aa2812537c19f034a2902536c5110a7529ae18c851c94d3148407a821501c1299e2978581088129961f083c094c70dec069852694c314ec270851094bf10f42974a5d8a1614ea52dca0500aa146a52cc51f00a201ac03f4a2f8a6214e4146829b03cd28de51b8a2e94af0cec52ac2c106b5294e11e823b111a221c4744a518a42153c0704a4f87fa100429380ff0a4929360e681d111c9292e29283c90b0e0f1a524c1250a45291e20c808902c529164b58265133d290e16184b306b5262e0ff898b0a5924f649e8319146601fa520c06900de239251fc445093e135251ec0c1016e23a251dc28d0a7128e629180ff024928de0ab83ff0a4d28d61898319140a28ce0e085309463056c517c4030a4928b604d893e945702ec05f853c943f287c2768524945314940878132926b148c1e78934944f0c4c18c851f0a6200c40e0807a944b289413f853a944b141429c827d0a4d288e0f48530944313fc29b4a1f931a097429b4a1d8a4a28641d7810f0a4d286e27b8536943304c429249399272149a50bc26b0a6d285619c838c9427050c2934997932e14e2508c919006627e42974a0f85760d6a506c53b0a2a1384200850e94170704145496b849625ac29b4a0984aa25ba503c537095e13da502c07b0a3d230619b83ab0785231646288c1045227f429d4a03899a132c4754a018492092c1db49ff825e14924fec4cf09a223aa4fdc41f055527ce4c684e1080a27ca4fcc521098a0e741c649f78a4213041b7838e93eb03c410a80dc93e704b429249f1852614e24f6c9ed0f6127be4f687b293d727ac3f249ed8f5a23fc3d749eb8fc224143f149e98a42084410b88e9071e24144d4c36f1351279e29c81b9051e22040f449b7936e1efa4f2c9b70f81278e0dd819093c3047c29149df8a72148c0908139051d277610a828a93b7221447249d98446087447449d787fa10624eac3e90a4d274e2368539039214ba4e8c521071a0e5c46e89a8936314ec14e89b1044623a24e7c53904260a324e6c2410ad608f24e2c4c9138a14e24e5c4db13930a2c29c49c78a2a14e429d89c584ea0a324e1c53102f6079a4e0c30311cd26fe290838d072e237426388ea937b094429c496d92da13dc46984a711d526ee147853893730d3c0648524936f1eec48087bc936b0aec1998362936705440b149b1853a223415049af89fa14da4bcc97902360eda4d6c46908d6239a4d5c50d0a7526a61b488ea934f115c4ce49a592520b9417089a380f62686018851a933f13ec2cd84f6933b116c230852d133705f40f24999805a00a429e4997848e0a2a4cac903098610942494993894612ac47549918292055c20c498f842a03bc11d498d89d2138c29282630a75262e100820313130b0c1ad4987838206f428f82d30a5d2616124853893070cf419788ea930314c40df81e692ff148405880dc92fb09dc282853a92f7033c06888e892f302841a4852092ef0a8c29d497591d624144744973834e068447249718246148a4b7c2a10a7525b629b84fd0b32) (ReplayFast.packedGroup 6 0x15407f812294cf14b4297841f0a3a12cc16089a708592ade463852314be05ec297846b156d297e0bd852f030623744718a5f14ce14e448c851b14ca0b4c4c3851f011629c255bc947118e148c458853702fa14b40bd852f030629ac46e88df11c6238418a8539156e2a6c4e981e90a3610844f3828f051608d4528836f0a4e09d4506852501fe2a4c47281d510f621e452e81571431251e4638523116214dc0be852d02f614bc0c18a6b11ba238c47c894710ce0c5429c8ab713a626b40f4851b11be2384147828b046a29441b7852713e209d453684770a75219e46e88e30a3e022c0e2805110d2149c1b78521150a01ea434c86910ce2194541494782f614bc0c188dd11c6297c53385391232146c0298a6505a6261c28f808b00f529962908a63042a02a406f48c7918e0c4c28e48c7916214dc463859311c2237429c817d0a5a05ec0c18a6b11be238c483851f011607044e58897042a14841b788b50a4e146c5328a05123227ca532c1c102fa14b402b851d14822994259833907362622463c8c7150222c429b88dd0a7205f4296817b0a5e060c4718947156e146c45c817b0a7214bc4ee852105a627ca45cc9d314be0b4c185852114c629cc1e8834501520eda4a3c17d0a5a05ec0c188dd11c6147c04581c113ba28142908929116a146c02a8934918f246446e853911c605ec0c18a5f038627744f949f1931a139c26f85250a7609d40aa89f1046225da532c28f051609d409b8139042228342928a3d156a07a418d851c956b149443d8879025527ce54088dd14292616494852114c629cc1a2811907b20eda458c8b10a7129a62938301075a275250aca150a4122d6297841f059e10fa504c8e510f209c2458c8b10a3e022c504817d0a5a05ec29781831502237447181c10a3a22d428d841f087e24641678a050a4224a4531821501c229cc534823901de16241a38a43130a148c500828a930b261413448b58a3a238c46e818302f605f429688b10a3e07040458897141229ac0f4818102ee2a0445a89f30a4e0dbc1bd8521156a294454288bd074228d453985230b12106449480b114c927ce42c851f0382237446f88e311c201a40368a41149a23fc0ea887913e614ec5368a5d0a4229442ca83e314c62a1445e83a101de29cc29180b1118d22d628f852f11fa091c02b8191140a059c48c843e93e70dbc29388df11c223fc0ea81d110f621e45368a5d0a76165429289f3116a148c4c2805501fe048a45ac36f11ba0ce4463837d06fe22d2463c3d30a4e231c4618a43131609bc4a3896b130a280427883bf05be0aa455883b5128927ce2ca8525040228ac4f9826a916b0ce41cd838c91630c4c28e4a158736285254dc52f08820c3421f4aad8a4e0fec5564a518a42298c5284ab78a5e0b2c20f843e941314741898a090a4e2adc48388e111be2374540818302fa05ec29781e1035a078c28e836f06f60f84471851f0a5a14845428a9b0a460e9429283ad03be0b0c1e988b1083e106c28d889714e628144d28099015e157417f88e912e60964480888511ce22d445d8a5d0a26276415248b18a3a14b416181ad0a5e1104219851d0a460f4c161851f0a422a140d6889714e628144d283450aba0edc17f8973116222e448088e6953714842968985117a29cc28d80970156107c15e88e9085a07e454d84b304d928260f1851f034e07840d0817d0a5a05ec0c188dd11c6290444b4ab18752043c2924ab783c6069c0f081a102fa14b40bd818311ba238c55b851f156228241b785271482225a55cc80b04ae2032504c51f03c6077c0f0817d0a5a05ec0c188dd11c614845428a370a3e069c0d08897140a29042ae852712e60fec1fe88850a4a282429d4ab78626147255ac52114c603c4528c21514a12ac60d381e303c206840be852d02f6060c54088dd11c6238428f8ab113aa290444bc51f0a5e01f403f89190a9a225a559c3c10a452ac628f81e303c205f4296817b0a5e060c46e88e3155e2ac448c843f083e146c2a6807e956301f428f4aaf80d601cc4b94aad874a2752555c80b131a2032554c80512d6201a553c3130a392a6e1298a9a954b05142934aa390a62392550c2ff0a392a7e05c80b50a792a5e54b85369537096c54549a3877a0efc494858313452a0654083ef15352a762908215030605f40708a850a592a664f181ab14352a6e54083df06f60dbc1ba837914d6237446f88e311c2148c20783f3081a2a6a52ac523039e249c02d8a54924f148c08f893f049e040c4724a5580a229dc47281cf14b9294e028807f10a6048254dc51f0116148429c81c1117a146c53a8215051625ac124824d0a6e2a6c52980f314aa29cc01589270a5a05f40f281e70356147427b831706222a442588a9903b6077452e49278a6e12cc54284f7030611740f24a5581b2045c5024a538a6e148407180ad012e294c29684b314a9294e29b817d03ca294c0d5892695371484077809b01c52a6611d824101d20a5c431853b14ba14f423c88ed0a7d2a5e1248268952b12cc27b4887847a221c11d4a9380ba0642528c52114a2038a542c03915092a4610182070a6e12d42964a8f8a9a01f2546c2ab0a3522760a58149029a14ec29284e115152a062c58a81113921be47789209503147c0e08538913b22742c5851f011610345408a6b10de14e245ec51f0062))) (q (ReplayFast.packedGroup 6 0x26b64d68ab693e327c44f34a6d94da294255fcabf154d23d647a8a9292c7258c55d496192c22af24afc95f137924ae495883d122e23c2471c1ab11c614b258ec96b0a7129560ea8a5490cf296c43349a39346148a543c19f150d27a610789e8918f231c2984a278636289a51ac31b146924f649e851e92db25b429b499d933a14c252dc2d314b527d619c89f491bb23742914a0b941614e2508c031142129165488a44963709a429b4b198246148a539ca730a4123b6476801a962f23ec0474b1582561492589c29d0a752c461f68526961f0e542904b0d87261482585c38f0a412c261c88520960f0f9c2934b0581be1482581c4f90a6d2c06280853695ff0fac2934afd8776148a57dc3bf0a452be61de8522925f23b44974af7886214b257ac29f0a752bce152853a95e310fc2974aef886a14b2576c1210a452bae071852095d303742904ae784de14da4cfc99f0a6d2b9627d853695c70a4429c4ae1872e148256fc2af0a3521c6438853095bb01f428f4adb876e148a56cc07f0a3d2b5e0f2853095ab05ac2974ad3886614b2568c42f0a592b3e216852c959b04141d8852495970afc28e497d887614ba512ca2512fa149a564c4ad094a23aa50fcab101fe0ee24c6c98d143d2b1e48281f704c207c2562c531037a05ec0f24ac386de13041cc4a0f848227345488a0e912322442eb49bd937a1bea560c7210e452afe39a8736954f2a9c3a14abd937a1bf255dc9bd0dfd2776390872491731c8439348658e421ca2536c7350e7127c639a873a935b1cd439e4a51954e1d124f3caa70e8d23f647e87a8953723f43d549d393a61f1a538c9d30f91240e48187de94bf297c3f54907920e1fc2549c9bd0e012ade553874895732ae440c483990721afa554caa910112aae555880e924b249436649478a4e13741fe88eb06de0f9a4c4c3d3131129fe1b9836b11d527ce1d0897e94cb024c05288e8931b095c4c68536948f148401c821901b9225e520814294c325ac12484f692ff0d0419c851b0a4200c44bf49718a46016c4b849f58a420d141a089a113e9227e1ae889f06b5238e22f851c913b12c41cf835a94b7147c48c82cf14b52a56270853a926324c4292495181c214824a7c4b1096e08ea491c8a511d5266e29880871335252e1a08339068a146c290803101bd252629d82750a4d244e02888e4923b0ab428d48ef83ce14c2490c38d0a41246e28f8a5900fe01cc47248f38cb21972492c925107320e4479891b125620f44788917124223bc44885d70baa174c162851c91e723cc48f86590cb923ce47986a312ae1a8448e86809123224448989490b3e16744a585af0a9216c2479c8f31246253c333866512a219e42b1867a937b1bdc1d086f8954f1d0451b873e91fb1e9447e87a693a714e44e9851f0f86072c3e249d38f8a274c3e149038fb6240c3ee4a5f8fd22a443f349078fda241c3f74ab99572149c29c881712fa205255cc817144a2052554caa90a712aae405880d1556287e50f853a95572aac55c853691bb03fc0914a578966295a533c2dd11cd25de4ec897691bf25ac14548c78a3e01f403d855d03ca079c438886d11062392458c18302f605f44588537118e07840f188df14ce146a46fc8df02fa14b44588537118e078446e823508ba147452f89cb096613da52fc8c714be2a9c290851f02fa14b4458853711ba11742918055153a148c29b811f137a2a5246ec3db0a39237e553852106de149c45885371502237c47083d911ba28dc44e839b0831237646381e303c205f4296817b030623744718a61112e0c4c28e4a6194c22a04553852114be147c1cd8a4694bf0c4c28e4a6194c20c4c28e4a619162231c553852106de149c29c8a6114be09d429d813904f61494204853702fa14b422e81e303c205ec297818102ee060c47188e10a3e019403680710a3a12cc16184f709f210b44b5898d09be142420d8a6513e60ce448c8439148601ec2338a2b1252239c09582ed05fd297e45888c70a6e05f4296845d14be12cc27b4a5f918e14e40f0896b051d2986458853702fa14b4463845d03be237c4708a0d080209d414f8a610462297c27e4a61931a13844b74a9d87b602cc0518a858736290a531c75f08421d82535c76b0eda10ac213853e954f2a9c5358a63118e078c0f088b10a6e05f4296818315022374471851f150a22f42918539042a297c54e807b070e24a41ea83b694d722c429b817d0a5a231c22e823509660f6427b853914bf25ac46381e10515231e46383130a39231e46388b10a6e2a0428f808b14be148c29c84db14d6147c0e0817d0a5a060c46e88e30a422a144c2807a94d7147c54088b10a6e237452f85230a72070446384db0116060c53588e306de149c530838714fe24a41db83d70a39298654088b10a6e147c0458a5f118e148c26d8539038227cc433c5230a3e24641c1807b0a3a24a41eb83b694bf147c04588c7116214dc0be852d02f6060c53588dd11be238c4708a5f0a72219c0e28897049e299c0f48883149a239428d81d510f621e445e8a5d14c21484292836f0a4e03fc0ab8a18918f22c429b817d0a5a05ec297818314d6237446f88e311c2231c291894714be2adc28f808b038a07a444b888314ce146c02a88bd00f6148448c836f087e149c2108a6508362a4c2928a4d11ca07545304a658a46) (q (ReplayFast.packedGroup 6 0x286c4d788d3131a13842928991143e146c547813b027204f453d884111f2211e51a884b9252015456d48f98a4a24640198ae10a5e26fc4e488a915f622761268a3d126d210628f89a5117a2b6a53eca7d0a6129ee2988a4314f628a60be852c943f1494298851f0382269c1728adb0786287c537852d057a295c5148a1d147a0294126812900b62a840308a8294df14c40be8a8715ad226e18c85310626147c0e08537139609d429d88ff0b12148444d8a6f0a36210404e889d09620bf44cf4a6f91360c6c18c85310626147c0e08521134a14dc4e589c704f609d447f8589144a27944f9802f005600e42978a7112fe2b1c5378adb0786026c543810911f22b5c29281731322212c541824f00b604a2425c52503a628ac55a4a6f86320c6c29883130a3e070429b852111fe26944e5840714dd23e629d8a0d074e280a537c319063614c4189851f038214dc290858913ca27cc01c852f14e22b1c015802f0062246413a853b138e09ec13c8a25134e03bc0be8205143626bc56b88710486134c4c684df09c20694537886314ba1494472893d08ea077447c884b108e28ac47389ed084604d40a98a8d15d62944565809f012223b40b488e89137148418c85310626147c0e08537139609d429d89c711fe162418d89a7143626bc54884df09c2226c28d8841006202745538a430a59226e18d83190a620c4c28f81c10a4226944e5827b11fe226c4f9898f123200c401c817d0a5e14b44fdc2bd13f5226e18d83190a620c4c28f81c1134e26942c4831114860aec296836302fa2a9c56b8871123200c40d28a6f150e2b7c4728aa1127a2b6c57e88a71136224c426884705e20fbc4a28aa905e527d616789f890eb11dc43a49e5857622724a5c09b025125fe26b84a7132927ce2908add02762c142b4895094e714c4472897303aa288a420c5210626210428f48ff91fe0fbc293858f0a420d14189851f0682146c5478031027629ca47fc3390a420854189831b0b120c64298851f03820ce429088ff0682146c513804f151e221402b89eb0a7627cc4818973144621e44bf851f0682146c19c8521006214c40e088c70472285a4f9c3390a42147c0e082150672148428f897f13e6252c4f2852713ea2be247fc3410a360c4c28f8a8f110a0ce42908a27120623fc18d83190a62070445e803106860cc41a28589144a14dc463817d134e05ec10a8a73030614b429789cb027612cc1618ae51346286c2938acf15a20eb4205841b11ae239c4758303130a2c1a420ca8f006204ec582483f8a6201a4520897315cf288c43c8ae6955f069447248d591aa14da42bc531038209d429d8a0310ae14c45378aae958f14c4511857311dd2abe0be8ad6951f0c6429883130a3e070418d8a8f1279217e143891104552be61fe8af8953f14c454f8a3d10be14945118aaf1559292e41d8a25153e28ac13989b70a4a292c29d4a5f8a6221640318a5e9497149c55683a506a213ac0338a2b14952a7e41d8a9f147a019c5568524938309cc4db853b15f3145420c4a3f841e223412048d5895e116c46a8a3e90af14b4257844509a929c6296845b0a5a107c25782bd14e129a6429884f16292a7e0168a9f11d2030c05e8998962713742508b0290e71394572487786de23aa43ac47511cd25264db894907fa14942938a3d132204e455a8a2310ea21dc58a49e78a6206040bb88ff144a09cc13a8a4d13ce149c43a887310ee2c4c534885715f2275426c89c090af0e941d78525147a2c540ac829910ae2b1c474883f162e210429e801d11d920fe41f800d0a792c4e13a852707fa09d42938273129228c42928b13147a08c458a89cb075e2be24f3c9e70a612a9e298851f038205f44634a5183b2077429e49e7949a288a55bc0ef15d2291c018852f0a36107c296817d040a08ea4f6c84d108e2c524f7c96b139125261fd84011291235646a8b02936f09cc13c853b07fa149a4f2c0d702762b724e9c23d052e23ba4f1c53102fa278a49cc275053624e2538c445159d2b2e00f8acb0a35240e027805711c927ae2988a4d14bf25cc511492b8d721b124acc6b90d8d254e4a9895890cf0b4c43349a39346147a4f4c21513d124f6189893c933b115c4ce4891912224aa47ec89111f92aa628383b4922308bc116491f850a0a0a4a6c94d123d23f64a688fc925724ac33448fd925619aa55ccab910392aae3fd8aaa920f241c3fa4a9b953623f247bc78511ed26b63ba877e921324243b4486590ca26b24abc70b0e2923d636f88f4924b249436a491f923e255a495c92b0cb521be40f882091fb23f43e848f391fa1f3a495c92b0c912ae64098ab895571ffc55549078fae241a54dc79f153523de3c688f692cf1e2c4b349658f122592484c7531211243e3a8890e921b1d3c486490b8e9a242a4d6c733135927c639889f094db1cbc5364abf8e5a2afa432c71f10c922e638e88b893bb1c6c4ee4ac18e322b0247ac6e911e9258e373896292c31b944b0495f8dc6257a4aec69f12b9256e34e895a92b31a6c4ac49578d02255a4aac67f12a9254e33e8952929b25344794891912221ba4b4c82312d12aae55589111551241e4838a5f13d61f644814a9b953629c247ec8fd13a52a6e54d89e491fb23f44db4a9b95361ee247ec8fd0f6d2a6e54d89ee91fb23f44f64a9b8f462a6a47ec7a111f9) (ReplayFast.packedGroup 6 0x4a244dcab1081e0c64298889b11fe0c4c28f81c10b120c6c4d283a11402237c28d8a8f0062289c027888512e60e6c4a848df9562103c44d858911fe0c6c18c85310626147c0e089a514020e844f1852d057a291c51a8add118e2124442817b12e614bc20f895107162a3446f884092a32ba44a8811910b6223c56d89cb163607cc0fd88e895630c64298889b11fe0c4c28f81c10b122ac457e8a9f0a36284451a89291402272254fcafd063214c444d88ff0626147c0e0858905ca28044e44ab1863214c4189851f03822ac44b589c895630c6418d83130a3e14c40e083110b120c5c47f889b15fa2ac454f851b151e221452f86e10a422b1440889e30eee14b44c587fd12d21fcc35b88390d321f4c33d884b140a2464019802d15c2248429787870982131c531881b1392265c5008249048a0bec17582f505f20b7c3868afb0f6a196432385d51152253447e89bf12ba255448286bd12b61b2c35d89250d921b4c47a8ac9162a105c3a58a170a4e1cac1d2837106ce0db41d783e50a4a1c5c36b8a6b0e06199c36e89571122258c43289530e1224244ac8713135a1b4445c86db13e2258448787070ece1c443b989dd0efa29b447b890d0eca1dc43bd878312ce218429d886f157226cc0c181770f32292c3ce86c312561b3c36c895f0e0a1c3c5608abf12161d8c3b787790f0225943cd8a9b13fa2aac48387d511e61f2c43a87cc93fb1fe44fe87f6936722142988ad7147e26cc4b94861910a09cc4f589b391d228f44288095162d285e29881c1148206845118879142d2c564828885144a2c5429383a507c2149420c80f702c608fc11d89b3029e218444688c510be250a58ac531038229040d08a2310f2285a564cac913112a7e298851f03820b9450089c895630c6429883130a3e070444d8afd0b1223fc18d89a51402272257ec319063614c4189851f0382226c4f1852d11fe162420883f507de101c4e489970a42149c124896b134a2bf45588a9f0a3600c44f98b1505860d8a54fc52106320c6c29883130a3e07044f1852d0b120af452389f3162a0d8a523c919007200c45234b1584f609d429083190a620c4c28f81c10636289451a8add118e212452f8a41027601b409b8177030225cc5398951144626ac074887b10f20f1429e8b1513f703342924ac586320c6c29883130a3e070444d89e30a5a23fc2c48a251396269c5218ac513f6146c54788411096281448c803315c214bc4e48a010492091413382f915f6288c56b88a9030626fc2508ad111ae140c20b89c70a2a270454f89390a7527ee189831b0b120c6429888ff0a3e070444d89e30a5a290c56282e514022722562c319063614c4189851f0382226c4f1852d11fe0fd41f789c90a42149c13389a513e62b1448c80310a5e27ec28d489b91360e7c2c483190a620c4c28f81c10a6e272c44d84150636269c50d8a91074208ec0be84b30a59226e18c85310626147c0e085371396226c29383ef11fe16244a388470b1214dc4a38517063214c4189851f0382272c503852d143e226c29383ef11fe0c6c46089f50a5e05e456b88c711c62a6448c88d3094e2742460c89b0a4e0c6429883130a3e070429b89cb11fe0fbc2c482e5128e230418d8517143e2b0e503852d0a6e14c428f81c1134e2a9c4b6891900722b0c2974947943e0c6429883130a3e070429b89cb1136149c1f788ff0b120c6c4d389470a362a3c4208aad0a5a290c4258a05123200cc57089210a5e0da41b889bf120a234c25084170a2a2b944e0853b131a235c2728a1d15b60be4568843715ed2876292853103822724126811b022a23a451e89ff162e24dc42a800d02b228bc0bb8998955b251c28d8a8f110a0c4c18d8589063214c428f81c111fe14dc4e5889b0a4e0fbc42089a7143e28945638aa702fa24640198ad710e22b8429781a511ca0da44df806b109e2ab4469840b0a2a275429d829b052a2872469ca1b11a626ba4a3c31b063214c4189851f038214dc4d38a1f1396226c29383ef11fe162451282e511822b6c1e18acd074a14944a3852d14ae0af444e84170a2a270429d89c912f204741268a05147a24644bf8ae106e22604297841f137e2a344828011162e23a24c0c53102f6260414b8a0e92ff246415e82e50a3e210401c8a47951a107c297489d8b1214dc18c85310626147c0e089cb0636269c2598a1a928f14dc2988ac702fa22045078ad710e20a5c0d2853b11ca14544cf8a59135e12ac4a34a1f863214c4189851f038214dc4e5889b0a4e0fbc47f85890636289429089a510822b6c1e1851b159a0eac1d683a5143e145c4f28a07013614b4563889d0a760ff457c80ed148e14bc4bf8a0314ba2a2c459847511ce11542588a1a913b14941398a7705360a5444e894a943f146c2c48adb0a4214dc18c85310626147c0e0831b134e2adc2968ac702fa27b45078a91052e267c29d4ab78a36148452182bd013603bc55b8a1f15d127b618c85310626147c0e0858906362b1c0be8933141e23e657c8a7b852e14ea44dc89b0736226c20783190a620c4c28f81c10a6e272c4e388ff0b120c6c29089a515b609ec29b85310a3e07044d38a6f143612cc2964a1f92322a32423c51b1422211a503c53708b6281a44dc89b07ea0c6429883130a3e070429b89cb04ea14ec4e3827b04f223fc2c4831b134e)))) (q (q (ReplayFast.packedGroup 6 0x269429183190a620c4c28f81c10b120c6c558853713c614b457389db0586085410982170a4214bc52d839b06b60d8c4908b0d095a12942088a8112452b9e18c831b0a620c4c28f81c10a6e278c29689a50a4609241008a0f15ce2a5c4f68add12e605ec48c88850a5e24f4547851b057a107c54649db863214c4189851f038226942918ab10a6e09244e44add934a148c18c85310626147c0e0831b146a2b74028805b13b52ac618c8531134a148c189851f0382162418d89a7156209244f1852d1486085410982170a4214bc52d8a850402283c4f681831446149c1f889f716160da44468a9d141314b415e841f159d288e298851f0382148c1248a0f04f625cc5118a0915b204e458c4a43863214c4189851f03822ac44d285230492272254ec51b00aa2a744f049ed8a622b5c477888112e52ac618d83190a620c4c28f81c1134a148c55889ed0a3622f402a8521140a2464521821707362482521c3130a3e27b428d831b063214c40e089a50a46015450280330a5e246445e8521151e2ac44d3858914860e6c53d488d8942223253dc5230146147c29881c100aa2814019852f123222f429088851242131c4e4896b049a210c2968a7b082e271c4e0852713a2241425088e915ca1394496c525020224fa53dc9c909662982421c531158e05f456b89cd108629ea521c52106360c6429883130a3e07044d385890736290c490852d098e29f44e4852712d62744251836111b22b924f6cab113da085410982170a4214bc167839b1241223625488ea955f14c4563817d11022b5c4388aae941f148c28f805115b2214c58c49ed86360c6429883130a3e07044d389a50b1227b4507841501f2221c0c1817b02fa14bc296841f057a12cc5674a8d9252015454648878a62269c29189cd0476221c4e9888d152207f453288e90a762984496852502022922507ca0f063214c40be831b0626147c0e089a7030614b415e817b0a5e107c2598ace941f27b4558831b063214c4189851f0382269c4d285230b12283c56b88ef052e220429d8515108614b44e484b314c12c4e4e8852690870814543823b0a4e03dc57c49ed95620c6c18c85310626147c0e089a7134a162415d89ed082a0e84421818302f605f4297852d083e12cc56748438a62147c0e08523129e29844e449ed85760c6429889a50a460c4c28f81c10b120c6c521835b0a5a2a4425184ab158e2a9c440891914de149c4f689d095630c6c18c85310626147c0e089a50a462ac428d8a8f117a0154442852107e2149c53781390a5a2a7449f4ab19562101c207841106360c6429883130a3e07044d389a50a460c5c2c48311144a210c14482150426148429783f1059e149c586827504f629bc540853b0a5a2c4c15e841f1512060c45a8acf15a625f44568895095222fc47583651156229429f82b1125e299a544c53b0a4614c456b887115122a0c4d5886d09c2237429248439562103c208831b063214c4189851f0382269c4d285230b12210c0c1817b02fa14bc29682bd083e2c0c5678ad3095227244b589af116e2adc502891915e225f445f8a67148e0ac45868a81115623aa533c2e714cd2ade20f82bd1252015454682cf156d210e421840f06360c6429883130a3e07044d389a50a46162450788ef052e14ec44d8a451391226e298851f03822b5c44d886b1391210e2038413081e104418d83190a620c4c28f81c1134e2694291858914860aec296835b02fa2a4456b81a5108627bc4d74ab188220c6c18c85310626147c0e089a7134a148c2c48217139225ac4d78ab10a362a3c45e8055110a14841f8852714de04e42968a9d127d2ac62c4831b063214c4189851f0382269c20889a50a46085c4e48a611522093c2098407081e210c44d817d096614b244dc5310a3e07044778871131e2204541852107e2149a421c98d0a62147c0e08a2514860aec2968363158e2a9c0be8881141e21c411d8a3f14de218c42e829711ca210c4a1853b00a2247c2708ad902be149442c883b02ba14f40668a689413016c50449a5934a226c5588289063214c4189851f03820c6c10a8217111608cc46b851b151e221447f8ae71206281448c8a1495cf14c40d08ae691ff23fc55882891136269410a821706320c6c29883130a3e07044f1852d111608cc46b851b151e22144c482110b1220fc56d84f509e629cc5028919142929ce442853103822894481804f00ae29cc4f5853b135610244a4483f86320c6c29883130a3e07045588217113608544948a05123228524c4ca8f0a420c6429883130a3e07042c4831b073628541618b0f1486262448c8363094a12b451a88a511d6015c1b7883f0a4d235e55882130a5e0854290821711360b3c50a488b9562085418c831b0a620c4c28f81c1042e226c4638919142926964d2888b07361482581c52d0a6e128458188d715a12c4e58985369117085455849a5934a148429b889b1562222c47f83190a620c4c28f81c10b120c6c1098211042e269c2978b0f124224641678a5b10ce28d456e88c7154e146c26b8929110a212429680571566240c52188a91162145429d827513ce149c04a836f12e922c629b8531116223ac48284a111d22c0c04a84dd13ce14ea4d2c2151561226e55883f5042a1482558cab111360e6c290484b8a4a28ac4ff4adb95b60f0c42580a30ade) (q (ReplayFast.packedGroup 6 0x145c29183190a620c4c28f81c10b120c6c258833b067e146c4d38a8f00aa29844ef4af9866a0d2c5014ab1908614dc28b89a50a460c6429883130a3e07042c4831b0a422ac4297821915f214b422d84af14c22722558c8430a6e0c6c18c85310626147c0e089a50a46148445e851b14e2279405685170b1212c40be85310a3e070429188bd0a362b5c42c88e314c2294a4f2c8430a6e145c4d28523063214c4189851f0382162418d89e5073a2ac454489f90a5e29bc4b58a070a5a2b1c0bc888115ae231c4718a99150e246446984a7162529be4d2852310860c6c18c85310626147c0e089f90a5e0e745378921123205ec4634a6f843627224fcca5b13f12a264f288430a6e145c4d28523063214c4189851f0382162418d83f10a4e21a4544896b140e2abc2964a8993ca0fc4293827504f6101c42185370a2e269418c85310626147c0e0831b144a272411b8a889563210c4f2839d0a6e145c4d28523063214c4189851f0382162418d8ab112d6281c2968af90a5e296c2628a6f0a4e0fc41cc8369158529be421831306320c6c298851f03822ac42c485370a2e25ac503852d158e22044d28a6f0a45279642185370a2e269429183190a620c4c28f81c10b120c6c29088bd0a36279404d8887051225ac1278a070a5a2b1c4408851135605cc0bf888f00a2044c53b88e50a7621ec0e9887913e600ac5828a2109c2212a4f9c52113e62ba429383a301da275a447c3190a62162442185370a2e221c4b58a070a5a0c4c18d89a50a3e07042918521117a146c4f28af90a5e21445638881049e026c512888f0a762c145308a21132a0bf417d84e1123a1494516893f124e149c5278acd03aa2bfc52e88ab14052c162588536911f147c0e08ad90a46148404d8a4d10a624fa4d5c5310a3e07042918521117a146c04d853710b2014456c8853127d2be6298851f007205e44634851880e0c6418d85310626147c0e088870b12210c29b851712d6281c2968ac711022694291824f049a0a2429088bd0a36279404d8a2510a214ec57c805102262164472817302fe21ec0e9887903aa26ac270852513fe28f4515888f00562c1257cc319063614c4189851f0382221c2c488430a6e145c4b58a070a5a26942918521117a146c4f2817d11372b64291809b117a146c29b885910a624fa428c31b063214c4189851f038226942918521117a146c4438589108614dc28b896b140e14b4563824f13ca026c53b8a4d15b2214c49f48878a422ac6189831915612166298851f15ae23bc43888c71102239401c81a514e214ba558c5310a3e070410a89c8923b146c48e858115bd210e189851f108614dc4d2852304922ac442c833b067e146c02a89e090b314841898319134a148c42185310a3e070429b8249042a2722529c52314a6147a421c3190a620c4c28f81c110862694291824910b22722421c84310b30c4c28f89a50a460854290828915620cec19f851b00aa2782421c84315620d5c42c484386260c6418d8589134a148c42c88431562029c298851f0382269c18b8311144a221c0c1817b0a5e214444d852114b62be44b5824d10d6267c5308a0915ca14ec20589c70a3609cc02a8acf120a139449688e8959f14bc29389710a422b3c5848aff119e228c4754acf8a5e14b4450838506da0d9c475841d159e2bbc57882b9115a14fa4b8c52109820dbc584486b86360c4c18c89a50a46162442c8843096614b257cc3190a620c4c28f81c11391226e44383190a6205ec297818306260c6c2c489a50a462164421852d0a3e07044d388bd0a3612cc504485186260c6418d8589134a148c42c88430a5a14c428f81c1134e12cc428488790b20c6429889a50a460c4c28f81c10b120c6c56b88ef10e2273444082970a761454443856b01ee226c20c8af9149e149c541886b12e1210e298851f03822b1c0be82051102226c11d80f91085216618d83190a620c4c28f81c1134e2ac44d285230b12216420a835514c22a9a42cc31b063214c4189851f0382269c55889a50a46162442c852d058612cc1ae889f10a229640c1817b159e2b4429788d1083e236c28d88eb117a148452d84c113922c24530836f138e149a52cc589063214c4189851f03822694291831b134e216429684b310a20b0c1ae8ab1144a23bc438888114b2148452b851b00aa27244b5824f14c22b94541891b081623642938b0706de260a52cc3190a620c6c189851f0382231c477888110e216244d28523134e14b42598851144a00bc0158aa712d6093c5308ae5133e2394541840b131a14ec0288a5913aa274c51781db03ae2b641e280e90a7a27ec5344aa7863214c4189851f03822722428c41114c2272242ccab1063214c44d285230626147c0e0831b155e014456c885310b22144290833f127d214618c831b0a620c4c28f81c1155e2694291805115b2214442988690a4e05f45538ac7134e2ac42c480ad117a2bb428d824d057624cc54881f5148a0d7429d827313a623a406b89b9162d24ce0be8241126623e242cc319063614c4189851f03822b1c4d28523155e014456c885910d2149c440817d134e2ac42c48a250822104c20383f1139214844b58a61117a26bc4698a9111960d4c4a7851b131a28fc12089b510ba218c14b88eb0a76250c26784e1050e247c488815f045605744448a689563) (ReplayFast.packedGroup 6 0x261a471c8e306261472471c24911c625ac29b83d1143622f44d7898d153227fc57c8115049e047428f893115ea28644f6894f0742106443d81c10a620c6428e487b940a2b6406b887b154a0ff44b7494f842a253c29883190a392bd610a83d115ea253c28e83190a6124c628f896b049214dc1e888e3143612ac45e88d31532149457c8115023a14841cd89311462264457188789263047408a852112620e6c28f896b049214dc1e888e3143612ac4698a990a4a27fc57c8ab1123228d428e48e3849214dc28e845b11c6115c296853102fa22f42988b0115ad2a66124853712d60f4454c852d140e147254cca990a3e0c4c28e4a99953227fc57c82490a6e0f4408a824f023a093448d840908020fec518853b0a4e284c520894112ee25ec06a852112622c3c5708a0b0b0a233451d491b92360c4c28e491b917a25ac124811d049e2be454c891b0a3921e6290839b10f224c44298b0e923714dc1e883190a6205f40e0899d15b229f4438891b11a6279429383a511d62c4254cc8bd15f2092429b83d1022a093c08e824d12d62a64427851f0a3a0c6451a8531123205f40e0899d15b229f443888af1236286c54483a507f62c444ea853b11c227944c98a9111f60cc44f4484f8626147254cca990626147254cc9ff15f2092429b83d1022a147c54c839f109e106254cc51d15320c64519899a909f0fec5188aa4953322f44b582490a3a0c4c18c85310a3e070429b83d109622a62580c1c1160121ee441887b109d27fe4d2851c95f32be44d2851c94571494515893713fe054c02f853c95f30fdc28f83f50a4229d429883190a39220628c8a750a612a2629b84e10a2a26ba548ca9113262a241204931914e0ce449f4a9595e628ec11888ee95eb05841d08a310831273e06589ce90f30e6c1ec841892ef27644bb887915e9238e47184590a6127162908987124122f618d851c923b14e418c83130a62147c0e089a513752b1e1648ac6953315cc54c48a7869a146c05983490a452b1e563851e96030c4c28f49c9963a272241bc527029609d455249158a6e12cc1ec8a1a909f213c47249cf818a23a246cc8d9130528961ae858d06bd261e4c38a5a94f329fc53c4a53852e28ea503c5370966116c50d49c99522099450d4a31946214ec20083fd0a4a26442934ae39352149a563c919059e233450249b5931a2b92429c51d10a626d45638ae3098a14e429789c9049225ac29b8a070a5a294c2588a1a94a7115c2308a5295c72b8c078852090a726d45638ae301e2148426285390a5e2724124853707ba1472505c2170a7126d628e89b50a72085c5058852936b26d429b82490a71225e44b8526936b14744da8539042e289451d81c110a52ac629089d115622b824dac51d136a14e40e389a5139d26d628e8ae307ba03c4290852f0992130429c824d133a298454884b3132614b447d89b50a4a2454120817d10a526d657180f701fa14741ee852f01e214842608539133a29844c98b1d0492234c4c189b50b0a131c41b8b00936b24a402a851b057626d4453891c960314844e88ae10a4e29fc0a480ff134a2a9241bcae301e2148429784c90a72093428e899d07ba298454884b30a5a13044c988fb106e2c741248b0101d603ec45e83f107f2149c07f89c50382214a4e2c98d15b220ec4e28a95126122f60b08ae29077281441d8ad8906f05d441b49c98a72071c4e4497792ee14ea429c3190a612b1e10b853894a714c40bc81bf15ad2b8e28e8539042e2b8c52983190a612b8e28e85370a72085c571894f063214c2571c51d0a6e0f6c29c899d042e29844d28ae2933b115c519899c94a714e41248a0a93bf05f411d4a8991f62762466c1c70a5d232646488cc96171484585858d161120de41b824096032c0429b4ab194fe149c42ac0ff15492c064d78591160120de112821f11d128a62598a28941b147c5208ad8922b276448a8a0c926324c450c883710aa14f2475c37b06ee23aa4f6c0f102c5283e1a280ad0a45210e29b892113a212ac466c8cd1435268617082e51342147a4a7c4b31452253a4f2c53709ae12ac50d49a586320c6c18989a513ca210c298851f0382148c1248a0f13da08dc4e449e59086269429183190a620c4c28f81c10b120c6c29b851713ca2ac4544839d13be029c529896b049a093c503852d158e214c29d88bd1102132c57c851b00aa281448c80330a5e131458488a1134e25b2440c53b0a46147c0e08a25141a14944408a5514b922062928881136e0ff45278a3d0a4e2a0c4c88ab4917b281c29685370a4614c428f88bd0a3605f442c80511135214e291851f0382293453b8ad910a624fa529c9a50a4627944ef80a710862a2455885370a2e0c6429883130a3e070418d8a2514a6278402a805b0a360cd41a58a710a76280c50685251472149c52483fd159a2a2c57f84dd10ed29c629b8531149a2b1c53889c293bf210c544839d1562279429b8517134a148c18c85310626147c0e085890636277c258833b067a0cbc19f851b151e01545028919006614bc26288570a4e25c44c188d50a5a2abc4b58a6114420bf446c835c955f294c5574a898a42277e18d83190a620c4c28f81c1134a148c42185370a2e162425889df134e29824efc3190a620c4c28f81c1042a27224e1c9c30a5d2ac64f288430a6e269455883f10a4e))) (q (q (ReplayFast.packedGroup 5 0x264442a48ef910614c429c8523038221f455183d9125229844e4851d04922c7448a852d13be28a443888ef11a614ec53c828914a5277e10a89df062626c253cc53b0a4614e4124824f163a21f41cd83d9110614c40e08a3b152a282c10981cd14f127165058213138a14ba585c5230a72220c29881c10a76238c124824f049a2c7443e839b07b228ec54a8a0b042629340e6852f0216296c47489051615263e4c7891d0a39263e45e8523131e045c29c824f0146146c04980a50136283c43e88830a62070456389af0a2a14ec4ec88e314ca241450a839b1241285629d83f907e2149c506825f03a22852490c5171242282c4e389cd0a4e05ec4e884c70a5d26be43e839b163a148c29c82490a3a0f6c4d7898d11a621f44c781170146146c5638111049e024c052809b141e220c29881c115622a2429d8ae107f20fc456c8527148209d40e889d915e52b864908ae1119226a453f8527106e09d420c8a3715492ac658e85230a72092428e83db135e2634469887d131e045c051851b158e044412780a50136283c441853103822ac41fc83f1140a2b6441d852700ca2904438884502ee28aa558c52512422b8446489a90a4e26445588a3d126d263e4c7891d0a39263e45e83d90a4614e41248b1d110614c40e0898f0a3a269449485150a7629dc54a49299252148c28e80550a360aec550887d06760c4c29c8249163a220c29881c114c226bc48a8a29117614b44778871118e244c48c890110fe2a3456f889911ce108c297821315a929e62978a5b16172c2c490833d135229e254ac53111de2a5451489b4931f148c29c88830a6207041ec898f0a2a14ec1278a2503a224fc189851c944b148c29c88830a6207041ec898f0a2a092458e88ef14522b944c68a25134a14724c7c87d0a4614e4124824f163a220c29881c1139229844698a2909620d64438898f0a3a0c4c1cd8a05141a246429383f1108528965128a3a95470f6428b84b114c121f644185310a72147429089a514e924fe49f8ad910fa2a8a439c4a310e5220e18c851c9363036c5024a89963a09245444a158a76276450a89b0947b09e451e487d90fa220c56c48978a4e05542938897021a23924d0c9a1063214c24d0c539038226844d28a3a934314e44948a0b042a14841fa89a1146928961188af2942b15c457949a19232268450a491380b6244a529ca53048123661ad88d914492a2629b83cb1511283e50788a70a412b560b28ad492d7269428e48e384e6083c51d4987849214dc4c388e30a3214c44b581c10a3e0c4c28e496b9476269428e4987842a14841fa82490a6e238c28c85311416084c50a852f117a) (ReplayFast.packedGroup 3 0x267c4e3853b0512293454a4aa38a4614e41248b1d07b2220c29881c11546145429d888114ee14744d28a94910322042918539110614c40e08aa3131e145429d88e30492093c1268b1d10fa0e6c1ec851d1476282c1448213138a2a542978a0f0676074452681d703b6073452d851b14f22c2c58488c3120a128c43988e915ca149400788d9112e24ec1b88b17139e031c4cc4a3b8a3a14e444185310382269451d48818a722a8c44089a50a392a8e29185391546092458e887d07360f644418531038224a453089c911a6245428e84ab0a5a277c4778a890a4a269451d8a0b04262714297898314b625c4584852714fe)) (q (ReplayFast.packedGroup 2 0x29d629885390a3a269453a493587ea24d245ec8bd123a147245ec8bd0a6e148c1248538917b22f429c896b133a14724b5c53912d6220c2988aa30a7207044dd4aa3917a0f64551887d082224a243ec87d15460fe429188830a6214e40e083f10a4e21a4124824f163a0f6456c8a0d14fa21c42968a29122a) (ReplayFast.packedGroup 1 0x1474189851f0a3a0c6429c8531038222f428e89a114ea148458e89a513752c7658e89871269)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x1000000000000002000002020000000100020000000000001100000001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000000000002000002020000000100020000000000001100000001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x1000000000000002000002020000000100020000000000001100000001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 56, 60, 113, 128, 161, 169, 193, 252] 0x1000000000000002000002020000000100020000000000001100000001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 96 ≠ false
    have hv : Q7.OrbitH7.ext p d 96 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 31) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
