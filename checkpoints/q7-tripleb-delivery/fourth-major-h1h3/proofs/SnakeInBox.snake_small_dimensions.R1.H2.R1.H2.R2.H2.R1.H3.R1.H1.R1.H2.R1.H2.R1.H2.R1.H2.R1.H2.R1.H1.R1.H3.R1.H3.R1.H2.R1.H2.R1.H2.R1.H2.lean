import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ae34c63897)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xde1ac2784b)) (.fork (leaf 0x1de2c45782f) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1d239464869)) (.fork (leaf 0x1b22644b889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x124898)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ce394718c3)) (.fork (leaf 0x19a2744688b) (leaf 0x13a844))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xb7d68236)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xf05d9256)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1f61ec3986b) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x17e2ec5b8b3)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x17e27c4781f) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xe35bf37c)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1de39c718a7)) (.fork (leaf 0x1a22c448889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xc7d8830e)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15e2b45588b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xfedf625e)) (leaf 0x1c234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 2 2 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 18 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(prev h 14 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1ea1d432835) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1de33c5788f)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1de39c678af)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x144681286))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x12689c)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d2394628a5)) (.fork (leaf 0x19e27c4788b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xb212422809) (leaf 0xc0d7a2f2)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x7506a)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xde1b435863) (leaf 0xf85e925a)) (leaf 0x3b86f0d019e3286308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x10ea1b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ea3cc728e3)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1c22844f891) (leaf 0x14785e))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x1298a2)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xb215429815) (leaf 0x122814)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x15a29416825)) (.fork (leaf 0x1da2b45282d) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x103e00260)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 20 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(conC h 6 (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfa1d439855) (leaf 0x10d613266))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x2023c440871)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1da3945686d)) (.fork (leaf 0x1ba2844e895) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x2bc3783f0600be1682b01e) (leaf 0xdbdb024a)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1e639c71863)) (.fork (leaf 0x19a2b44680d) (leaf 0x13b846))) (.fork (.fork (leaf 0x103145) (leaf 0xbcd722e2)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x4e01c)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xf45e1258)) (leaf 0x19e32c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ba3546685d)) (.fork (leaf 0x1021fc2f83f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ba36c668cb)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x14227c4e891) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xe65c5388)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ce31c53867)) (.fork (leaf 0x16a2744a893) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xcbd9031e)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xea1541a815)) (.fork (leaf 0x1da2f4568ab) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x1308b0)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 63, 15, 111] (by decide)),(inc h 12 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(prev h 3 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 19 4 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(prev h 15 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 7 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1f636c698cb)) (.fork (leaf 0x106a0b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x17e2dc578a7)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ee3d479873)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x146685508))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xe0dba24c)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x14224447889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xa213c25847) (leaf 0xc4581300)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x11620c05803)) (.fork (leaf 0x1722a452889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xf61bc3582b) (leaf 0xfbdf025c)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1be35c6785f)) (.fork (leaf 0x15623445883) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x11a804)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x14227448821) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xecdd2254)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f23a473869)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x123896)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1622bc1882f)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xee1d439863) (leaf 0x106e06262)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 13 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 21] (by decide)),(inc h 21 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 17 3 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(inc h 24 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x133836))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xda1ac32863)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1722844c889) (leaf 0x142854))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xd95ab248)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e6394718a3)) (.fork (leaf 0x19a2444680d) (leaf 0x125643484))) (.fork (.fork (leaf 0xca15424845) (leaf 0xb9d6c236)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xf25dd256)) (leaf 0x1a233c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1021fc3d85f) (leaf 0x1368bc))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1be35c678c7)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xd219422825) (leaf 0x128820)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ce38c53867)) (.fork (leaf 0x1a625c49883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xc9d8c240)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xde13c1780f)) (.fork (leaf 0x1762bc558a3) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xffdf825e)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 11 6 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 70 [72, 102, 6] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 2 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 18 7 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 7 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 22 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1dc39837) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1be35c4f897)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1de33c5786f)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x145683504))) (.fork (.fork (leaf 0xd619431843) (leaf 0xdfdb824c)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ca31452865)) (.fork (leaf 0x19e2bc4780f) (leaf 0x12d653278))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xc2d7e23c)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x2402803004003004)) (.fork (leaf 0x1622a453889) (leaf 0x14c868))) (.fork (.fork (leaf 0xf61b43582b) (leaf 0x12e8ac)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1be36c6789f)) (.fork (leaf 0x15226444809) (leaf 0x11de34270))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xb1d5c2b6)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1c22844e899) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xeadce252)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1d239c72869)) (.fork (leaf 0x16e27c4c897) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd1d9c244)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x620bc1682b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x105603262)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 0 4 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 16 6 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 9 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 24 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x1b235c6a859)) (.fork (leaf 0xea1cc2a835) (leaf 0x10e615266))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xdcdb224a)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1da39471865)) (.fork (leaf 0x15e27c4888f) (leaf 0x12964b276))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x11d88a)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x5d03a)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x12d82a)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x14622c41803) (leaf 0x1378be))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1be36c6b8d3)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1822844f899) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xe75c738c)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1aa2744c895) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xe615429813) (leaf 0xcdd94242)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1422741081d)) (.fork (leaf 0x1da2f4588ad) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x102dfe260)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 12 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 15 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1021e42c839) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x17a2ec568ab)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x14227c4781f) (leaf 0x148689510))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xe25bd24e)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x16224446889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xc658523e)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x12222408809)) (.fork (leaf 0x1d22e454889) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xfcdf23e2)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x2023846e8d9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xb5d64234)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1c629c51883) (leaf 0x149862))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xee5d53a8)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x141852))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xd5da4246)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1722dc1c837)) (.fork (leaf 0x1622bc5582f) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xee1cc29833) (leaf 0x10960b264)) (leaf 0x1ee3646b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 14 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 21 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 1 5 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 17 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 25] (by decide)),(inc h 25 4 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xea1cc2a853)) (.fork (leaf 0x1de2bc558a7) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1722644a889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xd85a9248)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ce39471863)) (.fork (leaf 0x19a2744888d) (leaf 0x124e42274))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xb8d6a236)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x2023e460881)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14a864))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xf15db256)) (leaf 0x1a233c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x104a07) (leaf 0x115623444))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f63cc5d8b3)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea3cc72875)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xe45c124e)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ee39c71867)) (.fork (leaf 0x16625449883) (leaf 0x133e604be))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x120810)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1762b45588b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xff5f725e)) (leaf 0x1e234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 2 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 18 5 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 14 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1f23646b899)) (.fork (leaf 0xf21dc39837) (leaf 0x110619430))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ea3545a895)) (.fork (leaf 0x1822c4578ad) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x144e82502))) (.fork (.fork (leaf 0xce19431843) (leaf 0xdf5b724c)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1da39452865)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x12c651278))) (.fork (.fork (leaf 0xd216424809) (leaf 0x11e80c)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x2102202402803004)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0xf95eb25a)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1be36c6b85f)) (.fork (leaf 0x15224444809) (leaf 0x138840))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xb0d5a2b2)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1822844f821) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0xe9dcc252)) (leaf 0x1b633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1d239c728c9)) (.fork (leaf 0x16e2644b893) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd0d9a244)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x152874))) (.fork (.fork (leaf 0x1de1bc3582f) (leaf 0x131832)) (leaf 0x1e636c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 20 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 0 2 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 16 4 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f23646b8d5)) (.fork (leaf 0xea1cc32835) (leaf 0x10de14266))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x2023f44087d)) (.fork (leaf 0x1de2bc4782f) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1da3345686d)) (.fork (leaf 0x1422744681d) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xdc5b124a)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1d2394718c5)) (.fork (leaf 0x15e2444788b) (leaf 0x128649276))) (.fork (.fork (leaf 0xce12423843) (leaf 0xbdd742e6)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x5602c)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xf55e3258)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x20220430841) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1b235c6a8d3)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1c22844f89d) (leaf 0x14685c))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe6dc638a)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1aa2d44a893) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x106151) (leaf 0x121892)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x13e25c0f817)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1508f0))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x1025fd260)) (leaf 0x1b635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 12 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 19 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 15 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 2 (by decide)),(pinD h 8 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1021e43b859) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ee39c5b8a7)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1ea3cc69873)) (.fork (leaf 0x14227c4b88f) (leaf 0x1448d8))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x12781e)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1a224447889) (leaf 0x13065927a))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x11f80e)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x14620c11803)) (.fork (leaf 0x1722c454889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0xfc5f13e0)) (leaf 0x1e234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1be35c4f85f)) (.fork (leaf 0x19623c45883) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xb4d62234)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1c629451883) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xeddd4254)) (leaf 0x1da3746688d)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d239c54869)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xd4da2246)) (leaf 0x17e2ec5b83f))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xea1cc1a833)) (.fork (leaf 0x1622bc5588f) (leaf 0x154878))) (.fork (.fork (leaf 0xf61dc39853) (leaf 0x1328b4)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 1 3 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 17 5 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xf21d439855) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xee1cc33863)) (.fork (leaf 0x17e2bc5382f) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1da394668ad)) (.fork (leaf 0x1b22e44c889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x12589a)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e639c718c3)) (.fork (leaf 0x15a2744680d) (leaf 0x126645274))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xbbd702de)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x12c8a8)) (leaf 0x19e32c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1c23746689d)) (.fork (leaf 0x1021fc3b83f) (leaf 0x11762726c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ee39c6b8c7)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xda19422825) (leaf 0xe5dc4250)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1de39c53867)) (.fork (leaf 0x13a2644a893) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xc214427811) (leaf 0xcad8e240)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xba1540e815)) (.fork (leaf 0x1762bc5582b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x1005f93f0)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(prev h 3 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 15 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 7 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(prev h 22 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1ee1dc39867) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1da394568a5)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x2023c4778b1)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xe05b924c)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x10d18f) (leaf 0x13d84a))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0xc357f2fc)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1d22a453889) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xfb5ef25c)) (leaf 0x1c2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1922a444809) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0xb2d5e2ba)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1822844e891) (leaf 0x148860))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x12a824)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd2d9e33a)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0xde1ac1782b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x153876))) (.fork (.fork (leaf 0x1021c437831) (leaf 0x105e04406)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 21 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(prev h 0 6 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 9 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(prev h 24 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1c23646b899)) (.fork (leaf 0xea1942a835) (leaf 0x134838))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x17a2744a81d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xdd5b324a)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ca38c628a5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xb212423809) (leaf 0xbfd782ee)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x72064)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xf75e725a)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x14624c41803) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f63cc6d8d3)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x14227c4c821) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe7dc838e)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1aa2d44e895) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xced96242)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x7a0d416825)) (.fork (leaf 0x1da2c45682d) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x1035ff260)) (leaf 0x1b635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 4 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 20 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 15 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfa1ec3986b) (leaf 0x114621440))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1722dc5a8b3)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x17e27c4b88f) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xe2dbe37a)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1de3a473867)) (.fork (leaf 0x16228448889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xc758723e)) (leaf 0x1f62f45d8b3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x15222414809)) (.fork (leaf 0x15e2b4558a3) (leaf 0x168eca592))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x12f8ae)) (leaf 0x1a233464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19a2444688b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xb6d66234)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12b826)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1422644b889) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xd65a5348)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0xea1942a845)) (.fork (leaf 0x17e2c45782f) (leaf 0x15587a))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x109e0c264)) (leaf 0x1be3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 14 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 6 5 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 1 7 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ee35c69897)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1a233c2884f)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1d239454869)) (.fork (leaf 0x1422644a889) (leaf 0x13e675282))) (.fork (.fork (leaf 0x104159) (leaf 0xd7da8248)) (leaf 0x17e2dc5783f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ce394718a3)) (.fork (leaf 0x19a2b44688b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb8569236)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x2023fc60881)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xf0dda256)) (leaf 0x1a233c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x102a03) (leaf 0x11562326a))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ee3cc5b8b3)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xe3dc037e)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1de39c71867)) (.fork (leaf 0x12e25449883) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xc8589310)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762b4558a3) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xfedf63ea)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 2 3 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 18 4 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 14 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b235c64859)) (.fork (leaf 0xf21dc39867) (leaf 0x110619268))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x17a2d44e895)) (.fork (leaf 0x1622bc568a9) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1de39c6786f)) (.fork (leaf 0x17a2744681d) (leaf 0x144e82286))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xdedb624c)) (leaf 0x1ca31461845)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d239462865)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd212422809) (leaf 0xc157b2f4)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x79072)) (.fork (leaf 0x16e2bc53827) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0xf8dea25a)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1be36c6b89f)) (.fork (leaf 0x13224444809) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x1ee3cc738e3)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x14227c48821) (leaf 0x1478de))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xe95cb252)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1f23a4738e5)) (.fork (leaf 0x10e195) (leaf 0x140850))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x122894)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xea1941a825)) (.fork (leaf 0x17a2b44682d) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x103e003fe)) (leaf 0x1e636c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(inc h 20 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 16 3 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xea1cc32855) (leaf 0x10d613424))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x2023e440879)) (.fork (leaf 0x17e2bc4782f) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1422744a81d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x10615f) (leaf 0xdbdb035e)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1ce38c51863)) (.fork (leaf 0x13e2444788b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xbd5732e4)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x4f01e)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xf4de2258)) (leaf 0x1de33c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1fa3746689d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11862926c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1be36c678cb)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1822844f89d) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xe6dc6250)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1aa2744a893) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x2a0340380600a213826048) (leaf 0x121812)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x7e0dc0f817)) (.fork (leaf 0x15a2ac4682d) (leaf 0x150870))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x101dfc260)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(prev h 12 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 3 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 19 5 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 15 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 56, 104] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1021e43b869) (leaf 0x13583a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1de39c578a7)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1f63d479873)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x144858))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xe0dba372)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x16224447889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xc4d82302)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x12620c09803)) (.fork (leaf 0x1d22a452889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0xfbdf03de)) (leaf 0x1c234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x15623c45883) (leaf 0x139842))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xb4561234)) (leaf 0x1722dc59897))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x14e29451883) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xed5d3254)) (leaf 0x1ba3346288d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1d239c64869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xd45a1246)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x720dc1a833)) (.fork (leaf 0x1622bc558a7) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xf61d439833) (leaf 0x107607262)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 13 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 1 2 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 17 4 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 25] (by decide)),(inc h 24 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xf21d439865) (leaf 0x10c611266))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xde1ac33863)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1b22844c889) (leaf 0x1428d4))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xd9dac248)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e639471863)) (.fork (leaf 0x19a2b44e88d) (leaf 0x125e44274))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xba56d236)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x85)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x12c828)) (leaf 0x19e32c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1021fc3b85f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1de39c678c7)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1f23d4728b5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x1288a0)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1de39c63867)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xca58d240)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x7a0d40e815)) (.fork (leaf 0x1762bc5588b) (leaf 0x14f86e))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xffdf83ee)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 11 7 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 2 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 7 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 22 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1f23646a8c9)) (.fork (leaf 0xee1cc33837) (leaf 0x11161b268))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1ee35c5b897)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2023c4778d1)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x145e84286))) (.fork (.fork (leaf 0xd619431823) (leaf 0xdfdb836e)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xc357f23c)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x640a813024043084)) (.fork (leaf 0x1722a453889) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xda1ac2582b) (leaf 0xfadee25c)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x19226444809) (leaf 0x11e635270))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xb255d2b8)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1422744c821) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0xeb5cf252)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e23a473869)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd259d338)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xda1ac1682b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x108a0f) (leaf 0x105e04262)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 13 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 21] (by decide)),(inc h 21 3 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(prev h 0 5 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(inc h 16 7 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 9 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 24 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1ea1d439835) (leaf 0x10e615428))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1da3345688d)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ba2f44e895) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xdcdb2362)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ea394718c5)) (.fork (leaf 0x19e27c4888f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xbf57723a)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x6a054)) (.fork (leaf 0x16e2bc538a3) (leaf 0x160eba296))) (.fork (.fork (leaf 0xe21a432829) (leaf 0x12d8aa)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1c237c6d89f)) (.fork (leaf 0x18622c41803) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ee3cc6b8d3)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1c22844f899) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe7dc8250)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1aa2d44c895) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0xce595242)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x14227c1081f)) (.fork (leaf 0x1622b44682d) (leaf 0x151872))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x102dfe3fa)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(prev h 12 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 15 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11462126a))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x17e2ec578ab)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1be2844f81f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xe2dbe24e)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1a224446889) (leaf 0x13e84c))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xc6d8623e)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1322240c809)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x12f82e)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x2023846e8a1)) (.fork (leaf 0x15a2444688b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x9611421803) (leaf 0xb6565234)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1662ac51883) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xeedd63aa)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e23a472869)) (.fork (leaf 0x13225c4a889) (leaf 0x1418d2))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xd5da4346)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x20230440841)) (.fork (leaf 0x1622bc5382f) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xf61cc29833) (leaf 0x10960b414)) (leaf 0x1b235c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 14 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 6 4 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 1 6 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 17 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 41, 25] (by decide)),(prev h 25 4 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x20238440861)) (.fork (leaf 0x15e2ac5382f) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1b22644a889) (leaf 0x13f677282))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xd8daa248)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1e6394718c3)) (.fork (leaf 0x19a2b44888d) (leaf 0x125643274))) (.fork (.fork (leaf 0xca15422843) (leaf 0xb956b236)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x2023c460881)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xf1ddc256)) (leaf 0x1de3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13683c))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1da394668c5)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14585a))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xe45c1380)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ce38c63867)) (.fork (leaf 0x1a625449883) (leaf 0x13466127c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x120890)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762b45582b) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xff5f73ec)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 11 5 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 2 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 18 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 14 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1f23646b859)) (.fork (leaf 0xfe1dc39867) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1622bc56891) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x145683286))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xdf5b736c)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ea39462865)) (.fork (leaf 0x19e27c4780f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x11e88c)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x610a212422843084)) (.fork (leaf 0x15229c52889) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xf61b43584b) (leaf 0x12e82c)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19224444809) (leaf 0x1388c0))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0xb155b2b4)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1822844e899) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xea5cd252)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ae2644b893) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd159b244)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xde19c17827)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1528f4))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x1318b2)) (leaf 0x1aa34c62895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(prev h 0 3 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 16 5 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b235c6a899)) (.fork (leaf 0x1ea1d439865) (leaf 0x10de14426))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x2023fc4087f)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e23bc738cf)) (.fork (leaf 0x17a2844e81d) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xdc5b1360)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x19e2444788b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x11d80a)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x5702e)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14b866))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xf5de4258)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x12622c41803) (leaf 0x13783e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ba36c6a8d3)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x14227c4e821) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe75c7250)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16a2744c895) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe615429843) (leaf 0xcd593242)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x4207c0e81b)) (.fork (leaf 0x17a2c45688d) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x1025fd3f8)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 12 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 19 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 15 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 8 3 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1021e43b839) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1622bc568ab)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17e2844f897) (leaf 0x148689288))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x12789e)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1d239c718c7)) (.fork (leaf 0x14224446889) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x11f88e)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x18620c21803)) (.fork (leaf 0x1d22c454889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xfcdf225c)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1962ac45883) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xb5563234)) (leaf 0x17e2dc59897))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x15629c51883) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xee5d5254)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13be704de))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xd55a3246)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0xee1cc1b833)) (.fork (leaf 0x1de2c4578ab) (leaf 0x1548f8))) (.fork (.fork (leaf 0xf61dc39833) (leaf 0x108e0a264)) (leaf 0x1b235c698c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(inc h 1 4 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 17 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 25] (by decide)),(inc h 25 3 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xf21d439835) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0xf61cc35863)) (.fork (leaf 0x15e29c4782f) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1da3946686d)) (.fork (leaf 0x17a2844e895) (leaf 0x14167b284))) (.fork (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0xdb5af24a)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1e639c718a3)) (.fork (leaf 0x19a2744680d) (leaf 0x126e46274))) (.fork (.fork (leaf 0x102145) (leaf 0xbc5712e0)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x87)) (.fork (leaf 0x1ca2b452825) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xf3de0258)) (leaf 0x1de33c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021fc3785f) (leaf 0x11762744c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1a233c668cb)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14227c4e899) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xe65c5250)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ee39c63867)) (.fork (leaf 0x16a2644a893) (leaf 0x13f84e))) (.fork (.fork (leaf 0xe214427811) (leaf 0xcb58f240)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x13a2540e815)) (.fork (leaf 0x1622b45588d) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x130830)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(inc h 12 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(prev h 3 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 19 3 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 15 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 7 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1ee1dc39837) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea3945a8a5)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x146685286))) (.fork (.fork (leaf 0xe619431823) (leaf 0xe05b9370)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x12223c46889) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x10114b) (leaf 0xc3d802fe)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1622a452889) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0xfb5ef3dc)) (leaf 0x1e2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1be35c6789f)) (.fork (leaf 0x11e23445883) (leaf 0x11f637270))) (.fork (.fork (leaf 0x10613f) (leaf 0xb355f2bc)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1c22844e891) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x12a8a4)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f23a4738a9)) (.fork (leaf 0x16e27c4b893) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x123816)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1622b41882d)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x106605262)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 13 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(prev h 21 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(prev h 0 7 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 24 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1c23646b859)) (.fork (leaf 0x1ea1d432855) (leaf 0x1348b8))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1be33c4f88f)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1ba2744a81d) (leaf 0x143856))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x12681c)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ca38c62865)) (.fork (leaf 0x15e27c4788b) (leaf 0x13c848))) (.fork (.fork (leaf 0xd212423809) (leaf 0xc05792f0)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x73066)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xf7de825a)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x18628c41803) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1d239c728e3)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1822844f891) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x129822)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1aa2744a815) (leaf 0x13866927e))) (.fork (.fork (leaf 0xb215429845) (leaf 0xcf597242)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xda19416825)) (.fork (leaf 0x17a2b45288d) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x1035ff3fc)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 4 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 20 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1ec3986b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x17a2ec5a8b3)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x13e25c4781f) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xe35bf24e)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1a228448889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xc758730c)) (leaf 0x1f62f45d8ab))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x19222424809)) (.fork (leaf 0x1762bc568ab) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xfe5f525e)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e639c728e3)) (.fork (leaf 0x15a2744688b) (leaf 0x12363f272))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x11b806)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12b8a6)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f23a472869)) (.fork (leaf 0x1722644b889) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x124818)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0xde19c27847)) (.fork (leaf 0x1622bc4782f) (leaf 0x1558fa))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x109e0c416)) (leaf 0x1ee35c698c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 14 5 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(prev h 6 5 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 25 5 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x131c398879c8a0f265c0a383db089514161ed83dd0c2d140e402829d101514060a3837289ff167c18b44fd932e167430b44fb8e762012270c4e10e1913de490892309c706cc4cb44e18d62137e35784c689b31e64525879c899322344478316898f1ea43d1831a898b14b44c844c3866210ac1fe44c190ae21844d744bf902612fa25cc4b90fde12fe40b831a897b14c44c8442d885610b434644bb81f203ec18c44b993361fac15187ee896f0b6416b831488b31f2422c44b59c2e389a227c44f18fd12ce2278c7c8963113c63d44af889e31e2256c44f18ed0d9e1b38b9689570d9c5ca449986ce2e4a249c367172112461b38b8e87f30fe45c4448d87f22e1a23bc3f9170911d61fc8b8288e70fe45c0442f885e2daa238c42f16d111be2178b6688db10bc5b2446b885e2d8a234c00b16b511262248b0888cf1124583446588922c12231c4491605103e2078ae8886b10d456c4461886a2b5a21bc43715950fb621b8ac887572aec1d583ed1559117e1d58aa8851b2624146445d906a294c41c445b8fb2116642f883288af157c22ac561135d114639388e50ea903be0778992889f31cc0008c74889b1a5434b86990d360c6c3df87c3135d112e0d78996829726340a4814a887301e4038443395c22b8c043c4df010e266a217cb5f06862d821fccb7d16fe05262d18997029216944cf43eb96da27845b7436797160d1c5c6435396962d2458f89d91641002e586800b088a11245a2835315f22c2458c800b0892103c5a28353168e2cb45978b1f16422c54583844b15ed0d4e59b8b3515de2754578400b889a113c2248b0b088a2bf421c8aed086a2b7c219836707d60fe42178353001638947118a6e8017002c53e435386a62a2a217c42f15290fe61fc8aa287d70fac559436786ce2b0a219c43315a1113e5868b1c889b1124222840f16622ccc58f8b21161a2c645848afb08972ba457089cf15c50eae1d58a97063a2a621d5c3ab1535112657f834516011116207843915d5103e2228449081e0fb41d58abd157e2adc5558aad154e2a6c0ad8a98889310dc5664445886a2b6a21cc439086e10cc5674439886a2b7221bcac500062b1a21acad306822b52219c367081e2b021b3c3eb06ce2ac21f5c3f907d62a821fcc42f07f22a4a217c42f0866388c7108a6c8867002c53d442f86a62a22207c36707da2aba1b3c3eb06ce2a7a1f5c3f907d62a421fcc3f9081e388470f8a6a881f002c53c43f986a62a1a1f6c36707562a721b3c3eb06ce2a3a1f5c3eb07da387c70e8a6887db002c53b43eb86a62a121d5c367151a0eac1f58e1b1c3229921f5c00b14e50eae1a98a8086cf0d9c1d58e1d1c36299a1d5c00b14e90d9e5418353931a29fa005c98914e100260048a1700150d460048a1500150d3e0048a1300150d360048a1100150d2e0048a070015001e00489fb0015001600289bf000d0d1e00289bd000d0d1600289bb000d000e00289b9000d000600089b700050d0e00089b500050d0600089b300050c7600089b100050c6e4c7898b13550c664c6898913510c5e4c5898f134d0c564c4898d13490c4e005898700110c46005898500110c3e005898300110c0e4bf800a860324b400542f79256002a16ec87900150b6e3a98006858f1d4400342c38e9e001a152c74d000d0a8e3a5800685431d24003429f8e8e001a14ec745000d0a6e3a1800685231d0400342818e26000a13fc70f000509f6384800a84f71c1c00542778b72001a13ac5b7000d09ce2da800684e316cc003426f8b5a001a136c5ab000d099e2d4800684c715dc00142578a1a001a12ac50b000d092e2848006846b141c003422f8a0a001a110c503000d087e280800683ff13fc00341fb89fa001a0fbc4fb000d07d6264800283a3131c00141cf8982001a0e6c4bf000d072e25d8006839312e400341c7896e001a0d4c4b5000d068e2598006834312c40034177895e001a0b1c4770005058623a800282bf11cc001415d88e2000a0adc46f00050566003846d0009055e003846b0009055600384690009054e00384670009054600384650009053e0038463000904e6001845f000104de001845b000104d60018459000104ce00184570001046e2268008823310e40044117886e002208ac435001103a6219800881cf0fb400440e3863a0022064c31b0011031e18c8008818b0c5c00440c3862a002205fc2a5000902f6151800481770a8400240b9853e001205bc29d000902d61408000816709fc00040b184fa0002054c27b0001029e13b8008814b09cc00440a384e20022050c1630009027e0b08004813b057c002409b82ba001204cc15b0009025e0ac8004812b055c002409382aa0012048c1530009023e0a8800480df046c000406d82320002034c0a90009019e052800480cb028c002406381420012030c09f0009017e04e800480bb026c002405b81320012023c097000901160378000807b01b4000403980d2001201ac067000900ce03280048063018c002402f80c20012016c05f000900ae02e8004805300cc0004027805e0002012c02d0001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x15ac219846107da1ef422f8aa513862a9a42bc46516422c94586843690a72c7c5928b0d086d213669984f71a6920664cc86c914761b32409c2a705520c52406c99702e6050422545a39322122c2d147c19066294441c462b93420efc1de89790f81149e4cb813d037a06e2195cbcf0c562f4201cc32b062900b601c802d0a4d03c6078899288f30c743ad84a308f11ef63de8ab88837106c6f547f3883637a2232c465168110ce2198ae48ad715ac57947ef983a1a7460f47eb93420f2c1ee8321077d1fa669988191a691a8e60e86a3183d1f9e43189928fcb1dfc247804313211f8e3b288348fc318d40ed831b000a0c623e8cc5904d6315a3e5cc2b183a27e460f47c799c61eac67247c5932203344eb80ca8f871bdc36347c18eca20ca1eec92307ba267a253c14706f5016602c84a7132506de0db89968f7f09ac37786f1132e264c1f4805708951bfe0a186ef132d0f0e1f1816907851bee241877884d7266437f826b0df6265a37fc6ff132516ae27a854288d316ac4d14445932e168430b442f85f220644cd437786ee267a207c31d08f10fe62cc86970d150fae3e987cf062d0b4667182d119c90d9e41b8a571065002e1f587bf06ce0fe421a8b7b085e002c586840f162a11a41a98b28801711a41a98445165a2d0c0058b5c8f7f05c45d243eb97722edc3df83eb17511efe21a8b77091a12ac238c171174510d623887bf08ca2d0c21a8445165d1efe5ac8465167e2cd459b8b571696276c5a44465886a2cac586843787562c4221ac3ab081e2c5a1d5c4650f7e1f0421a84370f7a0eaa3e0c43315cd1efe2b58af48f7b1ef44c98ab5094e2ada3decab500b22ada3dacc65000e319a3d9cc9f000a32823cbccad0eca32ba3c8cd6310ca358220fc41f133a37144878dc2883f370c1e68dc48837107c6f3841b1bc9107e4ce841f1bce105c6f2441f883e268a233ce0706a23822224ce0f00123842222c40f163611242b5844515f1103e23387910866103a3c8c56b15ed10ce570843313220214571417197322e6c0b889a08f1f324439f8c928f1b020403e899b108a26423c5c50d062e1d8441947858b421bbc3474783827e06f40db4753932e070402584e2848f30741238c1e8ad72bbc27c8af083672d245a585710ad60c6a0d7c75f109212043bc4091932e06bc04881b28ea3122c42485768e9f0d1418c474d86520a1c1af474b882e24c420347498d321a5c26347478f6a26ba3a2c7950f3e126c3a1831b0f5e26ba3a1c7ad0f660c6a23fc47f08f118666d4838f1b55073e4cb86190d6e073c18d46b18d661ac429a47418fd2266a0eec1dd13591ade4cb861704ce1862359c6b30d6e131a396c9970e02166c30b4417882e1c9620d899c8807100c4d1472393261c7637b85428b8f171c4cc441b928a106c4d147199326151438381e18aa20c6a0efc1df03c20c5238ac73d101d14be29789908e2705a4254c129037a066a02cc4a900b2265a388c99d07960ca41aa4385870a0e1c18c470f867e0cf418a470b878e0f3c4d647098f7a1f1c18d4707932615140fd85428e0b1fac4cd4703915a2672296c80f0a5a201237ac23306311b9e04180cc8adf15b42b789ae8dc7239c47188e111ca0c6c2b386bf8ad226ba357cda911d236aa1e6c3cd13410d66095835885570aac1de46178c2e265a33dc9a1077e28041dc467790b2219c4d7464392ea1f94419463f8c8618fc4d7450d8fca143233ac6570caa19ce3ae83168cbf1f8c3ae88348cbb1f9441a441f9bca379c20f89471335191e352869f135d13de414882306350f964cb84f707ca19064f281b48c7b1aa44d7462997aa2faa313cc1d046e307a312c4e90d1903ce07989928c4726642df86d08c43268419883d90bd5187e3f9899a8c3724941db427f84fe1d7441d46018e7a248428e45fd93420cc4140c3db0bd509fe13f82810ef117ee4078a2b101916be42485ae8bdf265c0dc89e709c517b646b8a4b11b5160e2c1857c876f26841db8a09077517ae1db89a08bd3374c1a68dd48bcf247c39a85e7135d16ce42485b28bcf208440745e583ee08842a6452d843e14b22efc327080d17663ac883a8baf36a46d588f311ea0c6a2eac25f01e9174607a89928b9f0c6c39287f28a6f14dc4d045bd9a0e346a2dccd6d069635ba2b0cdf10ac116de50284048b6b0c9c1ff45b38eb220ec52e853a8b6326644ba86cc8b5f25d43ac88368ae715cc6fd45618ae637e2176c2ed1335110622085608b5b238c47089ae8a230c8c28845ab880e27d41fe45a991b2267a2d3c2a5058e1dda2d1c9910dbe14aa148c29105361dda145c28b0b4516963c787870ef5168e396899c8b2310640f184028b1f193c2be4511934610ac288455f92ce157a176c2eb13fa0bb22c3c99707c6138a2bdcda9071236aa20fcde5083e379a2bcc79f14421e722bbc779149e1dda2bac825135d15ce6fa834f1bed158642487590a75157e2d086868a7b1e9c484877a8a1f1d6428741b98372265a29dc869106d14de4868915133a0c9c1dc45358f4a1e9c4d7453384aa0c6a298c7370f290d661ac89fd06b514464d181e30a2114b616d831a8a4f051c1ed81ba8a3b1e5c52787948a17264436f850a897312e44cd4511882a1012287c7d910be20f2286c7e3062d10ee1a7843a880310044d1450b9322212429445098636)) (q (ReplayFast.packedGroup 6 0x266a443c88711120c5a457c5350d3e131a456c8870e6e2282367c9990b7e1b6436748ab9332172c22940cf932203544e680ce915336246cf44999afa356424c48859a6e35223f0cd0f1a511f466878d228f7b33a467f47b5997e334a3d9ccbf19b11e5e3da87968f1f308c61b45e9984630f22cec2b71819163e5fc8c0c8ad72fe4609406b80d62faa0b8c171178d12d65d68bc6895b05c45e0446d975a2f0222fc45f1166349222fc45f1162344222fc45f115e340222fc45f0fa233aa22fc45f0f66335222fc4b508be11b42568c88896b1e3c660445f896a117c4568c4e896b12444558c38892311cc4548c2488e70adc4428c0e856f0adc3de8bfa856f01ac2f48bec80d711ac2488bd6809b006c00e8003132612ec02680f3056e01aa235c17108e62f0a21cc341002612dc21c4171883e05c45d744438c6207543f044318b92220c1a1859d0b0a163a0a6c43102990a3e221828e87570eac46943ed87562cec1f6856b16a1107e1d5846b096a2cf220dc41f083522de20f88b6916b22d445b493d9b4e36da49dcda51b6d24e66d38db4926f36946da49319b063652497cd831b2524b66a884b0925734c46a249299a5e3512492cd311a8524666978d42922b341c68e491399be33d2488cce119e9242666f8cf6920f338467b48f98926332a227cc43089d23b6622844e91bb306c61748db983230ba46ccc1b1861235e5f98c048017002c5f148d580162f82469cb3b08d50eae46983ab1625234e5878b26889337fc22444ab9bfa1122246cdff1c0511c66fe8e02886b10d45e54437886a2f22005c43500162f32219c433176110d646984710956123421b843516f1234e2198bb4919710cc5d944499c0211222b9cdf30ae5106e6f1841a916f378420d47f39bbe1fca20fcdc1083d22d66df841e896736f425947919b7612ca258cd5f096112be6ae84ae8b73356c2dc87911acd16e62dc8d7291673434458ccfd115f339c3e8ccd10f671e3c65e4493991e124a23bcc8d08ed11d664584748f2f321c236478f895a1e5c3d98c850f1e32523d9c7b319451e5e3cb8cb0889f3154227446398a6118a230cc5108c11ed6626845e895b22b425687b518961f4462d47b58f6a31a2456cc3511573084454cc0b110b2fdc3decbe90bd32f4c248cbbf08e705c45d5446b969e0fb20b8c56b02e212442398b71169a11aa0b8c171173915ae59c84b5961e2c8a19bcaa7066d119e5528336889312d422484671c1911262248e14896b12d42b584671c1515ae2248e12883f15ac6e8841f1b9115ae2f48dd8896712cc6e7841f1b8d12ce2f48dd6896312c43c88d6a896316e46bb44af895e1e446b444af8b7235d224cc4990f22359224cc5b91ae1124e24984990f1e327224cc7b31955124e3cb8cb888ef11dc249878f1935124e3d98ca888ef1e5c65b447588ea11dc3c78c9888ef1ecc65344758f2e32d2236c46d08ea1e3c64b44758f663292236c7971965113e227846d0fa2318a236c7b518e1118e25984630fa23182231c7b518dd118625884610fa2317a230c7b518d9117e257845f0fa2317222fc7b518d510ce2198499086e2dd423b443382e22e821f6c3ed092611d42368b7287db05c45cf433788c615ac219846107da117c3de432d866e267c196888513391d1e6e583dd1b991d1634a86990d361a5c3a287330636126c3cc87430e8d179e48c85e689c3001c36a84e087cb24841f2411d868605cc0a0811c8e2f00043b087390e2d01c61a0807700e1229e4cc86f70d8d22961a080ad011a01c2371c99912ea1b1a2efc9a30826177a23fc31d08fd160e1a1858286b326741c383588adf2384471856f0dc5114600284508987130c4d140f58c6207545a58b490aba155c3f0810b132100d64c98035005603d2451c19713ba0662055c3450155101620289a287fb0ff44d14407880e268a1b9c373133d1c36003870c8c3b18744cb42e785ce266a450c0010e2d0d361a6892e913f22bc4ce489d91aa267a44cc8dd133d225e46b899e91270d3c4b64755800a1d52448c8d3133d111e46d899e86a30d4422340d181a22642294c5291321223e29589908d9b1b344cc46c98d9226623f8c7f113351fb63f6899a85070004141487d869621f21aac355133922361a1811c85cb0b944cd42e985d2266a175c2eb13350bbe177899a863f0d2c18f45bb868e16ea445c34100e1032e065899081ab03544c840cd819a2642067c0cf1321034e0698990806f0c7401b41b5836a265a1aec35d13390d5e1ab899c86b70d6c4ce437586ea267a1bec37d133d0dee1bd899e86f30de44cf43ef869a0fba0d8c1b1132d21ee001806a877f0efc4d043b9877226821dec3bd13410eee1dd89a08afb0d0c2be4279800e09e21e0c3c1134121e6458899c90eb22cc4ce4865916a267242cc35112f90026004898090af24dc4d146cf8d9e2662429c8ab13391b4649d89a28d9724e44d140ed81da264a075c0eb13250ffe1ff89a28a8f151c4c944cb8682132a2a5c54b1325150e2a189928a9315244c945458da22662237c54513251196365899888a71b1c4cc43918012114a1c5c38b072226b221bc46f08ca2d4c5aa8b4b16920d4c429846516a60d4c5a48b4b16aa155c59b8b3b164a2c3421b48539322040459a8b3b164a2c3421b446588ca214c42b8465161a10dc5938b0f08c6) (ReplayFast.packedGroup 6 0x107e2478337083d0d4e247833706a50ade2478337056e304a46bc00b11ad22d623388b48837119c20d48b788ce22da259c46709651e46233879092631d1c498492f8e8e24ba257c855095d12c642a8d5309612c063a38d7e8e571d1c6c0428b8e560a2c4cd4aff932203ec02080d48f8705144464031832a00c40cd46b98f86266235ac6b90d6a0c6a491c9230bd52bf606989c101a12bee1ed814308952be605d831895ef06c44f681b895eb26841f181750bd52bce25289210f292bc660e8245183d2bbe4cd8083083a0b92576c9a30cb2257c42b45579696155c5a44aeb9b6236cc3578d991b392ba66d489031b5520fe42f883e95cf1d7c4218834846701f4119820a95cb051c0db4a93883a2a4a571ccd71976330a570c4671b462aac49e88b70f222b7e2b98add8fe6158456d4a3d8d1228f434343ab8de2195c1d54a87933e17b439e85ad123a2242541c7570eb60c5a46ac8e90732267a005c48f11aa002c5dd8aa0801710dc0054747934235e41968d7a891f2db40988b6e88cf1d1c4d04337866e2a944c8848f08cd202e4058a87133521566ab8d55150621544c84adb9c0a112256cc4ef09952b5e1958ba895ab0f641b94ad3807e0f2c568c12f0329240e481890106352b3e18283071359274e4e9899c959b127c2074acb969604045a4429f853e111a564c2c30536201a563c05315812b164af8969080d2b0e161829b101d2b0601f8036957f212c41d4a238a8e06842a14983933a0c6c4c18727058e1e02508c9910aa212145088a23111d28a62748a288aa7154c2aa89ae942328444c8471993260c6c24d8718957b264c2a784e90a8d243e3bf8781091e06541e6c90f079a267255dc28715710a863bd82a10ef12ae614c82828ab702fc17f8318853f0a7c44845598ab615644d74ab787960ee2532c4c714ca0c6a55ac09f06312ace1e5899c9563131c18d87270f01286e50d878094d313d434942cb85960c621e2c3c51359087e4028a69101e087c18d4aaf89ea2012556cda3127a290c555cdb11b6615ec6cb8d9c9527020c5494aa982921a3a553cc1d0d4e307a312cd271a750fb626387490c490eae277868686a70eac1a983ec954b119c02183369547330c66b447f894211fa066cda9120636aa017c0d1005e0332550cbcf038a2f424e5c31911a601044e54a9f90fa26ba4ffc99f06ee27fc1bd4a9d9b16367254dc6ab063529fe4cb84450b4229fa54ccbcf0c6a2f4254bcbf517f909ce4cb85950c3a09cc3484a95932e165434782730c392a4e0978202952330743558c1e8e0b04bc1ad426d8d1a09b434342358c3e08d43824a8f811602aa524c79914921e6a546c49b0f312a2e5e7863117a12a264cf8d990af624dc6d08db114852a1e640828b19052a161438314950735544288d56901732043958c82870713b440582570d190e061c183809503203c10f88048aff15fc2be4a7f83461872538c69514e1286e50d877e94fb12944c94a7b8b16239c42949cf8d2e273a53cc041063129de5a58b4914eb042c087831894e715f418b48118e622042538c69b135d29be6958d3e80e701cc4454a6d9a7e3532535c3d9078129a6398880f05861e7a533c4c706361cc43cf4a658e4e1df2529cd8f14a336846d84a4f885e0c62521c8b50f2215cc3f984710ac212aa1c0c381135928ee34c831a946f2ff460843298652268251ac4a50c0114ce4c984f51016140c2998546945b10342034a298d321a3226dc4db0fe9287634c84ed0d1914be4c9886f132613d42528542839b2644242877b13ce0734511852e942f134426542718e0609c44324a1588fa103a13bc5950d2e1a3a137c27704de1a3a509c54b145211ba2e7c72903971de40e587808973266c25c84bf09b6173a508c4850aa214ba505c9a1079619ea504c9930a9e13ac2a34a0788320ffa1e1c3cb078528064cd8729129e1c124fec48b121a1de24fdc4f109951c962d084f512ce1a1a210c4210e49279e0e681cb111d27964ce89711305086610c821d0895278e36c862293c31b644d386d293b70f741f1879493b30c5c4db840e93ab1a3c346859509d2131a4e9c58b1206214a4e7c5990d1d272e0cb89df0339270e0b48280915f0f741ec87948227131c35288ae8223044c08889ac937f114c51c86cc937b13a42a7854c9377265c49084449373120420749b78b96172418b49b58652265c4d9c5cd077126c60b6831493571bb437e85ac93531c1c23781cd12e117b62f6899e839f1e543cc829b039d269e2e285c3062d2696241840e8dcf00fc37349958246263e0a1888c931b048c0b2888c9317264436d854f09ae2124262498983fe092c2a34987933a253c394889e8b07170c2c149858636131c399879e9307267443288750e4e162c18d42a590ea0a9438149819082211c2d6497f9102220c18b497d8e3e22824bdc4e90d3225de3488a350d191c86440872092e32394473831a92db0cb41908331133a250c3654087810e2642320c9970c82138a390c7210e2d0ca61dc89ed078100e619480388dcf264412786e692d7268c20c81e7080516462c889a292bb07ac0f4831492b3268c20a81e507fd25461438282928f1bb436a86cc84b7096c36649458282223219cc33b06720c520c9c19313d206524a0c19d11a706f40e083189167020c1734851861221444cd48b18106))) (q (q (ReplayFast.packedGroup 6 0x202e6248253188d10d6405843510a62f1221ac43517b9214e5e78bd1177a27c45dd43899b520e246d5470390a6297c38149b3936626622b1c55d0ac60c6a5d1c083049e080c4f9c9f304012e8639b84a1062d2e7e27a8a22973b266437785cd08a52e6e421884b167a02ec1734295852a0a0a5ccc73f05321e52280c99f085614025cbc75f1429281e4d184b7140d29ae1988a6a958f05bc563489f91e610e243ac99d113e291c43a4b95932e05a42254b93838606fc4d644d389a6132a030c80514aa201a02ec06100ce01740554b919a2e36c45c7cd2b1b4234fc2578b4c96ff2ea425a8bd917b62a845dd846c92c7258c00449d1932e12944e8481d8fd234ea2bac81d0ae927e6041820293a3265c38084449357274410549a98fb2218c4194931983a090460f48dd9296224a46cc8dd11b2307460f8c1513f23022110c88f044214a2497cb5b08c91d1e4c989ab13511cae3a3872a896312c43954475896224ba230c46108e910de21b8bdc901710d45ef472b8e5624c2249c72b1b2111de23b880b0926333257dc477199122ce23b8cc681a7264407d88f301a51fd642787f4823f266c20e88b281df047c0774af793321bdc2a24ac7815e2b1a4fdc17315f50c961928aba9387270c4d049b593c626624a3c9b5134122b64a389988fbf1f7c45649bf8ca21354265499582ca2652253c99f0856129a21cc00d0871263e1538b7e82cf01440b346198fb627ea23cc48308f117066d48dab0c3217021c4c39f071124ce19a898e8f9f2bdc4cb44e58c9a133c27284ca8b0326fc4cc457d8c9e16042e1857c8e431f3c390441796b6105c4998402896b1e5c25a4b8d92be1b425c5c9b70da52e264d1870f07fd1fd626e87f4970f12143bf4b858e1e0a0a3fac729129e1fd25c1c73d133d2e06198899e96ff0ccc55c44af9a9a12ba5bec5850af92dee4cf88e50e6a225a5bcc3e307792dde3a3892e82cf02bc0b38ac096eb1abc4cf4b7388d62c0c3148aa117752bae5ad8b64938f2bac3f4899a81e3264c07889c70ba10176023805d040d2dc63b0876316cd0a36145828c960334ec2dccb011a9616e25b7c6df16bd2db65b3845296d723ec6d54b6990861f8a033c06500d2081a030c06100ce081a5b3c6570caa0c5a1bdc021003e0064118837a95d734cc17f8d34820b008400f8b4b169229dc08289910aae264a56dc99d1b0a362c6d1893d116a15cc56d85610fe62bac3c84b658fba217c3e04b638002269a5b0c99904a62d7e2328a410d9129b66958a6d095d280e2bd85d7133d22166718a0319c91266442849895bb36346d18ae1127a361445a88a90ae636cc56e4b5d8fba20ca56ec79115b919ce3af86728f3321a4252879896b725e44cc4b59932621a42a14b5789da1aac518c68d14621a2a268c4d10c9a1a8a57ecafd13212ab6101806304112a3e60487ef14a7304461347bf93222c8455647838f221cac52946ff8f06265a37ac0410382067a1bdc4bb151d08c611886f481730dcc05c837a8d5b1f5c3ed83168d471f6c27984ca87931bfc3df40ff983a307c35186ad135d03f607e80ff071612ea1e2c3c907891f2e61687cb181230425aac7d910c61f025a9c8710fb21f025a8caa715220c6a2e0c395135911e62e084788d6b307435a8c1e9657264414380cf11e702b4057831487130e241ce899f063223cc5954b4f9a7e36c46a68da1095e2d363958d8e968f0f8c22548598dba242c42c48b1908622c459e4b45828a27fa5a1c99f07b60dca5a0c99f07b60dea1cbc39711d2267a59fc99b05122732076c0eb13ae03b24c7c173131d2cf6425884305d52cee42f88049673257c49f49cd93360bbc4e682e896670d2c4d74b2d826e04cc596899896631bc43434a33909620d2043c99f113228cc44b4085810a021a597c90300060c6258acb1513312cb636c89a70d912c6658c89969657000c18d4b298e7622823c5c45b10be1d8c3c5460190be18024e2c997036a27140db4b2784d61d4a592c1231647093c1014b1d8eba25f238ac85f0e2923de425884305cd04ee09d89988eab23dc3aa4b1b89e626da58cc04b162f097c225450b9322122c2854b158dde22aa161c87f12b624fa09dc6ef0d9d03be09d816d1119016e077805b01d5076e3e38cec83971e040e582c3063507565e78bd103aa076c18c41e18a9e07822a4c99308de289c2a44b138eb2212441b4099840602641034b11829216841bb4b0f81fa03fc4d64121824204ec44645b59346104c2da4b0b80ce0184100496b93462c2c19f896b0e1d2c2e4d18419080a101c0f284b692d712dc4b5430986121d6441d4aad86a6107c5658b34954b171425089a4951310641734a4390d220ca496c997027e06f40da44ad92361e9c524448f933225d440c4467891e119c556448f933a119c6d1893d15d6290a035c48f177626445528b21095a265c3148ad700d510ce2478bbd132e2ea45508433178a2f62465c467151121562338a428e8f215449644998e8e215424c45b990aa16e23cbc48f11951246405879688eb202c23a4337891e0cdc2488c3c88ef202c23b48f9901623e221bc48f086d2c26247843282e30cdc2478170886b123c21a459d891e0cdc2ce4473891e0cdc239445f866e202c247845e960f0cdc24784ac960b0cdc2478491186d2c0e247833700d511ae247833708d5) (ReplayFast.packedGroup 6 0x18a464e4cab8082067261fcc3f17d90e5e6d483971b5532a632486db0d992f665ec8bee994f2a645a8464d963e26445d48629161a2a2c0d9444388862f4226ac4d50c9932966768c529947115c4b84ca188da18a264fc1e503ce0c5264ecbff089d2b666898d268c9b193456c4c9b8b32239c2c586970b75294e5fa8a52993324ac644cd3f16ee12bc63d49dd926e34ac6444205840a27741034c978c522ffa64ac6290b1d324e61e8c270c522bc40ea454b89d2152a648cd27191f33b46298d12991b31740028b5099172f3c5e881d5068a18c261ecbff187932265a78854990f00140d94c81969a37746404c3b88c22ffc61d8c3d98122a3c6088c3c990b30ec230488b8c522ffc608407580ea222a641c231041932066d08c7f9b6231f63c88ade8067070401988a298f724dc5a68a5194a2215263cc4850ef509366d489031b55065e126819698ef167c5be4945862e128420746b383d22512024c6b3009131d64cf859911ea2272639c95311312e5e24a8b96937f13c44df4c718dee1ae451f8464988f311c4ce47bd8f6a1ef2076c0ed13251be637c800898df049c44644d38cae134a636c953135d31ae261899e98c32eec630899698d321a441d41c7838e1312269c4f309a5319e129854498c32c1c6304c658946103a427c4dd109d318e0f28c5498c318a456b8b0c90e721cc0044c5f957a1c62318c6310c6a0c6a2a5c15702aa07842a58a1f1579317660e8245183d316e4cf8971113217b43998c598b320c6a62bcc1d184d3156091888c807716642f64037807600da617c8eb11e226ba60cc4810a510fb64e783ec8f371e6c50f879e8f631ec418d4c0794fe0c6a5f3c7c910be20ea5f2c73d17c9102e4d1840b0846101a3d7c6990d2e29c43d7831a97cb21bc27a896700c11fce392899e8ac31fcc2b04bcb908a1f245b9c8631075232e5f28c18882330bc2084467985e124c23388cb17952c365f28b0d16e52b766178adc889f2f9c617844e95b730bc56d4bf3985e119a570cc2f15c101ae5868be500d5245661788ca90ab30bc42a47bd97ce1ef219bcb0d17ca0cda405cbe7122916f65f385bc82e32c340b8459d961a2f942ce4473961a2f94239445f97ce2f94586880b08bd2c1e5868b06960b2c345f28b0496072c345f28b0286a72c341a9462997ca18a215bcbe5161a0ada46bcbe511ad002e5f2800b17e6301a2b9cc2f0ae51586617856098a72f9c6814bf197ca2fc25f7cbe517dd31465f38d04940309240df819a909f213c5004c4f825e10541af46b190de126c53344df90de12843ca40498d62137c29a4037809200da626c9a3080e27dc1ff4c4b933e165c47385a894771a5c51d4c49824a2232623c12f082a0d52622c99310de282438c4adf985e22dc56f4c438c4e3022481c397068a240a003c007135930f66148bf50b1d30e65f28b0d160e18a4550423d847a26b22f4c5e908c1080e0938202986f02fc0508318986b13bc6114a4d8e522932618c12f040522164428cce985f37b44b48dee97cf33e43ee8cfa8f97305c3e54a1984d61b3225ec4c5143212f2122c24504820c624a2c12512892f965f28be70cb7196c4cc44639a76118a612cb4d1b41308e3b08763062d26c60b789b08f1f1e3c2484c2190921d7c41b4c1b92421ccc3b184a30f350b1e14d82c7010d306658681d5020a2dca529cbfd14a50b6e19384150e090a7614e82db010d11ae5868993166e2b2c2354809901229644034c13879a0eea450c3170d5a22823dfc1270239107e586841f0f7d303e252886f0f4130364598cda8e83266c42784dd0e81302e20983270b6a27dc2034c058fba16d23c1c4af0f051c164ce83cb0e092fee3278651062d295e04189908fdb266c3a08a570fd9107e20f83530aae2cda5fcc4810ebe21243bf4a4d9336210c30f45a98b52293422347258e021c925f1c99101f62f8a5fbc9990db620625c8c461184e30ea34fc69f0b75118e2dc8d8a85df04941aa406585ce0194177446190161182227c80b11b2305c2278c2b11f230fc48984630b7a22cc48c8cdb16ee33c449b8d0517222152248c80b09212fb6405846291db202c4764beb9016113a208cd97133e124c6d08467127a362c42a8d870d5e36c2206c40d08222e4a5f4c869039d0d46208835097c7264402080ce97c326642e488a697bf268419883bc8ceb1d7c33a4b398fb22ce25eec9a106422f5e1e583bc86ff051c1bf4a5d94ba20ea2d9c8690b65215e4d189750fb2215a369c6db0da52a5e61587cb0fde2a5a101c41d04050e5e1cb88d506310cb619689a097ab127c4dc4bd392d210ac44e4bcd932e165c316861c84e709cc5158a948c8b2f3c3228bd08d6f265c25286f70d6d1ede67187b719c92f2e6c28d8a965f2354597452f8a5e1c044c94bc98ec6128c3ca4bc7933e224452f889c9787210c3ac883a93c719244cc86ef13c50d866cb83611b312f064318bc087131c042d0869285a336a46d588f507110b2e6718ce505a20b2a535c9a114d627ac3104bc1862e1d7c41d4bbf90862eb25dcc975026a04cc3c54bb7800a0c6a597c397165d2ed604d835c976713c42a14bb1933219645ce437b80fa0dea56acad5133d2ebe4cf814716852d564ba8b54975b217c2ec4bab811603c2384cce30e1233925d3c99f07d214025d2c5670ada175a4f8c69b0d15)) (q (ReplayFast.packedGroup 6 0x15965a585651691356e64f8b0491c72d9c59847bf8b3e15f2052c0a5036911be237870711c50176118805d0631077e18a81df0f7d2e364d18659171935664cf8147168104360868318871f0e541c789ac9aaf05a45ee46fb8ebe1bea04dc09b04012f5e12f8506897f05a45eb44599846116225cc8630f81091e25c84bf048d350e0ba8d428c1b0524306844a87df278c5de423f848608fc18c439b87360fba4cac1e5132935565508bd89aa736e43c84a41827e2d02344c68914821a2a164c2c90eb21eac3c04b6b96d636a2038c1e700e135464ce858911ce21e26a7c65b0a89017603e805c994713c440248e391c2238c6514d4d80b2015c2a14d4b83ca079c4094d4988560dfa6a2c6d917f61b22637c8430ce620ea5d5c6f10b5505ce0b981e5028631ba4ffc99301f22eaa2c9c99f027e0e1c4ff457f8b2615fa6a1c1730629298e3688a630d9534e66138bec976f1a9c5db82449a6f2c84698c58f083e32ba697c04101f621ea0fec1ef03fa1002694c353083e2cdc3598b209a4b26dc4754a7792ce29da671c8b319c512ae0a8858b0955348e374868e9a43019c18c4d118eb2192468843dd87ba268252ac991164211aa4e5c01b13951d0652a87409397006400e89ca9a3b33c440544918f1e1fbc2484d198922167468c4d1b86a614ec59b4d198fde1e3a68bc729188d30f64008a3c95a30f343bcc7290ef11ef61938a0a84df265c4cf85a114fe1a1c137868e8f5f333c3e387bc84df07fc13747ad95222bc422147098f5a1eba165c2cb068a1c22547cc8517fa2a3a223cbf518122f6c51b8c3c853f093c568426f888e0a7c137831a94fb29f45ac435f879604bc20e835e96a32d440018c5c891b13a43484449891a112268ac9990db633e25a7c9371a2621546968b4e99db33b44cc4c89923232225d9c6ef0c9233d2277c4ef0a8528d64378a3495e71cf44378af288fb11f418b461f8dee2ecc4db4235894626e20e5c2350396187a688c8690de225ec263898509361362687caa70365306e2638c1b063534364a988dc9a0f2bec66d48a38082228a1cfc39f0e110d460f588a484b309641a84cf58b2a1a5c67a4445888a265a40bc5350af1136e40b84da9a0b131c533849d149129ce218831692c726dc539486b92e621ac4b14a2b94561a42681c16d18a934060f18a06997f2ddc65f4cff92e626ba660c5bd17de3302222c9b7088a0c5a338c25319f1111625186ef088912ae3248a3b0ce111c623884aa99fb267c2d08c50891f266432986db091d33ee4cc897511d533e64cc86490dde151267bc735178d33d63488a2b04ed18be5478c848c5b18b431789ae99df28341ff4ced86a6107c59b8b2119d71b6c57b4ce9849e07e43e24ce786a611b2671ccdb194f33c45f74c939a3e1f4261ecc3d1926309c3148005194d338620c8083040d04465a581111691333665d87f0996326dc60c4c7d90be2f0a628c99f12ce1cf45e34c4197ea2ff42b58c3c944b34b469f41d7979e075c5e847f18f661f1c652449197ea11cc3c78c430921091e51287f0846705ec119423d983a307c123823c8887110c5e74b2f9b522cbc6d54631979e18c45e8493d89262b6c6d0857b1b6224f463e48ed8b1616ea2a5c54b1325227e0098015113d11de476847697d72fac23b48f991da23e22b9cbeb11f112362b9848c88e315cc238480b98a2202a5f8cc511a312fbe6288d16886f10dc5f84435886a2fc25f6cc4117d92f6e5ed8bee995333344d148eb91d62662638cca913311b1e3638998983331c44cc4c0b983226425eacc0b13451f4e2e58bd4855b1d9415646b39962266226ac7d309a90cbe19786b28f63220c3d8484f909e266a25ec4bd13212a963af89b885b70b6c4ce49e393c6266219ac75b154903be19a80ee93f727ec4cb45838caa220c2cf8582986f01a461b4cdf808203ec0e0804b10f5303e4cb899310de129460786b70e0e131a66cc843107d33562198bfc979b195c27986ef0abd1bae4cb86eb179929de2cf8b30892b125450a456396962d242b18a76985f30bc6d54b3189ea2cc2669c4ed0c9532ce2b7887d0b592c1620a83fe85270a4c1414075811201d2248cb0509212e964b386ef19651be64b086f891d71bbc32484528d7f36a46d588f11b56175c5d288eb0d7d334668f844e93bb347c69344619a3e277219bc33708c132266958c88999b104c25b8c4c999725c444c464b8b3e192c34545a9932613d44cf8967157a151c51189710b5222642cc873503c133260af8316998f1ea424e87a084eb09d444e4cc1923234ac5bb8d3f197f12bc65ecd97133e26746c286af18f5294649b8a508feb12fc3fa4cb98c5215aa65bc85f179132d64b384f50e0232ce2d08a3c9383066c4e08198886710cc5f743ed87da1e6a5bfcb7f17dd314e6778c5299631bc46544915969a245263fc7ef184d31de2638798820f2d2c0838b4893bf26741ae89df06ad1d3e4bd89cf06350e7e1a382ca873b36a46d585d7073e0e743a74563800a158a570c99f11ca1ccc44c46b382ca1aca075c25f01d5232e6d08ae1127a362c6c386af18fd1b1e37886c6832f06fc0cb47b7892636823d8c64b18ed193658f8ba90c9a18a400288ca8a53338c67287b70f61071e0e38528995f2ea44cb8bbd154232820edc1db18a532b666b8ca4987b30f43138c26993b) (ReplayFast.packedGroup 6 0x26b26fcc921198d37963d484d8951b1ea4546477990861de26edc9a308260c8c6bb447b88f6125c2074cbf9b0a34b44958de3197d370668988559a5a24ac5bb89371bca215269ec5b91927324c69e4dbd85f21c520efc28703bd26962e289a499df268c67784029aff26741918ab5933a0c641c28ab49adf05240a3868690cf25cc4338b128c471bbc3114af593420aa457a4d5b93420f6c19883be820708ec0814d178516345a27ec997094a248427e4d5780b212944964ceb84be015c0dd4ce9933a0f2c1ac4c7f932212ec6e0831895cb265c1ed8ae49527093c549412b825606f44e04b0583d207ac40949b9960a268a45fc75b137122e645f88b90a3927be26384d8886f10dc5e7843516122ea44f78bd085a71eac169487793260124263887713112c0e3398c7e848f091c4cd490f9436243a19bcb03066d12ae6ad89a282b305642554cd999d2264230fc61f13250c3e1878d7e97af2f5c4cb49ff93fe264a5dbcdbd13411ce64408738832b1b7c0ca4b2991022ca25d5c3db1aad12fe25f89a0901b20344cb4a4d949a26625afcd6f13312b1e3e48cd894f72eac4c94173867605ca11ac5cb04690c1e675899884b30c1c12c491f94f6267237cc91f0df11f0e19d81e90f8516de4d185b707f91196232899886a30b641a84073815a01ca515ca2b0d1d205640a899a94c72d7c4cc46ab8d562eda3e6c2a9158d134e3e684d2937f1f344df4a4f949e34ca4becddb1aa9245600e801903a91fae011801f03a902d605880b506e51d2e4ce8d8712290d6e49087eb133d00c61ad803103351336266897c878326842f589eb07811b2e4b4874a8503268c4d08a630d96267c19682809bef350c2fe4d459a8a2662557c967155d37d61a3884c9447288c18d4df39332269c6a24209826216141044df1933a10744ce82870e21025e04b83189993098c6644c318e7a276a55ac28913bd1dc63b884c70eda08824f9c12f083a27cc618435f86420c641c2828906bd293e69a89c7149d1c764c9849f0e3900c60188ab4809f013c271467d8cfa201a6f7c26b00b2138a508ca11063527a6142829486af0a1c1ab410384ba040c13c4297852e267a116c06900be08b2015c1b70056112a232c465147e114a447c60d036327a40d844c58db6223c262848509ae25c25c6c14908952bb62a181010a9929864d189750fb22e345308aec970b2e1418a435180f20d42435c6f1123a21aa6f6c3c11bd725e44cc4297852e2e9a6f4ca710c9225da6f3cd2d12562ddc49b88b5089215843c88de59b6236845a684af1bc727746a04de1879a0ee26efc421128631326edcbd906562dfa63bc75918ed372e4098620813b372c100809d01261f3a01ac09109c600d418c4dd9903e209c4d74b45933e10ac5a24bc1826e04cc09a8bc09baf25a44af83fc96531c7c5944d0f9a32343c3c7436586ca0d726eac7e91a1535d64cf8d750631374e5ad875908b537464cf8921178d0cde19b8c848bf7217c2fd4dcf810a020c2854a41933e0c641c28a408a63217c2984dcd9a7a16e24ffc25f13fd2e0e1ed8b829b97023c04b87ce9b93218c27d4dc7909211724fcc9970632234c04989c49147020c5928d628e2f228c18c450d849e27e209fc99711a60c6409f89c48993132418b850d0e2d37163b283bc9b8726440de88d30976370603f8afc9ac7204c6b1408980d20c62039c08900e536fe4ce83cb05df0bbc4ce493f9286221c49f4dbd87c612fa161c943058536ee333869285871f641614db7879a0ef26dac9990daa1ba43664daf836a05243208da6914f229c4cc4da78de228f2453c9b7114d31064cb816907c631026d2c991049e01043e248fb91c223ec4cf83d906f91c464ce812f0e2135de6bb89a29b3f2d6c4ba8c4c9af3265c1f18057101911366bc87b9089904264c8807f060a042406540c985d603240554d558f2e265c5de8bc51aa9305e5fe8c17152d33f64cf892119f9011e023805f05d1018e034806305d131fe4d28316814b016425280a4866f107c3cb8bc517b22ffc15b8c7f066d2b7e3c88ade9b37122c48685f0899719442654d95932e06dc05c88d2880b10644bc89750809364e4d1841506460ffa6c8c9a10666270a617c7a9170d2c8e6178da881d7264c04680ea80ef01dc5914d8f98b21a4a6c4c28911a5360e4c98b3715962c1a6c0c99d06420e1438241df8072077a6bfc6a1022535f64d0832107b60efa621ccbb0f5d2b7e45b8adf0ac225e4238497d89ce132a39cc73912f90656129812f0329215e4d1895b10ad2b4e1278ad298830704027864094bb2974589493d90921f745d645e99b3224f44cf4337883e1e5c5e28bd908da18a46208bf508e60cdc62185e89af7196c2c04d7994e21eec2264d77885610026bac385052e0df266cc75919b12c8e0978b229ae7264c25d8319011203c25dacbb506a901d603a8314813f1f2463e4095813e02540dd4075993e23cc03a4d71825a090410040a5814a112a6b7c6df0d911836135860c8a67218c2994d6d83c630226b5c5bd1231018642f806086cf21c41b34d6993f623ca6b3cc9f140d29363788a4c90e725844394533944614ca6b2c16911a606ea6b1cac7062935863e48c7c9abf1f2425c4a4d8cae16023f3c0570fcd25263e4886318dd20563e48949102a2932406c25f101935763b288431075)))) (q (q (q (ReplayFast.packedGroup 6 0x7c4263819d033623dc3f283cd09122ac2063cc1d047a07c417380c705d13a2e68d8e7b1d1325e42034e83885608741b94ced97522c245bf8e7d19d9191e37786469cdb25a47364927975226445908acb083e2c342fb86c7166d191e1ee8e7f1752196c2f58b5b0eb2346c5bf88570bee114a1adc3dd1cfe2ea432d835b004e01444cb85eb16b6266437787591a36114c5bf85f710ad0d6e1ad89911d0600fc0578b2117522644565841f16fe215c5868b37133228842fb86ef0cb61514129856f90d2264427a809f15da1556067899a86b73a0c1ee8e7f13323a3c6198c851cfe0f744938a2112360d6c377865b09ea21bc4de854d0aa2155465087651d121424589859512de154c3238e8a86b72cdc1a98b7f0dde0c7432d80251d12217c5898e6b12f21f74356835b0b92166c4ce8d150ade27d40f1801d158a30ec34381ff02a2200453e4e8f8bd62d6c746c85f16253a2e4ab8692994317ac5ad8b128bef182c2fb8bbb17a23282744c00f001a204c4d04e839cfe10cc42b8caf06a6107c59b8b211d062c7a743c4c71d0b31e45584e83932e059c3b289990de20f7410c831d0cb613d43b18e6b1092391443787dd0d5a25e470b8e830a8a098c598896908d13a0e28b85250a4616942a64b17932e051c58b4e7f9cfe3a0c219899910ae32bc1a98b37166a107c5908b1f132e059c3b2831d0cb621244d08331133e31a40f18c5794ee1ab2472c99d0e4e2394432456f96fe2fd40f18bfd181215bc60881ed18ad1f9671d87e49d073a0c4ce832713413a0e4d0833119f930be61787a9090a38ea316c62d06993a063568e6a9cff327c19e89a09cfb182c2fb8bbb17a22f0a61dcbf503c62ff46198c09182232146468c268adf30245d484b516fe2fd42238bfd08da30445dd8941184d13162b784c49283307457881ef12812f0e5e28bd889df264c277831687d70fac5e148e9986630fa432c8651339215e0f18c331875021e1968331010d077e43f8856823f266c0ef811e88770084011801d133a104c6bf438f935a10ec474838f133d14ae4c88aed01a107864c881e10a551c0e381899c9cf70d4c20f8b370b662c8273ccb1f161939de42f873710091cbe397871b114121164228be69ceb1c0427a8a3c9ce730546154e71820e3232737cccf0f8e32b22d5c9930e0216aa4d5cbcf17a218cc31b89ae841304c44d58208998332ec4598cc09c8f06bc4bf4de583c23762660cd85199e1f1c66d891319810da6196814906d2225a237c46f132527262db899a8fab04f40de89c887fb16dc1fe899b0faa2f0a264c6430991317e47288e718bd29f62f583bf0eca0f3442484c715621e740bb877a9353126c6f2476392ea26a2275c99309d6151c12a88068ec325fc5bd44fd9326218c4cb86f715e629f425287630ec213c430f84fd062d0b1e3af8acc853b267c39a829d058e11426ecc6db1c8d001e6998d3505ea001c6ec4e6d829208a45984e5f9cbe265a735c8491759301e4cf83dd07c622744cb8735136e301a511c99309ea1bc45114e6983521e7a103c215040d14ce4c986f109ea14ca281c4f510c6140a733c31b147613b43494a239c42218c1258a229ccb08546704e638de213d41364e61932e015c4cb81431cbf0fa42254e5d87ba0f6c1f1899f1106217c39e8ca312fe308c26f45af90be16ba72dc99f0b2e3742651c7db194529a63788a689cb3268c21585b685270a141494e0d862e19cc7064e579a660bd469a40e18e4e0c6a06cc0e101b22cdc5a48b0c9cab259c471487d8ff621f2729c9a30cc2215a728c801010d393e6ee8de6945f01641ee8615089521964328a2f10f139364258835906e296441a45f18b1a17c271ac32d1346215c4ba87d91c69284e5098992942f13c450b4b8d96fa10c45c64cc199e23302725cdd91a69392624d854c9c8f135c25e4c0587ba0efa5e5cbcb1092266c6028b728217042c03f80ca809f265c0e0804e9c8b1d6429d4961996a267a44cc3dd07810e4e39e8961123a22621c6c4af0b7212c42f440fd81fa0e341c98b0e9c87264c37b8a7c9c8304cc09a8c2310be1e5271fc317150608d271ec23f1c7a08fc11c83d49c7b0f5411d83189c77291c3bd4e39908e29c268dc41f1a3621245904e3790ae267a71ac96d133d38ce6948cae85ef1e5417b879c82eb265c0ba805117ad38c65ad85809c5f008463f4aad87b20f7428289b70ec214c2093c127002e327c20a8aac9c5b264c4378a7a96db1bbc5b64e2b993e0cf423441ff8d1e07fc3434c6b924231ac4d049a5826619cc4d2480f8e6a206c407405380b2014c0288601132d38a668886f1139d389e4d088130bd538964cf89670e7a2272711c4b71c4527264cb81b7139206e26e4c4f512ce3722711cbe5133538864c984f510c61bc42a34e1f862e1cdc4504e1d8b361bbc70dca3b145520ae4a7869b105623f44494e19909a000c5274e17879a0f741df4e15943a131a709c3cd0cf538464b4895f0b6d383e42089ae9c1b1ab459448df932e157c27689670b4209cc53f831b12e21cd446f426f92ce09ba705ca1d14cd3826263857886b30d6455a4a5b92d2296c2ef4935884224d42034e078eca17f2702c1491455380e4b48bb30b36131c51e8e01900215e26ffc1490d2137f6523877e9bf70f2c6be402d8382012c07d8041005a21ea1eac3d507c2) (ReplayFast.packedGroup 6 0x2dfc4cc865b018e264442b8caf0b9a30cc6428ba9096a0c1c0f1844708da2eec0b489a082b32cdc326846d177605a44d0406f80de031c73f8acb134205bc0b48999132e2eec2e686ef02b20f040d58b37094a26ec2528ba916122f144cc86ef1866321473f865b193e02c405986e310d23a0c2a2846909ea153421685170cd62c840d2844683572eec4cb8ba906a62dfc23688570c5201ac48a8a991a2a30ea0d2c41f08d905660b489970cb62d6c5ce406f818e2ea40378b3706a62dfc42b8999195e17340d58bbb08da19343148acb122a2a640358d15187501be1ee8159018e39fc5d48b090cb626840b483b113d60ecc4cc8c33132e2eec4d98c850dee2f14037830715ee078c223846d083e2c7c28b81a480df056406389a102d2265c4cc8e7f07660ec44f589b3177605bc0378ba90cb62c8420f8b7f08da215c64f8629122a2a6461d8869132e1bdc3ac81cf0fba12dc41d88431335073e27a886907ba27444cb84a50a0a05244578be917321cc434c8283191610b40e841a5932e12943968869034a073a0e8c0bd06ed073e4cb84a50e0226f40e74159818e39fc32d89a107b2352c0b489eb132e37b45ce40d99a9629aa063c0c701b205645fa81e503ce0bc40e88813134107463b28c33190a0d4c59b81e313321bc420f8b21181227d473f865b10d221245468c690fba3a2c0e88a67152226f461384a519aa3042178c0d903c627d40638e7f05e203641a98b3713321bc420f8b21163e29ac5ad823d0a4a3912178c353166e2664378841f16422c7c32d82f106a62cdc4cc86f1083e2c842528869137a21243ac8c7703a23a2c3ee883a85e3265c4e18b5b047a1494722427789ea21bc2a641d192d2398a0d2cc350a99056606c8e7f02b206944cc415986a62cdc4cb89990de2107c59086db047a21a432d8759109239ec63489a11ab61f741e683cb133a056429f82770d32074213bc1f9085a11a20acc353166e1bc420f8b210db62c7c4de8e8702b2144c27a854c82b305646ef86cb1cc507462168468834b03640638e7f083e2c8414d8353166e1c0443484a5137a1d644248e7b18d21f740d289a11a9629aa0d2cc770cb6078c234896904ed03665d48b7f10ae266465781d1177611b43148915153230ec06c8b370c9a2b2c0358e6b0fae069214dc6ef16b631c211ec65b16b61b320d2c6db0dde13444db8d4e81b32dfc4cc8857195e2ea40e88bbb08da18a454c891518761bbc0eb8bd1018e39fc32d80d9061e2664431823c81b3129443489a106e61d943cc87950e7e0a6c6458631147600843d584e9137a17940d2842d0a9a26442ae8255063e0ebc1eb83a507d60004244859b0be62c44338861905e2276412c804301b20e2a178c99b0cb61bbc2168aad16220e144ce894f05e11226377865b0c2e1a8c4db43eb932221a425289990dde11f432d8c9f11e60c7401284890b3617cc1f586710aa9122630c8aac86e7268443484a50dde2f3c5e8863303ae2a2c5d4837312f225cc4b783c107720f5c1e5818102fa26743ac8c770f320d144c584e9137a17943d5853503aa2bb42a6834f1296095438580d905e2266a1b9c6ef0cb622ac5f086ad09710c7e32d842d06e63a0c6ff42f18e521fb206ccb21019e0bc418280d9063d0c3e4d082a70552327a11ec6ef0cb618845ad88ab17c21ab43e041d196fe215c5d48aa10c5208f44c88b2108d6218c73f8b7f134207443b28ba910ae2a84314823d13222c842358999195e078c37780c70cb616944b9896f0bee25bc4b987650dde196c05982a70f321e943d3848912d20c3c4ea45f7993e0aa43cc84a50f2a1cfc29189d512d2233c5a18149145516963b288330b4a172c2e486ac8b4b196c36345238f4e1e94187c30f0c7a044a244c97512f211a223ec00f002e327a0e8cba916fe215c5508629047a2644590846b195e39fc4c88167193e00044e1865b16b6229c25c81d10d4508f65bf899910ae32bc0f186ef181239fc4d083db08fa39fc5bf89a107b6078c42b8caf0eca212411e8b5b106908f61df83cb079a267449e823c88fb270c1de8bdd16b60f344ce8c3318e232145fa8bfd1822309c1adc8490eb207c211ec84903e226643778c090cb630cc6428c2718222ff45fa8d15091e181c23489690d1e07fc0fcc6970e923a120f8caa715223a1a0d2c8cf0711066e013895c818f26641ad8e7f018e10cc42b8caf193e0f7432d819b06a62cdc20f8b210de22c7c32d89f503c606945ad86cd0a4a39120d2c353166e107c59086f1002e000400a8e2707821d940598e8b109221a44b48c691cc62cc427a87db199215344de85510a11066e1a98b37083e2c843788b1f07ba114c2a289790a4a145c29183c11c2e1d9463485a5105e13d42a640c79cfe0f741ad86471342248464f80b11d06302405480b30eca2ea46198c85018e39fc1ee835b0c8e26846a58921193e02c474180a90166000451087650dde196c676885713ea07e447b819b12d20fdc13b8e1710be287441d8509098e1f6c701847d0ef5066e5d48e8b0bee345467d8e89124d031e5fa89f50e22066c4fa8a2113421bbc1ee8ba91612196c1fb8427077e0f3c1e3809f10be031c6138c1117fa2dfc73e8353083e2cdc5908b1f0a8a13d428b854c83370dcc7458b7f096a2ff42238c1108da309c5dd8c1d154e2a440d281ef03da)) (q (ReplayFast.packedGroup 6 0x2ffa20fc41f09691e5e20f879686a70d4c25a472f8e5e0c5a137c26f133d00e601c89a087170e2c4d144458cae195422249bd9846387a4ddcb6d133126ce71589a2934b193c70e49959b96268231ec63d133d0cee19d89968a7f14fc4cb451382da144a3dec7bd134108262c2820892fb1f5c73b41df83be268a4a6cdd9132121664a68858928304d44d245178a2e265a1b9c37313450e4e1c9899e9223218c6514127801e049a39cc7570e711d6e5d589a0846b1d6c11a49079866107c3cb843513262cdc4678acb12fa24445f58649187e25044838b0d02762ea24c5c6ad0971261e3ae89858fae2ca241fc759107d241e5de899713262cdc5658c38892330cc5de8437181212446948beb1aaa241a4bdcbbd086e10cc4888c3317d630fc7198940874b23641d24961987e2faa1d2c3a517d5241e4838c3e92b70d4c3cb494198062ffc3e5492798121fbc739438989ea259c1c449118016300c46c490f97ea059c4b049079806305454b48cf93262cdc5658170915f10dc5fa800b18022362248cc090016236c46c87ef17ea3002239c4730921223e6678cd703b51d2e6c3892516ee29b43a54873909220d242bc99110a2034241cc535135e245c3cf4773932e09ac0a4888e8ecf173450543c58ece1dcc41d4035878a00d210fc6fd043d20be0418419100520761008c371399200e0f28b248fdb167c34347e59262386203bc015001a327c03b40d78a1a093c09483190976035a177c083164908be4ce812502ca0bbc6c489c083ef07dc117868c8fab131c6fe8e868fa726746f88ad306290f1612e826907891ed63be877b051623da018c35500611e663f0881c8e63265c490844486af0d5c4ce4355817a0d52318c97508b506c64cb83e9028e18c412f805703611cb65de8437001610cc60188d91642107c6578bff0f9630fc23b8913101633c466d8cbb11651c96431883a8807100c4d147119a161f8464947019326127c37b8a128dfb39a43ca46cb8eb2341233bc7950f3e01643a4844b0cbf09ac515465d9322122c110464d8c921bc44bd4635979e2f4448a824d0c6a191e55089968c8b265c5c9816913890c8e4d184150646078c6bb463d8b423742204c41906e6374c19884088c6f329462988850f690f9e041809887230c341f383908c6724543228c8c8c63265c02b83e9162d18a64cf8299174d17de4c988630b5517ce6cc8d2b125635045bb84af08ce2d342dc8a511a76033442645e5921a29922adc4f70006156a2ecc94319dd16c626384d9124212744c245a5934205a46ad45878a46348c29a455d9b0a362c56d897917e5155643485d88a17264426b850a8a7f015c2c3451782d2008c00f801b07b604fa289c33f18a914165b78998807300e45054489933a16144c3447d90063942236c96912b616da223c1b1089511064d1897903c6396419889a088070cc472c431f87960c7a200c91d0dfa25cc43943eb81f6035e02080d687af1294380827687731d7c3e943b382f633aa1d8c99717760cac5e143a5982e30fa073c70b135a0efc07389c087171f243ee899b08320dca1bbcb5b10710dce2018a0f08010cee0b48b46863f0c9c68b430f98c2163a178c7d5132d0a6e6fa8a4e85071cf44908bc883db392c69941d18e7a2cea059c0b3015223da0b3c33b1329031e4838911110a336a037c59b11c501ae0358b3506a62dfc42b852f195d01ae0638b3706a62dfc5d4885700d62a843148a551cfe26840b481d100d6031c59b835316fe215c657899917522a843148a550dde196c36d875905e2031c59b835316fe215c6578999175201ac550862914aa268473f829b02d2059c4ce81cf0eb201bc4cf865b050507465fa81e317fa30cc6048c11190a309c60e8aa7152207bc0f6830f1752007408381d11cf10c3e61d89a102d21d6442484c7090a243c3bd828b079a291c62342f1909225d432f865d17150a0e11a88491242217c5f3873d1cd6266c3cf8cc70fba1ab43d18bd51c39059e0638b3706a62dfc42b8caf00de33f2089cc2b1ada3052035c0c7166e0d4c5bf8857195e26645dd8ba908da1934565806b134218a454c891518760a6c36d8bd1179e01bc4cf8e7f0cb6059c4ce81130eca212411a809f133624f420982830b923452141c8350c6e18cc4ba896f1b3e177c4b487850d3619dc356883a8357267c4b38cf71ccd059e0638b3706a62dfc42b8caf00de33f2089c9a1079626cc67c40c7818e2c8420f8b7f10ae32bc037899f0cb6078c39240c78356265c06381691341031e14181ab0866215c657841f163e265c037899f018e0a0c0d5843310ae32bc4cb806f133e30cc64281e318121d944cc886b10d2107c58f86f11cfe196c4248d1b14ba31a44bc896f0fba11a44b482f117ea2ff46088c27183e2a440e88113003a136424d8c3a818f059c23e8e231cfe266443480c71866321418786db109226840f18c090de2196c11e85b11bc20ee43ac8e2b079625a44ce82f103e2294a187cc33190a078c604886917ea2ff46088c2703a2007461d875915190bc64e789a110d225ec68883dd1496301453e8ab2850706ac4cb8e7f134205a422081ce83a3093c62e80411281073e23e8af502b2005464f41ab80de078c32d8725133d05664d083e31c4d031e1ee8ca080df031c5d4806f163e107c5bf8857195e05640378b1f083e) (ReplayFast.packedGroup 6 0x265c4e1406189e60182147c06109e6022446388c312fe0abc4bf828d065a270c5ad828f1332192458a428f977a26841ed828f0fde30244bf88830112308c1468ccf144e351c030887f1bba231c46288c3065a2d6c4cc8c33092219240b48b2d175210cc25f8aa11612275465d89270f8e0fb461f8913166e30346738d1d192e30445c88cc319ae329453e82c905590abe65b8996855b361465d8c091b72342c6898d2d1256378c5bb84af169a15742dc87111d1e1ebc4c88b2115963462147c8c3118e21fc4d1897f0112220c611828d00c2268444089990e621a040b485fd16b611940af885f0f290a36030828f10fe268c4d082c913360d9c5ad80891102220c4cc8b6503a210641d78765144e018427c88c71192230c099831d0e621164204837110be32dc41a88731c82111430b884b1322057c156889f01062d84157831505ce2e6c101828c851f13cc4bf428d851e0a3222cc419193e11163b2883510e6295c05943678592266c3b2808900c2268443f89a3118e232446288c3088a0f6c1b3885f09e613b43ca879f12fe01640af845908560dc426386250cb626645ca826b1456114c352896f12e6161a312c06109e625fc18e887f065a281c4c646178c9219dc0b4445980c213cc4bf831d13420b244cd887f12d50d9e0448061118e230c1b344458112018446388c3132e0d9e2798cb712fd0b263e48bbe83eb015c30b4089811235844cd416389e625fa044c16300c221fc279897f01120cb42db8371063a281c4d08d0282c721fc4d1808913420f641968d4b078102260fa897f00c20224513868116b619e445581b0811307d44bf888310fe268c5ad8a2700c213e4044816303ea25fc5ad87c915cd058e4cd836702c6196c44f83f31321058e16c8b5b134222ac366845304a6058c28b8835109621244c880ad00f2227c01782c918fd0fce339887286cf0b644d0899916b613e413586ef132e05a429f867310e620d44c8884b015a01e444f8dc305930fcc5cd4089888a07d44418c2306ce0b2413581f512fe21fc4cc8b5b17322cdc51380611bba0cb422c865b0c9220d418e88491322093c0444459906a3024619899912b627444d083d91a8e36e44558581132e2ef42198ba9154212fc67389d51b0a325c46c8cbb0f9615cc4398843187e26445908d0b11662b2c2de83371a32330c3f887b314da344c54b8d2d1bc624ac2578475169a15742dc885f0c4a1f02222c99b03ea220c5ad845886cf0b2413581f512fe21fc4d189a116b6204c1b389a313d2266c3b289990c9221cc4c8882e86cf22ac4cb8166859307d44bf887f134226645ad8a2705920ed44098e61162a19241b38765106a268c4248991105d0d9e4f4899a859307d44bf888113322d6c4618367162a111443f89a3134207d44bf8b5b065a220c5138367162a2664324865b063a0f6402b816902ce0ef418a83cd0ce60a64164899b096e2eac204817b179127a63e48b68811326844d18419109621cc5d58991024604a40418d6319c212dc6d28b3d13d202225e4c37103752eae4d184190a1a21cc4c8436783ea25fc18e888310fe268c4d08b5b144e0cb44cb805713f60c5433989970532015c4d083d90a2e05a402783bd0a7e36dc0c0817d06ce0b5c4f4831910e620d44c8884b17390d9e4cd82c98e52210c1b382c8973b01fc3e241f580c22d6c0fa885f0f812e6627a80608c4b1fec68f8d350c49289e4c984f500c10fb651383ec8fcf1f9c6a64b7f896e0742410c893104a208418d4b179332172c60c440f8a86057c23241d18856078c2044061910601844c98869118a074435684a114f62662030c99910fe268c46288831102018458b81d11686217c3ee87c90d5a308c4db899b0946103c57d841919de2d6c3b7883696db069464a4b47803a323258bc99700c2220c58b89a110fe268c46388c503a220245a1885f0fba1f24611899b168e265c4d08168968f102420c837119de27145ad883710e6264404188b117360bfc469406180c22dfc4bf888318462db4462865b11921a1c379868b168e265c58b89a103a21f745cc81688e131c2451d4b9990fe268c4fa81e503ce217c4cb89a1118e230c1968b9d02b2352c5ad8db7106a308442389910a46020c5cc87a0973b217c3cf8523108e25bc41a4b9982b61ed2030c8c7118a01844cd4b8d9ab60f343a48b8b8e52210c3c04b7f918a2d0a5b7c5230f012db643f81e313452d1e43f89a3118a232432d81e316212d0e3ed81d09677217c3ed883296532d342dc855c8d97217c3654b1790be231c4628b1710092c966048c94962f26841ed899707b2231c44188c317921ab2588c6ef0d0d1a7e47386390d3d2c3624588490ef52bee490873d0f412bde1ed8d649567266432c8452909f304469c435386a62f645ed885319cd1d064ad8bc517b60ec45d48ce68c8f1d044cd432b896a325c5d4832b0c8d1d06394894f0e82213a1d2c8d7074925864e889d511b2249c4b04aad87b2301a2b7c6f10add2a9e4418b8c83f31a640fc417192b605c254bccf317dd2a2e6798bf0901733cc4054a7d99e22fc2063cafb018d29b657d8cdc916722cc0634a5d91663372529cc2917d9292e6148c84942730546164437886e30024f5c4371805002e21b800a886b10d460049d5886a300a4e8c435001515ae586856a8b1f2c342c744b5961a))) (q (q (ReplayFast.packedGroup 6 0x52430787ce84cf099c13a416b82d61192360c99f12ce1b0439d473987ba0f8c3cf472f8fae1ce22d4c44f0db616a44bc887302c21d745fd86cc8b5321242d487db175916a6424899f089e2fb44ce864912ce1d642d48a1d139e131c6178bf312e20c6c4bf872f0d83167c2f645a9933a33f43ac844f134205a44cf89670586268c424899b00b230bc2d486c1065a0eb42ff8c9b182a1e8c5bd8bf30b3e1cba60ac649188a399c12f8c148d8324f474684191b3d16a64ce8e6b0fae113c36d86490b520f746288cc90a8916a64ce8cfd133e0b0c49e885f089e1b6c4d0864902d201642a285a904be1b041f64c1582920fb25c3c1a9170d301e4ce884918060c6c3938e4711c9300e0d48c7898032dec73343b382820ecc44645ff80b217fc0e2864097ff0d446b14bed9342266c4cf844f157a19244b3816913d228744e78a0b0e7a1d6442f84c70f3e30141e54be78ca6268a55ec9a10a8239ac38dc7dd17a91c665508c968b53267c4ce8c5f02be25fc55e89670b5217b41ee85991992304c38d871894e7128c5394a038f0e1e4c5014bc9864e2f9a161c65312ea0b0a541c7ef1a711c6e38d88648d8308a42c8444f889e19443278a830d8221ca181c30318d92da64268d3a889f113c4bc8e8c954f346466649df817e277a528cd0b194d21b66528a8a8ee70f6c5f6454192ea21b2227c7c71a3e184c5de854112b62f1415689eb001609ac02c8d470b5e027c433885f10921d644d18ddd1336342c7358b13158e25bc4d08db918662a840b48773199e29444ce8d85089e15044ad8613177a2f1415689eb1a3e351c2d7886710be1d6404f899b1a1639ac4248ac7162625bc619877314a226744d0873d154e0f741ed879f0dfa1e9402486e912ce31445e48534954f15044ad8613177a2f1415689eb1a3e351c2d7886710be1d6404f899b1a1639ac4248ac7162625bc619877314a236144ce8ccf134205a45508db90d8637743e3800b11b209ac36d805907da02442718aa7038207143568a4f173e0c745d48ce7192e1f2c61f8477122616f448c8b7716d2342c4d081691b72141c6604b698c5e341c6538d2b1a7e12bc65e837112d5113e4cf8d990b4a0f6c5b486ff0bde32ec1e68185183e07045d48a4f19ce325c22780cd049a053c7434a5b92962082528cccf134205a46dc8ddd13461f1c19383cb17aa296c1df8d5b124e258447483dd133e365c37489130e7a16f43cf86fd0f4a1e9c0248535164607b448c8b7d194e34ac69f84af096229445a68d87178e2f262d6894b17912df665d8c0c8ee7217c4d0816916261b0c735809f133616bc4d187590c2601643c483e30f7a1dcc4ce8bf30d5a0d0c58e8b7d133e0cb45358af5054e359a5f9c84902b638ec5fc43f38b860fca2c9c5931ae92fc619189c294073394501463b8c76213254bcd07152d0bf669982fd1a69185e661861697df0db45f6c37108952fa664b8cb897cf0cbc654463b8c7607b25eec99f1502332a2a0cb370a822cd2501cccf19591afe50186bf1299185e536861697b7342c6e04bc98b322082341c6830cfe2f1a312ccc3095e29b4312487f8d5a21fa55bc9a1064e2ada5d5c9a1064e2eda5cfc58d1b352e66536803896e725c41b44b698de6038258ec88316f92b9e4c9808b01f217423abc7570fbd21b63ec887e801321b40044ae3862a26c45694adb97ee1bdc59086cf1752107a07ac6771776265c59a8991163e155c58380f485930b246c54ac78fba2eb254bcae3152d2ace59085e9166d2aa63138b9095132fd41b3437986f216e252ec7dd1bb5295e42f8308944f109c21189ac941b0cb41908e368fe3020c544403999761ecc3f88a971b81003e4d08013001e05b401c49e9864e38d2095c3cb0255270e4938bf5182d26364d083e30781232e6618a5c83eb01640fa473b862e1ab439d8b1c9193093c09783cb0deb05a437a48c796b620ca28fc0850a3e215a362c6c51065231629e89ae823b003c4ae811c910337944c8486f90de2aba43fc849107d214e66287b282ef05dc3be47998dde2aca2ecc3cb188d0de63cc871086eb267c1ba8a0d06f110864c988630de22e7a050c765106d026e050809a873710842ec41d383a60e6a1bfc3db06fd1f7e38f87de8e831a3451887730d1512fe6198c3e81eb325c5e88bcf13262cd407a84be8e6336a447f8daa8d4b34742ea880a8d03265c3a981c104d62aa44e24679883e0ec45d4467797761d02312cd3f1a56185e6538a970bab221466b408d9326023402b84bb015a17522f4c84916e512fe64b8ad709691166346860d0d11038634c86970eb216941e68849089a1dec3c0848501c106561e58194888f196c1358452883f107c5ec8bdb10a60692222cd851a5624ac5bb899d1b32349c6f18de7095e36a46d580cd0bd2102646a82c887db111c4cb43af8f1e075464a436799722e4452583338c4e2c92164c5b91c3234ea157c993166a155c58342ad97b22a8214cc49311962b6a146cc9515410226199829915a901860308b5b1106022446388c310be0abc04488c310fe268c0308b5b11060a3c1468a27118e0cb415642af932e32dc35687c0855b26841ed885f02d23a3c5ef89910eb22d9456387c1049e20d44cd86ad109610640418cb70f8a22c45cd8da5031204fc034820080c30a3404488c711860cb4030897f196e) (ReplayFast.packedGroup 6 0x9d64c88039186602944cf8db90f8e0b0c0b48d471a16266c02c8275064e0cf419f8d85075a029413a85ed07ba267c397832d0942125a1d6c99306a223cc5ff870f199e2b041d68cbb0bfe264c12f899115962cdc6ee8aa1133e1abc6cb8b210fde326c67e85268bdb129405284a104ea0cb401c816900b217fc0b4899f0e5e2fec4b38c9b0de217b412f844b029230022f6c6f1133e259c39e885f122213ac270c9710d81125e4cf896718a2316c2cf864284eb02944cf873d10be1d6416180391336016423685b704ea267c39e885f0586129424b87df0fba1064626449780b2089213ac99304be0e4c1ee8739178e09d40e287a50f4e1e8c4cf873d178e1cbc42f864919361a0c342831b1686201c6648255104a151422984e10dba33fa1c9ccfd044905461df83b31c4d00e6550803907c61d643e38ccf13da0f743248d47133602944cf86af1b2e2c843cb899110be05dc39e872f12ce33f46288ddd0e7238a45de81490b3e16644c98b37119e360c2638acb17b2325c50e8643186627543e5862f04d60c740af815b12c230fc6838275018e34740e281a317521fd46c289e902a1068e36c890d0be105462da8c49096d00e668580a516421e5c4c88aa1072606840d1849d092e126c5a582a5177a264c59b88cf1b062f6464b8c3313aa1f2c3178961097e031c2de87590c92351c4cf86af1b2e2c844c8805910be05dc39e89671bba00e41968327067a0cfc6c287f51752160c0a886ad06822cec279883b1ac625bc4b9874110821a6c41c40399b7205a45508c091a16267c3578d97077e32ec1e58cc30c2e36145368bdb0072280c68c8c51175206146134393933602941c98ba9133e24340b4864900b205dc4b3883f12e2221c196832711ca31642f6488799fa267c4b3885f02d201641df81850832309c27183ff18a209ac3ee8ac7123a245c4408e671456203c71c47f59b722a846048d0b1a3233145368038872705a46a38d0b014a267c3578d9700b205dc39e896719fa377441f8bbd12e236e4443832d064e316c2f683931b0a1e1c48b860d0b320c6c47284511216206c6f484f50fe9221e052899f02d236e467e8bbd02ee377439e86491a8e342c3578d97077e0f2c6c287f5094229dc356886e8feb2c843cb841f13aa249c4e887ef1812236c55081a5192e304469c8477197622cc2de899113262cdc56587f50b3a30cc661878f173120fe32484ed0d3211623efc3dd1cba2f723dfc96709e62d0a386c98110b216b232fca5b0a69190e3568c14844b089411483ec8be7100462b86f109ea259c41f8e29108e2104230c9171bd1029604f80a4889f1f2439242a58daa1ba434a870c82ef1d6431841518f7e1cea052c9a11542342c4cd8d4716421e5c4c8805907b60cc40b4875902220a946c280a502a2053c210852918660e6c4ea849d09362ef44968bd71b0638644b08927097e325c31780c70b7a36e465d81770c2e330c4928b77089e351c03088951b3236ac31883ee889f28246ee8d1f1a5634fc2578b4d0aba16e469d8d271a26329466b8ccf0f9a24d21f7cddd08c10e6e3cb841f17b22ea41f78bc4854b05a41e58d7c82230f346ad40a58eb2266c42f80a508062ee45048643110d029642f87c71b0a266c1988e1102d20f6c3248d4716421e5c4c88059054a217c3ac80a517721f7c4448643062d029603087c713360cc4708816907b619246a38b210f2e264402c85b70846109c2d283c7079e02940888993166e233c58782ad1866275449384bf0be62ea436c89e3030a063c0c8818d138a17bc499826b019e35bc2a288f309e62d8a152ca090b6e108c21385a5078e0f3c052811113262cdc4678b0f055a30cc4ea8927097e0a941cd82d70fba27942f98ba9031e06440c688d1019d0a9661981690b4a36144cd83311c220f6c02c844f0be62ea42c689e3030a0a9461385ef1476197a4f2c64911ca1cf451d8a810f0a0c6c5f7826b1101113e47289e51476113a2f9cd0b0f2e258465d88b30b7a36e44cd8d1f1bba12d43178617198617cc6938d13194a335c6678af512692826324894312ea2ce249ac167140d234649988f28feb2c8420f8991159612d4619862e82ef06a40bb40a580b21bc427a8e6d0936129473180a51aae28a46d7831b144e07040c0817d000a042418c444f89da1d02138c94f0e5209c442187c90b9e136c4c142a3889e16a43248849134205a42fe87651ab60f3436d84d1054639ac3eb83cb133a07e45158cc90a891b4e3e487f485470a8c2d485410856268419881e30b6d0a8e04f899a82c3027c2d4844f180e264c43181610b522af44ce80610856301c227899310c6282442489a106621d642d28725170e0f343ee893513c90586324896709a2108427a88810a66369c3a78ac918ae1f5c4688cc902c2056c40486d305461dfe416877e980f16a42278c07133616a422786db00b2097c55e899d058626840b484030a0e196c3048544980f19244b384d1110228744d083db066205a42f583bf0eca0f3460383ca957b2af44cd45a9813e16a2613c0590292183c0da4c219bba2f6a60ac4e5062d07fe0ff831a980732e45544bf380b20524307833a970f300c5238b868c6f18dc6894bed978a0ab2293c95b02e22f644ea89d11a3e2ef42938b071c323272440c967139d1f3e0ab88808ebb29c4515427580b2)) (q (ReplayFast.packedGroup 6 0x2b922bbc9a102d225e44cf8dfb1b0a25d44d185a5030a32ec1ed8d990b1a1b6455082a30a2e234436c8545121a26844bc897513461d640b485db0ef2266c1ed85a5030a0a8c4e28149031e06444b984e704d609ec2f780591282217c47f857d120220b43bd85770e9214d444a889b12ae22243fd889292030c247358dcf0f8923fe42f86ad1d020c246e787c491a3366c0d18b21090e15143f78bbd0016302446d8797178a2f644ea892711f236e44d089751bba25e46a3826b0de214fc3a98c331b06333c527824d187e325c3e3809f122618bc68588ce833702d40cd48cf998639bc24b488f836a138c0a4826b147922264ab89f08ed7257c49f471b8e7a0b0c04f899b0eb2217c13a879d0f2a1dbc3b588bb10761c6c43248878de21f5c4f04393934626844cf833108062bd41c9485b934227ec72f80ed1c4e052427c803d1c2228f242cc9571439213e4c98acb166e30cc68c4339933e0ce431483149057264c4318a7a8c1326dc304860b0a6120966898d1f08890a8e4c9886314f61b0401cc2a300711d0e4b386490de213d43268e630e8637a240dcb3b148620463eb8df28f9f26743e789a28fbf3a3404f8e6b12f21c6c4cd47cf90c60c9c1e5816916261d644bc86b1077e1eee4cf85a9186106e602581b88aa3126c2a882768f7330243f7884e8ae31f1c6678c0d1a3a36644ce857b1b0e37746618e6f0ae22f6c3f48d1f0e9517ce1a984b5192e2c842f98ce68f03121c3da47338e661e8c228477f867e047235cc9b70d711d3e4258e4489ab2dac398845709a91cbe65d8ccf0f8e338a390cb211b050a366c1828c8d83192436047198c5e1b466618e6e8d831bc471846b192f2356a2f8cb3714aa17c4673469f933a0a3c3a386208d0b016425285068c431da43b688648c2b1eac3d48cdf1205139e4b784e684b30f3c12c45cf8c92210c4ce8729129e0f345688b8b123e173c4c1831b12fe1eec3dc815d0a8a1b544d789551055183e32486f104b5058656d843282b705840ad45f39c7e2ef22f8cbf7177917962cc869e8bab216c420883682ab05543e7457194fa17545454503969615c45a444db96d61cc44d744cf999e341c0af44759642107c0d28c970c5e02944474281983e1a9c60e427582b626840b441cf933e268c368896d12d202e20afc7c7194d056e01c89a31286194c4ba87d905021d9431840a59976330a01cc03903c6073c24d803908ea267c32d81cf134205a405283e312ce13d43788a7710c61d3c39a872709121d9455782751592057c0ad877f08a512262f58c13076e0cb44724475814a00e44d081691a961882052c1cf143e128424d86f10072196c24481cf0936268437880390cb616941e683cb014a018447289670e9d029601c865b039e1bc44d0816909360f6c2818b210f2e12945de8bc515422f643f78527199e2df40528d0b0f8e329c4ea811313a2302446d8477121216f42d283cb1b0a32ec3ac8db91b3211d40358cc319ae32941564489933e21ac326875909ea315c4b385f311021ac44bb874f102225bc48b881b14e111d624d86f10cb61b640c28c27091228ac2a286970ba61792156cd4716aa3082052c1cf055a253c0e7849b134205a437880390cb60cc42d28759171a0f341e588430e5202943c0878709ea1f24515842d09b6052435889d316810ab65f2899e839f00e40f1899100720ab44c989a102d21f344d081cf067a327a208ccbb199a1ecc54542ad964226443cb88cf055a11d467e8bbd1b061c644cf82c3013e342c66789d5124e23a465d8c0d0f8e329c4e888d908ee22cc68e875910be133c6618cd7194a344c6a38d2d1256378c4d081691bba267c39e8db9197e12bc19383cb096210446028d1f0b72314437e8d270b322da2267cc330c5d11d64d083db013e00e44c8899b10be11d436c89930cb601640b485a50322061461384cf0c26185467a8a2b0d321b2a267c5ef04d615140af85c30d5a0c2466c4475999e00e459b8b2113221e5c46782ad13aa249c474806b1a0e1f1c04f8d0b194e274446c8477018e34743ac8aa117521fbc6048993159636e46a381771bba11d44c285f1177a133c6628cd7194a344c6968de3125612bc258860f082216e462187108c1f26840b48db91ab6310c1e587111b0a2ca22f8cbcd14e511d668589a102d22a840358ba9199e1fbc6048db90cb6267c6cc8d5b19760f2c6618d8519ae32946898bdb1a5a378c6d48dab125612bc23a890108ce16e43888c43099e2ef4309860f093a386a206c26b0a89086e4cd8b93081a234c03f82fb05d5085e10b821b07d9139e4238858899f1674619878e8997139c26784ca8bdb349c6958de312560e342228d3b1396293a293c9d5022623a2281c24d15d20704613848889ab36a46d58b6b15d223fc2ac44978b7a185c4928b77169d12367318e0a89131a6424643ad895e377463d410b821626421c9c62912b904ee64b84b5160e2ea409d8bbc84eb1ab427a89671b92140c3218a3b1b1d06ee1ed8169037500e601c89a0814b1c8432684a109aa25c418b897f091100e604f8169154200e46a38d0b133602944cf8b210f2e27444c88059058637743ac885f0e7a36e46198275000606a424e849b0e722ef43208993119e360c0de880d17b2325c52789d50f96236461f8beb07260c9c19e8bff1a3e33021c9c3930b6d) (ReplayFast.packedGroup 6 0x25e44cf8d9906620f6c6fd85fd0eb232ec6c280dd028e10ac2808c33016a1cfc2b980e3072606c44cd815b1325038e65d8ba9161210cc6ee89a31a8e333c3e3885f013e244c1fe879d1a1601ac4ae87a90f4616f466180270d6a39bc32085271a260704397824d10a903764ba89a3133e059c4ba89a3134205a44bc899f0bfa0374153833115ea038c070415b9086113a071c7c9177d03864d18d67133503764ba89a3133e059c04f8d0b12ea268c4d0816912f2267c02a8ba9161210cc4ea8927007238b40c18c33187e1cbc5de800b11b232ec47c87c7199e244c2de85171596217c0ad817f0c921fbc6fd8d850b4a0f3c1e381110bfa0f6c6cc8db91bba25cc55084e71a8e037412e81c906220c4c34a82a5145604040a48263138a07040be8181149e038426885190aa614542b6827f166e09340db40e1933636644cf80cf11e611d405a81a317b5037604f8d0b12ea268c4d0816912f2267c02a8ba9161210cc4ea8927007238b40c18c33187e1cbc65d8ccf181a2ef400588d911f21f1c48985bd0a2e2b2c42f815b02fe19243f78c091bf636142d283cf078e1d6408883db1b3236e46ee89731542139c6a3875301c2293c0df817d0302038c18883130d2a0a9451581010292098c5ca80dd09a214642a985150ada09fc59b824d036d037658489d5124e30fc565899b134205a44cf8dfb1b0a16941e783c70bfa0f6c6cc8aa11642033c0d280dd11e6325c59b80b50c5e068c3fa41c9813e342c4ba89a3134205a44bc899f00aa2ea4584843313aa249c01c8e2d186630fc3978cbb199e30345de800b11b223e43e389130b7a145c324815b181237ec6c285a5079e0f1c3ac811107b636e44b98aa109ce072442f89a3133e1d640b481111542139c34c86970a12386400180e2839328ac0a489c50382293c07141b78be633420d1ca2702120e5a071cd47124a2ddc04f899b1976268c4cf83311b322ea46ee80e3198601ac2db83ef144e2dac3988b3281c7027c6cc8d471cde038c5ed827716d61cc422a824c807325d44d189790071060e4d0899f02d2351c5508bbd12e625e44ba8ddd1b7201545d484331b32268c2d283cf1bf636140ad809f0306002c58489d511b232ec49388f90f8e333c4898d0b0b7a1924273826904ba30cc2a28c3f0daa1b6c3978b21034a325c3178cc31cde063c5ed41839342267c28b815b0c9205a44bc8dfb1b0a25d41ed8055086636e44b98bbd0ea6293c0c186d50a89060e5d489a31bba060a0c7cb6b0e622ccc2e0418380162c244ea88d91976249c47c87c7199e244c04f8d0b0b7a1924604899f0eb205a40888d991542139c6a38c330a8a30fc36d8c0d1642069464b862f198639bc071849704ee2dac3988457049903864d0899f0a2e0f6c0b48753149e2ef4005805517522c2421989d511b225d44d189791976249c47c87c7199e244c04f8d0b0b7a217c0ad8649181237ec6c28759022236646dc8ddd12e62a842738d47138a0524515869901c21a5434d86970a122c840d28c970f723034619862f198639bc071849704ee2dac22b417f8c9226841ed8169038a05fc42f89a112f225d44d1875902d204444b984e70d32038434a869b0d2e113413a8509149207241808e0f0ef505fe5158149184e2714716415b977a002c02a8ba9161210cc4ea88d912ea268c4d0816912f2267c65d892711f230246fd8d8506621d6408885fd07b636646dc8ddd12e62a842738d4704d61bc437486ff1866264c59b8c3f0ea6339c4598a4f192e18bc6618a6d0d4a038c1e48af5054e26544798d7300420e5c08e8d090c8e125c590884f199904766b389a281c736646a38ccf1cde027c66b8a8b1a162f6c4928d13019a2dac398824d16ee34b46f189af029e12bc4208e8708ce2c842dc884f18861c4202ac9a102d225d44d189790db2063c4c3815b12822fec151811d0546063c4c389a102d225d44d1897902b625045fd858d0db209ac36181a307c635844cd825900aa07140e181bf030a05fc0c18d9b077e0eec19f881300f20b642c8842508520fc45c98acf05d6038c065405593420f8c0db84e30292050402a8b1d16060d043878e2683471b0c4c389a102d225d44d1897902b625045fd890d0b1a1b644b984e710be027c3ac873d09b2266c4ed82f704f6366c0d1876f10761f6c356897f0e362c7208ec545134e0d0408e83e306060cfc387881300aa0eec0c28640823b261c4d0816912ea268c4bc815b12822fec36c85450b861ab4486885f013e1d6439e84d91336276c3ca87a910761da408e832d064e18846a888b90a5904762c689a102d20f041df83cb030a063438183e51bbe009c16b811d096d0c0e4d083e302d226341df8159054e063408e427b8f4a1cf413589a102d2268c0e2827b036e138c2d6830302820da41e080271a010a8e0c78987134205a44ba89a312f2056c4a08bfb0546259c2c18643062e0d0427983f903361f341f180570e1e0efc0c2888e8337217c3ac89ee831f24344d0816912ea268c4bc899f06620f6c2d285fd0eb20614324840d0ba617142e186c30ef2266c0c78147085619040cd8e58831f25e44ba89a30b4a06140c7819113421d640b483db121a25cc27382a3138a052451580e1089a1df43bd871f10960c5c3e280850d4510364bc89751346267c2d2818513421b640b48577081a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x267c1f48169066209d40c18ba9034a325c0718c09014a342c65d8617092222cc2de85171b3205dc6ee864909ce351c6dc85a51bf617f46c282b519be293c0d185d50e9e1bc445682770c1e06dc27a8b6b0e620e5c4d7810b12ca06046d741b79932347c69541a3909e33344124183877e1b643248185143214fa06ec64900aa217c3ac8b3b030601547468b210f2e2a845de8bc517b22754493809f1a1605dc3ac8b3b0f8e333c32484e71a8e03744d0898712ce30cc2488c3f122616f40ae8ba9034a325c31784cf014a39bc6898d2d1bc624ac257872b02fe2cdc2ea84f50de221ac2308e2881bb03744d04183932629ec25c85d50fae060c66486c68307264c37884f50c92139c598869112ca1ffc3fc8697144621dc53887270ea905fe590879715422ef45e28bd913aa249c61f8d0b1752069464b862f099e30240528e6f1a2634b46f184af1b7205a45658ddd01ca1c442dc849315ba157409588c9149e126468f87d082bb192459689a71a8903965908d191885037604f8d0b199e1f1c02a8491122616f47468b210f2e2a845de8bc517b227544938c33187e267c28b816902ee37746048d471b7205746dc809f1a16333c3e3805501ba124448985bd1d1a2c843cb8aa1177a2f145ec89d5124e30cc61f899f0a2e2b2c0bb8ddd0c92351c3608b37027618bc26780a51cde344c6968de312560e340728d1f088905765d481a5192e18bc26780a51cde344c6968de312560e343888c43109e183c68f85ec81cb23245278d3b1a3e349a06ecaa1177a01547468b210f2e2f145ec81771bba1d6459d885f04ea03744c3873d0a3a24740bf858312820c5a06ec9a11866027c6858ccf0f8e1fbc5de800b1812236c02a8e8d16421e5c5508bc517b22754493899f02d232ec47c89130b7a37ec6dc81771bba351c61f872f01ca333c7468b210f2e2ef45e28bd913aa249c04f8d0b0f8e1fbc0058c0911b623e448985bd02ee1d6459d86491a8e03746c18887097103965d481a5192e038c6618e6f1a26347c22240dd9bba342c64b862f198639bc6898d1f0889015601c80551326218c53d4071934205a41f18e2706a235844cd405580aa25d44d189a102d201c41f180571af2089410c8091067a2ffc4cd87c9177d01c606e89670c92015412f8039134205a44ba89a312e6139c42f809f0eb21cf426c82f71336276c3d487a306a201c4072870f00a219045ca81c50292326c73340e590be00e44d087590e7a276c04f899b02d225e44ba80e5193607144e2821d045216da072c9a112f2217c01c87590e7a276c0b483bf07961e54273897512e6136417b809f133601c43d187a912ce19244d18e67118222ec3108ac70832367a048c97912ea35844e4407180921e943d4896712f21ba429a85ad1296208413d8c9a80ab00e44158975134626840b48979177a25cc6ee8055086600e406e817f0f7a36141f189670c921abc02b883f0306365c038833f1c2630cc0ae8bbd001601545d48b090866275446c892712ea268c4b989791bba00e406e817f197623e44d08c33187e22cc0b481831b2e0f8c4b38057107e1ef46c286af1b722a8413586f10ea614fc0488b37149e07146738c9b192e14a40718cc314da3474072415d9102002c5d48b0913aa23644938cbb11f230fc45989a1067e1d64565864902d22a846a3809f1a1616f40808b21034a325c07187f5166e2cc40a48c628203212474340e59bba351c04f8d0b02be347c64440718eb22ef4005805517522c2421989d511b2249c4ba89a312e625e46ee803901ba05fc65d88f913421f340db833d186630fc45986490e1e068c440834111e60cb40c18d9702d20f8c4b38057107e2b2c3de8d850d5e2a846a3885f013e1cf4263899b1a161e8425b85bd122e040403886490db621243ea8545185e057427040719642069464b80e30fea2cdc072807082031cf442f89670c92139c5ca814906d228ac5988a3d0d2a29c427c89810ba22eb4080887c836f26840b48bbd12e625e44ba89a31bba0154219803901ba05fc1f1896700ae20fc3e687bd09ce26341df8e27054e0d040d185cf1ace266a0d1c0ad068226840b48bbd12e625e44ba8ddd00aa10cc01c80dd02fe0f8c4b38057107e261c13586c30de21d4c29f80910f6207146b98317193600140d14183934205a45de897312f225d44d18ddd00aa10cc01c80dd02fe0f8c4b38057107e1ef432484e7051e0444472875903060d0c1e4888106362204147896710be1cf426387a1122e23345158a3d14e213cc420873b0ef6057450a418392f225d44d189a102d204445de89731bba0154219803901ba05fc3de828f0eb209c44cd84e713421f344d184b702d226542d283cf078e0cc43ac85fd07c6259c02b883f0c92217c39e82bf0306268c198826b0de203b43b9803d07f9060e44084c70f42245c4668a2b166229c442d834b04d209740c141a3942a0c6a0c1ca27145a1c2a0bfc64917522c244ea8927001623644d081691b722a842738d47199e1f1c42f809f0eb21cf426c879505ee342c4ed8743166e339c64b87b908ee244c2de817f09ce01244b38649134205a41478dfb117a2334310868b0b0e2eb43fd88dc82ff32ec39780e3198639bc6898cbf13d20f2c1df40e3986618ba06ec039177a002c02a8ba9161210cc4ea88d9134205a46dc89751346) (ReplayFast.packedGroup 6 0x267c0b3811c809f013c3ac802716761824475404f813e266c4cf802709ce25d44b98039009e110408f404f933e25d44d1833102d225e42fe809f13360f6c4c9804f028e100c215825f03d202e405a88f312ba014406e404f804e1d6401c84ad12e6139c5d986490dde013c3ed84e5175a1b2c42086110eb9013e0138975133e05a44bc8cbb1bf636146dc8ddd007225cc3ac8d990c12013a08fc6f70eb212b442f8bb30c9209dc08f895708ae1564284411f9cea287430886ca81bb2b9c57b404f8c92264c5658b37004e1d64256809f1a16217c2738d4719f2013c36a8da91b561cc430a89af0af229244208611175a01563ff88011621013e3f7895b13a2302446d87c7199e30cc4f18cf91a2a15cc5d486d51642244c1a984b503da27543e587b90c5e233a013c9a100aa03744c9804f09721f5c3ed815d04d61194013811f07c605a40bc804f01ba264c5aa89a300aa12e43ee8d5f03a2266a0bcc1790bfe33244c988630c92259c21084f50de2326c20787611ccd05e64c9886314f5057601380dd1326218c0ae80dd132605a4431804f0d0a29ea0aeca7b0f262fcc628411f809e0374013805513262d544d1899f06620a5c2158baf07c631040b48d5f133612e43ee8e8d0e9e047c15e82c504c224b4320831907822f7c21e818102fa042410d402b80b229ea013c9a101ba264c02a87590baa12e43ed87d710c6013c27381790e7a100401383dd07b6137c5fd897f115a20e43868c72804f015406e899309721f5c3ed804f02f21d642ea802704d61194015805501ba264c6af84b9009e2d544d187dd03a2266a015c1a31992060a013c05501ba264c25c87d70fb6013c0bc87590baa06c44c984b902d21d642ea8e451abe266c3ee8b551346218c273828f028e0cc43428507005613643a3869f0eb6376c01381eb02b906c60d18183029201641f641a39326100439e875910c6139c0c184a117f625fc4568a8712a620e20c1c99310c629ea0b5ccc302d505e64c98d5f133612e43ee8b55134607444cf411f9326267c0b488630d0a29ea06ec9a102f205a4027825f00aa037416189a306a2047c62082f107c61f346bc853f1026358c38784b705260c6425d807f1d1a1d641de818102fa032c428883482f3027c4cd4177830205f4065416b9cde344a0aec759106a2d944258621065e1d6c2098315016202a46a480650709047e273804f01ba217c3ac815d00aa2cec4c3873d02d21f040b5875900aa20d44258841009e037416189a30c9236d45b2885f12ce1cf404f835109ce016402984d90a3a0bdc3d487490ed21db448e870d135e252c410811f123d05ae0b583dd13b61a0c6288cc908c905ae161822504320e2a0aec9670c921cf40b4825f15ca2f5c0e280591936136428e87a90f461d2448e88bd119a399c374865e81bb013c4cf81b10eb2217c02a8e8d02d22f5c02c825f15ca07141ed81470a2e05d4530864906a210ac19885011ab202e46ca873f09760d1403f879d0e92131c30a858b0b7619fc41a825b1096032c0c0817917be1f0c05a8314809f015406e804f13262d5425c8d5f1bba342c4d08b3512b61f5c32489930fb61bc44f0843313aa249c3f78bbd0016302446d8aa11752339c64b87b908ee05ac27a87e710c629ec3078d4707c630cc207862f1b72315c063899f0b7a24b468f8cbb1752302461986b30d8e18bc5908cc91986185c51585ed0d2e344c2b18aa68217192426883f316bd038e3788580809f038c02789a10a2e192406e896700aa261c3ac8b3b02d20f8c530833102160a3c0018cdf0d020ad451d875b1b6e2392085ca4f0fde2ef40058c0911b63a34590879715422f145ec89d5124e32ec47c873d02ee377404f8d0b10be015c2738d471866057461f8ba9116606942de8c970c5e185c6618925021613d43638b3110d61d0466488cd089a1e82085cd0b177a2a844278ccd1a2634b46f184af0e56145c6dc899b149e042c6c28b4d0aba16e469d8d1f1a4d038e6cb87ef177a002c60488db00aa3a34590879715422f145ec89d5124e298406e804f130e1d6459d8cbb11f226841f1873d12ce1abc04f8d0b02ee217c02b864909ce351c619815d187e2ea445981a50b7a325c31786171986038c2ea84f50de21b1c598886b0e8233242268de9122e1e82071cba91b7205a46ee8d0b1542213c6668d131a5a378c6f3892b095e36143958299064e2edc09585b9056a337c5278d3b1a3e349a027c04f1341022621382690721013e02a8e8d16421e5c5508bbd178a2f644ea8927186630fc24880dd0f9a267c28b8177013e342c4cd864914c230246dc8cbb116616f4044809f1a1601542488e8d16421e5c5508bbd178a2f644ea8927186630fc53080dd197622cc2de80e3133e145c0b483e902ee377456586490db21b0459b813b0c5e185c0c18a19009d060e6dc87cd133e366404f899b1a8e293c4928dcf02ce106425b8183121a1d646d48dab049a18543c04183821636145bb893715be36c46d08b4d095e34fc68f8d2a81132ea40d28c970c5e185c052818309ea1bc45b286cd083219ac2168a2b06e605240448c9e83072ea40b48ddd1a162a846a3884f199a344c1278d1f0bd9042e3e68167096e0cc45db835f054e01d2071c0551d1a2c843cb8aa1177a2f145ec89d5124e30cc61f8a6101ba015c3ac809f1336)) (q (ReplayFast.packedGroup 6 0x17142e186ad18122cdc4ad87ef057216fc5de8db91342267c013899d0af636644c98acb1a8e268c6c3875907da20ec4ea8bf110922c846c1832b01e21ee423b831302ba06de4bc87c71812256c3f782b90f7211dc1898ccf1a0e347468f83c4808f26844d189931336011c1a881b705ae350c3ee885f004e26744cf8759031d06de013899d008e0c8c4cf404790be26844d1899b008e0b5c16c8d430fba267c013899d0eb2063e1e586b1106500de16b82d91a86267c19384b711e6265440983f5006e063a0aecdb902ba267a078cc330c5d011e32489a1133e264c013899d0db2266c1f78019003e00840db8057008e0a1c4f1854504d627ec4798d73079225e436440479326015c07c86491342009c4ce899b1346104c36c8047131e278c2a2826b1ad203c20dbc027133a268c1f78cbb138e36e46048b3712b61fbc15c89a1133e15ec6cc89931596351c6858d87199e1d643e383ed036e27545f8897911f2042c4f1891316422ef42de8d830656347c1e243d1858a349c5bb82f107a10f266a189a3132a0f242a243ef804e266c36c89a31342264c4cf864907b62674193841302d233a46bf89e3164e15121f6c0eb164205a41e586b110e506de4d18d1f036d03ae55080ea87cb24645bb8a6f07a324dc2578c80878b32ec68587b90e5e0b145bb8937052e112414787911b62309425782bd1a4e344c7378cc3186618ba1d6c91914de2ddc1d643bb852e36c41cdc39b08e10e3614b84711a3e0e321d9c44907371e44147439388c60e2a1c6ca6f0f060a3a1c5cd87133a0c045558791051e11c41bac41b054b24ec181857b1b2d06860d082a4869b362c1804313999e1f1c489416b997605aa188c49312710c1e2498da286072d3449c4301969a368a178cd2d1a810b166958928857b34ac6a042b993a2236a005c00b11b50ade4e888d88547002c46c429991ae236214bcddd11690a4e6ee88b6851f37742b0427f92ea268a073c0e7134109ee320888e84ef1ae44cc42759ace268a138cdf7134101f6010807c812b02544cb42638c462662130c1691bf505860b0899884b717644ce4259864e2832118c6e5173d08a63f8899a844b241c4cc421d8fb20e2a0f5c1bb056d074e21e825881eb03d44c941cf87a2074a0e5c5890bc907260dd856a837b079428941bb883e12d20d1ce19149e2ecc34b868080fb0064127812f00fa068a0dbcddd0fde30244e888db133e26744ea892711f2244c2de874b194e30342938d9283631bc42a841a383c61054641418f933e0fa42c9418393be2cfa070c99b082601ac12787f1010604bc070820c82e32a342464165850e25720aeccbb0ae1050e6998d35109a209c31f40eb82e22f62070c289046103762de8924812b05940a189c48123213431c863a80e332ec368404f89b228bc3cf402d82d2097c016403992ce220470a40279342009c0278039130e01c2044c6490eb9021e58b898a80e3192437789670b42349440c86a309e636ea01cc087009e261c01384310586268c0b484e712e625e401c86010f7a022404888630dee01c4391846f09e219cc4ec80dd065a11f404a872481bb013c16189a3010e01c4013843100720244431872309e225e44a4899b0ce61bdc38381690c0202244c68b0508da1cf457d8e5b098d02561e2877510c901c60488027009e00e4300808708620b0c4d180710f9a0cf419f870f17fe0d044a4899a8123009c02780390c02021c21882c31346264c3e6805700e20cf419f870f17fe23cc1a0899b01d61f244388c6e80e3009c02780390c020f8c4bc80870586268c0b480710cf607a41d9408992f20cc42fe842b160a0242043c04f130e009c21882c3134605a45d98bcd174a19243778967136e0c5c2768785172e306c18d89710e4e1cd404384650a8a25e433486651c261ef4381404f804e013c044809501ba12e43eb87db19610376027808901ba02244c9825f009e015c04a899f028e0f6c4d1865312861f640e78af701162d4c07640dd933e0f6c0a38169132633ac0de825f00ae1f341988ba7052e18a457b808d12ba022c6b180ed07660ae45ef4095933e0f6c0b4897512f2268c6fd85fd02220e4c19887651336129c4a787290f92210c4e981ca8113009c32480dd031e03744cf8a610662009c3778649009e05a4273897312f204443ac85fd0112172c30385c90c1617e43568a2b16621c942268969108229c41a682bd11f5022606e899f14c20cc44bc804f1976009c01c85f718661fbc60489e317522c244e888db0ae602240b48dfb1b0a1ac41e785fd15ea36e44b986ef09ea1f9c3248aa109ce0c1c338854516421b541cd815d13aa249c61f88b3054e17dc4cf83310eb22d543248bb302d2027c15a8d0b19be16f404a80e10c2e243c5474095857a0a9c27a88630dde2bb42fb87e716aa37744cf83db1a8e02546cc8d1f1a5605f464c40958aaa060c6cc899f01be23cc0a18d1f06ea34ac04a8e191931060e28f86a3013e266c15e84f5133e0cc42b78857008601e44098343028625140c1897c831f12e43eb87db0d71060e4b48ad482fb34d414d81ed0fee246c6634179920a072a06ec179009e264c3e6899f14c20cc40b4897512f217f415380dc82f3192401386ef162a114c2e486ad10be1f020aecda9031e03f412e81bf04f206ec08fc69d1c09037604f899b14c2) (ReplayFast.packedGroup 6 0x104c4d08327006a367c3ac8b3b06a20bd4023409792b627543e586490275011e18e8315065d00d601b896710be1cf44cd80350fba201427c87151a3e1fbc59b895b18120ae432480471b2e333c4c98acb1a8e342c0138d87133a1f1c49e8b2101d627544938cbb11f2244c2de8097138e01fc07c82ff123202ac5bb869d0f0a2ef46c1832b01e21ee42678cc314de39bc2578d13184a349c49d8b011b162aac1498db9045a0e2a04bcccf0f8e2cdc4ad8993159603ac4ea89270fde302415c8cbb11f2244c2de8d47004e361c4ce809712f230cc0858348812f009c4ce873d10be259c3ee8a8105a2333c3e38b3712b6264c56580eb13aa249c3f78c09057232ec47c89130b7a347c6a38d87097e1cbc1628b77126e0d2442f87591076211c42089670e2a347c39e8a810c92351c4b98db9052e11c414787911b6230942578a6f1a66209c04b8839110221340cd81430341042e61f872e806b00d44bc89e309222ef40238d97199e2cdc4ad89931596351c013899d1a16361c3e38e8d12262c846dc85bd01d6360c4ea832b01e2249c3dc84cf0216271c4928b771976330c7378d13144a12bc612893b052e112414787911556362c5808d1f1a4d042e6858b3712b6264c565803512f23a3459080eb13aa249c4f18bbd1b060cac3dc80f1099e333c24887c7122616f401b80471b2e351c0138d87133a32ec1a440359342268c013899d064e05746dc8037006a00644cd84130e7a217c3ac807f02160e744e387c70b6a011c6cb8b371a8e342c6c38d1f19761fbc4ad8c090572333c4d18c3313c615cc5de89130b7a24645bb8937052e11c414787911b6230942578a6f0e5e2fb4293411395422f0a085c4870f521bf470b87b4806b0574013899d134626844cd85b50fde2cdc4ad8c090572011c6cb803713262b2c6a384131a16361c65d8035050e27340858027133a268c4d083270eb200dc023885f1336104c4b78973052a0f2a085ce8d164203ac4ea8527022611dc189872f0b7a0d2201ac0271346268401b885f133a266c2da8cbb0f8e1fbc59b895b18120ae432480471b2e1cf466789931596351c6858d871866278c2b98bbd1b72244c2de810b004e268c4d0899d064e25644d089a3004e26744cd85b503ce264c47989e3177a009c4d189a1133a266c2da87ef166e256c6858315006a0b74144872f03aa2f0c29342dd9a16333c3e387ef166e256c60482b9004e268401b899d197630cc2b989130b7a05740238d471b0e347c1628b77079625cc4b78db913460c9c3ac86491b2e217c39e8c050f3e00e43d287a70dd22c8c0f689370719042e596810b164203ac6c1832b0a4e18bc3978cc31cde344c16e43498c92217c39e899315962cdc61989e3165a2ef46dc82dd1b06344c1958718852b192439e8c050692259c39e8c0506ba2ed414a8c750ab619f21a4c0390f3d0bd6408883285bb259c68f83d105a213b434c8a810c961ab201ac99300a20c744f1815d004e26744d189a1064e1d644cd85df006e259c324804710be1cf420989cd022a0b742e186c30d5a220401c85fb100a087c39c82f505f213e401a8c0485bb0c744b9896f004e26743ac864910be1b642a280970d5a167c1e5829592ce1cf4602835d0f3e3894478858682bb26840b440b1895e0e4a04bc6e90de6217c39e85fb10760b744138838808f00dc4c989a3004e26744d0832713361b640ae80470fba0b5c04b865b12ba05d42df83650c01025e72c897910be1f02023c9a302ba10ac4c9899b06a22684013899d064e00dc2098ddb189a196c0f48097133a350c1da83a9008d025e6cf8b2d028e097c42f873d0eb22cec027834902ea2f5c04b831500b20d14000851d098e269c18b88c30afd025e0a3825f07b6267458c817515ca0e1418a837f06ae02c41438295012d0d9630985448693180430986ce82bb009c4ce885f134626844cd815d0fba0b6416b8d430eb2063a116c97907650596147844882bb1fbc59b895b18120ae4013899d0af6333c4c98acb1342351c4d18d0b1b0e05744e38cbb0eb21f1c1f689d517e223e448985bd1b7205944bc810b1866278c5908c3f177a1cbc6c1892506562ddc3178cc31cde344c51284af06060a5c224828f0f2236c41808d8b1602347c6934165933a09820aec9a1004e26744d183271336104c67488c91afd011e143836512a100de4c989a3004e26744d083271336104c4cf83db008e170c2e285c70b7e1ab401b825f028e10ac2538b1902ea0e1442f830900fe059416b84b712ba1dfc116834905c900de02385bf177a36e42e38027133a267c2bd8d99166e256c4c98acb134626846a38d0b1336361c0ae8cbb07920b6468f8037138e0fc44bc810b092230cc59080eb1b060cac4ea87cb0f7218bc45986170b7a0f921f8c9a302e6265201bc99b13460f24013899d134205744cf899302e600da0b2c99b1346104c6ed816500c90fbe68983d08793268c013899d13420c9c0ae899f133606dc0238027133a26840ae85c50b861ab41e4897910be1f021e4c9a3064e2bd425543c594de16f42578925184a1cac18183ba86470a5c1cd41b7854e2aea0aec32318122cdc4ad87ef0572011c2df8bbd1b7226844cf8027133a15ec6cc89931596351c4d18d87127a1d6459083ed1b06275419580f1124e1ee423b8313036e0572191c85f008e))) (q (q (ReplayFast.packedGroup 6 0x11e023804d0eb21d8a026cd0b004e26744cd80350eb200b40238af31342268c04a809712f630cc5d48b09086627545508bbd0826217c5ae8c4d0f9e2c840d28c970f9630fc18985bd087e20d452187d71a8e074c2008169025636e439e8d870baa211c0558027133a266c01a8759134220d4423802d10be26a42ea8d0b15e6268c4bd8c3317522c2421989d515422ef43e78b21034a325c3e58c3f062616f44258b5d1a8e104c2008db90e7a361c3d38cbb0e5e01344d1899b0eb2217c5ae81d0809b365c05287ab1a8e268c6858cdf053603844928d1f16ee0132052cb35014a1bb436a8565047a0cdc1b98cc312d2347c2758e6f0bae0fba055c4d90f361ce402c84a1122e19045fd81c1115a1cbc41c80a5069e365c5c98ddb0d0a2ad41798217041e01fc06440a583da2c8c4928b77126e0a5c224828f0f2236c461284af1a3e29ba04bc0351342268c04a899b004e26740b4897915a62f2204ac02d008e1004013899d0eb226841e5816910be193432486f109ea259c440868d012a290c62b84a1033502564b78979180a1d12023c75910be011c4ba87d91065011e01a8993004e26744cd8759134205a44d18047065e0d443e94047812a268c6a3802d12ce192401a8ba916122cdc1a989d5124e3024013899d056e264c56589a102d20f2c6dc873d10be333c5508d0b12de25cc4bc86b10eb230141df87bb0e721bf45908709037612fc078878508ee0c4c2678bbd0b7a213c6628cd703b6344c4bc86491812361c01c87a70dd230cc0f680e5124a289402340959a8e00b44b38649006a2ea45848b3706a6275449389a1004e26744c98acb02d204ac6dc873d10be333c5508d0b1b0e02546a3802d12ce192401a8ba916122cdc1a989d5124e26844c98169004e2674095873d10be2a846858d8707b6068c61985f112c230fc64b83130c5e16f4267892516ee21cc04b80271b0e19244c98035134205a44ce812b005a259c1ed81a31a162ea45848b3706a630cc4b089d5124e30fc18985bd154217c464b862f099e24945bb80390dde05fa04bc57902fd02566cb809510e6342c01a8ba916122cdc1a989d5124e0adc4c98acb164206ec3dc8477062616f407884cf1a8e1924604802d1542009c6c3899d00721eac3d486ef19be2ef41ce884f198a39bc6898d1f07a1025667284d90af21ce42d48bbd03462c840f581bb01e22a0c61984cf0e5a24945bb817e809b36e43d587a919be0e7414d8a6f095e0c0c14b8449051e1e446d883011b162c040b58d26808f1f845bb80b0805b009c4ce899f005a0c844d0402d805a218c4cf8027133a011c3ec89a107b605a41e5862a808f268c016899f006a009c4ce8047134205a41e589cb0d62183a023c035004e266c4cf89a308762674209802d10c626841ed81690796074c358835900fe0ef4130862b0eca10fc3ee883510960bb4179821b025e2702016c99f004e26740168321134100f600f8e2e805b00b44cf89a10fb2217c1ed8169004e26741e5862a805b264c4cf80351336009c4ce89a3082600b41f489a102d20f2c0e987cd008e006466f8041038208bc16682cf032e12dc51381b70bbe0dcc4798d63087e00f41c0804d06f9011e4cd899f004e26744c989a3005a26841e5841306b201fc0b486b107d20aac439843b03a633a442f8b3b10661f743eb81b7008e267c0b483cb0d620fa4155884b1069011e63f82ed0f7a23cc17d82f3087e34945c98094805b268c4cf8035134205a4013899d07961ac44cd83db10be333c21d8ba9166e0d4c4c98acb0af636645508d0b1b0e1f1c3ac8db9077a351c7468b21186606ec1128097187e244c2de8047028e10ac01680b51482063c0558a5c808f18bc05284cf1cde344c7274035806a25d43ac845a806b009c4ce8047006a268437886490db215142e185c50d5a01b44d1832707c605a436083b7054e2bd44cf89a30d820c9c4cd81730239011e01a8027133a266c4d1841313420c9c19a8759008e03e43ee8b6500da11044cf40f99b3e206a023c9a3133a266c20986c1008e1f74036899f04c101b639e886e808f268c36086f102d219243ac8863133a0c9c562817107ba0efc1e5403590be00d44d089a31336011c3ee82d905ae350c3e089a3004e26744bc87bc808f192401a89a1004e011c135806d0b01011e3248047165a1d6459d82f480db268c4ce832707c6266c4bc85b51a960f02027c30115561e4414783750891011e01a899b134205a4013899d12f216d44c9805707c6268c19383b7057e03b44f1803d089601b40ac403792f236e41cd40359342268c4c9899b006a011c16b885f0fba00dc013899d064e1d6402780ab1066266c4bc846d0e2a0bfc1bd404f90be011c3ac87dd009e20ca055c99304be07a44ae88f300a22b9a027c993006a2684013899d0fbe011c3ee885f0eb2268c4cd835105ae350c184825f006e25e405582e30512013c07d8bc9156e00a457e40ab9342268c013899d006e1cf442f8993133600d402387590fba02ac1e5835105ae350c4ce83270c561ce43d58cde81572684013899d008e1f741e5885f13360c244d18027133a26841938413176a0d7418c80bf15dd013e39e8319068e04f402784c712ce2a02023c0271336268401a899d1346104c1938d9f0eb2011c1438835109608a2023c99310be009c4ce899b1346) (ReplayFast.packedGroup 6 0xee4046c9871ca9019604f899b133206546198197154206645de809f1a1630245fa8b1f0f2e044c5fe8c11014230fc4d08b37132636e402d89911092347c49e88671d1a1d642da896f185e361403280a5168e2e42032c05b132221243ac8c2f163e1e5c5fa815d197615cc45985bd166e264c604899f0d5e365c6a38cc30c2e29b403283ad011a34cc69a884d1752209c40f81cb091623120ccccfd00b5065e02d8cfd132d03a64c8854f01d106564cc8991109225d428740f59322264c2ab8b35163e2ff407580f483271c9c564877680cb267c3578d9719761ecc0ed8411058a0eb45bb87e9008e342c032418f8c2e0f120c1c9a7184611fa0bfc2611341016e02d89a081571bbc11a817280b7016c4ce8999015626440bf89a3079605a43588e8c82ff26442d7899882071bc42a540e983ee12f2062c1c10371030e0df82490205016e4d0899110921d6402d853b0b66268c5ad899d082a31a43ee899f01560c9c4ac8c4d07fe196c0f3899902d2096c55b80a9062a0c7462b405b93221d6443989911332219c0bf89a30eb2267c055899d16b625bc4d0832702d22adc1e582db04b60efc14580a9017a21141f083cb02d204bc4d18327132210544c9899b127a16d42ef84ab01d201440128029032a016c4c888490eb2286c3a887710a4617842ee85990305016e0c9819904a207cc0d388d31726016c06280c305d5060e47a85ba82ff26442d7899881432cdc4c98b1f0f2e2fd421a8991182e39cc05080eb0502321a0b9c31716ce166c51541079b323092064c6590d8d02863cb8bf5086a305c73980a101d500165fa8b3706a62ff46088993163e03245c88a4b000a3174083858e823b2fd465c811c81930d4c5fe8b1f132230445c88a4b05020322016cb5b1b0e36e40168d4708c5057621a82b6815702ac4cc89791d1a2642055c15d134202ac0bf80ab134205cc4c88849133225d44ce832107b21f643f183c082e726840ae80ab02e605fe4ce8df113460c9c3de800f02de09d20b9c9a1015626644ce899702e60c9c3b389750f3226620b9c9a11332267c0b9832d12ea267412c8e530cc61e2a0b9c99912ea267405589971762282a0b8c65b03c62cc20b5c2910b4e22720aec99b13221f247354153936202520a3c5111345050e58f82af1321050658082cb192102365fa8b1f034a32540468990808f267c6cb80468157027c055412b952a07fa08ecd390666294a046cd0f02a60232055c0ab1341042e4bc885f0dde042c42f8b710cae195441b88330fae1ab44db8c650a42298a085c8ab08a620642e486ad118e0ddc611851b0d4502ae4c8810b134626644cd893d132e08d420c80ab10921d6442f8c2f024a04ac0f1859103a231ac6268969133e0cb439e811d112104ae4d1885f024a1d644cb82350dde33f41988cef158a196c095896f12e639ac740859b027a28aa095c235025621fa09ecb110277148c700412b8b92114a092c979162504765ee859b0d59042e4cc8541132103e65fa863515d23254548878e81e71f9458040f19b1a0c1a058c1070a060a6a045c08b0162300c56b81c881db0c0c49d86af1b3103961ad890d175103862918578819306cc2c740b58af62dd2055c99113362674055865b016a26644d0893d0b6a25e474640b58156266433186611846291422d40b19552022a055c99101562d6c74640ab933a268405589a3064e266c4c88df1133224f4255899702de1bbc11a8ab7004a06542a285c91d0102ae4c88541133102961b38b91160e02860838c5c812f148c3bd408d97ea1e3c7388472811730246088b910f5a0d9a03fc7970cf101f60388ad880cb344c2578d270579017e70c8a6e808f30943578046809f104c026c4b719dd00f668f8d991a4e0bc42578c25127600f41914047926e0eea01ecd99133e36c46d98da91b5603346ce8399059100d6685899b160237346998d35138e1f4417c83af188500b66c3804f1339009e04f8027133a00b44d08259064e2f9a016c027133a011c016803d134205a41e583e30556017c03e89a1006a05a402383e31336009c4ce83cb05560254095803d10c600b42098b5d097201343ed87d7063231044db8c1880bf1d8c4d1403d805a00d44cd8027133a011c4c989a102d20f2c1f187cd012a0aac02f899304be015c04580ed16a6268c197803c80bf017c03286311345017e0238035134205a4013899d025600b4046899307c6097c02b8d650282204c5db403d8826264c03f89ff015e23cc41a84b7050e23da016c027133a011c0168649007a218c37884f514ee26840b4809500be00d401e86f1008e13d43f389a102d200b465a896707c609ec0e08027133a02543248b3102920cec09583cb10c6266c3e680df0d662edc0508b551096268c0328c7e80bf103c4c5403d804e2674023803d134205a41e583e3055618c201ec047004e26744d0816907960f8c1558095012e006401a89931346009c4ce899b10e6074c2098835109600f40568b6500bd025e4d08047004e267401a89a30796264c3e68065176e0a9c0b4812b09760f8c4cd841300ae00b44b3831911a608bc66f88f3056603cc27c8ba504f501964ce899b08260084026822f096d017e4cd807f079605a44c9805700ca0bb4143805f05f60bcc6b1812513822e4c186826901d902564bc8a0a809b266c4ce82890305)) (q (ReplayFast.packedGroup 6 0x9641e583bf180a1ce462885230b32167c5338e8109da120403e8976806f26844cb83db1b7232ec58f879717ea057421a8bbd0226305c47c8bfd13222664424805b00ca1d642a0885f134604944fa81e311d20cc46048c33116630446a3883b1d1a027c3ee899b1a16101c2de8d1f084e108c1e08d4b0e5e0b140b482610b4a04446c283cf03e22ddc5c880711a26349c058803d095e1abc1b88303052e00dc6d883011b1600d458081431cae1912081c99f12ce019432d89911326040c71681b11cc60c6c3c98ae1065a2632074c90d13221b7c24580650cb61bc40d880e91cc62992079c28101e501964c8899900ca15044d140e58d7e2642002c05b1322304400280e5172106863e38ca6833706ec608411d9602375408e406583722d6c4cc806512ea26844c8809f133624f42da41518c921a5c2cc8a6880cb06e44cc8975132221244ce80650c8e2d6c0a88ac708320ffa0b1c9970b52267c32489cf02c61b0c552415180ca26444ce81b9134221240a8858b065a0cc44cf88e710ea2b1c20b89690075063e4cb864912ce326c4e78e63038a09ac29f899282a326640dc8b5b00ca26444ba89a102a2063c49e85b482a7054c4d0418f9322212436d899b09ba1f240e3831f048d05464ce81f302a226440328999133e10c40c781331d01063e4cf8431130e38fa0aac9871322212436d84d718162fec35684cd1c1905460328999132221244ce81b912e625bc0f9899f03aa265c2d4819b00ca26444ce89990db606e44d0899702d22d6c0f981c9133e21241f18151163e1e5c4cb8bbd0226275415b806503722d6c4cc8d4703e626744cf86af1b2e26446c28db912ea212436d8cbb029e055c0aa865d109a1b4c0d98b371752342c55081bb03d61f2c5418c3311f222cc68f8337031d05460a88759133206e44d0833f132e264403281f30b52267436d816916b60724424897312de267c0ea864712ea066418d81db055212dc0d089690b2106864ce832d133e1cd44cb89a107c62dec1b48bad05821ccc306844b0ff6097c5ac41519c2617ac3b2819906361c9c47281af110625fc0d0834102a2264a0cdc19b0eb2217c39e894d04aa092c2b485671a1a20e20e4c99f133a25cc4b78991109219244b384d1039210c43c281f70ce63834226820e8393267c4b38991109226744b9896f03aa265c2d482131322267436d89a1132e05a44cf84d1109207fc196897f0eb2384c24081c883ff267c4b38997134205a41f1820903fe265c4c8899d133e13444b389a110920c6c39381db16f61cd43b2859f114212043ea421383361d6442f873d129a095434c85690ace237441c420f948e12043bd41c985420722104c64902aa1a64276899300ae11620ffc99109a21924424899d12e625bc0ea86db0332071c33985850f62167c43a86c30cda28aa0fbc4d10c9210c47068785089a2fe20f9c991127a01944cc81b912ea2d6c4ce89910c8e106467741e182aa28420edc16907c612220eac4c51321072e3e18994839308840e6831a82a30f8c0a841bf89da1a6451841b99d1a26420dbc9670b421bbc73341a792421cf46258597065a11b46e841a39a3e0eb20b1c96707f2058c01d4199833226420d0c9870d5a38345fd8a16833312140e689e71bf9065e4cc86ef18e101964c8806516b63a320cac0b51b09064e4cc8b6704ed04763f08d3c81eb0dc44e240b193ba0bc2052cd1f0589028610a8c08811b1a9c54d403b933e239c01d40858b420ee4046407d8d760882032c065013e266a032c06513322644424807d083224f4677407d92ea1f6422e4065816226640328c33133e01f405280f51542259c27a886300b6261c378899110922fd458f8797083202145de811317fa0d9c0d281431752122c48686df1b9e168c0c981e1040a14e42cc82371282028207ac09f1335029602d8cfd132d02865b38692810b261c37885a107722d9c1c48237040a0214351831712fe26dc4b18c67041101f604f89911342065405880a1034236145508065163e1e5c5fa815d197630cc2b98db91332016c21a899b1a16106468f80a500fa2ef407a81430f96047445985bd033102c6058809f133502c603281951b7226844cc89910832065c6c280b1013e342a058cc330c4e068c5c88d1f166e264c58f879717ea057465d857300b6267c3578d971a8e10d44c880b119fa016a058c997177a2a8412f811317fa305c65c8c3f034a2c1c4598ba9016216f46e783ad040a1cbc10980570675068e03e8992832f1f7c4d0407d9a3e2c7c3cb8bf502ba32ec619857300b6267c3578d971a8e10d4050816904be02945de8113182e30fc45986170b7a0b141d68b771a6634d44e38047085e12bc46982bd0a7e01f2052ccfd00b5028602d8cfd132d01964cf8991133201940d18419163e1e5c5fa815d197630cc2b98435133226846dc819500ca02840528bbd0226305c61f88b318122ff46088aa1133e2644424805b12ce218c27a81971a1616f468f81a11b0a06641b38b91034a0a045d4848b121a1b7c0c981e08347065c4cd41a18eb22f2a0ccccbb1a16185c27a899f12ce05a437886af1b2e351c1d682ad1a6634d44e38071105210bc1f187e711a606d449e85510e7a2dcc1ff41979092113c26989490cea29da052c99900ca267c4c8805b0b420ee404640a180b6267c4c889970b42) (ReplayFast.packedGroup 6 0x24419b4209966e19bc30c41779332009c5dd8b2103ba30cc65d857302ce03d461f8237066e2f3c041817683930984232414784c2266401389970eb2217c14889210e7a08246f5897512de07241938bd50fba051c32d840308da087c2cb82670c39051e3ac885f0e7a15e43d28921133207542a286d51072254c10f859711de051c44e420984c211920e4c759132e217c39e85790f4a24840e481d5133a10c410486ad0b622eb4375858b0eda1da441c894b0e050a464cc899f052225d4220429184c21192141c97111d909ee2188e0c84ef2a5c4428ca6846f031c4cc84e705861abc01389970eb2248442f873d198e32ec11b89211a6634d40f6884d103e209c47089050f4e18b211bc617046d09ae0078ca884cb1d6442f84c715f5068e1ec833108062c141e0419983322a740d142619332009c377899684b309941c842318332068e0d18230847b185c5518a6f191e12bc693823c84ab12bc128c99f1b3215ec123423d960208f211bc0dd14de0922112ca6f095e30241128c2510a603b468c81550c6a08da0eac97303a908f625887b7062208f2124cb77095e091e49b8c25047b055411bc18f04630a3c117c4711bd61122116c34d054a0554238828f031e069c6d483611539089653784af02ca349c3e38c8e837307244bf89bc82cb06e46128da901da0592110c06111bd06ae4cb899f0b4206aa10dc993166e2b2c2ce4219851e063c0d386af1b322a720ebcce703ad00c64ce83cb025e00c43824217888621644d5419b80fe2eec4cb8b070335084e42f875910861f2441e419b83362b5c445420f937e25220e7c1cf161d06ae53f81aa84131ab42658e0c83ff1f7452b41f980fe19dc59085e9166d00d63e38d0b192200d20fbc85f106507ce3e38c8e83e3063c0d38195153907ae5c8863303ad07865c7818e83bf30940c74195832a361a0eec1670545076e4f582a282cf044c4f5404d8832059c02641d797d22aa45928a4a836f29bc05887e9036d075643086f8839b30945c886248393217c14141c786960242032c065132507164298636837715ec6cb8a9c8373309449d815508920a3c0c781a71b5603342048a9c82cb063c0cc8164836f342c64741b3953a069a0d1cdad0345050e68f814283632fd404540c9933225d406441138f2e044c03f41af8cee256c5f641a79b66354a0d1cdb3096506666d88292831f36c46a941639b1622a20aeccc514d905566dc829682a33474162414390160b1209dc5bd0589042e68e891881eb06ec3e5408b81ea022a081c1a7133d040632481b6800f0bf4003405b81ea016a027c04f134500e601c899e81c7038c4cc40f580760caa06cc03b177a2c1c19580d9132d03ae23b831281cb0e9418940d999722a82062c6ad014902ae4cf8175132e35e419c40a590be308c4194091979e2f440eb81dc80e303144cb4065893e16aa01dc0eb00fd00e64b3803a800b019400281e3132226642d789a2800b001404f899a800b26844cc80d9000a264401e8039046a1bbc3ac885f09a239ac74087d70b3602ac3a485790ffe30f201ec9791d1900e608580d90f8e32ec00287ef163e1e5c60482b9132e2ef408989d5138623e403281030a4e22cc6678c0d1a3a266432d8991007a1cf403880911b2e16a46a3809f1d1a219c3ac885f1b72342c4b784d905ee1cbc3d4803901ca1ba436181ed117e3a043d88d8703450246038899704c101c601e896700e226744cc800513223a340b181c880e3040c4cb8991000a26644ce81691c0e04441ed8331007a259c085893d00e2265c4b38151193610644c981c501ea101a038c849020207e46698154807b267c01e8261132d00f6081899701b2267c4c8800513321b6c4ce81691c0e361408587c719761fbc58f879718120ae45de811313aa270c47c80650a4e22cc6678c0d1a3a36e46a3809f10ce39ac42484d11a161f5c0cc872f014a2ddc4ce8999000a139c6c28d9901b201944c88d1f007a344c038806b134e08c4285809115d20eb2085c9910b5e2662081c999134616bc4c84047932e2ef402340e98eb2040206cc9a101b226644c880051a2a172c2e48e8081b3264406c8b5b1d19036606c80e91a960192074c99701d2015c002816907c60364535899f0912019460989990f7a26744c8884912ce0864104818f06361d640e640e981b2265c0b487bd133a29ac4cf800507c612240328991133221244c981e103c6063a06cc99113461f644cc89751b8d016e5448aa0808f2a845b6400593220014032865b00b626640238a610dde26844fa875910be08d467e810b066201f47468e6b10ce3a044b787dd0fae1f6c2cd8ac5015604ec343407d81b22682023c991133201940f18541134500de62b84b8800b00dc4cf806500b6196c4cc81df03c632ec58f879717ea057421a8997177a044c60b88f911d222cc6dc89a1132221243ac854110be30bc39e812502d2351c746809f10ce25bc68585bd000a26644c88e8d12de219c4d0899700b600dc4cf80650cb6077c0f1896702d2217c092873d0eb2079c42483e31a9626346098103065a1c3c02b803b063a040474084ed0b3e116444b86a10a46095c65940058e5e02940238759006e267c032805b0cb626640ef81e312ce30cc6048bf5132e2c7c3cb8bbd02262ff403580e90009011e0388d13016212bc25880471b0a)))) (q (q (q (ReplayFast.packedGroup 6 0x32ec459897506620f641e082a91336347c09d8b7712e6192437785450dba1b546cc87ef0c6a2dac06981ed0f1e29bc42984af0059003e0038999004e265c68a8055133e02446f5833107b20f0415482a712ea19c45d9800f133e0cc402a83d91332009c4cb8007012237ac1e087650c921bbc2a286dd0daa2ecc073899b102a210c394894f1aba05e4260400f933a054c00780eb133e2674198843b19d2104c16c804f158a01142998be314ae31fa075c09f1335039e4cc8027132e001c4f181d318662eec68a8b2102ce249c61f8ba9161201fc4b08055133e02446f58cbb11660cc41ec83c105520a9c4b98975034a192437785450dba1b543388d991a8e2ecc3f78c090f8e217c5df83090a5e2eb415a8d0b1082136c05c888b1722034c3c780891b0a054c20982d9015a01e4203840b17362f8c57e8427039e31fa069c999004e265c00389e317522eec68a8b210c921bbc2a28c09043613d4335842d12d502e654c8217135600844ab869b1296208447e8c8a8123266401389970dde1192044c15d194e214c0e28087828602c412440559332009c4cb80070eb226645d986ef00aa172c2e480870d5a132c59d8bad0d9625bc4b9884112361814044405590be1d644cc8bb30dde19242a288eb0daa1b744b980911442246c06980911236288442f87591766192402a84950a1206fc4ab87ff102d01563ed885f0eb2192405c86ad0f4a166c02a40d3975a210453889af12ae06fc518850909e62e5c05c405580aa15e205ccbb30dde192453889af02e6255c39b81bf1c11024642f875917661924365814f02ae06fc4d289570a6a29242bc84a30e6e190a043c85f0eb21bbc32489b70e6e15e43a48a2b0c0a180c2984007934202e404389990c9e001c1078992810f034c19389990172193c3298091000e264c01389971336039c6f5808681a7266400380b901a6193c107899281a7266405c864f000e264c013899701a637ac04340d3800e264c431899b1332267405c864f0ca2194c32d8027132e100c4cf8e0d0b961c0438e849f03f6265c49086b704c902e605c87c918f902e64cc8027000e265c4c98091133602e419380d301ce37ac58b8be11315039e505816f04d5034e19389990dee374c3b386e2817326644ce899b004e001c04889971332264c37b87591c8613c405c80d31bd6068c4cf892104f61cf42e58c0e81a72c5c5f080c4817326644ba8757114d0246003899301221d640ad40919336001c4c98999004e265c25288690eb21bdc27e899f08560cc4048865b0ca628fc2db892f0d8a1f5c30f40919332009c0038993132e13f44cf899b1c8613c404889750881024658b8be10189012633b8161166d001e003809f133500b6612893b02aa08bc147818f034e36a46d580cd153a23540a0400790be26640138997012217242e585cd000e0d443e6870f005a267404a86ad0f8100b642f87591332009c4cb80910b92172c3568351000e1f34387802d0f8237ac16181a31c1a132c490873d198e25c40f1873d124216dc0818bd30c060992016c0071332009c4cb80910b92172c35685cd133e00b40d18deb10be1f02016c7cd06a2267c1ec842b0e1e074c4cc8027132e374c4ba848f04b229ac4ca81cb077e1d645828b45028a03bc0c4817b030e03f456a80b905760ac443d8a33173a0c62003c999004e265c04885bf175217242e586ad0b9a351c68f81d315962eec6198ccf0f8e1d6442f809f061207e441d8d0b13d6076c42388491642051c51a81d50c021cf459b80590bea12742bc80f517a21e9c3d58769009230fc19b84c919761cbc0758aa30276323c0db8d27095e12c407380d3087e00b4003829b03b234ba069c99d0796104c1938d8717aa0efc16b822d160234cc14d82e105be01046df80d2828f26640138997012217242e586ad0eb2217c46389990eb218c44cf81e30805039e300849d0bea180c42f87590b92172c35681b909960a0c2d8409186a209844cc8027132e051c3e6870f039237ac4ba826b034626744cf8431130e024436d85450ca238fa048c85f133219244cc8147039237ac4ba87cd06a21c3c0bb82611332009c0a381c91bd625d40d1899f01ce2b2c1a881d31a3e351c3e6870f12e609ac4ce8d851b2e151436a8997136a2ea40b6867b1c2607a42db8429084a0f1c587809100861d7c12981810fba10646264181957e020c3e240918ebe26640138997159a1de459b8d0b012105de25b8419189903de3e48c6e81cf26640e481471bd625d43e683510e1e05dc07389d71332051c0e48deb12ea068c4cf8027132e1f341a8870f04d6267421886ad1c1a09844da8ba90a8a1b546cb8d8512e6351c68f81d3159607a40b685b70cf610a42128c7d1a16082404840e7828e07246f5899912ea009c4cb87cd06a21c3c130854504a626d40ee876511320f041e983df043e0d443e6870f03a607a40b685b70cf6109458780cf0312060444681490446089c10881f501ee09e418580e6843f12dc20c8c4c83bb26640a381c91bd625d40d1899f004e265c3e683510e1e09ac4ce84310d5a383441d81dd133209842a28253028e07246f589750f9a0d4438781d303d205b42db867b085210941e38b0f0a3e1a8a0eec4b7083231320bbc4b708323132048c999004e2eec59081dd186632ec2b9816701ea30fc0bb8237060a) (ReplayFast.packedGroup 6 0x9c5fa8436834b02f41474079817a01e2027c0bd009d068e4af89a2808b02f402241a1817a08c2016c0bd0059066e05e8250801f02f40074199817a08f2024c0bd0091015605e8054811302f4044404d817a01320aac0bd02a9059605e8164819303244d14197817a09d20c3c0bd06e5060605e844082fb02f46774179817a16da0bbc0bd03f905b605e8c4c82cf02f45034161817a2e220afc0bd12d5057605e859082af02f42344153817a177a0a7c0bd080d051e22d89a2828b02f41ff4143817a130a03cc07913450026379800882830264690413f93261bc418b84ef0756126c62c4139932613a44c4868c817702ec17541278f9a23cc6b18c9f087102f605e87d910be1f02018c99d082a0c9c093816d006100be04c802e806300141278030800f001c002412b850a0c52091c9931cc614ca08dc9691366046a090c7d709f5047e12781690e261c5a08dc9671702375a02ec019003e008402e410d933a0f2c09783550e0900ee4c98b37159600ea05dc0bb0451042635586888207196c131410194fe04aa07ec0fd013e266a070c73d01c103f66f58011002a03f44d1870f13320f0400b800112d6281c6f889690cb627dc084898d07b204044cb8103133d04264b48deb0022005407e89a30e1e26641e083dd12e625bc42f87590212000407e8011002a268c3878deb13320f044b4810d07ba26644b9896f1bd60f344828329128e265c37782730a8a0404365885f09da28c41c186a90496148c13e8257105a2a7a086c2d707ba005c3778cfd1b220dac5c2828b021a1bbc3ac885f12e625bc2768383146220b45b7410d8d962a5458d826c8213265c1ed899f18a21cf42cc879f0f4e148c26384ed12ee1ba42ba880882072f344db410187ba265c377827307b2267c137855f179a168452f84ed155903f64ba899881eb0c14084810d019503be3ee806c81d7315c036402f85d600bc0338af881cf1ab459d80a4811b023434440d3979a034a037c13900dd034e4b384ff11c5028e2ca86a70d1d00264b280088127028c08b811b1359023e049808f0401009e01380048037008c00f801b049e04a40b4820104821e144fc40cd96420a3205ec975133100ce0198cde81730f2c14f4095933a10746c0409187d604fa043c99d1be22b8a03bc41500ed01fe16d80bd04b5009e013899880f30c9c4dc40558a52213411e404f984a0662024cca7191e021a022c99d1b0a0334123400f9b0a267466784cf14de12bc5518c8f1a4e2c041a680ed02aa0864117400b831e06ec0d34007934226640138997000e002c02a800f133a0c9c02285cd179a172433985cb0d5a02540fb40459332009c4cb80070016192437785a1145619ac2a2400f932e1bbc32485a114561a545e68ba512ce07545d984e70862261c13d844d0ce626dc24a81010e6a11443fd87fd001e203c2f3400f844206aa005c9a100f22664013899700aa003c4cf83d9066217342e585c90d5a01fc4cc8055133e0f6419880451bd625d41e082a9001626640138997000e278c377864900d6013c50284b7037a048c1278083023e0832005c00b013e342a005c999004e265c00785cb0b92002c7408b20801726640138997000e0154007899f07b20cc42e68cbb18662eec2e585c90d5a01146f5875903f227ac4938c3f0c2e1fbc604800b0ae622cc1e082a9054e02546c2897312ea36646a38bb3009203745bb80911a8e30cc0038999004e2eec0fc89eb124e30fc30b87ef1812002c2b988b301ba2ddc2738055132e2ecc4f18ba91b5236ac46a82cb017218d43f78999004e2eec4cb8c3310a61e3c10d84d507ad02e664780b1095e347c0164091926e0554117828f031e30942578d1f14dd01fe4ce83cb012a0aac03f4079813e266a024c99f1c3201f40908274808b011404f8d0a808b26640138997001e172c2e48055133e0f6419885cd0d5a01146c283cb055601fa022c999004e265c00785cb0b92262c59b8c33000e2eec4f18649009227ac4938c3f00aa32ec3f781971642264c5658c0903362e444658ba9034201140058573116636646a380911a6634d44e38829165e0e7c03c409181ba2ddc68f822480ff217c41940798886346404440459332172c2e486ad0c92257c3b584f30d4620643338a30801f30cc0038999004e2eec4cb8d151642059c4938c3f13c62ea4584807f12c2267c1988d47176602446f58975197622cc00787dd0f92266c6858d1f009e185c09d8045133a361c6748b771c3229bc12a4045801e1f246858c33000e26640138bbb132e34545908167124e30fc4f18ba9161201fc4b08055133e02446f58cbb116625d419883d907820a9c154899b1a3e1fbc3ee804f0c2e04ec0e98a590eca25cc32486ef0a8a1b7436a86711b32351c5d9852f008a36140ca81530816177c03c80ad084e2bfc0be8a6f095e1cac49b8155045e0a3c0c787b71602349c0e2878f01a6071c05c40458f8e26640138997000e01544cf80911bd625d419883d913c60f04154800f0f92266c68f8d0b18662eec68a8b2102ce249c61f8ba9161201fc4b08cbb116636646a387ef1196057c09d8b77008a022449b878f02aa034c11789150fd60a3c52781e0809f01ac20c8cee808b351c00787c91a1630cc0038999004e2eec4cb8d151642059c4938c3f13c62ea4584807f12c201544cf80911bd6)) (q (ReplayFast.packedGroup 6 0x5e45bb80f31a960f0a03cc31d18ae2eb2019c997133a0c9c00280070106065420a812d013602741ab8051193d00be4ce841513420254002808300f237ac017828711ee1d6441a402f800e267404a8005032a020c101800b0dbe00140ca8007133a10544d080791bd61d6442f8835118e21443eb802f11e6264c19a8032812b02546f58b64812b001c4ce89a1000a020c0ca8415012a026c16d4095812a30cc00586df16421e5c0038bf5086a0adc4ce8cbb0ae6078c32d80eb133a268419382d7193e05bc50540eb999e1f1c5638913021603ac4cf80ff00bd042e0f282d7193e00144c988f3012503fe1d8817e80bf26744cf857b1b32333c65d800703c630246198d1f1a16361c5fa8d47182e28dc4748c0d0e5e042c0e38b771546066c5c884af0502017a04ac99d000a001c549400b933a00140038a93133a268408189970016352c5d5407f83ca0fec57a84b680171f1c6678c33000e040c0d58cbb0ae6244c3ac81a7177a265c0f18c090cb6342c6c38bf51a8e347c0cc8c17187e1cbc084809516ee1efc075899301e62c84424848b1cd614f40b98d871a8e1f1c6198007020606ac2b9891302122ddc0f18c0917ea066451b8759132e196c4ce89a1064e342c531854512de25cc37481ed14de12bc0058b011a4e323c5518b91183a2bc407f814b02d201fc09489f8812b267c68f89a11b0e26746a3810916ee066c2578a6f138e04a404a40f3800a264c5658b37000e2fd451b8cbb199e342c6a38d8302c607ac0588d27154612bc00580f3006903ae19a80ea8333040c5de81af02262cdc5908335008e170c7404195800a093a0bdccbb038a358468541799976232c04f8d0b04ee04220bbc999097229345b081738fae269a0a8cbbd035e2ea40a8416380b62a8c0f94151932e2ef455081d681e303c44ce8d850d5e03b40b181a0829b200c6b1414b97061e9442e87388017361c4ce834d054a002c0aa414788320f9a09fc20113ea082a02ec1e300b9037630b80dc8217347c085410f862e2d9c3f640fb81f6043c71040879336021c4d04129800a23244ce412583c61f2410e8e65133503164cc85050b86171406241199b2e267c4ce8d850d5e06fa08bcaa3191e349c580872b0f6e066449d81950366055208ac86d036d042e08581510fd22942084cd0b1a3e04ea07bc759028d019e03388b080d7264c41a886309ea212c03585491bde151a071c82f00ee2a12064c6ef02e502de0a088b08133266c41784b701ae0c52049c84b109206ea038cc331721013e6938b01009d01ae53a85190195011e3788d4e804f011c4b484f50192009c4cc86f11a9e1514497897d013e2d9c4cd831d02ce20ba023c86313321bc42a286570caa353c497817901ee266a019cb6701c5006e00281d3004e093c041807b062a02644cc8d0b02d2106411489cd060a00cc00d8033078e00141148305083227340e9807b062a0264043870f1a1605a4094804703de05dc031816112d2024c1d183a7170a1cfc05b836f063218f43a9404782f6009c09483c7000a020c5fa8ba9161210d414c8419186632ec2b980870d5e307410281e300d630247398c3f116632ec0028083083223dc3e383150e1e351c056801d19be1eac00281d30eb21c3c0b4873d10be20d439c8deb1c4e057c1698579022a0b544e281cb029a052a00dc50d1746080432d811900c604240238023047238f4385801b087e02f2023c169000a042401384190106093c100811917463024286806b078e23dc0e98bf517522c2421a82990e1e30cc65d85730f8e1d6404386af062a351c023824f02d210fc1d38b93170a067405b8a78808f057c05e809300e2352c6678913015a347c61f873d10be293c73980471bf23232038c70f170a248c39f80b706de2f1c18c863d029201c2084c24f038232aa056c6171b0a347c5278d6b14de2ddc257800f0606204c55c813e8067009c0028083083223dc4e68229049e2fd45d48b09086a0a6403d870f186632ec2b987c7062a02646c28d0b02d2351c01984a91a3e293c05681090eb207bc0b08deb1069042660e820503c601ac6048e73187e22cc6b58b77001e204c5bc40ad860a074c013824f010605a420c8a01138208040e18119159e0f5421f83be813305a40138419079604bc143874d000a020c1278033103901ee013807b00ee001203dc04d000901ce61b8c4e809b2674013841903ce061c4b4807b040a045c4cc8d0b049e074c056889f00e6229404c8c331a3e13e4604873d10be035c182884b0eb2013400e8a4f008e24842d08cc7021101363ac885f03a6093c4cc816911a60c6408f8be319be0f1c09287ab0126013439c8cfd0ea5011e0138bf517522c2421a8299197615cc4ce86af1b0a351c2198c17146e30fc4598d6b16ee072c6cb8937037a0554590818f008e3094525862483970f6c1b881c9884e19120dec7591976351c6178155191a07340c740d783ce01cc056807b083202ec06b413f9b2e06f209cc139027d071e6858048837f24dc0de413993261bc409c41bd83be05520d2c1e502c1068e188818f02a900be01782e682ab05540d2411b84a6149406840bd834602f408d40f581ea26420ddc6e7132101be09a806e810f021c002405b80b606c20dcc6b104fd06c65dd8997160e06c20d2c1a5045d06ae5de8997004e22ba0d3cbbd132e) (ReplayFast.packedGroup 6 0x12021cd6113420f2c003812f064e266c20a8001132e0014041824f0dea038c4e68073040100ee003812f082a00ec42580430f1a014c424803a80a726441278b0b0195010e021803b109635844d083cb064e266c1448c4f017e21245778990808726841e5812f0002265c0b488d3033e093c002403b9ac226841e58007025e00044cb8169064e266c20a80050106093c10086f5033e00ec00280071ac22684000899702d202e409783cb049e067c0e1899b0106105410080a7105e0c9c58580690486010c3ac8d61133610540058ac700c60a2c4fe8b2a8087264c7228ac71bd60bac1df83e1159d00ee4698289189e30dc59f81ff05c900d63908990800300044cc40119342087420284b88003000404f899a8003002c67e80530002004473582350d5a1f6c3eb893d10be1d6420c897312de37ac4d08331030205f40ab80c90cb625a42cd813c802300140038053013e342c65d8c3317ea010c59b895b086a0adc2b987c7199e244c0008deb1342002c6a38b210076305c61f872f181a04240328aa3191e02c425784b1002232ec619800717ea010c59b895b086a0adc2b980530f8e333c489809f1a160014590803b182e30fc39781091a8e01945518c8f016212bc258824f010611e401a805308f232ec619800717ea010c59b895b086a0adc2b987c7199e244c04f8d0b000a2c8401d8c17187e1cbc0848d4700ca2a8c64780b1095e12c4606852f159600046f5800b0302302402f8d1f1b32349c08b807d023a34cc69a89c7188610bc4118829165e2d440e3878f1b0a05fc1874035933e04644f9805e80232ea452a806f0302302468f86ef006a001c20c8d1f105e093c68580830016351c05a812f079601dc5498ae3027e1d3432d801105ae0a1c1c3815f017a018c1af836301462d5c0018d9900a900d66c2800f1a6634d44e3842f1052208c5978b51009200d46cc834d012901be67e800a80cb00140218b210076001c12787590106106459b852f159630cc000897312de37ac4d0800b17ea06c40458cfd02d204442d2846b03022ea4604818d032228dc28687c51722040c4258c1f0bc6025a02fcbcd010d014e00280070106106429780011bd62684005824f0f9a014c417814d02be327c04284b702ce049c1a0896919c205f419684f90dde267c14e89870abe043c2d089b70cea125404640438a5e000400289a1000e01bc51a80430f9a014c64f80a9083220bc04288a3096e019402f80d710962f02054c09f13350216003882f17fd010e005806f130e1f6c4db87c9133628d42978001000a2684003824f00a620bc479812717fe036c0328085019e010c163406f8dee218c0008deb1342267c19880a90fba1f2441887d70fb6055c4cd89b712d210ac20c806f028a13d424a849f0cb600c42a6868d1cc6092c28440a9800a001c12786f710c614bc00089a109ea027c3ac8e6b175a12944cd8abf0832020c417852b11e602cc07e406f8fba1ab4562806e80cb002c4c380d280bf218c3e4884302b6017c33a87f28003019404f899b000a001c417824f015233840f380d5000e001404f899b049e02a4670865b162a00043ac8b3b01a10356479831501261d6441a40d1936e26ea032c99310c612e403287d70fb6064a054c09f013a00143ac8e8d167602a43ac884b106902a62978007133620bc0418419049e1f146d2803f096e026417580bb00020504122865b162a032204ec005000e093c4d081250eb2217c419409580161abc0d140878016160c706407d8f6e24ec0f8815480f335ac09d8a4f0c2e24c45c8405f9aba0ddc5354053854e03f2019cccf19761f1c5518114806337ac03e402f91a6047a012cc13141e36da005c007001626744d0832704b6001403b819500622b8c05480fd0426021a005c00b013e266a005c09f133226744d08005010610540058a39012a00bc32d81e5004a37ac6bd84470d8e1bbc4c9803300a61d6441a4025805e079432d899d082a268404a800b000a28e4041809d133a26841938095000e105401781e3158a196c00580050106065435d802509ea1a346b88025133a26841938095000e105401781e3158a079432d800517ea002c36f8b210f2e10d4041819500be214441688f717360344091405f80be26846f8405f993e01e44cf80ff1342267c079800718662fd4072805e813b35ec22386c70dde264c01980530eb220d2029c85111ee2e6c14384bb11e6046a012c00b133a025420a802f03ca001436f8083032a264c0128007000a26744d08083032a105404d82da804b009442888f717360342012c007133a10544d08327012a30cc00586df16421e5c5fa8435056e001465d8573005e00ec60b88e91166264c02f802509760432012c09d12e626744d08327012a105401781e3158a054c32d800b0dc21e14012836d01d61d6442f80e0804b00bc0f1800b0d76196c04e855f09f226744d08327012a105456285a1132607940028a390dbe020c0ca8025134237c2012cc9f11e605bc02980d50ba2010c0128537076e186c0d6816b0201034614384bb11e6034202fc9a1133e03cc3e3805e81e70f64075c1e503ce26741938d4b1c4e0c940b78c9e813b001c4ce89a1064e30cc00586df16421e5c5fa8435056e001465d8573005e00ec60b88e91166078c6048a371a3e342c6c38d47132e2ef41468a4b0c2e))) (q (q (ReplayFast.packedGroup 6 0x36146a3899f066230cc5c880250c2e12bc0848b77134200044cb899f07b63664002801b004600bc1e38007049e027c4cd882f0106217c0b48ba9083200ec6c2800b1a8e309403e804501da05540c78da91b560e5c04d839500063864580802103a230246198037005a2cdc59a875304d2097406f8acf012100b665d8007013e342c0008bbd0016339c07c81c51a3e349a012c0051332268400d8001132e008c017809f1336001c41787c7197600a45fa81a70866305c69c8d0b1722185c0588c8f038a2a8c3c78ccf00be26346f5803d013a2c846048d308047001c0008bf5034e10cc60b80291a7200dc01d8d851a8e271c04f8d0b197600040d5800717ea069c2198c1708ee22cc06e8b770c2e00940028999134200044cb8c33004600ec6c28d47138e027c6858cbb0356001c5fa81a70866305c23b88b301ba2ddc30b899b0832093c02e8c09003220bc3e383311a3e29bc00784af00b600b402f8853131a1e3c01e8d36804b04642578d1f14dd008e01d8d851a8e271c04f8d0b197600040d5800717ea069c2198c1708ee22cc06e8b771196185c4cd8419000a093c02e8c09020a006441787c7079a30cc0118b35004a016c68f800e804b002c3e389a10002265c0b4809f1a1600ec6c28d47133e365c357800d00922a8c66783e310260092011c00717ea00044cb8aa1177a2ea46738c95001626644d083cd0f8e001465d8169013e342c01d8d851a8e1e3c0e280b1095e046408881b900b600f466787af16421f841bc845f02ca12640114037805201c2016c9c7003e00044cb8999134205a404f899b000e20bc198805f0bfa018c1fb807f0cb610fc6f583c7049e074c04183e300361064685803b1b0a002c6a3806505e60bec0348d1f135a2e4c100802d018606246cc899300d61d7c01b4065813e266c0418419133200ec6c28001132e002c1758b3d139a0c1441a828b0ebe01bc0618993084200dc126806480df26841e38007049e027c4cd81d30106106401d8d8500161c2c2e08243060608041c78155026221e40c78061020d01966cc81be80c7268421f83c7000e093c04f899b0106006c20c8205028e050411f831904762b3c57582ea80bf027c4cd89a11a960aa41d3816680b726644d08331000e093c04f899b105e020c000899707c605a400d841917be06e46e28d4b1026050416c8b3d1069013e0a4809f133610644cc89a112ce0dc40b881868053006c62e8029000a093c02089990036317400280fb013e266c041800315220a04005835b0eb2032c4258ab0809b1f740be403583ce027c4cd84f909ea227c4c94029800a26841e6800100362bc44cb800b121a00ba011c0f11b31006e619801a803b26643788deb1c6219d441b401b800a0074003824f013e266c417808309ea26643788419134200ec00089970016006c4cc809f133626840e98007105e020c43184190002265c19883db004202ec011874f060a01646f58e2d02fa055c32d8e6d08460722011c999134200044cb83db0662027c4cd81d302d2020c20c80bb0e9e0c146f5817d02ae196c7368423084e2e4c0da401b933e259c4c380ef0176295c3ed8125021e0c7425083351c5a0134095801a80431d6404f899b0002265c3ee82d905ae2b1c25b88c704e200a4049401d800a001c5fa8001034e2ef459b81af182e30fc1d2899300460074527800b00420e5c04f899b1a1600ec6c28d471596017c604806300b6333c189882f0e5e04245bb8937009e02bc0498d1f197600045de8b37035e001c5fa8a37034e305c61f800b004200741cb809f1a1600ec6c28d470069013e65d8001177a2cdc0d7800717ea28dc4c98acb013e266c04181a7182e30fc0058021003a0e5c20c8d0b007636146a384b71736347c01ac1bd14de2c8401a84af02c6013a02dc0011326008c00e8a4f00be018c5de8b37035e001c5fa8c09146e2684565809f1336020c0d38c17187e0e940058021072e1064685803b1b0a351c3e6882f096e32ec5cd88b31a3e35ac5bb893702aa06f40c78b21006a309402d862480c736644c9806500c626843e64063813e266c003808308322684000899700de1d643df8967013e266c20c89990016021c486894109061e243bd877d0f6a212c145806280df20bc25b800d00360a140a64065800e2fd400081a7177a2cdc0d783a5182e30fc189805f181228dc04f8023003a293c3e38d0b007636140058d471a3e35ac5bb8cbb001e2e440a881eb05022a4448680e90069018e3ee8dbd05c9017e04f899b132626644d0800100be365c6cc818103a205d43ee8b7f06861efc052405f813e266c4cc89a1000e347c4c9835103c6189c5658bf50002069c5de8b37035e305c61f83a500460074527800b00420e5c20c8d0b007636146a3805f199e02ac65d87bf116635ac5bb893702aa063c61284af14de185c5c8815101b2021c590831d127a00f40b0405f813e001c68f800117ea069c5de8b37035e305c61f83a500460074527800b00420e5c3e38d0b007636146a389131ad62ddc49b8155031e30942578a6f194e32ec606400d813e266c16c800d134200044cb807a80ab001c1278001132e078c320823311a5014e0998135133200045de8113035e2c840c18b368087021c4cf403f8f7e021a01dc03b007e3584003899b082a010c16b84b7193e0bbc002403f807e) (ReplayFast.packedGroup 6 0x26840008bbd17ea003c005809f1336001c00280830012000c20c89a100022ef44cb8bf5159600444cc86f1013e266c20c80131332170c3568bac8027011c2a2817d0cae010a008cb37035e036451b8b211812078c12f815d042a08ac0b08ce100a202bc06085d0801f2cd40d78a371812078c0a1803f133d00360018007013e266c20c89a100022fd42198a371812078c0c380a10409002e04f899b083226641a081e7010e05f44cf40098006001c04f899b083226640008bbd17ea094c36f8b21022628dc60481e3040e0572001c9990012264c00180110016160c00689990012264c43184f50de212842a1400d8d5a01b2004c00f013e266c0038009010200640058999000600442c1801b083200144c380130fb61ab433989a7063a00340018999001600442c18007013e266c20c80810fb619cc4c389a7000a007c00c801d1332268419e8017002a000c00580110b061ab400081ab197630cc2b9802917222434357809f13361064685803b034e351c4168d9f0df630241458a131a7222cc3e380ac803b21cc41a8b61109622c43e28069027e062a006c00d193e37ac41a8b61016d004e00081ab197626644d08005186615cc0148b910016000c008890d001e027c4cd80090102271c1a2885f1a3e259c20c8d0b007636140d38d470f8237ac009800d067a367c6048a131a7222cc30b8d6b14de2ddc257811900c200743af8941090620ec3da8ac303521da46a8831a803b2664001803f0021004e4cc800300220c7401f400d80260032007c85f0016266400180110b06001c04f899b0fba0b5c0028987001e1efc008400f862e19cc18e8abf0131002642f800b1332000c00885830f7e308c0078deb16ba001c5fa8001034e26640028c33177a00443df8003001e37ac0628b2102260e940148b91182e34e4063809f1336020c00585831846217c68f88c701ce20d42e2884b001208a2007c01d00522664000800518662e4404f899b0106003c00580030022160c3df8c230e7a217c68f8967083206ac0d38021003a027c4cd84b7000a027c4cd8007105d00860098021002a079c1a88035032e05f46048121100e20141968a13062e269c01c8d3908f613dc23b80c700120ba2010c01300522e44008800b0d5e027c4cd84191a16268401d8d85000206ac0d389971a8e1c3c0ac816d199e302465d8aa314261f1c2b98d391226341c0248d970041002614580088027027c4cd84191342004c0d2401d8022000c4cc831d007d003e4d08001132e05a2004c09f133610646858999007636140058d47197605e448687c71282120c5bb86fb0f6a20b442387a70f121e1c531800f00121b5c0f640119a3e351c01289c7013e342c65d8029000a00044cb8011132630cc5c8800717ea069c5de8b37035e305c69c861714de12bc01d8d85035615cc45980dd16ee0d14001800b121a36644cf804500fa14a4580800f1a4e015c0bd802301d21e3c60480cc802300944e38019197636640018029013e342c4cc803b1b0a00040d581a70016351c378886309ea347c00881e31af630cc604896f12e62e442b98a131a7222cc03c861716ee29bc2578c2501da05540c7824d09aa3922008c003133e266401289a10002265c1ed8331000a027c4cd8419002225a4215801d02fa1f7416c82d71a860efc0158999013e266c20c899f00060014012801d02fa1f744d0833110c600044cb867516ba1b1435e8026805739b409189c5030900764318007013e266c20c8deb15d600740bb8066804b027c4cd89991342267c1988003083200944c9802b002225a4215802d0caa00bc4cc8003133e0094015809f1336264c4d08331002225a4215802d0cae195443184f50de2150c3ee8ba1100900be0be8deb066a262a016c99313321bc404f899b083238c402681228057000c4cf80251326347c00081ab1976001c5fa81a7177a2cd40d78c1711f200a469c88b313321bc47108d99007636140058d471af630cc4b7897317221354465817916ee24dc0aa818f184a12bc0198030804b267c4d080010a2e000400289970036000c18c802519be002c48687590f562c32012c01b063200ac4d08001132e267c1ed800502d21d4c06f8024805700040d58cbb000a26844cb8c330ae600a40038bf5034e2ef45908113182e34e4459899f00360c64025802318121f1c5c8809f1336020c1ed8d991a1600ec6c28d47051a1e3c0b481d3049e01043a980f504d209742e0808880472684000899707b6027c4cd880d0045009604f899b049e2f8a011c17516fd003604f899b096e01d2001c85f0036027c4cd8419133226840008997001600143ac802311a600bc0018967130e1cf4010802b000a008c00180211b2e002c357809f000e00040d58bf5034e10cc60b80291a7211dc65d88b30f8e342c4d0803b1b0a351c0068c331722185c465810900922ddc5518119199e12bc3e6870f004900ae4c98a7b01de12845b3802b07ba0e8c1d0873918a205b43d1859f027100ae02c8999134200044cb81690036309c02a8b308043006c000899711a6001c127809f133620bc041875910be26644d0816908320cc41ed802b10be0082015c02b011e0dc40278319029e264c6f5803d1c9a3692015c999000206d44e2802a800700040d5800717ea069c2198c17005234e423b8cbb1166027c68589a10076)) (q (ReplayFast.packedGroup 2 0x243ee8001177a044c55981ae8013001404f899b000e020c0018bf5001a002409b800b013e266c0038083083226840f18187042a0812005cc0900a628da004c005013e266c0038083000610644d08001177a2fd400488491642044c51b8c0903c6061c0508204801300246f587591069002600180071332) (q (ReplayFast.packedGroup 1 0x6001800717ea002c0048001000a000c0038bf5001a266404f899b00121f7425c818100da267a006c993166e2b2c06c893d1641002e6048a370eb2) (ReplayFast.packedGroup 0 0x9990006000407b400384fe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000880a000008000000400000000000000044010000420200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000880a000008000000400000000000000044010000420200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000880a000008000000400000000000000044010000420200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 58, 76, 86, 90, 154, 183, 205, 207, 215, 219, 234] 0x4000880a000008000000400000000000000044010000420200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
