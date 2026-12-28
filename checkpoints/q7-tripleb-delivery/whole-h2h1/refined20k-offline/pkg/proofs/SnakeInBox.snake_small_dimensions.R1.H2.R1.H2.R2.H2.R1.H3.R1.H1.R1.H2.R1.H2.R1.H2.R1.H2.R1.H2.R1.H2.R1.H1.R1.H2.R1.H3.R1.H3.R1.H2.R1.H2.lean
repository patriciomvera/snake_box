import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xe61ac33863) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x102131) (leaf 0x1ce38c63867)) (.fork (leaf 0x1aa2744a893) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ae354698c3)) (.fork (leaf 0xf61d439833) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023e460881)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ce35c678c7)) (.fork (leaf 0xf21a432849) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023c4778b1)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1021fc3783f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xea1942a845)) (.fork (leaf 0x1e62d459893) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x2023045f8a1)) (.fork (leaf 0x1ce1a433847) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x2702e03c03906c0d014018) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1422744d81d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1ea1d439855) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xda1341680d)) (.fork (leaf 0x1822c4578ad) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1da374688cd)) (.fork (leaf 0xda1942682d) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x15e2b4558a3) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x2023846f8dd)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x17a2ec568ab)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(bitC h 23 0 0 (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 28 [27, 26, 20, 12, 60, 92] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17a2d44e83d)) (.fork (leaf 0x1ca19422825) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1722644a889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e635c69853)) (.fork (leaf 0x1e61cc31853) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x2102202402803004)) (.fork (leaf 0x1de2bc5582f) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1d636c668cb)) (.fork (leaf 0x1d61ec35863) (leaf 0x12581a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x13623445883) (leaf 0x10c611266))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ca354648c5)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1e23bc758cf)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021e434839) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xee19c1b827)) (.fork (leaf 0x1e22c456891) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1de1bc3384f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1d62bc5588b) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x14224447889) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1f22e45a899) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ca1b432863) (leaf 0x11b806))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1d239c72869)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e6354698c3)) (.fork (leaf 0xee1cc29833) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x5702e)) (.fork (leaf 0x17e2c45788f) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d232462889)) (.fork (leaf 0xf61b43582b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1e638c59873)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x18628c41803) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xea1cc32863)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x19a324628c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0xc758730c))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1ba2744a81d) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xfe1dc39837) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1822c457831) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x19e32c6384f)) (.fork (leaf 0xfe1bc35867) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1d6394718a3)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1722dc5a899) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x17e2ec5783f)) (.fork (leaf 0xd219c31827) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1b62744d88b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x14620c11803)) (.fork (leaf 0x1de2bc4782f) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d633c6584b)) (.fork (leaf 0xda1ac3284d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1111a7) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x15a2744688b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ae324638c3)) (.fork (leaf 0xd219c32829) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1de3ac678af)) (.fork (leaf 0x1822844e821) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f23646b899)) (.fork (leaf 0xfe1ec3583b) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1a233c64851)) (.fork (leaf 0x1021c437851) (leaf 0x1298a2))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1622b44682d) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ea3b472865)) (.fork (leaf 0x340580a012223846010) (leaf 0x1378be))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1ea3cc728e3)) (leaf 0x1762cc5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1822f45d8ad)) (.fork (leaf 0xe619c31823) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b6354698c3)) (.fork (leaf 0x1e61d439833) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xd613425843) (leaf 0x7)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1a232463889)) (.fork (leaf 0x1d21a432829) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x14622c41803) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2a43483905a0ac14c21012) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e62dc59893) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1a631461883)) (.fork (leaf 0xce18c23827) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1422744681d) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ee3646b897)) (.fork (leaf 0xf21dc39867) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xba1540e815)) (.fork (leaf 0x1822c4578a9) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1da3746684d)) (.fork (leaf 0xe21bc35867) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x15e2b45582b) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ce394718c3)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13583a))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 41 [43, 45, 33, 57, 9, 105] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1822fc5b8af)) (.fork (leaf 0x390360680ca18822024) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1d638c658ab)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12d82a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d61ac2582b) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1ba3546689d)) (.fork (leaf 0x15626c45883) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ba3544e895)) (.fork (leaf 0x1722dc53897) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1422744c821) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1c23646b899)) (.fork (leaf 0xfa1ec3983b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xde1ac1782b)) (.fork (leaf 0x10e1b1) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1a233c66891)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1d62ec5582b) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ea39471865)) (.fork (leaf 0x16224446889) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x17e2ec598ab) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1822f45689d)) (.fork (leaf 0x1ca1d434865) (leaf 0xb956b236))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1f23a473869)) (.fork (leaf 0x10d197) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61ec39863) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xba14426845) (leaf 0x6704e)) (.fork (leaf 0x1622bc4782f) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b633c668cb)) (.fork (leaf 0xf61bc3584b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x15226444809) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x2023e440879)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ce1dc33827) (leaf 0x120890))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1ee1dc33837) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xda19416825)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xde1ac2782f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1d62bc558a3) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d639c718c3)) (.fork (leaf 0x11018f) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x1de39c678c7)) (.fork (leaf 0x1722dc4c839) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x10d1bf)) (.fork (leaf 0xee1a433847) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfa1d439865) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x15222414809)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x19a32c4684d)) (.fork (leaf 0x1da1b43584d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1d22a452889) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1be36c6b85f)) (.fork (leaf 0x19a2b44888d) (leaf 0x110619268))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ce35c648c7)) (.fork (leaf 0xf21a433849) (leaf 0xd159b244))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1c629451883) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1b235464859)) (.fork (leaf 0x1021f43d86d) (leaf 0x105603262))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1a233c48851)) (.fork (leaf 0xf61dc3a873) (leaf 0xeadce252))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023fc778bf)) (.fork (leaf 0x1da2b45282d) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1d239c718a7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xd619431843) (leaf 0xb155b2b4)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(bitC h 30 1 0 (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 0 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xd619c31823) (leaf 0xb4561234))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1de39c63867)) (.fork (leaf 0x16a2744c895) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ae35469893)) (.fork (leaf 0xea1cc29833) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x5)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0x1d21e434865) (leaf 0x123896))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x2023c4768b1)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x2022043c861) (leaf 0x10760740c))) (.fork (.fork (leaf 0xe615429843) (leaf 0xa213c2684b)) (.fork (leaf 0x1762dc59893) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xde19c31827) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x17a2744d81d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1be3646b897)) (.fork (leaf 0xfa1d432855) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1e22c4578ad) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1da3346284d)) (.fork (leaf 0xfa1b42682d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x15e2b45588b) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1d639c728e3)) (.fork (leaf 0x15e2444788b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x17e2ec578ab)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1b22844c889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e636c69893)) (.fork (leaf 0x1e61cc29833) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x2402803004003004)) (.fork (leaf 0x17e2bc5382f) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d63346588b)) (.fork (leaf 0x1d61ec3584b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x15623c45883) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1de33c5788f)) (.fork (leaf 0x17e2e45b897) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x121812))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1e23bc678af)) (.fork (leaf 0x1822844e899) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b235c6a899)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1e22c456831) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1e63ac71863)) (.fork (leaf 0x1a224447889) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x1de3ac678cb)) (.fork (leaf 0x1f22e45a839) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1822f45a8ad)) (.fork (leaf 0xda1a432825) (leaf 0xb8569236))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61dc39833) (leaf 0xf15db256))) (.fork (.fork (leaf 0x10314b) (leaf 0x5b036)) (.fork (leaf 0x17e2c45782f) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d61b43584b) (leaf 0x124898))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16a2b452825) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1c23746d8cd)) (.fork (leaf 0x15224444809) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xf61cc35863)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ce1bc33827) (leaf 0xc8589310))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1da394668ad)) (.fork (leaf 0x1ba2744681d) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1ee1dc39837) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1e22c457831) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1de33c6384f)) (.fork (leaf 0xde1ac3382f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1d62b45588b) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e6394718a3)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x114621440))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1722dc5a839) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(filled h 26 (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x17e2dc5783f)) (.fork (leaf 0xde1a433827) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1762744d81b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf21d439865) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x12222408809)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d636c6588b)) (.fork (leaf 0xfa1b43582d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1622a452889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x19a2b44688b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1da394568a5)) (.fork (leaf 0x16e2cc4b837) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe21a433849) (leaf 0x122894))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1de39c678af)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1b235c4c859)) (.fork (leaf 0x102a03) (leaf 0x131832))) (.fork (.fork (leaf 0xe214427811) (leaf 0xf61cc1d833)) (.fork (leaf 0x1762d4598a3) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1e234467891)) (.fork (leaf 0x1021c434831) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1da2b45288d) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1da39452865)) (.fork (leaf 0x13625c49883) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x1ee3cc738e3)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xe61ac31843) (leaf 0xb6565234))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239c728c9)) (.fork (leaf 0x16a2744a815) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b635469893)) (.fork (leaf 0x1e61ec3b873) (leaf 0x12b826))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x4f01e)) (.fork (leaf 0x1de2c4578a7) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1a232462889)) (.fork (leaf 0x1d61b435863) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x14624c41803) (leaf 0x10960b264))) (.fork (.fork (leaf 0x10c153) (leaf 0x20238440861)) (.fork (leaf 0x1e62ec59893) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1c634c61883)) (.fork (leaf 0xee1bc33847) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ba2744a88d) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xf21dc33837) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1622bc54831) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1da3344684d)) (.fork (leaf 0xe21bc3382f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1d62b4558a3) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19e2bc4780f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 5 (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1d638c5586b)) (.fork (leaf 0x1b62744d893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x11620c05803)) (.fork (leaf 0x17e2bc4782f) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b633c6588b)) (.fork (leaf 0xe21b43584d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16e2bc53827) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ba3544e85d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1722dc4b837) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1151c5)) (.fork (leaf 0xf21a433865) (leaf 0xce595242))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1c22844e891) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1622b41882d)) (.fork (leaf 0x16e2d4598a3) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1c2344678c9)) (.fork (leaf 0x10416f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x110a1f)) (.fork (leaf 0x17a2c45682d) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ea3a472865)) (.fork (leaf 0x1a228448889) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1ee3cc6b8d3)) (leaf 0x17e2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1ca1a432825) (leaf 0xba56d236))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1422644b889) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e61ec39853) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x6d05a)) (.fork (leaf 0x15e2ac5388f) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b6334658c3)) (.fork (leaf 0x1d61bc3584b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1922a444809) (leaf 0x133836))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x2023fc4087f)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ca31461845)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1161ed)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021e43a869) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822c456891) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1288a0))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e639c718c3)) (.fork (leaf 0x11518f) (leaf 0x115623444))) (.fork (.fork (leaf 0x10815f) (leaf 0x1a233c668cb)) (.fork (leaf 0x1822e45a839) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x2023045f8b9)) (.fork (leaf 0x1ce1dc34867) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1422744d895) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xea1cc32855) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xde14427847) (leaf 0x7a0b40e80d)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1da344668c5)) (.fork (leaf 0xe21b43282d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1d22c454889) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1be35c6785f)) (.fork (leaf 0x15a2744680d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1ee2dc53837) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ce33c638c3)) (.fork (leaf 0xe21a432849) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x114a27)) (.fork (leaf 0x1c629c51883) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1b23544c859)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xba15426845)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x10e1d1)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12a824))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1de39c71867)) (.fork (leaf 0x16a2644a893) (leaf 0x138840))) (.fork (.fork (leaf 0xe619431843) (leaf 0xb255d2b8)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 0 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xd619c31843) (leaf 0x11a804))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e61ec3a873) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023c460881)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ae33c63847)) (.fork (leaf 0xf21a432829) (leaf 0x123816))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x2023c4768d1)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1be36c6589b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x107607262))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xde19c27847)) (.fork (leaf 0x1762dc598a3) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x2023045c8a1)) (.fork (leaf 0x1ce1a433827) (leaf 0xc4581300))) (.fork (.fork (leaf 0x104139) (leaf 0x1e23b4758ad)) (.fork (leaf 0x13a26c4681d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xf21d432855) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1622bc56891) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ba3446688d)) (.fork (leaf 0x1da1b43284d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1161f5)) (.fork (leaf 0x1762bc568ab) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x2023846e8d9)) (.fork (leaf 0x10f18d) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1da3ac568ab)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fa2f45689d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1722844c889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e636c698c3)) (.fork (leaf 0x1e61cc31833) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x610a212422843084)) (.fork (leaf 0x1de2fc578a7) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1b63346588b)) (.fork (leaf 0xf61ac2582b) (leaf 0x12589a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x13623c45883) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1da3345688d)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ca354668c5)) (.fork (leaf 0x398370680ce18823026) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1e23bc758af)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021e42c839) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x620bc1682b)) (.fork (leaf 0x1622b448831) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1de1bc3382f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x112a23)) (.fork (leaf 0x1d62bc5582b) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e63ac718a3)) (.fork (leaf 0x16224447889) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x1be36c678cb)) (.fork (leaf 0x1722d44c839) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xea1b434865) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e635469893)) (.fork (leaf 0x1e61dc39853) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0x5a034)) (.fork (leaf 0x1de2fc588af) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1b234464889)) (.fork (leaf 0x1d61ec3686b) (leaf 0x124818))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1c23746d8d5)) (.fork (leaf 0x13224444809) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xee1cc33863)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1aa324628c3)) (.fork (leaf 0x1ce1bc33847) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x17a2744681d) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xee1cc33837) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1622bc48831) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1be33c6384f)) (.fork (leaf 0xde1ac3384f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1762b45582b) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e6394718c3)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x1ba354668c5)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xee1bc34867) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x18620c21803)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d636c658c3)) (.fork (leaf 0xda1ac3282d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1622a453889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x19a2744688b) (leaf 0x134838))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d21a433865) (leaf 0x122814))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1c22844e821) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23646b859)) (.fork (leaf 0xf61cc3583b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xee1cc1b833)) (.fork (leaf 0x16e2d459833) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c234467851)) (.fork (leaf 0x1021c437831) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023f4768dd)) (.fork (leaf 0x1da2c45682d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1da39462865)) (.fork (leaf 0x13625449883) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xce19431823) (leaf 0x1de3ac738e3)) (leaf 0x1762cc5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1822f45d89d)) (.fork (leaf 0x1c61cc33863) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xf61dc39853) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x87)) (.fork (leaf 0x1622bc558a7) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b232463889)) (.fork (leaf 0x1d61bc3686b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x18622c41803) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x108153) (leaf 0xea1cc2a853)) (.fork (leaf 0x1e62ec598a3) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1c631461883)) (.fork (leaf 0x1ce19c31827) (leaf 0xc658523e))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ba2844e81d) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ae34c63897)) (.fork (leaf 0xf21dc39837) (leaf 0x12f82e))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x13a2540e815)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ba3344684d)) (.fork (leaf 0xe21bc3384f) (leaf 0x12789e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1762b4558a3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ce394718a3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1358ba))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1d638c6586b)) (.fork (leaf 0x1762744d893) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1b235462855)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1de2fc5788f) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d636c678cb)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19626c45883) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ea3545a895)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x10f1c5)) (.fork (leaf 0xe21a433865) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1de3ac738af)) (.fork (leaf 0x1822844e891) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c23646b859)) (.fork (leaf 0xfa1ec3583b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1a233c66851)) (.fork (leaf 0x10116f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x107147) (leaf 0x10ea1b)) (.fork (leaf 0x1622b45282d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1a224446889) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1be36c6b8d3)) (leaf 0x17e2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(conC h 6 (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ca1a432845) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1d239c54869)) (.fork (leaf 0x13225c4a889) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1b635c69853)) (.fork (leaf 0xf61cc29833) (leaf 0x12c828))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x6a054)) (.fork (leaf 0x1de2c45782f) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d633c668cb)) (.fork (leaf 0x1d61ec3786b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x19226444809) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x2023f44087d)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ce19c23827) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x10e1ed)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1021e43b869) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x15a29416825)) (.fork (leaf 0x1622b454831) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfe1bc3384f) (leaf 0x128820))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1762bc5588b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d639c718a3)) (.fork (leaf 0x11318f) (leaf 0x11562326a))) (.fork (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1822e45a8a9) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1141bf)) (.fork (leaf 0xee1a433827) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1d439855) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x19222424809)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ba344668c5)) (.fork (leaf 0xe21b43284d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1722c454889) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19a2b44e88d) (leaf 0x110619430))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1de39c578a7)) (.fork (leaf 0x16e29c4b837) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ae33c638c3)) (.fork (leaf 0xf21a433829) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1121ef)) (.fork (leaf 0x15629c51883) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23646a899)) (.fork (leaf 0x1021f42e83d) (leaf 0x105e04262))) (.fork (.fork (leaf 0xc214426811) (leaf 0x20230440841)) (.fork (leaf 0x1762d459833) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0xee1d439833) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1da2b44682d) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1de3a4738a7)) (.fork (leaf 0x13a2644a893) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xd619431823) (leaf 0xb1d5c2b6)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 0 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1822f45d8b5)) (.fork (leaf 0xe619c31843) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1aa2744c895) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ae35469853)) (.fork (leaf 0x1e61d439853) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x85)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1101c7)) (.fork (leaf 0x1d21a432849) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2023c4748d1)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x12622c41803) (leaf 0x132834))) (.fork (.fork (leaf 0xe615429813) (leaf 0xda1ac2684b)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x19631461883)) (.fork (leaf 0x1ce1bc33863) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1ea1d432855) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xde13c1780f)) (.fork (leaf 0x1622bc56831) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x19a3144684d)) (.fork (leaf 0x1da1b42682d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1d62bc568ab) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e639c728e3)) (.fork (leaf 0x19e2444788b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1de3ac578ab)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1822fc5d8af)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1b22e44c889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x640a813024043084)) (.fork (leaf 0x15e29c4782f) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b633c658c3)) (.fork (leaf 0x1d61ec3582b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19623c45883) (leaf 0x10d613266))) (.fork (.fork (leaf 0xea15422815) (leaf 0x17a2d44e895)) (.fork (leaf 0x17e2e45b837) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3883906a0cc18a30842044)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x121892))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1c22844e899) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1a233c668c9)) (.fork (leaf 0x1de1bc2782f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1da39471865)) (.fork (leaf 0x14224446889) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1822f45a89d)) (.fork (leaf 0xea1a432825) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1e23a473869)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf61cc31853) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x5d03a)) (.fork (leaf 0x1de2c45788f) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x19e334658c3)) (.fork (leaf 0x1d61b43582b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ca2b452825) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1c23746d89d)) (.fork (leaf 0x19224444809) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x2023c440871)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1aa334628c3)) (.fork (leaf 0xee19c23827) (leaf 0x120810))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xfe1dc33837) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1422741081d)) (.fork (leaf 0x1822c4568a9) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1de33c4784f)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1762bc558a3) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e63ac738e3)) (.fork (leaf 0x10d18f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1be35c678c7)) (.fork (leaf 0x1722dc54839) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0x1ce1bc34867) (leaf 0x11e80c))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1b62744d81b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21d439855) (leaf 0x12e82c))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1322240c809)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d636c6584b)) (.fork (leaf 0xda1ac2682d) (leaf 0x12681c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1722a452889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x15a2744888d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17e2dc4b837) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ce33c648c7)) (.fork (leaf 0xe21a433829) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1de33c5786f)) (.fork (leaf 0x1101a1) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1c23646a899)) (.fork (leaf 0x104a07) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762d459893) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e234467851)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x15a2944682d) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ea39462865)) (.fork (leaf 0x16626c49883) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xb0d5a2b2)) (leaf 0x1762ac4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 0 2 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xe61ac31823) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ae2644b893) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1b635469853)) (.fork (leaf 0x1e61dc39863) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x5602c)) (.fork (leaf 0x1622bc5382f) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b232462889)) (.fork (leaf 0xf61b43584b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1e638c69873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x18624c41803) (leaf 0x10960b414))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xd219c32863)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xee1bc33827) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13a2544681d) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ee37c6b897)) (.fork (leaf 0xfe1dc39867) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x4207c0e81b)) (.fork (leaf 0x1822c457891) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe21bc2782f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1762b45588b) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1d6394718c3)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1d632c5586b)) (.fork (leaf 0x1762744d88b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ba35462895)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x12620c09803)) (.fork (leaf 0x1de2fc5782f) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d633c6588b)) (.fork (leaf 0xfa1b435865) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1fa3746689d)) (.fork (leaf 0x13a2444688b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17e2dc59897) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x19e324638c3)) (.fork (leaf 0xd219c32849) (leaf 0xced96242))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fe3bc758af)) (.fork (leaf 0x14227448821) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1ec3983b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1622bc1882f)) (.fork (leaf 0x16e2d459893) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1e2344678c9)) (.fork (leaf 0x108a0f) (leaf 0x129822))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1da2c45688d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d239462865)) (.fork (leaf 0x1a22c448889) (leaf 0x13783e))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1da3ac728e3)) (leaf 0x17e2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1ca1d432845) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1b22644b889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61ec39833) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x79072)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d61bc3582b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x11e23445883) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x17a2b44e88d)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1aa334648c5)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021e43a839) (leaf 0x130830))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xde19c17827)) (.fork (leaf 0x1822c456831) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xde19c2782f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1762bc5582b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e639c718a3)) (.fork (leaf 0x12223c46889) (leaf 0x13683c))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1722d454839) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x2023045f8b1)) (.fork (leaf 0xd219c23827) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1422744d88d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b235c698c7)) (.fork (leaf 0x1ea1d439865) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xba1340e80d)) (.fork (leaf 0x1622bc568a9) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1a23346284d)) (.fork (leaf 0xfa1b43284d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ea3545a875)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x116a2b)) (.fork (leaf 0x19a2744680d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1622bc568ab)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d21c434865) (leaf 0xd259d338))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1161ef)) (.fork (leaf 0x1662ac51883) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1021fc3d85f) (leaf 0x106605262))) (.fork (.fork (leaf 0xe214426811) (leaf 0xda19426845)) (.fork (leaf 0x16a2cc51833) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf61d439853) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023fc60881)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1ee39c71867)) (.fork (leaf 0x16a2744a893) (leaf 0x1388c0))) (.fork (.fork (leaf 0xe619431823) (leaf 0xb2d5e2ba)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 0 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10aa19dc811067509be1378b1682bf057c58d426b84d62c5a1a3cb1d122e26d44c743459246069a1a1ca4f0d8e29c41a0c89b1469027e04f8615162909d658b829b04e90cfe13a8b16867b14ac58f433b934618cc32c4339961e16ec52786fe866f0c1c1818196866b1094216807708de06a2191cb11029a135411c42f986160be2190c14d08b90c7e0dc86870d9a1a0218ec27516ea09ba18dc1cf16210c6646e8bd911c10c5e47488e7035d0c5658b8573041e062c1354313916229a446c430d88020bfe2a9852685fb26c44db8b2a85f7258417d415f82be24dc17dc965035d0be6184819685ef2c542a9809d0445041e082810703510bd655f8aad0a5d0bce4808905034d057e58d893302be24da178c5410f2d0bbe1c38385032d095e58e88ff04ad0bb61ec8b1d05d723fc4c542e986d20dbc0d442e79fb23fa2124c2491c2d0b8e1248e1485bb092470942c584923842160c2491c1d07960f28d26857f079469242bd83ca348a15dc1e51a410ae60f28d1e82a3054468c42b782a2345a15ac1511a290ac60a88d12855f054468841f983f233ea156c1f919f10aae0fc8cf6855307e467a42a583f233ca151c00b19d50a661168c9c852708b464d428f845a3262144c22d192d0a1e1008c7a842b08546354285842a31a210bc21718b908c610b8c5a83f7313411881fb187d0a061188c3a84cb2c1c4324093960a024a131cb1d130e2f8c4c54259963a245c12bc9b51309094e588873d174a1cea128c73f0d1a1c12126c0fb1619092670580011c1908fe67e869519fd08e60e58b10846f023c0444219961e1c1c38288cd0b7a0c9a0d6c1ad0e0d00ae194802b066108165878705173e1c0a101cc7318ea07fe3068b1283f333bc0dc8cf082a33434687814f829e1ab40a88b14829f053c58841f799fa2d6c67f41f39a5234ac0bcc179030a2c3c3648b1083cb346c0e08d1c819718d40658b1681e7337466d8b57196d002e0058ccb19b1002e11b80f3045a327c10d8c910432320410a8c7103ee07cc0fc81ff040607940058fe71fca3002005c00b181d07960f28c1c8407080c61341ff83fe30d20fcc1f9188907ce0f98c5483ef081463140f3845a086c1008215042e32cc65a8ca1194632746468c8f190631f46358c5d01e607ec0fb8c3d187e30e461680f1185503ce6268c4701e62c3211bc22d043608046638cc9196e08d46578c9d191e31ec6398b4b18e908d665b8ca116a6328a118c231185206c4615423183ee30b2116cc93037e325210dc201043231fa100c21b045a08040fd81f7189e31446248c3d187e30e461680ed185508b610b8c5e8437085463642198432085c1028c6084330854637421798ae000c62c421598ca06cc633420583e6080462941f383f207cc62141f983fe07e461941ff840607fc6124203840608147f28fe317fd08160058c0c8407079460d420183e607ec62041f383f207cc61841f983fe07e461141ff83fe08047f18fe117f908060058c0a83ff079460c41fb83e607dc61741f383f207cc61041f983f207ec7f08fdf17f507ee0058c0883f3079460b41f783e6307c0fb81f91fba3f6c5fb41f9801630120fbc1e5182507ce0f981f71fbe3f745fc41f78016301a0f9cc1503cb2c24608400b960a300a004c009173a002a0e4c0091736002a0e3c0091732002a0e2c009172e002a0e1c009171a002a003c00916f6002a002c0051676001a0e0c0051672001a0dfc005166e001a001c005166a001a000c0011666000a0dcc0011662000a0d9c001165e000a0d8c001165a000a0d7cb0b160e2c9a0d4cb09160a2c920d3cb0716162c8a0cbcb0516122c820cacaf700150646579800a82d72bbc005416595ce002a0b1ca8300150586449800682bf223c003415d911a001a0adc889000d0566426800282af211c00141559082002a0a9c6bd000d051635c8006827b1ad4003413b8d66001a09ac67f000504c633d8002825719e400141298c3e001a093c5f7000504962f98002824717bc00341218bda001a08fc5eb000d045e2f480068223179c003410d8bca001a081c5a9000503fe2d3800281eb169400140f18b42000a076c59f000503ae003859d00090396003859b0009038600385990009037600385970009036e00385950009035e003859300090356001859100010346001858f00010336001858d00010316001858b000102de0018589000102d60018587000102ce27a8008816313c400440af87d20022056c3e5001102ae1f0800881530bfc00240a785fa0012052c2fb0009028e17c800481430bdc002409985ea0012045c2f30009021e1778004810b0bb4002408385760002040c2b5000101fe0b1800480fb0584002407b82be001203bc15d000901d60ad800480e70564002407182aa0012037c12b000101b6094800080d7049c0004069816e0012033c0b500090196058800480c702bc002405781560012028c0a90009013e0528004809b0214000404b81060002024c07d000100c603d8000805f01dc002402d80ea0012015c071000900a60378004804f01b4002402580d20012011c065000900860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x6e40be81490259084e103821284a30944587430d861a2c7a298cb130f3e2eac3ce452b963e14c45ba852a817306fc05c45658e6e2c42297c52f163d149e2938b1e8ac714c458f45618f8e2c522afc7c3162915763cd8b128ab71e6458945578f3e2c4a2aac7c5162915463e08b148a9b1ce4588454b8e0e2c3a1d5c3ab1635150e000884e838b07145444541838e2ba229fc005112907260e4857c8a6f1ffc58b452d8ff62c5a294c1bf0c51149649c8b1a8a4700041614521926e2c6a28fc98f163914764c38b1c8a33262458e4517837204b21d4c3a916350eb61d68b1a875f0ebc58d43b387662c6a1d8c3b1163514560e086be8a2706cc0444511836200ca0e8c1d11621143e4c68b1c8603001418044f7838a13da0e6c1cd162106f60de8b0e836f06dc5874079800601e20ddc1bb161d14360dc8680844f089c58a422984522c52112c22516290ace00382b2845708ac58a4509930a2c72283c703161d141637e8b0e8a071c1458744ff8dfe2c3a27ec1c915e913ee54c8b1e8013002457e44f995262c7a27ac801162d13ce3cb8b1289e32a6c58f44ef952a2c7a07cc0f9161903de07b8b0c89db14a458f427184e22c5a139c273162d0c7618e8b1689d706cc2fc44e990062c5a23cc7fd162d11d63fc8b16855711d423c8b28851f06e43bf82070d021a9458a421785560a3c67280f319ce2c346658ccf1976085c65080cb19450a3e665828e89cf3b3c1cf8ed089cb2c5c3fd8bc50ffd06d60da8b0e89c32c744ce863304c50c461878311032d136e6af87471ac10fee1fd819681fb03f458644d794d628e45f08a308917122c625428f851e334a1aec35d1f59133e1ae8faa8407080c63b444f889e321a265ca5f1471131e020802f06550dc673e83711cfd12e66d987d51b6912d658987cf0d1a1e7a1f0cecf12ce3b420abcb1d130e055c1f040998652026419544af8ea607f40d784ad800a06a2254cdf1053e37ba251cdc11b8636cc6da8da716ee367a250ce7d11d639fa24fc7bf1629126e40687fa89330534232406d86622cfc196406b80da01ac11c449785aa0eaa24aca490869074e0e98b1089230a7c4158b11161a137c02f8238891f258c4af8b2a85ff0bfc58f43d785aa14f421242a789b205b425542a38d9a1b540d3429f853e2c34153883116210a7e58b829f16190a4e58b827d04d90a1e108820f032d08d658886ab07ad08b61de89671635086e37286e7034d08061fb84b1084907e60d885ac83ef1b8436c81a683cb2c4c3cf8bb70f3505464868909034d03a658e898917d22612005c1f7091e07940a882151a1607e414982870016080410d822d19d633b411a80e91946337431e8c7481d331ec64782a31942336c64180e916190a8e64e8c8b193632c46618ccb19a90a1e1438cab054603cc65f4293854603cc1498cc319ae002c676448f83e634d20fbcd491a8e123c69b81f71a71123e10a8d07056e0afc156c1f31a650856156848f051e335c10a82931989123e674828f1996334a147c215198232fc11a821783f6329a10ac1fb050e32b20fdc28f091e124410a8217091607ea248c20318f1123e2278c8889172c346238061189112266fe80071bfd121e71b80051c71121658e8e45116e391a23fcb1d1e1a26e4785447d9efa130c7bf435d86ba3ea429f8fa686bb0d7458f44699f9207247e542999fa200247e94293850e32c414c844f04363232143c29308d2080c1434469889e322a0f9cd2903e62c5c3748d2a88c738a44418e2a8447088c58a4345963a0d140d388a71309115e349879688ab050c0ec81d2889f320c04f8c848893336c66e866f0cd206ba0e7ce771d163a3473e8e7f1ce22e2473341cb8b621962038cb11039601c40e74445835e06fc0d444418b6e1c1a21fc6a10e7110d651c8be5146510863ce8b12883f1a4c3ce441d949228da09dcb110e6e04ec09181ae88331e54589413b96220f5c09d8736882f0e0c1bc81a8882b36cc6da87e51625104e5198bc7147510462968b1e881f273c4e881a6881b1c04587417982f21b4c58b4403921e2c721fac331005610b421280a700ee06a21f5c107035200fc07343e9915222bc0d340618b9a018458843e788de11c40d440c18182030c0cb43e5881e10340cb43e3963624dc5ea893887c324cc58d43df93162c721eeca4f14a20b5419443db931e2c721ecc3f514610d2609b834887af1ccc58843d388e204dc21543d1962e0a6c0b4831c879f119c5af8460874f2c74492863913090d164928344874b22740d3435d9f4e3ea41ae8aaf16350e8640887fa873f25d44b781ae8737276c4ec81a6873335946bd436387de0d8a1cbc95b175a2562136c26d162d0e5658881d516be0c6a080cb0d053604021c9c6890d010e467c881c51f250e3e586829702010d4e58b829506a50e3644c898c87171b1c51b409f813e2c321c4cea11d6d070e78c81c31e350d9e7d9836681f72c3414d80fa86ef2e2c29743758f922c521b9c3f70a510d5e1ab8fbc86cf0d5c7dd43659416282459543638a7a14c2095c1590255084e58a821316261f3c3e4413d961e1c0409e86fe86c31dd4340435f9eba11cc7af435d9f4e151c7d4435b91c62e94470435992e22caa1abcfb7038e3ee21a9cb17040e09aa1a7c6c7147907560ea8b10825704ac0d3434b90f623621a4c4291702)) (q (ReplayFast.packedGroup 6 0x9ba33ac2a30ce91a166d987d91b691a0e2718b10853b0a3414e86348d030a3413740b9813602e233fc8dd17ae237a33ecea71d5d19ee6af874d1ac119e67a5835f0b8a3d547b3863c8c6b11b431a467792b604a44a846758d061432335c7cd0cd519ce3498b0e8cdb14340d344f78cda2c320f6c1ed09ed19b614d80f68cd71f4c59546699d8e3b7209dc0dd01ae043409d46679c320b6470d4665962e0a6c0c1826a8cc721d44ad816111c5186630c82fb12ad197e18b81af10ea238a30ccbad0c22186208bc4ff022e140a32dcbb30819191e7a186459eaa3d9a320c88114d2238a116c22d035118fe7c384e31f1118f62c4847f06ae162c1568367057d18a63148b168c6b11ac594462984fa0f42109c207162a18545d682128c4f21ec42c89cf0a8518963e881ae8c4736446d346218c3e2f5c2e48a7111bd187e2e48a7111b9187630184ea8c371f4430885548c330bec0d7887512b5185e2ff84ea84e32c5c1358b6504e1185658a869f0f9e1582109c20704262c52306c60b10361962149c6c70dc60a4c587427b962e09ec145831c84271a7c1094547957e151c58d4365932e26941b2457990ba15e2304c4b700860ca22fcca6d001117de40686c3100906f658781b716b206f211acb1114ea08d22d9c5b303f117d636d86d7034d17ce42a886f0a8517c646c88dd02b604ea2f7c6cf0d96069a1f9c3f307e2065a205c9e508162c7a2f6c6dd14e228c22f5c1af062e21dc47145e98d22156a2f3c9c91396069a2f2ca0d141e06ba1fdc18302da2c3c0bc83a087f31b445248a3c85af0fe41fd426596360b5c52c8265072229721b1c363163d06ee09b81ba8bc7083410581968bc300ec2ed45df8812101c0cb45dd83b207740d445db85aa130419445d98a7a14ca24ac6d10929175e01c81870a21175643d85428ba7267c1e68b1a8ba32c5c361880d09e9164658b86db0c7611d22c3ceab1d8916167558ebe8b073a0c74c4581850a39b22bfce571cd9122672b8e72890b1224242457d9b72373a2bdcdb91ba9122e2458da28aef36346d144af9b1a36a2157c2af1af507ce0f98d56895334f46ab449b83e63542243cd3d1aa1118e23185871d59118e16085851d350b0615884a91d090ac614284871cdd0a16231828505620b04710446388c63962142c49b050a160c6f3449b893616046e8449b893615fc6dd449b891615f46d2448b891615ec6c7448b855e122c6be42b9800221f447188bd109d0abe15282b91acd0a960f982af1aa508de0d9801305de08da0f9c2a503e634fa23ec183162e05b40c4849b161d00ce007800d0362016c19b8032888b0e0c47888f906f21112234c74d03ea12ba1b0c6d7139606e4353868b06c10e464df886c848715dc12141fb83f61642118c1fb199e08c423e8ce2854b07ec152846919a10d761c8835c8b1b0e442c645898b1216322e7cf591ed917367ad8f6a8b8b3d647b545c39e6a3d222e0cf351e8d16fe77b82dc8b6b3b3477145ad9d963b8a2d5cecb1dc116a67508eb88b4f39e474745a59cf63a3a2d1ce791d21168673d8e908b3f0af473142499bb609222cecddd0491166e6d88dc48b3336bc6e245979b62371a2cacd831b31002e0058d728b27002c6b84591999e0a920fdc59103f632a22c8cca519790a667e08298857f3efc14c42b79f823f12156cfbf1f89085610a8d5a850308546ac400b842a002c6ae42178502350210ac591055a0afc15b8217042a34222c8c2811a89163e1408d4285333f0c14c43579f6a0d5a1aecfa506b916367d1835c899f3e84267458b9f3e133a1c8cf7b072116267bc8390889f3ddc227447f9eea113a171cf7105c50b7678482dc858b3c1c16241c39e0a070c23f8f128387070c79045879d2e161674084a99cd6121e2318e54857b389c15e42bb9c4a0aea15ace230569121670f82b088c70b0424284871c3a118c7164487890e38ea242c4851c9109266f68248855337ac15442899bd20a22244cde505090b062c182c10912378c2548df28913122470045839b9a16066db857f9b4215f66c5857b9af2122e6b182b99a9e0abe0f98d3a854b338411841f388fa07cc15c82af1a02337c15241f383e634b223ecccd08d3329465c42039872080a173cc3704050a66173829908d23f3a14cc2991fad0b9e173847d08d23f3223ec2991fa90e461c88f8f08fa3e121c8c3911f31113e2278f8d08fa3e0a227c3911f2d0b8e1718f8b08fa3e02171c3911f290b7616e847f1e2d0b760e18f24858b0b1423f8f14858b070c79142bd857a0b142318e34858b121c72142bd890a394215dc2bb057a118c71942bd890e390215dc4851c9d0ad615a82bb08c638c215dc4871c7d0ad62428e4c85630ac415a84631c5d0ad62438e3c85631214725424984920ac42548dfa8563122470442a985c60aa42548df885531224703428985ba0a242548df6851312247024285858a0a142548df4850b1224701428185020af410b8d0505690a060f98d30846308c415d82b10552340a118c1f31a5d080e144844f04060a141188281091504b60dc817f028e04b22bcc001114e21f44274575962e05dc149443f96221cfc21f4341949e0d022b8c1b907e604cc0964441961e1d0c2204089836602ec04e808887272c3c52486970e090d260dc8392859711c41a442c380020b2c1f882c28ad7) (q (ReplayFast.packedGroup 6 0x2b8456a852b07de2c7a3fbcb0d00b2040206cc0cd016e1db406c42eb963a267417547f5818e03240cb47f3881e104a3f8c4850e6d1fb61e28b288f93394c72d43818f920e0459442af854a0abc1cc81bd1a950f0e1e183e116351fa64ce83de8fcf271453483f88fcb3b643f1c7331dde070a3efc8110fb107c66af81f11ac103ee586805f01f51ac63a186b087873b3c1e18ed08fb7337466d811316191f6623c8bcf0a591f5e45587a88fa70b642a143819cfa0e0473f47cd881e216c2a147c99cfe0df473e47c79cfa2e2473f47c5963a246c28443a591460e923e1c63b0c720e6a3e0c6e513b628c23dfc99d13210c4e44083128f7b15545dc855e8a8f151c58947bb8f46069c45985088c2f1dbc30986168c6f18dc6518ccb01e51e7631685ff0ede1e723dac17102ea065a30eca6b03ee28c2179c2f30c3910665e48418814b02940d447b39d9e195c76846fb962a367425c8da71b7919ce58785bb0df5191e2cf8dd70b4e0aa41c482bb0b56397c2428e750e6e3a2c2e28e9f0b123acc1ab8ec70ce63b741b38ef30b161cd423f872f0c8d1eb67b3847e88ab115458847a98f522c723b0cb1d0c6e1d821a3cb1d04b22ec41a347ab8876074a3d4c51f1762142205cc1070171117622e808b08c91e8e48a8919034d1e7e45989150a391e7648c861309d51af61c282c906061af23cdc18d001a0c2c01c80c0821700e419441098212042c15581068947370c2518d9d1b4d1e661398b5104d503060cb80c10a211e5e2e586c58d8a1a162d881f88abb157434281ae8e0f267428e46959b661c1c6da44c7961e09f40db432b865a2df419544978ba6267424b8b1a827304e434a8b0e817702ec05e81968133026426381a88f2b1cbc7a143af96fa0eba3c9c63b0c72069a3c6c9b512a11e2e58d83b316920eb23c4c5d30a391e1e174832c8f07203c30586588f032c3c25b877e8b23164458b475d8eba2c423bfc04303691df602981a88ee70b541fa476990fe150a3b3cb1d04b226d44568344844f2c541158b4d044d074658881d11686074a3b0c9a30a391d7e1e586088ea30f2c3a8417382e62c5a3aec0530eb30a8411c47578d86140a19dc5bb0675164641585908eab271c5688a9c82e720ac2e8413f827e05cc28b4629826e11c421742099cce3a1c74484a11ca615fa0fec62904122c520facd5f1ac207d40fe81a88ea30b5425883288e9f06d403a81b68e7b2c7444c873b9346146239cc2cf06611bae084810b165119e605481a88c7f2c3c3498a4909fd0dce58f853d06e517061938b87065d16fe0e081ae85cf2c5c31984e4858b0b9c375863f1cee16841c485ab0b7e170433c8f431e660b147798edd1d8e3acc74f81ce8c7b0b9c33c458f85ce18f2242c6eb0b7d0b8e17382e283871bac0e1423f847e163a142c6670909080e11f866704060a1473942b58cce0ad215dc6670575167e333859e850308fc1404217847e085a0f9c203047e07ca10ac23f0429118e1018667047e118c75f42b1847e199c10182b08b03080c11f86670b01122e11f820309150b06101823f0cce0b0474c449b840608fc24d42af847e080c15742a5847e080c15240f3847e080c0794595801616522c4c2e70b110d76173835c8b1b0b9c2c6444f85ce113a23fc2e708fd170e31f85c28e6f18fc2e047358dd60b1216ec6eb1df20b72399c63f1e611cbe31f8f328e5318ac31781a68e47052c28b471b82fa06040cb4713829a08aa387c18b031a065a386c4a31b0e3642385ca3f148a2caa206cb0f088216dc3a1840c8e0f1f8c3ef81ae8e0b2c4c3b587038fa20792380c4d5029208e2206cbb508191bfe73e84451cfd1bf658785b10df7206c27f46f9840608fc1528399055e136c6a646f7933a18c428e46f586d60db459446f3936a2642378c14d03a51bbe1ab858b06ce19ca376c5511792127a314c7731625164e4068b12801708fc2c986ed1a961b4c314800a8ddb0a0400546d3837a34da31fcf2708163ca211fccfd19fe18fc11f8b128c7f04e458742e79f1218fc36942038dda080c2de82e68ddb2c3c173804704051bae77e83cd1df519ce7e382988c53085c10a461b82ee134e26984aa89c7136c69c4283850619cc279431f89c6135451a428f8306061451941bb83b206ea0b0cb17017e18a2092c1a70d1607dc58981a7081e0a3a078c12501e2069a0adc16102b6254a06cc1a707361aa418f40d381b2034c1d5405b8c362c5201bc05b006d1ba64e68a9c85cb148c35e82e50dbf29c446c46db961e069c1518687022d00de01b8510876307fc30583b08bd31a445d385e88daf135425546d394e22c422f4cb130f9e17a2348cb130f9e1a4421046c99102281a360c2cd0d791afe58b8821103609bc0b48b0e8d7b0b8429143cd879a26b458d46bb8076144232bc0a9078606a2090c121023e195a35ccb1704fa05dc13746b78b922c4435ac29b1619094e588873f0d3e094a359c5530a651ac639f81ae82532544331895b025206ba357c383064d1ab67a88f6283df357c0f78d608abb36cc3eb8db48a8b136c6a68486846312fc2a281c883f72c4c2ad8bb30ab903ce0fd80f3046119ce13e867316251a7672d8e708cb7357c3ad8d60837b357c0f08d60807b2c3c0d485dd007a06f2230c46117061192283c65b0a0d1a6615682be8d2f36246c846898536) (ReplayFast.packedGroup 6 0x2c5a2c0c5810b050c6645086e10b650a2e18b831884e709e41458272918723c40d748c1962e09e4145826e91772c7447f89b50a1d1a0658e88ab11fe26d43d44563962e09e43404535963e14d42a485629123336c3ed889103511a663e887cf0cd623bc0d7436786ae0d9c34c48498b9621222c5cec3106a3b643ca87e31eaa3cfc7b38f510b1a3d8c1ab844f0d3202c62c58366815b0ca419680ad016114e629a8539165118f62a38abd0849088646088c304410abe46182bd0c79032e45d80cb055d0b1646088c305891be645d80cb0df1199e461863c8b1f230c2c745839182160a101c8bb0196199c10145a9918216a21c4c8c1071107ce06581f288c7230406588bb0cce118a2c0c0cb11761602245c0cb1176122a24dc0cb09350a9606582a481e7032c079439991760e622cac8bb0b29002e45d800b1b06366a1abc8c306ad0d9e46183669227230474e491191763602487c8bb1afd24364608e9e91d322ac474415d82420bec0d7815d0a49241e21684330ac523f658f856316e613b247dc1fd040e1392312c7cf0c4923e658e899d0c661472019c03b006523de1e683288a2f04cc28b48f3827213ca474c99d0c661bca160c63310090ac645d88c101960ac42c188c905811bbe461858d0ddd001e0038b288eff130c524877f161d239e455851891bf15dc2bdc57b0511233e5878043119d236e2618a3291ab018411c48d1970a0c9a467cb0f026613040da48cd80fe06a2033c2f905ad00b6033802d0149232e26083269193399c3e348c39f5e15647d848c19d262c7448d8e94894736b425148bf8cba2e84330423d8faa08f458a48bd963623fc4ce8520917735d40fe8d768e1b2c546cf8dab0e190fa605b85cb07d122e6020836f065522c63ca8f54915b229c45681a682170f2c085420185aa0802457c57f114b15f414245bd85aa2292023c5bd008e2c3a452c53d0859228e31889a31146146244fc2d506611e5e31888ad0f2d22564aa8beb12a5224e31988928a87069c3d1854287d30fa433f4865912a032e6508ca301962c323bdcd931b4e21920fec1fd0ef62c5a44ec7331ce9226e29e83f706e62dcc2b148978eea1ddc0d34895999603ca449c81108f115ae2ef856a9123009c016832c8b67172c31885b2911f2c5c40784e4911b2c5c3bc84e4911739f420b8e7e91130a246de8dd2910f39f42df8e7e80f701ec0d4488587de0f5a43bc99d10ed21f63558a0690f304cc2124065875601941d948778c1624f20a5c14b0ae10a263338288850b199c14242a98cce0aa22cec6670b39092633382488563199c15845818cce1602160c6670581099629e83ef0859058e0b1815d04c91ade1e58b1a85af0b5c323c4b1095514ee4558b1c839314ec0e442218cce365c2cb8dab04921a5c323421d8442087411c45eb8b762c3a18cc3190d6e17aa439cb0d00be13da437c9d110111a5e6e084a309721a5a436c9d1092921ae26189e708161092401cb110b92200a434cd5f0ec63582433ce7d11f239fa432cdbf1b0e15da431c8ad0b9623620b9c76b02e521862a58ba30a0504e609c8b128acb17243a185648e831d043a282fc90bf00140d7485d840212c403bc0770859216641084f2871b2c744da838c8c431a343e7873f0a2904ee09d862084af2c74455825690af137c19046679bc220846ef42158cce085409a8d54842b08546b641359abe35846a68b6f1a95049e0938135034d2146587880d0c7d0c862a98320806f05ec01b477b8ef62c4a427c1df03b62ca2300c60109d521364a88be712a5212e51d8bc314611c1e69c84a9161e35a46b581bd1a96121a0a8cb1d02a21c1a1acc96906b11a3e587873f0d1e140a030c0611619212602381f8908f242c58e473787d21e5a2cdcb1704da2d541394541956615022cbc59b0b2e36cc6da8dab1b3e2ddc6ce472f8ff614f429545c3904614b2242c4850b850b7616e85c2856b0b7439b428985120ad2140c2811ad9199e10a8d6e8b871cbc2e142bd8e5e3d120e1c1c31daa3bc215dc2bb0cce0af4732484585763982399c2bb1cbd070e0e187328e6b3bd439a41ad8b7a06b2421c0cb16191566570855916291a0e53b86829083032c586482190422c4a411c0cb16191eee3dd8b1c8f9b103c411479f81a21f323ccc0c5016a22d430e42f3819a0bca05cc01f0171084e0fe82128e031e7c58e413f825e04fa0ddc1bb161d00de05e80368def1bdc58e46c182fe1c022f4c5e916250fc61f886c08d7f203c35f4627913e189a149c6dd052515e64e485788baf0c2c2eb44998aa6126211bc00d046d1b2e2a38ac081b3035406c46bd880e1af22dfc8f1082e23e42df42318f322c5a053c3c90461021e04380a708bd14363ba86870d96143241fc2d9160e219a049c1ff012512a611f84a881fb2c3404d80fc9033130c40c46ed853e0a5c3768b14907b22d445981a689e32b442784125824a2c4a25fc4bf09762ca2058c0b1165120ee3bc84ee90730f9429148378d0e13ca41acef30e6920c620589d709d9017602e85109047069c0fb86a50eda202225ec4bd103311ac21645f1853e0a6c5888a7103ee172c2f848138b7616f4194480b961e16c431f48098d161432401c7430a99200655d84fc8fff109c2168139098613fa359c2070d651ff606c81a68ff70ff41ff819688332c4c20c84f28ff3)))) (q (q (ReplayFast.packedGroup 6 0x180c22b49af8cb621a40d74927901a1a4c28146fd8c16115a22fc6fd034d079e41e89268147079c0d440858146021422f49ad83c62ca24d5ca431479219e0c184f4906f0a8419146ad9e960d7c35641878eea20da03ec18710cd01ce039807d03a126a60a787250471269e58a82a1044526862a286d312a515462a8855f179e2c523f3c8ab0fcd088e58a8553029a088a389cb150aa61c4a4cfc80d112e14b2153c4b7054d151625489530a8a228a433c17f032d12be6c38d91095e2c4a2e1c2690b85168e40786330a59157673385a70b4639f473f88671cea23c4399855d090336f4154411999ba336c08c8480932b102c51844818fb6120408d491190ca24424c9c21b12b525ee0fe8270807b006400b801b0079255e74585a892ab128472949118952254a3c4c789161d21ae4358a30908f15cc4238b1e8d7302fc35c48ed962e08440638270906725a44a7469991da1a623bdcd910df51cd641586dd0cbd00264db8add1066002230fc47304c90ade6ce891116290a6615b829882472c4430f85c9024519b6247895717ae255232fc80f058109de143827689d32c5c407863309d1052e105814a8bcf08442f3411b8236337230aced90e6909de05f82768567211473a418f831e0aca044c20d0111181e58a869f0f9e18522f3c20f05f10c5e18b865f0b9219fa2c1c5f50cd90dd65d683748a9b181c4bd412382461532257c4af0ef50afe31d86390f26179c42d8768855b0ab415f43998732160a173cb170ef2203c17344e9962e1dac41584e88b0715dc2c143799ca625344898e7d1cfe0de42bf461586ea2eb430a498f8df60a223a4c7490e962caa4c6cb9309d9262e01986bd050d0d9e4e7836684ef09f40b48276827704ec588498981e6121a4a2ce8b1201247e75d8584855f39d474585a90b560aba34ac94d1226219c2bf869511490abe7388901129a3b1c15749119626361c25c8944921b083417b479b856618d22fccadd0bf11aa63548b1c85ef2c5415082f68f0b18cc45a88b311dd18ae315878488d311a46af46e995aa1ba22f8c0c5016a17c22b5c20f002615aa2cec011001e1e6a15dc59d0575092612482ba8b3f16742cf43578492167a15bc357056d0ab61ab82ac8b5324342d4490f921a3ad2480c90d1d650a061408910842b085448842a99bb20aa2451cd6b121d0886005822082bb057458d47ff92c61ffa08ec11d162d1cbe3978b1e814b029458b489b814a2c5a1b3c90106cd1cde05b873687d302d41f4479f91362c7a360c0c50f3d0bce05a82f28173007405c45d79396175a291c76d123d10164518b1c82e705cc58b41ad827206b209fc405027d049e3608b108207040c093403382ea00ca10fc21f03a9015602a811904990b6e16d85228d5f208413e852c890701043574481890612040d44987915628c24afc82b0ed62012115c22300a208aa496cad9125915ee6de857a8ef7257c3bd49859d763b0a429c8530a49260e3fd84ec930326d4320497f8c5a18c40d3497d81ea069a3ebcb1d136a1f5a38ac5150e2a084a418c53d05de20c24bdc9650a4925e61cc84ae92ef26d44314877957a21da14bcb17052e081c138435d936a22ac3d442e388fe0b8c1ae47078e0e243a489ce89122514e631a8538919f2c3c13e8171119d25c631c883c92bf257c6de45398a72258a4b6ccdd0232336a4b4c8b511661f324b3c9d71461258e2168b59084d00ce064803284ef0a6c13b411d8c66029208dccdb02360472300c601034d257e25c8d9e8afb172c1cd42858afa0a124aec0411195256e455894e8e9b0af47aa4659808e19621bcc8f106f20a143a6857d915e15f2461c8410c5a18c442c45d78eda175a3e3ce7d1cfe219c46141118222196219fcd39161e2c446a681bd1291082648987c704110a36146833e855f3b7475788351d860b743f282ae92b3375c15440a58ed6203c29b402f805e02924a9cd69121d253e51a8bef14611ce61b4873888d311a46b0494d9d0e244a3c4c043098d0ca63c483289293121c1cc48b7916e2c72180c3690601251e1cc8d9290d721ac51a48af873215da2c1c8af0b0525162bb88a492873a1c4898eae8e9b357c6b081f5037e1d3249ec005089124e63ca8f9d12710a266e9828892770e646c98da692733d547b3847f0ddd047608e8b28926f0cc45a0832e8c8b17143ca86450b1d1aa63c982568acb159458845d78d52202205ec059017a175a49ac68d0a6124ce353850c92632aec55a8b2a925f15fc2c140f189fe03c420c476f8eda1dbc0d3483b963e2ab441d445796262af422b492d905e0022490cb170da21de429648f38b8a0e24490413d961e16ec527813c8d1f2c3c3638a490d1d10a621684290a8e23ca39bc0b50e6d23be58b8897111d1cfe587873f0d1a152a3c2c78511dd24ae5648b2a92532c5c368852c924f27141fc49258d261062491c1fd040e14b2490c5ab0fe1216658987cd034e2c443b6868b10b20f42474cd4b11d22c42088c1110cb9247e36c86a510dd2476143852691ef267432c48ef8c261802474c49b11d117562e587cc899f172c0fc436790b617521aec35d099e0d9a474c39909c6032a3a9c8ff11d1162e7338e5d039e39c448682091d66162a3a6c74d0ea606ba2c5cec712263b74757858a917f28ac2774817917e23dc32e45b3903e205c595427384e6) (ReplayFast.packedGroup 6 0x1c4f24a5994b22c42533cb1d13460e32532c81114c90b6e16d8b0e821b04344714a658da20b02382c80f0e091f2e0d786250c221f2a52ec79d0436197a0f3ca6b03cd15ae58e899d0ad620f45254a5b9622017c588814914b3137c11c4a57963e154c1bb48db9d9e0ee4768448d8816123446d432f86d20cba2f6c8ab0bd9294e03086830e6208e2528c6830471292e28c8beb0a392906349870894771e8c3eb45d78dca175a04bc097163d0fce4f28ed084bf097c0638b0c84bf097c58680c907e5261e534898694571b745358a30945326d43e24a2594aa1a4c339452f8f8a03a41b98b1a84bf14bc58d825f0a7a2c7c58e88ab068d288e25884d28ec32c744508760927b1f6c32d893d014517ee25886d684d317ec58e425f963a09a412f85fb163a22ac1a384ec8bf7246c3eb41e983d22ca2198c2d50662227c2fd48178796010c2ed46eb8962136425545598cc2205a297cb1d0ea50b6e2dd84fe858f0b1c16d447b8ab22b542974187830e2c4a0dac5b1008e06d223bc8b503f10426084847708f61baa1fdc18307f62c5a45cc4b7060a22e21d0cb170da20e8235dc2d512b91a56738894d0d2a39fa197c2cf065d098e2e9826282f705ec18586ba81872c7c2ac8adf0a5e081c58a4039842a219411f4011818600e400841d39622074c5a381d494431b444e94a1f93b222cc51d4a1d91561b1c538886a8ef7081c5898d870ef50e2e26084c307162c3a50dc1a710f6150a17fc1fd0ef20bfa1fcc40f07f10dd63128374812f273404b4507961e1b1c3588506942f139c001822c80f701ec0a181a884df0a7c415826e91e70bec43a88ff072d145e10785168b17399c73a85a111e6162a508c55915aa0dda46fc6251625144e58a8d9d0972237a277cb1f050e0dca04bcaab09dd023604680970a2527f6165842293eb2984536866a93432c7c143892c931b12dc17c88148e0b2c4c3028704923f2c7c29e83ef108d0d4e58b871b06a523c626184b113a516d650b86fe8b1f3b242da87f10b8a27d42c744f994d228c2225c44b047113c656884f1179a13e234ac94d0d2a23c473e4235853e0a6c11a47e38fc6247c76d436791520d9a496cb1f131a1042482c3ef084706a41f38a1081430284054842292070a8402f81d68de32c4426a86f08cc3011c330481582da1b5a37cc8651029032e37c80cb161d1396272852d0a6e2c4414f805f047205e40b78b0e85030a046af8215042e34e469b8b6d1ac109065898b150faa09022c1c0b70b050afe47f82be8ceb033433a401180222682131c26316391ba648b86e8844b03541124837906e2c422d1c5a3162d0a9e18282a68a9b153458d47358ed61cd2391ca73125913ee204820b0e450dde58f83770a4d13be58f84fb17da13ba3dec7bd162911d623a8b1681130e1c0444561860627f21bacb1506ea15823ecc29f120518ae3ec8b168ad72414315400f801e15aa116c22d1d9d25264a4870c8a8b151438344f189e22c7a50cc01b002e028a50bc021003a028a505c6c7083917ee26189d283df17ec0f743e187c23a9c2c24a0594162c6a4cfcb170da2267a4bec99f162d23a60e084e6902b23a440a407b83a6009403d4225961e0a8c5278a04826304c44be404f80c6013c112406980d2015c1124a1185a6258a116ced1078608b2214c1ff01220f9c2144a0b85920eaa504cb0f103618fa502c6870ce519d634d8674940712dc195422f80d2015c1174a01807e0c9a3adc75b035d00960e9802504711f0e53487c3130d11d623c8bcb08e9274e4e98a3493ff2d8c0e64789961e12dc3c4470d8e1a1c1a41cc839032d02260478088913f12c444f49fd85c20b0a4fdc2df10ad27e658e89190fad27d67b38f550f2a20d44c28ede88af115c58949f194d222ac42549e78a8e2aac47e494992a6136c38348159a962c445878d3709b625220a9ced11d9e205440e89e4828b054c0a2820493cb25ac4b98b2a92bb0dbc4ae4467820e042423349e383520b4419a4397936a0e5a1a5c9b50695164e76d87e289e707fc2c984f293c307fc1d540f985aa2172011c027004603e24efcb110bba06a40a181d093bb0534150822e93ab018446c43ad80c60eb201bc311006d05060a089b28eab12cc43c46a7963a245c3eb43f580ca0fd211dcaab0d4d02e605c823304762ca2353c9170ea9160e3538582908f211c58f423d847a02e24e9cbf3146526e60cb833713431c6c02e43af962205a44dc43ad963601a41d783ac8e1b08fc5888d4d1aaa268234bcd910e1a36b434b473b963a228439d49259626206c492465d8c16267432e49cb936a22ac44088d8875b01a403183ac939320840fe82470a591bbe23f86ee938f16ec52a870889d71ddc27549c39622074c22e85dc9383292451941f5829e074a0f7c60f09d5028e6af8d6103ea2c3c26d8b1103de028a481c09f01ed098e131851f114e1e4a45fc4b70c3520ee182883a908f154c19e483b93822c7c58988470816240c41d484793822c7c5898aad0ef2203426c89c308fa12c42558921108e22fc47c446785be119a4e1c633163927064e08b130eea1ddc58e88ff107a23e24e0cb1d102218cc1fd86d107ee13642968573096212aa03bc07708490fee31983fa93530a7c4d449bf810601f24ddc3890b5526e642781d2936705b4301c5dd03ad00de01b819688af)) (q (ReplayFast.packedGroup 6 0x1cde40689208df7218458746f9811a06a22f5c9630bd61ffa375c63316391ade45487688d6712c442e87868d4b18e43c9883d0ed11a3e182807d0dd504a608681288997290c26544ad8fb625b425684488a1f22dc287451796220a5410381830a2d13fe58884df029a16bc150805f13fd0116022804309fd13262648b1e8ccf247458f46578ed6201c402410d821a236218bc899062d18f60bc86c306450826104894c8c6f2104319826a88231044353457f929a244c464857e8bf31adc50245af9622017c26f824485c30b8442b45a5832e00ec4dc455d962e1b442ae40519362014220ec9c5083916861cf80030cad163e555892c8b170eec1da884e8acb0854432823e86770c140c186ea8043181419d401d82da008400e801909aa277a2aecb170c661f7a2a2c6330f05150e2b28bb91005149604483e48a2f2c4458a84d50115107e589881b083d144e34184d5129d13464ff82388993100452b427582d209d2262c8eb11b912be14385730ae9127e5888d4b09b6073a243c69712b111363f48b1c889718cc47b441188222e5419e44398cd6007c2fc442f89921344594440d8df215da1f9c6e702a106de0db8b0e86bb21fc2a1433f91d208b216bc88114ea218a045cb1109320c840458024859b0fcc767427f91021e320e4c27f0ad213140e442c5937a1ea2161c5a10b4a232473a42b79b0e1a5a157c865090d096e12d8524826704cc66580f284b70b6431e41338e0e0904099833f055e2c54415825b16390abe3838133067e09040fe820716261b742d18b1c814b18cc05242a98c66223a12dc6dd03fa197c58942558c6626d439e424b91ce2c72122cb11029a1d62121c2070a6d090658b8dcb0ef60a22110c88f1625081647f87be839f35544a9415b92b20aa43bd8dc882672c4c6c384af0512144c1038dc8821720f41cd8a2a815f0c2c085401f905a19aa00dc01f0042006c29e8904809b0fbc359403994e222ac51a402d962e2c4c0168b0f163a206c3638843163e00e42b98b75009a14f416a8a7111560d741348797143a28d404a8a4b108e125c3d181391486265c58a81ff0eda0024049c66b0aad013658b8b1f0812101c3fa8b0c80732c5c58f80390812101c3fa8b0c80732c5c58f8039162e0324586403980720844026853d125900e60168b1d161e210c4558737162e2c7c421802d16262c7453b8b1501260d7c79b8dcb1b0e00e46ca8d370c6e151434b89591b221bec14488451b3a369c3ce8ebb1dca002c2cb82bb1e963e740ad820f04b60a1c1778001059a1cbc0d382251ca615840578e5b1cce15747b781cf019e39c42d48ea712020b14099858e82b72c7c29e892d04d104ce7678ed107863abc4ba844a823f26d443d895082330c14511409396261e74587881b0d8e1a3c206880b0a4629243498969081e069c1028095005e06bc302841915661d0453d402d805a2c7202dc94110ed012e5388797081e282a017c87110aa150a016cb170c6e00b458f80390016361c6ca85971626210c7a58dcb07de14f416a84c114ee18a475d8b151b3a12e43ce8dab1b82256415d804b163e0e14017820f0fea2c32017cb1f070a01343da83ef0a7a0ddc02d83ef026600bc28b405b8fea2c32025c52b0ff213b40fe820f0096096c12280a7161a02fc06487f5196e3b9400085611cce29c445589b500b6047c5898b17163e0fbc53b853d162a13b453888ab199626d43ce81f71dca14ac586854f05aa13043148093162e2c7c1f78a77162a1e943088bb90072002c6c38d950b2e2c4c25c8d9d1b5637046e5895905763aec29e82d5098218a41af823f1f3a172c2e4872d0e2204946a58f37110a258c25e8d55027211cc08c89490a2a1be43bd8a17035e0adc14488f3108a3a9c2c5409391ba23644a583df14ce174c4ce8065082e0c9c42480410125047e3de87d10f9e285c37f83170b4e394c39980af1ede047c0678ea6823f39d474585a90b563e7458f8dcb162e24047638edd106a0b7415786671cb61e541448f370ef6049439b870680b72c7c29e8b15162e1fe40fe856114e222ac66589b51cce000477283ef0a562c34107854f0f3a367475d82d5098218a41af823f00723e746e5821300b6285c37f83171ca6056c08f85cb0b9204940d78f3712c612f4479843902323a9c16181f305f225247b78220823f26d44558a7103ee237446c894b10ea0f7c0d785d3133a000c08f806503f2024a0adc9b514e22c543ce81f7093e1ef435281a70b960fa423b815b0b5e1892067c99d117502be17c8839089a0b5a04ac9a51495024e0928904805f10ec217402d963e2c5c2b9824b04aa2dd42b4856f163e0fbc29e876105aa13043148b1d108629c445587d713f2095c1348a4b122a247c29585d3092e07dc2a483b300ca01240678093129e241404a89630082090c1938241005a02bc017879a950729c44ad4a819b5637024e0c40f138129fe58e8a4b07be246441e4761963a210c3b08beb0e7529f64508a4a94f71e7429187ba94f324540fb46218d3e188253bcb1f040e295a37dcb1f0ef6295c37d487d8236122a402c8251009112e443894c888f0b243044223888e112a03dca6b10f901464cb83de804b2c540a680250e26088c028807a836f01040ee81b694e705340308a530646253a278c4f1163d279626184b71471001e7678ed10772) (q (ReplayFast.packedGroup 6 0x19e22e3c4c1163614f416a895d00ca19e22dac3ef161e02b441684511636001414f84278da222ac43b863304d226d440789290a7a0b5412c824b012a13b42958997092e19ac12e81ff0aae04e4213886b0876294a297c79d0c6614f440780d9107a159404a8a21132e125c2618a430cd607fc1eb81390aad02b61f780ac89bb196424ecb1b0796023c22d40ad962a127458e8451163613041eb853d05aa258c396829f00c218cc0b7814d003611b41ca84d103b617740cc819b04d213744838065014e02b448b8844893b127458e437185660dc228bcecf07823b4224ecb0f08a22c6c29e8b150c66203c494804d84d20132093ce53024d116672d878488a31d4c58e441f928e24f438343fb88a2116411c412781da1a5432d88ae81db394c7388695129a16d44574005800a15cc58e85a301ea1b943d187d6800b00141fd8b1c800b2c74200806101da2c3c4fc87d7122a086c2d1825f02f60a7c31988ab04b226d425b889b163609a4297872d083e127418489a906360a1c333886f09da1eec2a385c7161a145c38285e9035e00142ee808d024d145e2a98b14883f1b5c2d140ed8c6614bc396829f00c21b443f383a109aa10041ca89a90a2e21bc3ce882d104a18cc52486d10d2626d4455880f049602543dd8997083e03b43b2870891372c743a9452f963a27e43eb852f0bcf245410d452f8c661d4c45585a3136a09a458d853d05aa0fdc258824b04b20f3429785e707e907a67678ed1067e0f041dc81e88f7f2c6c16a853d10ca01943df457f928e25e220fcb2b003e107a244c4890afd117e58785ef08bd21e658e88ff09c119860218660838b284c0e247858e6e1e121d8cd87115d0bc61d882f090ef29845218a3490e32c3c34982da90cf29a43e0444b8086011c2254127824e0be2431c693138d107e559841e87ff0ffc43c416f82de218a255c2f90955219658d82d50a7a0eca431c1690b45116e58d82d50a7a0eaa188c211041e0c42229c45308b6134227bc09f0fb213dc44d48618a7a28a4295485d84be2104494485996261dac3ea853089c7242442c422183fa08820e5c0cb114a394c49785b5056102de05b80c50395126e6a58b110f0e126c271438d90aa0e321b8c3711289215e2a7854916510cce16a833290ab246c58e484994d2272a422c8b70ba6147241cc25f01f51c163828b12905f084438746d783061b5a286c9a30a19149e14382308807100c4858526900f137c0384689962e02fc3444805819622bc3ed84688b1f151c2c7480392ae1fa42d4449f826a127c69c47879a961e1a3c2c9450f0a1fa64648e708cb300440cb432b8962227c19585d30cb10b461b482d10659138e4a384e30e0d1f7e3418a7116220a840a6805309a11556317880f124515462aa89a90aa112a609c86930a7a080216dcb0f14aa0b6a09ac4a912a6228c09a82ae8fbb0f4c4f144d189a22c42144cd871626222414484b91b3e22ba3dfc58b0bb904a64da812880e32c4402f829b00e11e264a986d301e51e0645786d3019501d63c480750f01139658a85e3134d0e9658e83a50e81072e394881103950a462728b0c8467249c5874229852208cc04d82288f4b2c7c2b98a768f370abc45746998d32189213fc91904fd1e4e58e89b51232142218bc9b5062d10ae589860b157a2492213c42b16fe109a33cc5bd00ee19e23c6cda709011b7e45586de81e703cc4a988a3026a26223c3c7831aaa228c24f8d39131116565878d3709b624420c3c595030d0e9e2bb870d0b2e1da41d341f38f0607ca3c2ce8d12011d86746890e8b533a342d4473b9d16243a161c84505851cde4228e768e671ccc16142899b7e0a22140c2811b291c961408d9680170a040054215842a3652386c2151b2d15de10a800a8197032c2bb47078196364a254c865095108fe432823e81e703cc254448794e62c42070c0e1090d00be01781a68117022c58a46fd8ed62972012c025162106260c488668bf70fb42fd46f3915a286a2c1c0d50b051ae637e8b128d6f276435b45178a2e2c52028c0511639150e2a18b1084eb09d458b4095812a2c72067c0cf1639047e48a811e814b029458b468d8c661cea183c0eb11e5030e56880c280230c1c008438b89620e2a33ac0d50ce917de35c8b168bdb1e1458b457182ce15c21e4c737162d007600e8b1083930f240e4456594962c72112c0cd0449143644c86f2890f1ac43468708830f165c0c344158aca372c3b08d97049225646c38696874f25641244187890e09220acc1870b3e056469c8217042a361c6ca86970e0e332c07943458dba2a0a0c3c1591a72085c10a800b0b2e361c6ca415982b2085411f8ccb01e505660058d871b2a165c1ab859f0d2e372c6e48b13030e0e9c58e8769136a18cc40686c312be367c6d58dc11b6636d420a87dd02b22c7c2b98207163a22ac2974159963a1e5c36186330bda00e445588e7148629342848997165605644178344874f1c3466580f2868b225c32f41879b962c4c58e8779199603cc11f870d093e18cc3cb85f70e4a26d458e88ab163a18cc589880d0a320e9c2848651068a061c545850c8f0703cc11f477b880220523b4cb151b3a12e45404105820a024407347618016365c2cb456b8c6615aa043c83d147902160438085064d15c60a485708eb3399c73882088e832c744d186331495) (ReplayFast.packedGroup 6 0x2c3c113808b045601fc36181a900a6075c3a38a49046500a64da88830aa605345878693101a135452480290eba01cc0d4809b0176083410582f90bf502ee4ee89a710b21dac22884c9163500a601486de812310442a38420808b1ee43db840109aa0c84441884d047500de587880d0802135419081790c6611f44918779029a0c3417b89be803b2c7410f8b1f027e27145868045003a2c7410f8b1f027e01141aa85670ada2c3427f803706c22c6c0488256803b2c542eb82bf0ed60d542b98b1d0086017c18284d907961af43af880f065e0b6413b84810c560a4429b801d145e1b9c0a4829f020e1e8c05d82c504990afe58d809104ad09de31d87a30d49011609f8305161e2034349883b16361b4452480450ea1051e2b98276812325c415f40378542017c05e8043060a13641e5875f065e280c22382c906da0dac0a380371366213c04883bf017108ee05e8b1b05de08ec3d389e7084104fe58e821f163e26d42c08b0f0086138458d89c5062622ac2b982f5161a167c09f8adf06b62b7c3b58881136a20ac355859114ea281c017810d141e1f2a1adc01d14d212943208a03088a283c1c7413f817a22ac1e5804302da22044da8b15029a154c1508089088e082c115813f0ae20b5c1ad87a3034e105c2bc85c08ae32c542a9814d054208ac41b857100c2170420b88e08b3f2c3458e8581161e05b41b085d70b3d0c4e58e821f163e100425b89b5102a008c18942cd859a3aba2cfcb15106e018442444e1963a23fc2704581963a1f9a2b8c4d505920b3c03e80248abf289c51788d910f6086a2a2c20f0ae1150658a8d9d09721e32297c99d0a8902be16a80ae8a5b01640bd44f58d9e1a1222bc53108ae1e9c2f784f487cb332c4c4863307c900de26c816d006e051c481444781120f2c17c8447032d0a166ce828487cb223c6a6412f834e17bc342412d832e0f94097812c8a4b225c2d144278cb621a4213451d8e761fa43b044f799ba19bc66d44ed8eea1b942d141518da229344e940b7963a182c4ce80b702a1072e73381cb09421602275c0530729124673382b30871120636e895e88eb3974738820881b725542c040d7836620f200cc0d701b61f1a00bc0170032222a21cc94512aa116204bcb1f0ef2025a213c85f0145100e30785fd09d5056e38682b702b50fc641a8f9d0c890f66200898c871f1a8c364438380860f2c16a8817170a232a1aac401054d0d463f0854084ff2b7c309827e85eb2c7431c879285e7102c4e6837684cf0184341873109a10656115860281ff2c7407f8005032a1dac32f80f502832c743d187d681ff203c0028b1d0c662c541218553032a0fbc0a08b1b0c16267420182f50a3a2c340ab80ff107a269c44b809f05e505061f7880f000a18cc12185530bb209a2011c023163a26743198005032a05043bb883d0ac9050658e800504ce22aa011c023162a2c7400286fd122a1f5a011c1e316360504011407180e21be2181cd550f1100de0448036848707f41214267963a197c07a8b1d0c6606540a8423b817a149210fc779047505061fb853d04d2040447e4029961e1c643ab4027828206a2011cb1b163a18cc13488ab14d200140ca8061136a22044fc87670fae16d42b287bb122a0f340d880f50b961bf429e82d504b2219423a83d911e221ac5868b1504be218447e807707ea19e414d82670046238c1c18327004e00a410f838e832b1dd4372865e80d706544954005800a1dac3f587770eea1de40fe8b1d107a15944ce8b1b162a247c1344023961a0ba41aa835106060c9c0358197013a008a191c5c70765095612a8b1c861f0c3c1f8400583c60012166c88b12990986411825f0a59093e523840f1465078e58e88a10e8100160028b1f0201071e03289fc8377129c19141b78da226aa080cb1d11560d1a056c19d03260e52055cd870d2d02a609c8884809b110c132400589da20b4412804d000a394c396829f101e018458e8ee50fae27e431988ab136a245c48a8565012a086c1e689970b86168c130824f04ce15a42b780ab163a18cc4558565079a27e43eb891504361d4c58d826914d216d447883d90b7a14bc12c8865037602a40db81a881573d2c1ca80ad0b6a1774213848714c2053c21c8b2b038e2b2c427855f013e13dc0558100815b0184396829f072a3e743a98ea7163618cc13488ab105a209425c8f6f1d7635340058ccb0f0635543c487250b2e3cdc1f7835f10c2096448f87bf0a9236743b48b0f0b3e21dc05682cd1b4e120439983890b561fc42e286ef1ece3d543ca88351dba3b1c0f183ef11ae124451a843b0bd1078e733889d128a222c0f183808bd3130c2de45dd93f216d4213868309a116d658e87d713f224544c944ed962a203c58e87d713f221e43198269122e245458d821b1246247a24ace5b024d02b66c38d90809b2c7402680f50dca1e8c3eb404d815a0134002895b14c218cc13489b511561d4c407824b012a0f344cb843903ca07fc22d445195561ba2213cb0f14921a4c24a886d139e117a12cc2d50a7a0192026c04d163621e2026c72d162a02b414f88ab009a05bc24380f50dca1e8c3eb404d8c66203c58789290a7a0132056cb1d07de16d40b784c1015a20b42288005053e18cc13489b511561e7458d853d05aa1f5c12c824b084e245427683cd043627244328065036e))))) (q (q (q (ReplayFast.packedGroup 6 0x86c3d1839b143e1adc1ed84c3057206440b14037806e0fbc58f8100806f00dc080403d8d5a083201bc037007e2c3c58d81e3070500de58d803703fa1dac58a891f04d100de00a8b1b163e14f401f8b0f007a12cc12a8817015e0b541848755006e065a02bca71062d00f600a8b1b163e14f401f8b0f042e097c0b4827d0a8a00f41e582d50982203c02b4217963a22ac7b789b51cce00fc587801516362c7c29e8d39042e332c079870d02820d7c7a581bd1d4e3cdc6e483e5128e128c4ac82bb03a20e2477282551ca60f2c16a84c11b0e25e414484911cb639c475d81651d5e253400b87a910aa04ba119c01116360bbc26e410782fa004458d86bd05de127438d4057961a10b42378077020e2c6c214833507520eac02b87f705dd00fe01f8b1d1156245c37589b50a1107a63758508839f1b4c0e741c783d2000c0e3422f8e5a1b7a01fcb1d007e246c3eb42019d7605960bc8ec30fe205fc117403f96360f2c01f406f96360f2c22d403f963e005401f83f7163614f40f184b105aa080424e83f5094a0be4037837282570b541e5853d110229a445589b511c6265447880770cf2105c5004093915626d43e187c4807f09a458f8b1d163600fc48f81fd0da2081c2d1403f802a078c58a880d163e2c6c1e5845b03fe1dac25a812d10ca0b541f7853d163a024c52684c30b7a0f5c33c807708e6168409c8003007e13cc2ab832702ca1b2c3128417158621d429f8391072e245441f4093963a22ac17a86d110ee26d458a880d0ed610d451a8a6d0c661ea45328005012a159404e89970256024a039c0f30da601ca105c3a304160e7a117c5c5106a24e2114cf671e7e089e06386ad055a083622780b08417000c2dc83e70ffd07ce2d586690fe20fc20e9c13f1ece074c15641d58f5a02c20c4c1891271074e23f80b083a3399c2d389550e65071e7678ed1045a0f041dc89ac83873b640e14195857a17320c4c7950b9905fe7648ede82f33b1c2d641679d8e3b7a0a3c5770b3105062bb85968017002c2cb413f9f3a1622063cf9d0b1902c67ce80b080e3031c038412f838e2c6a012c1d3004903ae1ae81a681c303ac070404f914e013a031c063162104b612c8b1a823303cc20f41098ee2114207fc81b10c503364498b168177201c58840b987da0462059c0cd0b05027631784f4813713b458b409784522c52048c68d1639022606e830680230034008408586e21242041c1350e0d0206394812e80ff11bc6af8d61014607ac1db863480fb221c1cc407383e6254a036c10909be119c0a1846080d301642ef406589820cca031c16702920742027c9b510f6239200ac1e3002901160f0831a806f0bbc24e401d8f46189c0d34015963a005400e834480532c540a6890c803b00743738b1d0dca1e8c3eb402583a2075434189d4803b2c744558015163a253c00e80970c66203c2b286550c96194431f8661161a2c7431985650ba62c540a686830542099c5348477004a13b40a04025962a154c0a68169052a081c0458025091a021200ec01d0dce1b940a0401d803a1dac58e80150c66203c32f816f0cae1abc002882d11562c743ce80950aca19544cb865108ee103c5198a3f0efe1c2c335813915661e8200ecb1d002a2c3c3688a490d2622ac21a886d05ea273c22f4015812e2c3405e801d09aa1004014816d002a017c0228029002a0c1458e84b7008600dc5178a2d0dca1b9c3d186330c2e1ea4194821b11a61f4a022cb15029a154c15089fb05c2178c0ca4037805200541aa85730ed6168c58e4015803a2c740148401161a02f426a89b511560bd401b856d0ace005401b8b1d005222ac17a89b5008a1294516821b0dca1b9c379891504c6019200acb15064205342a9888308ba013c0318073000200542238b1b0dbe1aa4393807c809f13542008b15029a154c22e832111060a8425b816d017a009441b86f11386083410585e300c2077c027806905f20204470806d017101f63ba886e80e72c541508553029a05b426a84e50bc6026c04e8195025a1df2036c37d00d9019616c860880c717d438f8721069501163b580370ae6168c58e4037803a2c74014816d096e100445582f5136a2c3405e84d5102a0c2407f855f006e2c74014876b161a02f420084b7102a0c240a385a2806f2c5419082a10bc6220c36f808a80532c740148b150ed62c3c5328b1d161e1b4442889b5006e1fbc32a824a806f2c3c368876b0b4500a6587880d003a100458680bd09aa0534150802900be20ec170863d1636022403e81970b5e240c27d8747072500a600e84d50802154c0a6845d09322c341508321161e1a4c40680bd163a00a458e89b5003a100426a83211106154c5878693101a2c340bf80370ed606243db87a70f72011403188830112213458d406380fa020c040884d163602441e5850113c2079201bc01d161a129c01b8b1c805300a42b685670ae601fc3b581730de201cc05980630a3614042f180010102115c3c5806516360e742fc406381361dac24c82a10aa605345878693101a08bc4ee87d500c6216421080b90a8e0f1c20d83a880ff100426a83210932154c0a6845d005215cc4da888305422c3c349880d017a01fc0fe851b0a02178c05d804f00d208f429885f8817701cc2e8872d0dbd01ce3ae8073035101fe26a84010aa6053422e84990542) (ReplayFast.packedGroup 6 0x3da050c0a105a60eca0fdc3f7067507a610a814080830dbc02041dd8736135a089cdcb114903f67a58f371d623b0c0bf883511623d9c17186ad1e7e1f941f0859280ab03f402a81a881fb2c3408980fc83ab332c10141cf9a96073c5884041808201920e9cb1d11fe1f5a0e7cb0f1a6e136c3cd41ad962229c4363854281cb32dc457867b019620140728448832325b427b833e83133b3c76883b9078210ba06dce6701b60ac20c2cb1d122e1f5a0b3c23f093d05960ee829b09d5037615980dc82c70a6c52d4161963e245c4eb84f08023004458e88ab068e2c7a036cd5f1ac207c405181eb00d9054e7b781d28293073c09a412b9ede11fa093c8ab09f1045e29e8982820f245c48d891e818f22c43f2822880cf3d2c2e7813f00ce0ab201ecf671d86031c3f282ad1e7e00f205ecf4b1d760214334883505ba3abc76180bc8203241c3d5408b8d0629c404540fb89aa0be432340f39336207440040f18a7a0bbc4964011963a004447f87d681c705342a9849908ba233206fc7cf1269034e39d80d30a3903764ab880301a712843e440bd8fca1d341af810080cf0d7c0ea40118022135400a8b0d162e060c2b980bf0cca0a6c18a8211017a019a049c06d060101fe729849480df1b1c541406d876a0eec5944011802a2c34008805f16360b541e58161161e2c5c14d80bf09be041c35e831d0466208452d8149001e1b1c0eb81390e8e140c37d81ad098623441ee4011963a26d4455801112361ea2008c011163a2c6c1e58015161a05845878b17053602fc0378865025a01b453488ab030a10741a0812a80db037c18e401180222c7445583468023005458b80110ad215bc1f78b1b161a0a6c05f807f00be137c049827b063a034c1c2850b070e01b407d83d50c6a0f3c232834d0292038c06040d3802a2c5c586829b017e024c18e827b00fe00442b4856f07de2c6c29e81610a56152441084df161a017c58d853d161e0a6c05f83cb05aa158437a80d3046603ec52d8149001e0f5436381d7027212fc3a38218812701fc00a8107162d01fe00a8b17161a0a6c05f807f063a09a406f806e80ff399c58d8015162e0fbc29e8ebb00223b945ba8b1d06be3d2c7b78ea719961e0c58681611a6e03cc3868b0f1b9605f40c082ef0156247c4ac8b151b3a0e9c0e8838901ba0054586816116362c5c0088b7502fa0604177891f161e2c74455818510ee3b942b4856f1e963dbc527834306820a3c6a68a6d1d4e00546e58ccb0f062c340b08d3701e60e9c38680ab12b207441c48b15097236747338ebb06be2c3c0378d8703fe36444c7849102f2024c6c38b1b0796219416a8ccb002a2c340b08d3713120fbc29e8b0f115e206c438807f0bd5024e45284751d5e3b0c0b2817f1e6e20d434989e905ba10642e281530125037672983cb05aa01bc0968d8703fe36444c784911cb639c406e8a4909863cdc03b82cd02c903766c388ab030a399c7b7828f007235344c481271d5e059479b89e91249024e09f87e505321d340ea4011963a005458b8b0d0536004404989170fad004658d8b1700221af4083852681273a9c00a8dcb19962c340b08d3701e61e0c3868b170536361c34b8959082a364458d83ef14ee263c1618389162a12e46ce8ebb06be3d2c58e8f6f161e399c24881791dca03c47728b1b002a2c5c1f7853d1d763a9c6e58ccb161a058469b80f30f061c346c3869712b210546c88a77131e0b0c1c4849102f2399c1e5835f1e963dbc587818502fa0604177806f10ca04b40b38015162e2c6c29e818102fa0bbc49681fd00de07fc1e5812d030a3b941f78ebb1d4e372c6658b0d02c234dc07987830e1a361c34b8959082a364453b898f05860e242488179163a399c58a835f1e963dbc58786931492024c7298e5b1ce206243e887cf022e221c06e894d09ce058a08bcb0f11be206c08b4189949222ac0fd89e9051d059e79b87f10b8a04fc15680b108fe3d9c45888350cd2059c7688ec312ea3abc443894d1ce2396c0c48e5281e31a2411881fd041a20846658d3701e6361c6c88b1b07de29dc4c78ea70f061c3434b89590922399c58a84b91b3a3aec1af8f4b1ede2c3c0c88e531cb603c43638d4d1312049c7578ec302fe20d424285c5027e0ab4058847f1ece1d343f2820b0b2503c658d83ef14ee2c544108b0f14921a4c45589b5022e03c40f4420d9e6e1fc42e2813f055a02c423f8f67116220d433481671d9e3b441e18ec312ea25bc1de80a31d5e221c23a894d114a39c44578e5b1312394c2dd8d4d149e141a105cecf1da20f0c2c2807d92ea0ef4051807c81e32c3c52487c5086a27a44e789d101e107a6524882116360f2c037886503fe12d414181e5073e27b44fb89e91572189451c887514da1a6429f4191961e1a4c16d86d50d9a1e7400e4189903604f410541639d5e19a476188350fca12143a681018b8a074a049cb0f14921a4c339403f9e6e3d2c1af8188806f13043ee40238a7a1dca00ac015163a1d4a00acb1b007e2c3c00a81e30705005658e88ab136a005448b81e8802b00dc58e8849163e008c58f8037163a22ac4da8a69007e2c6c00a87c102c60bd408087c301261eec2aa891e804700dc01f8b0f1636008c0f184a5102d058e01b8b1d109200fc00a8b150ed60404002865e820322ac17a8a690f8222044da88e30dce)) (q (ReplayFast.packedGroup 6 0x8ac58e8573162622ac02282bf13f21f5c0fd89c0808b08ac1718b1d004a15cc0378b11053622ac5248b13103605a44fc87d7122a0a8c18f89c10c6216c40fc8a4100c2011202dc79d163a20f447f87a90dee069c42d805b0d81009611f8d39026a1c340a08b0f05c608ac58e85731ede15bc2b48b7516260c34134806905c608ac19d802480d314f416a83ef123e13040558d87006e0f4c25e8963084a0cf458a8d9d1b2210cc21d81d30972150475382bb01161cd46e5802d131e0b0c1c480531a9601a465b82af1d4e0d7c7728a19002e22bc4528e5d0f0a08044a68ccb040501a6211812f075a0f1442b829d04f2043c0c7806880a714f41f784c105aa109425e829b02d209d403481990a72075c1e28053025d022e16a896308da13045888165053604bc1e283ae80d309e4146402585c608ac186826916ea247c034823f1a7204d43868b0f162206f46a682af128e128c0a080e31b96256415d822b02d20a6c0b282e3163a22ac18682691dca15cc7b7856f0ad22dd45898f4b162a36744c784b90586074c3eb89b5122a3a9c1c4808b10820a0c081897f04c6208413c81b90d16361c72e812103e20094588830d05c61af42d284df1622017c0b4829b02ca0c3417184d1063601c40ef82cf05be162c0498431055610ec19e83c505e100963ac8eaf02fe20d416e80e9028600944c2821681d308b411f81350e1a0abc4a384a312b2050415d898f05860e240f88e5d0eb23abc0bf883505ba085c75d8ec2811708fc69c81350e1a2c3c58881bd1a9a0abc4a384a301c6372c4ac814105762c4c4c782c305c608ac0e98ea707122c744da87d71b3a05a414d88ab061a09a477285731ede15bc2b48b751e9603a41a08b5f09be394c0128e671cb608340e08d8701da08c2034cb0f04562c440b4829b05c62c74455857316ea253c289806905c608ac186826916ea247c58984b905c608ac58e88ab161e2c440b2829b02d2144c22a89b50f5232dc11f8d39026a1c340de8d4d055e251c251814101c6372c4ac82bb04d23b942b98f6f16ea3d2c6ce898f058603a442086310c5a098c665840f049e361c72e8e530e6e200c24480d303e2067c7538eaf045a245451d817f0ede202441a814f0d360b7410b84d1095a161c02f80da80d32c54014808b00d209120cfc60b157a138a074cb0f1622059458e82e3061a0a6c0b48455136a3b9439e851901d2394c1e6820d1cce1af402f8163058a1fd418d807104ea0b3c1b481a1033e0c9a106cb0f16220594116823f1a7204d438681bd1a9a0abc4a384a31b9625640a082bb131e0b0c75383891cb636747a58d8704ee1a5475d820c81c72c3c1158b1102d20a6c1718b1d115615cc589880f13f21f5c48a821b1326144c1aa8487048a01641a680290bbe038a1aacb1316220b8c1158b1d115627e43eb8915043618cc04a8573132629b45308565132e203c58a876b0cae27d437e8b2b000a2acc1a3434d94c229b44fc8b1d0fae245410d88ab0c6615944cb8095101e1dac32b89f516562acc1a3cb1d115615940f284210c9a1a2c23b8a3a812f025c31a422b96260c341348347162a247c0fe8344829b28ec58e40e3962a05341508553115618cc4ad851312461f7c389822b01c50d1e5898b170ed60d1658b8b1d13f21f5c2f385a286832c744d18a7c867715cc58e89f90fae29e454143338c621a12197c573014a2c72194c56b16390c860028b10855b32dc15642db88020b6a063cf4b06be3cdc65b823f042a059c34b8959030e0b0c1c485ab0fe2171417183ef006e00cc2068e670922229423a80c6863313340f5c37f03d50a1625882f90dad048658881bd09221e1427f82851cb9013e40d84410b9204840888687009e25fa18bc0610695032e06588a4862b05dc255431390862c7445580ce861b074c58d43078e521802180ca3f0601020645680808603298c04342f785d20192166c81b0599024e167809285eb1c3c05c42e3963e061215fcb0f10360afa133c267162100de3ed8036804b2c4476888db0a2e24fc427802485c316c4306407380e6059a16dc305117d0b4e064852c8597130416542cd8e8616dc52042c5962205a40b187f50b49037673380dc857f1b5440542019e6e3d2c7538eaf040103862dd8a4f01c10af631986fd122a143215cc6a315be283c53489c50d9100f67a5835f0b8a22c475d803c818f3abc76186690c2a031a158c6050e0509de5888d4d04ed0ab61578118852b396c738894d01790a46291840f005d0a0e421863307a109ee25983ed0c3509de0de879a84633aec106c45903e23abc118406782fe07c441a82dd1e9608343a68066843b0cfc33440f796220a8410e80f684cf1c6c2d74263855e06f46e583b11149097e35a863684b3163c348423b9636123c11d42578c0a156a126c24d162d095658a86110fa21ef20b2c16902c909363fa829b04e108f6291879d0632007211dc9310a4108ce58782a30465029658b882b014908ce5128b0e846319a4761883505ba085a114c5df14ad086629e892c842f1f943a685cf027e0a64058847f06be3d9a106c5870fc505fe4c2817e83e33aec0bc41ed80b2091201bc96d006d032e66580ca83d711ac25d81ec80db2c6c6af8d6103e201b40f587ed10c9082e40886d10c5507ee48a82a2814315cc0fd404981422c6a018c0310092) (q (ReplayFast.packedGroup 6 0xb242ea82e480270b8c186800704d20862007c02f034e06bc308811e801b00fc003830d05c62c440378095162200fc00382e3001a0844107800f0802060c07d400f9626003c15f8b1d05c60c3401f800d16222c3c40d81fd0f3a103c158820f04221a4c52488ab0536005c35e805f066e0a1c38d87f5072a004c02e89150be6011c28287630eb5005e7b78b13163a0b8c003803f00de3b9425c8d4d001e34dc157800d162208fc0a4815b04822c3c40d81fd0d723a9c6e58207074e0b0c1c4879d1b0e36446ce82b1057e399c24881f100c6035403c801d002e006419f8044812b2c540148a77040e08a420380c906a5018e15f840f161e292440d823300c6069a03cc40f1156035448a85f3003a26bc729807f115e3abc452892f00cd004e2078a49034e0a8c1a48a37029e2942006cb13001e0afc037803f1622001c18682e3001a01e40098f6f0cca032404a80f0802701bc6e5823f162235340a4870d05c60c34003803f1626003c15f8b1d0f3a103c0068d870d2e2564587842b1d4e061c6c88d37055e292440d88ab1dca0a6c73381d10712004c13580c90452263c24881f1015603543b6822500c502ae0378dcb196e08fc5888d4d02921c34171830d000e00fc589800f057e2c743ce840f001a361c34b8959030e0744587842b1d4e0e246c8829b1dca22ac733801304d60324114898f092207c42ef8a111b3a26d469b82af097200740d387a300fe011443d8eaf0786064433b8ccb00ce109c06d4095963a06e451d407996220a6c35e871b04d6058c3fa40638cea1b6c273804480272c3c524828e801b003400980f0801f2c4c25c8ee500de372c11f8b111a9a052401f829b000e0c34171816911da361c039800f040e083c1208d9d07b23dbc03180c900b20f441ca81a31a72020c753807880c72c4c58e82e3061a001c01f806f1dca12e4588829b11da01cc007820f07b23dbc3ce8dcb047e35340a4870d1b0e1a5c4ac818703a2090406e82071b3a07f4733816902ca22ac143800100c63a9c03c84911a7207c440d8a49054602540f081d9034606940ce80ff148208b40da8e53081e069c14a86750dfd02561518a49072a0184199840f034e28dc1a4868303e9020e1b3806280f3399c65b823f162235340a4870d0d2e2564159818703a203740de8277114a397423a851d03e202f4757819100ce332c06d4063957a2c7445580cf0c16230a007c2e3061a00fc588829b000e01bc47680731cce372c11f8d4d02921c346c3869712b2061c6c88169039205945898ee5163a09c42cd825f04e6032411485df131e0ddc161854f0a920c4c1c08ea7071201e458884d507b2003c0cc806280f33dbc24881f100f22c4446d822d10ae133422a4079852a394c4d1838d022d01ce35e82c480df2c4401f8007061a0b8c29d8b1d0fae246448a821b0a2601bc5888b13163a1f5c48a89190a761bf4002807316262c4458e87d7122a1bf4002876b0c660b8c003803f0a7615944cb89190436025442a89b5101e0d34382895b08020b4c25b82db0dae19fc46c830910ea2684143854704b20d1c0d788f5003d01ce58782bf069a0fe2037cb150052081c114818103d9014e4d28a4509f900fe589800705c600fc0298b15163a2c5c36e82690b462a0c20082fe80a700fc58b86dd162613a458e40459b3a263c03f80bc807f2c445898b17000e0c341718b1d0fae0d1404d87a303fa1dac0d88b15005208a2012c2d50a7a13041ff803305dd001e012806f0d8e0c3411580451d760b8c1f782d50a7a3cdc7728b1d0ae63dbc2b7856916ea2c4c65b823f04d222ac01c81d314e20d0c43b891f067a130c52688191d4e394c58a8d9d0a9216f408d84b90e6a002421d8433028e372c016800719960d5c039870d0156256439983890b561fc401f88350cd211644c7849b0106014c69b406f847e2c446a681490e1a0504186822b008a3aec17183ef05aa14f479b80251dca2c742b98f6f0ade15a45ba8b1304d2074c4fc87d7136a247c055833d1d4e245458a8d9d0a920a8c0378d3701c6150415d810f1ca61ccc1c4814316220b8c589822b061a01142b4856f0a7a0fbc13481d316ea0cf4037810f1ca6040c02f84df1d4e32dc11f8d4d02921c340558141123e2c740128d3701c6150415d8733071236746d38b15097227e43eb891505460a6c75d82d51e6e206c77285731ede28644b6836f03d603a458883ef0a7a236c0e38857039a045421d811900f103a62d587f1007e20d433480e908b1040e171822b061a01140e98ea7196e08fc5888d4d02921c3413480ab02822dd448f8b130ad215bc58e80250a7a0fbc19e854900de34dc0718541057607441c48e671b3a2c544da8ebb1dca15cc7b7889d01da040c0454143824216ac3f8803f106a19a408184588243206c1e1833f07ce16dc3ff4119808e1ffa087cb1d136a08942028a3a820701b46e5898e81db36746d38b1509723a9c1af8a19002e25b44a28201129a39c472d80e98af6332c24540e39a9a32dc1578ccb023101b625c8d4d16220b5429e8b1d196e18cc1258ccb079a0ab41d9812d1b4e19e4036857b097621f2045ce671d4e0d7c79b84911cb607c41008e710fe2253401f8019043a20d2037c2d512c610ec219808a80d31b1c524881b0a461e74419883d0fe618c42d886c50e2e2902022c02505c6) (ReplayFast.packedGroup 6 0x12c02c8a711626206c36382e307de0b5429e8047006a1cfc3ff83e7037e011475384591ca60ce419280a880b326e46a581cf114a397439b87850a3a3a9c104808901be11240ea404b85ea3dbc19b8a7116261cd46e5881b0d8e12e475d82e307de0d7c79b8f4b00962c4c40d8ebb05c60fbc1af8f371e96011c01a873f0ffe04841f381f3037e0e240228ea6809726e40e781ad114a397439b880303e60484273836f009500fe1718b1300320c34009802f163a1cd465b80370b2a090469b80071b960fbc53b823f1b0e08543b489591b3a007440d84db097207f473382b3007e12440698ea708ea022406f88a5089222bc66582a4807f0034589801905c60c34009802f163a1cd46e583ef000e29dc65b823f1b0e08543b48959006e165412084b91b3a051c15d82c301ba399c69b820f0422007440d84db0d8e3aec1af82d50a7a3cdc7a581f1007e03e425482f909620a1419c85bd1a96394c2378473055e332c448862100fe072c37f8a171d62118c3348ec303860ad430a874d1e7e06547b38226807f0034589801905c60c34009802f163a1cd46e583ef000e29dc65b823f1b0e08543b48959006e165412084b91b3a051c15d82c301ba399c69b801d0d8e3aec1af8f371e963dbc77281f3007e064466582a4809f2c5453b8b17163a1b742d1404b81c20944261832c808b0224305899d009e06ba01bc30d05c600341f78007005e29dc5898cb7047e004c6c382150ed212e46ce814700322c7439a8dcb12b20aec016801d1d760b5429e8f37006e13044b182cb131622142398e6703a206ac3108ee507a2285c0b3824119960374159840d0b5622943f8847501a619a441a803d0d0219f2017cb13003a05cc00c401d962612e411f82e3002634e409a815b061a2c3c6c381330032001c1f7802f14ee2c744c58d9d0e6a399c6e582b3003a004c1718133001a2c4c25c8cb7047e34e409a815b061a2c3c017898b1cce0acc00c8b1d0e6a372c38682b71b0e07a415d82c301ba0fbc0038a771b3a0844260888502720b5429e896308e60ffc16580371d760d7c79b8f4b050a3b947b780450d3e1f3c38a4045942e07cc06980cb08e900766a582af1996039402288a5003901167a5800d06be3cdc171830d000e2c3c1f782d50a7a13041ff8013042200640168ee5196e08fc69c813502b604cc38682b71b0e07a415d82c3131603740f887f10b8a352c1578dcb1cce29dc6ce81c9006e3aec07288a508ea01147b78177062a158c0c489070d020bbc75380c6808b0d7c79b8f4b03e603f47678ed10786036c4ba8468805f2c4c00c8b170e6a2c7200ec47501a50066186800705c60fbc29e802f163a006400e86d50d9a28ea017cb1511fa21543eb401d85c60c34009802f1622001c00683ef0422083c14d80191626206c16a853d003a1af426f805f066e0a1c3fa871b0472144402387ff08760d8c42a87d6803b001c00682e307de2c4401780130422083c1428f6f1b0e0c3453b8d9d163a353465b8019003a34dc1578b13103608fc0a4870d09720adc0a0815b057607f473381d1008a3b940098cb7047e2c446a681490e1a0b8c0068b13056e05040ad82bb03a2399c1868007005e2c744da8d871b220fbc53b8d9d041e084400c801d1a6e3aec12e82470ea6024407d80a704d23a9c7298f6f06c614d41c4889d01da153c036808a808b3b946e5824101ba0acc01f849101a63a9c23a808901be229466584490f0100fe589881b1d760b8c1f7835f05aa14f479b8f4b03e207cc3f88ecf1da20f0c09085c5077a25bc4ba80a3110e000c0d788af027a2294729807f125e03f2017c01900262c4c0fe8b170da2168c58e401d801a2c4c40d8b11002607f417183ef061a0b5429e80070982258c44283ff032606ac0ce8b1d050624a4108829b015a016417781010e5d006618682e3161e004c0fe8b130032262c1a24019861a0b8c006853d05aa2c3c26083ff1b0e2c4411f8d4d0292004c58984b902b61c3415b8141057604cc16183ef0596258c69c80071d760d7c79b8f4b1cce0374159801914ee084458e81651b3a26343d98ee504ee3dbc0f9843901a63a9c23a8753022500660098b1303fa0d1200bc9b50cc62c5409481af10f61dbc12a4013861a0b8c003853d125a21543eb400d807e001c18682e3001a29c4017800d002607f45898b1d11560114186800d05c600fc0098b13163a1cd401688ab041e0844538898b136a1e7400c840105f2005c0d8817b062e049200bc28705de005a00cc23f05c600fc0098d87042a2c4c25c82071b3a2a04006830d163a1cd46e589591316399c11e8e53113a1e740f482bb03a222ac0038f6f009634e409980dd1cb639c400c8d4b055e0de406981f11dca020c7538eaf017a00740334045961e0afc52486c71036094416682b1035e1e74148402f962a154c53b820709920bcc20384090fea14ec5058b0f052e1b744ad8b1c803b3b3c76883c300f9006611f82e3007e004c6c38215162612e41038d9d150200341868b1d0e6a372c4ac898b03d20aec0e888ab0f3a012c09980dd1ede08f472989b51cce0724016820f03fa29c4003829b02d2230435f82b11dca020c753849103e214f416a83ef098218a400c82ef03620494148887b045e043430381ae80330fbc1b185350a9e0e0414a88db045a0c6442b40178002)))) (q (q (ReplayFast.packedGroup 6 0x195c0028a4310920ccc049805f0ffa0e6c3d183290aca1eec028800110fe28c42e989bd05fa007c34187d9112a25cc43283870e3601742a84019801e2c7405d801d11561cd4588879d000e05843198b0f098200a403982d50a7a0ffc00c86e50dce086c0008b0d011a017c1a085650f76174c4de809100760bbc0cb8031092d00660038b1d02c202ec039853d05aa2c3c014800f003a1dac39a8b1102de13044558633101e18ac160802f161a0a7c019805f004a0d042b280190ba60ff44ca87fb0d7602441438683063601c40cd804880e7003c58e88ab0c662c6c4ce8564805f003c58e88ab0c6626742b24029817613040078b1d003a22ac39a8b11000e05843198849130226d4134875310ce001458d82bd07de0b5429e80cb090604ba00ec007163a05840078633101e2c5400e8b0f0da2248c03980290eea1ddc04981070fad00a658e800f003a2c3c3688007005e276c4998b1500e62c342d181610052027a017c007163a058404f853d05aa003c00e8b0f0da2203c16086330fae24643d1883d005e0c84199409f801e007458786d1101e2c7416082610b462c540398633000e2c6c305852f133a23fc32e82eb006e16dc2d8870100a205544de89b70476297c2658a4313b60e6c18381ef013e1f644398061162210fc3a2815d038a06ba049c007001e1b4458e883d13a6290c0a88633101e2c6c305852f133a23fc32e82050b6226f44db89b1021608ec58881550ce220e4053401d801e007437286e70299007605d84c1162a001c58e8161001e18cc4078923068201cc00e87790eea1ddc41e8565133a174c58d82d50a7a0ffc048803b05de247a00ecb15003a01cc27f8b0c80ab2c6c2f082ef00a9024616a84c10125015658d82d5017a24da00ec00f163a001c0b080bb098202b400e89db016604e4442401d817601cc0078b1d161a168c0038161015a009429e82d5006629ac40782c1053e098431983410982031400c8077116e20f404881b30bfe0fd400e855901960b1c4de8054815b01cc0078b1d161a203c1608007053e098431983410982058458d860b133a23fc0888565116e02440e0813707de02b2039c00f163a031c0c28073162103164ca80d70ff502ee0078b1d000e271405d879d0bae20f406286e7043603ac4f98a1f14d1031658e8007138a261a05dcb1d000e271405d8b0f13e102ee5868b15000e003c58e821f01761b7458884ff00e502f609682e88177001c4e28b1d130d024e46885da81231304319880f0c16267432e844b05da0b4402a4073800e0584319880f109209a43a9800500e62c6a046c29f05360472039c243123d013658d896110a5003e003800f14d100662b28341133a174c191400f801e2c340648b1d000e0584069879d017a006458780d9107a01344ec884a809b2c74069879d000e02f458681610192003c00c8b0f01b220f440d83ef0a7a0b5458b8b1105360a8c3fe81b10b620ccc3ff8061087a110c21b823902fa0bbc4b3852a80330fbc29e82d5162e2c4414d800702d2130400c8963009a212421b88d4801f003c0038a68801f2c74069879d000e003c58782bf0ffa292450f400f963a001c0648b0d02c202f400780199622017c58b803302d2072414d800713161af40488073017600642298a59072a09343fa82ef011a06a422181db03be15bc049400f800e29a458e88ab110226d408680d3057227143ce8adf019a0354062800e819b001c0648b11162e05a458e884900c22c3414d83fb0446001c5348b1d115622044da810d1092034c08489c50f3a2b7c58b894f04d203d4098852b034e1dbc36485470d1628342f2862504ad03260698b1d000e1e74066839b01922c3c3cb40cd81a62c740038a6b0f3a033458e800701a61e74291896901b903360718b0f01b21b1c41e8a3081932c74069879d000e0e6c4ec89db12fe058458b80bd161a037c4e2883d081600940668565133a0322071cb1d000e058405e82d501a61304070c6ab14d62b7c30f86c881bf26d416b40dd938a2b7c3cc861d082603ac43f89eb00f5036e31882e080531af401440cf8b8a20d406740d3962e2c540038b1d02c2081c05e88ab136a041c3d440cf916201e403f80b1053103364508007068218b431881dd07361b6420988c501d5032e2e98a7e818f001c42480c713f215f2064c5d30b8e2192063c0070f32049c36c814c817b2c6c0e94029962a2c440148266815b2c6c0af82fb04b502ae21e842c8153285428a409585ba0252003c0071619014e55c8052814f2c5c36880cc80df3aec03740958b9e054a048cb1102fa058a045c7870f060c0a03fcf67025501f672e873680f33dbc09f406f8b5205e2036c38902f1019e4a384a2801f22b4007406392d20a4202ec0f71619015602a8b0c8027004c58e400d801a2c7202cc0f1163d013e2b982da80970ac4589404584162c5a01fc0df162500de52680f2806b25640c381d0805f2c3c36386c50b621cac388854b027221aa00ec03309820ffc0cb401982ca2c42004ca6f0011001e0c2800680271e8c006c9b5115a1422003c30d05c6001c58983ef002607f400c804f061a0b8c00683ef000e00bc53b8b13196e08fc0098d87042a1da425c8d9d028e006458e87351b96256415d802d041e084400e881b09b607f416a853d006e34dc2ca8241058600fc35e82871dca) (ReplayFast.packedGroup 6 0x2c3458f800913161af401983cb017e010c13e831d0016233c0cb4009963e005c01e800300362c3c5868b1d0f3a00940088b1112d2352c66580290f0e0f2c05f804304fa041425c8dcb1dca399c538833b136a08f414b8e531b3a1da46c3808312b200d43118ea7113a222422c869d00de3aec016801f003a00445888b1d0f3a25a44da801f14e2002405f80530a46273c207897f07d225dc26786990ca6192432a864f03ca0f7c0fe893f129609c429485f0803b279400e817500722c740088b11047a29c43ce89690086148c1e581fd04221ed400082c912fe1f3419383e9099e16fc329804a807305c402c401d963e3d2c048874f09ce222c33489431d861f941af801c805b00445888a7112d21b8c370829303ee09bc03181fd0696172438e8374804b00445888b1d12d2148c06e401f962229c409d8bb90245006e0018017163a00440348b108017023c11b80ef01cd000e0e9803d163e14f416a83cb161a02fc0058b0f119e09f402184c1020a000c0198025093a219419b87fb008219e2001c03d07962c3405f800b161e09f402181050022352c6658d391312130458f81c9002e2c74588800900521e1c0e98ea70a7a0b5479b8dcb1cce000c0278b1e80073d2c1af83ef0596006c4428265066a3aec6c3888b01460fac09c84730006061c34b801f03fe25640168ecf1da2236c273896b12e60a7434f87cf0a2a0c743a587490dc616cc20c816b0071002e02b80111622005c01e81d3161a332c58f853d1e6e372c0d68065001600445888b1f007a2c74455827f007e1e5c1cd400b9e960d7c1f78051001636741038269108d002e6a5878700162c4426d80291a6e2624033895904923aec75384b91dca017444482c313761fc42e28079053202c403f88b1106a19a421c807d114a361c457403f94e20b5401f4065817e14f416a83cb04fa010c26083ff004a04141f7849d00ee0cdc17b405780222c4458e8017007a074c75d84db1a96332c3c3800b00523a9c79b8dcb163e3b940d6835f00ae2c7c0088b11002e00f41f78b0d017e14f416a83cb04fa010c0e484c112c60414442833503260c7414e837b0686232a02bcd371312019c4ac824903a2013c7a5805113761fc42e28079053202c403f88b1106a19a42488d87003d01461f786c700a2139c2de862109860512027ca7111560b5406f827f073600fe1c580e0805b3b942d3808500da19a4016403d83a62c6a016c7f1019d005e58f8401163e013c0328017161e05dc13e8075096e010c26380571619005e032801701562c5200bc065002e0c14258808c802f013c7298e6700222c7458f857309722c440328017005a02ac6ce8d870d8e022434e89b502b2372c6a582810ed2256439983cb1dca12c416a8ebb007a0194258804f015e00440d68b11163a002436380ab163e15cc47f803700e201ec129881b007d00f6753845900da00f4291809314120afc40986430caa1e8c2874093896202bc40b8309095d00f658f853d09623cdc2de80f90fe211cc02886210cd21bfc41a894300790226665809480e32c7c29e89b511fe022430c81af00e2083c23d401780ca02ac0328017060a12c4046401781b22c740088b1101be1e8c0d688ab14d62b7c58f84b105aa005c13f82b907360382032cb1b0d0100fe41486c7007e09443d787b1148619b202bc177096e010c13e83cb0ae602fc2cd8105041e084417c8098809f2c744508b1f013e2c3c027809f161e010c0568b1b07962c7c2b98b1d00222c4405588cf14e22c544da8093005a15d402b821100e20be42ce806500c2131204fc0ad163602ac58f80ad163612a40088b110d8e293c3398011162202b458d8b1f162a12a42b98b1d013e05dc021827d00222c443638b150ae62c7458685f70b3608d4107821100c2172c17c80c1000209fc3fe409f805a15d40fe80570fa2181440d8556811b2c7c1fb8573011a134a02bc011162215cc059809f00ad024e0088b11161a02fc58a85730bee027c049828a816715cc13d83110ae902b658e89b51132266447f851e81572c7c20087a4812309bc0484071963e0bbc58a853d00b21fe403840958f0e372c04a409f80222c4413e81770aea09bc1094095911209042ba805c81272c3458a8adf0d56184412a86ed12f501ee129829f00f50246109826c811b2c7c0c6818b05de0c3c277407b8bee2c3202ec7871a962c445878d3709b6262449d405188e211cc3108a168063003c0038b13006215cc0b08b1c8063001c0188b1302c22c72018c05d1626003c028800700f602845888b1d0f3a0fdc16a853d0962013c35e80b905ea2c3c417818d03160e1c06c88310a6600c4055407b801e01ec0c1805101220c2c1848185050e0232048c5fb001d0236007826906e501ee02e8b13163a001c00783f700a214f40618b1101be1e74003888105aa003c258839b00f603844f785230de5017658a805c8117003c18281bf0c0a0ba4195405d840e0172039c5d30e7101c60fe825480a7207c029405d801e01440c284c880a32c6c0e94049933a036a01dc00f0dca28bc1f94031949229ac41e834e805f17b447c400b8e4a002a014c08b0e49003e0078b12803f15fc144401d906a1d3404a4019936e1c8a007c007001e203c58e863302c2007439a876b15be1e7458888ab0032157436880d910ba29945108151161a)) (q (ReplayFast.packedGroup 5 0x2c440028b0d054200040078007109201840dd400580620014005800505ce003c134879e8017029458a40058d4e00c45888b1700162c543b58005000e00044244005962e203c00285368013002400a400b801e09a43cf4001800200c458b4001963a18cc40780130002004400586330dba203c000803108f2209c2f6809b000e29ac00c800d138a014c180808706b215944cb83650e1601ac1a8401186820042005c0310026003c00b81e3117200045888b0d00be136425b8633001a06fc182809b001620f458a8565054201cc0134017961e004c4078633000200840088b0f000e1f9a008c017001e0fdc0084013800218140df8017001e0c1458d8965133a23fc29788bd0a9a0f8c023854705b2231c1fb86b28023005c00784b105aa14f403b808a801b246420140018002003458d899d0c66005c00785730aca00ec38088b50a490006000800d1636003c00b83f711fe0a9c5888031005d0036319800f002e00442b9800d0bda15944ce80150eee1dd41d28001096e0c142e984a7065e2c545ca82d50a7a18a40a5805480230034319880f0062003c4468735162a0884264400d8002005c007800d0ae6002c58a8b11001e05b42d78b0c801b003c0008b11002e0c1425b877a80171dac1a240018c66203c00b800f000e2c3c00085730036003c00b8001172a15b42b38573161e18cc18280070da2124c1d080450136078c0fe8013016e15942e9800d00162c3401182d50a7a0cc4096836b0a160042006c633001e005c0008b0f0ae6026c05383a10eee2c44002800c80372c6c305899d11fe1974024883b089a044458889b713621b0c00a88ef08f201340ab81550d6206bc3c889310f1e1a84054400d8c660032000cb0f0c66003c003801b0062000400b8633101e1cd458a88fb001e2234264401b9636182c4ce88ff009220ec01b8b11006229ac00c80a70bda267c413820513b226c40db823a8003005c587800f0c662c4400d8031162218cc5878017001e0e84053809b07921ddc002883d013a267c00083f70f3e0e1c347401b962a0284022400d801a24540404017800e058458e401585522c5a009cb17116a22cc4b8897c802300ac19a80970859002e58b836103ce02d40688639133d000e58e8003162e005458888ab0dba26d400587750c6605341258655099d002e0018b17002a2c4458b86dd0b4500263ba87770025000e0c28009163e000c1038269123d000e58e80111622000c39a8b1480132c6c58e88ff0fad000e58f8003162a081c01e891f04d1000e01e800300362c3c5868b1f163a00240088b110d7a148c02d8033001605c43da82ef0939002e01e801b161e) (q (ReplayFast.packedGroup 1 0x2c6c47f899d11562642000c0010c6600c458b4001800e05840028001001e001c2b98b170016037c004400b801e00142b98b1700162c543b583448017) (ReplayFast.packedGroup 0 0xb1300062c74000863300622c5a000c9b50002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800008080000000000060000000000000a0044020000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800008080000000000060000000000000a0044020000010000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800008080000000000060000000000000a0044020000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 77, 86, 90, 101, 103, 157, 158, 207, 215, 235, 250] 0x4000800008080000000000060000000000000a0044020000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
