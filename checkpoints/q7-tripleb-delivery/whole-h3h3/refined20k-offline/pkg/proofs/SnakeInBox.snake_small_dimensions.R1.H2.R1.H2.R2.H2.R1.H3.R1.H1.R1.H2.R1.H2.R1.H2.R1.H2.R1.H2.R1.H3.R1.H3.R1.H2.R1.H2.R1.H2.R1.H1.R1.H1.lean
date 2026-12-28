import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1a631461883)) (.fork (leaf 0xbe1642b847) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee3d479873)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ee35c63857)) (.fork (leaf 0xe21a432849) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x10ca17) (leaf 0xde1ac2784b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1be3446788f)) (.fork (leaf 0x1c61ac32863) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x72064)) (.fork (leaf 0x16625449883) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e639c718c3)) (.fork (leaf 0xea1cc31853) (leaf 0x12363f272))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xb956b236)) (leaf 0x1822c457831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1b232462889)) (.fork (leaf 0x1b21642b819) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f23dc798e7)) (.fork (leaf 0x19224444809) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xe21b435865) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ea3cc5a8b3)) (leaf 0x3b05e0b015a2a84602c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b635469893)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xf21d432835) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x120890)) (leaf 0x17a2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x19e324638c3)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23d4798e5)) (.fork (leaf 0x2022043f879) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f23646a899)) (.fork (leaf 0xde1ac3184b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1da3345688d)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e2344678cd)) (.fork (leaf 0xda1a432845) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x15222414809)) (.fork (leaf 0x1b22644a889) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13c848))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x11e88c)) (leaf 0x17a2d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1da344668c5)) (.fork (leaf 0x1be17c2b81f) (leaf 0x1298a2))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2023fc78881)) (.fork (leaf 0x19e27c4888f) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1be35c6789f)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xd212422809) (leaf 0xb155b2b4)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ea3746a855)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x103e00260))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1c22844f821) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xee1cc33857) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xd159b244)) (leaf 0x17a2ec5683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 0 3 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ca334628c3)) (.fork (leaf 0xbe15c29817) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1e638c59873)) (.fork (leaf 0x1021f43d83d) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1c23646b859)) (.fork (leaf 0xf61bc3686b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xda1ac32863)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xe619c31823) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1aa2744a815) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1da39452865)) (.fork (leaf 0x1e61ec39853) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x11d80a)) (leaf 0x1e62ec5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b6334658c3)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x2023e47b8d9)) (.fork (leaf 0x19a2b44688b) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ba3344e85d)) (.fork (leaf 0xe21bc35867) (leaf 0x11762744c))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1be36c678cb)) (leaf 0x1622bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e635c69893)) (.fork (leaf 0x1ce19c31827) (leaf 0x1308b0))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x15a29416825)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1d239c64869)) (.fork (leaf 0xf21dc39867) (leaf 0x13f84e))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xcd593242)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 8 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1b21642b855) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ea3cc72875)) (.fork (leaf 0x12622c41803) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1be36c6989b)) (.fork (leaf 0xf61ac2582b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762bc558a3) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c234466851)) (.fork (leaf 0x1ca1b432825) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xba1540e815)) (.fork (leaf 0x1762744d88b) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xfa1d439855) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xae15429813) (leaf 0x11f88e)) (leaf 0x1822e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x10218428821) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x4e01c)) (.fork (leaf 0x11518f) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x202384688a1)) (.fork (leaf 0x1021c436869) (leaf 0x11f637270))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0xb5563234)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe21a433849) (leaf 0x106e06262))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1c62cc51883) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd4da2246)) (leaf 0x17e2ec5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(filled h 13 (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ae1642b847) (leaf 0x12581a))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3cc71873)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1d21e434865) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xee1cc2b853)) (.fork (leaf 0x1ca2b452825) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1be33c6384f)) (.fork (leaf 0xd619c31843) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x2102202402803004)) (.fork (leaf 0x16a2744c895) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1e61dc39863) (leaf 0x125643274))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xbc5712e0)) (leaf 0x1622b454831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1b21642a849) (leaf 0x128820))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x11e23445883) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1da1b435865) (leaf 0x13683c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1be35c678c7)) (leaf 0x3b05e0b015a2a85208c)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1b635c698c3)) (.fork (leaf 0x1ce1a433847) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1422741081d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1d239c728a9)) (.fork (leaf 0xfa1d42a835) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xcb58f240)) (leaf 0x17e2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ce35c648c7)) (.fork (leaf 0xc21642b855) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x2022043c861) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1101d9)) (.fork (leaf 0xde1ac2582b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ea3545a895)) (.fork (leaf 0x15e2b45582b) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1c234467851)) (.fork (leaf 0x1ca1a432845) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1b627c4e89b) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ee3a473867)) (.fork (leaf 0xf21d439865) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xc3d802fe)) (leaf 0x16a2944a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ba3346288d)) (.fork (leaf 0x1021842f851) (leaf 0xeadce252))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x5)) (.fork (leaf 0x15e27c4780f) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1141df)) (.fork (leaf 0x1de1bc3582f) (leaf 0x1388c0))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xb355f2bc)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf21a433865) (leaf 0x105603262))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x720dc1a833)) (.fork (leaf 0x16629451883) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1da3345686d)) (.fork (leaf 0xfe1dc33837) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xd2d9e33a)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 5 5 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 0 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ae15c29817) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1021fc3d83f) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b235c4c859)) (.fork (leaf 0xf61b43584b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x2023e440879)) (.fork (leaf 0x1d22a453889) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xea19431845) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x14620c11803)) (.fork (leaf 0x13225c4a889) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1e61cc29833) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xc05792f0)) (leaf 0x1e62ec59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1b633c6584b)) (.fork (leaf 0xfe17c2b84f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x110a1f)) (.fork (leaf 0x15a2744680d) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfe1bc35867) (leaf 0x13783e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1d239c728e3)) (leaf 0x17e2bc5388f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1ba3646a895)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xee19c1b827)) (.fork (leaf 0x14227c4e821) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1d239464869)) (.fork (leaf 0xf21dc2b837) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xb215422815) (leaf 0xcf597242)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1a232463889)) (.fork (leaf 0xf21642b849) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x18624c41803) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1131ab) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ae354698c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xbe15c0f817)) (.fork (leaf 0x1b62744d81b) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ee39c53867)) (.fork (leaf 0x1ea1d439865) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xc758730c)) (leaf 0x1f22e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1a233c6588f)) (.fork (leaf 0xce19431823) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x5d03a)) (.fork (leaf 0x16224446889) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ce394718a3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12163b272))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x11b806)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1b235c63857)) (.fork (leaf 0xf21a433829) (leaf 0x10960b264))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xea1942a845)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x114a27)) (.fork (leaf 0x1021e434859) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd65a5348)) (leaf 0x1161bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 10 7 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x19631c61883)) (.fork (leaf 0x1ae17c2c857) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea3cc69873)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf21a432849) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xb215c2a853)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1de3446784f)) (.fork (leaf 0xe619431823) (leaf 0xf15db256))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x7506a)) (.fork (leaf 0x1aa2744a893) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1da39471865)) (.fork (leaf 0x1e61d439853) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xba56d236)) (leaf 0x1622bc48831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1d234464889)) (.fork (leaf 0x1b21842c855) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23dc738d7)) (.fork (leaf 0x19226444809) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfa1b435865) (leaf 0x11562326a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1da394668c5)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e6354698c3)) (.fork (leaf 0xde1a433827) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1b627c4d81b) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xfa1d432855) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xea15429845) (leaf 0xca58d240)) (leaf 0x17e2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ae33c648c7)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23d4798b5)) (.fork (leaf 0x2022043e841) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1b23544c859)) (.fork (leaf 0xf61bc3584b) (leaf 0x110619430))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1de33c5788f)) (.fork (leaf 0x1762bc568ab) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1a233c66851)) (.fork (leaf 0x1ca1b434865) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1b22844c889) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xc357f23c)) (leaf 0x17a2d44a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1da374688cd)) (.fork (leaf 0x1021842f85d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x2023e478881)) (.fork (leaf 0x19e2bc4788b) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1be33c4f85f)) (.fork (leaf 0xde1ac2782f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xd214424809) (leaf 0xb255d2b8)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ea35462855)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x131832))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1622b41882d)) (.fork (leaf 0x14227448821) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1da3946686d)) (.fork (leaf 0xee1cc2b837) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xd1d9c336)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 5 4 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 0 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ae15c29847) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1021fc3d86f) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f23646b899)) (.fork (leaf 0xf61b435863) (leaf 0x10de14266))) (.fork (.fork (leaf 0xa611421803) (leaf 0xf61cc35863)) (.fork (leaf 0x15229c52889) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe61ac31823) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x11620c05803)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1e61cc31853) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xbf57723a)) (leaf 0x1e62d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b633c658c3)) (.fork (leaf 0xc217c2b84f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x2023e4748d9)) (.fork (leaf 0x19a2b44888d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xe21bc3582f) (leaf 0x11862926c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3cc6a8d3)) (leaf 0x15e2ac5388f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e636c69893)) (.fork (leaf 0xde19c23827) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x7e0dc17827)) (.fork (leaf 0x13e26c4b88f) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1e23a472869)) (.fork (leaf 0xf21dc39837) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xce595242)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ce35c678c7)) (.fork (leaf 0xc21642b819) (leaf 0x12789e))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x18622c41803) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1b634c6589b)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x1358ba))) (.fork (.fork (leaf 0x102145) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1762bc5582b) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1a233448851)) (.fork (leaf 0x1ca19422825) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xea1541a815)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee39c638a7)) (.fork (leaf 0xea1cc32855) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xe615429843) (leaf 0xc6d8623e)) (leaf 0x1f22e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe619c32863) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x5602c)) (.fork (leaf 0x16224447889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e639c728e3)) (.fork (leaf 0x1021c434851) (leaf 0x139842))) (.fork (.fork (leaf 0x10c14b) (leaf 0xb6565234)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d21c434867) (leaf 0x1328b4))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1722d41c835)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1de39c6786f)) (.fork (leaf 0x106a0b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd5da4246)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ae1642b817) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee3cc59873)) (.fork (leaf 0x102a03) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d21a432829) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x20238440861)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1be33c4784f)) (.fork (leaf 0x1c61ac33863) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x2402803004003004)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea3b472865)) (.fork (leaf 0x1e61ec39863) (leaf 0x125e44274))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xbd5732e4)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b633c668cb)) (.fork (leaf 0xfa1742a81d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15626c45883) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ba3546685d)) (.fork (leaf 0xe21b43282d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1a233c668cb)) (leaf 0x1622bc5388f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1b635c69893)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x7a0d416825)) (.fork (leaf 0x1422744d895) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e23a473869)) (.fork (leaf 0x1ea1d432855) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x121812)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ce33c638c3)) (.fork (leaf 0xf21642b855) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x20220438841) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ba36c6989b)) (.fork (leaf 0xf61ac3182b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1762b45588b) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e234467851)) (.fork (leaf 0x1ca1d436865) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xde13c1780f)) (.fork (leaf 0x1762744d893) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ce38c63867)) (.fork (leaf 0xf21d439835) (leaf 0x12de54278))) (.fork (.fork (leaf 0xae15429843) (leaf 0xc4d82302)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1021842e859) (leaf 0x12a824))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x7)) (.fork (leaf 0x19e2bc4780f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x2023846f8d9)) (.fork (leaf 0xde19c2782f) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb4561234)) (leaf 0x3b85f0b015e2a85308e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xd219c32829) (leaf 0x105e04406))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xea1cc1a833)) (.fork (leaf 0x1c629c51883) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1e23bc678af)) (.fork (leaf 0xee19c2b837) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x123896)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 5 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 1 2 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1aa33462845)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12681c))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c23646a859)) (.fork (leaf 0xda1ac2582b) (leaf 0x134838))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x2023fc4087f)) (.fork (leaf 0x1d22a452889) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1a233c668c9)) (.fork (leaf 0x1ca19431825) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x12222408809)) (.fork (leaf 0x1422644a889) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xc214427849) (leaf 0xc157b2f4)) (leaf 0x16a2cc4a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1da344668cb)) (.fork (leaf 0x1be17c2b84f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x19a2b44680d) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1be36c6789f)) (.fork (leaf 0xde1ac3382f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ee3cc738e3)) (leaf 0x15e29c4782f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ea3646a895)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xda1ac1682b)) (.fork (leaf 0x14227c48821) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e23b4728cd)) (.fork (leaf 0xfe1dc39857) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x122894)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 4 7 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d232463889)) (.fork (leaf 0xf21642b819) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x13224444809) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x11462126a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1622bc568ab)) (leaf 0x3b05e0b015a2904602c)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b6354698c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xee15c1b817)) (.fork (leaf 0x17627c4d88b) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ea1d439835) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xc8589310)) (leaf 0x1f22e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1a233c6384f)) (.fork (leaf 0xd619431843) (leaf 0x12b826))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x6a054)) (.fork (leaf 0x1a22c448889) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e6394718c3)) (.fork (leaf 0xf61d439853) (leaf 0x12263d272))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xb8569236)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1d21a433849) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xde19c27847)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2023c4768e9)) (.fork (leaf 0x1021e42c839) (leaf 0x141852))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x124898)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1c631461883)) (.fork (leaf 0xee17c2c857) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3cc71873)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1d21c434865) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1be3446784f)) (.fork (leaf 0xe619431843) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x73066)) (.fork (leaf 0x16626c49883) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1e639c718a3)) (.fork (leaf 0x1e61d439863) (leaf 0x13a844))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xb9d6c236)) (leaf 0x1e22c457891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1b234464889)) (.fork (leaf 0xc21642a849) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15226444809) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xe21b43582d) (leaf 0x114e22442))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ba354668c5)) (leaf 0x3b0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b635469853)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17627c4d81b) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xf21d42a835) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xc9d8c240)) (leaf 0x17a2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ce324638c3)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x2022043e879) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f23646a859)) (.fork (leaf 0xde1ac3182b) (leaf 0x110619268))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1be33c4f88f)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1a233c66891)) (.fork (leaf 0xda1a432825) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x19222424809)) (.fork (leaf 0x1722844c889) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc2d7e23c)) (leaf 0x1ea2f45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1a23346288d)) (.fork (leaf 0xfe17c2781f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x2023f478881)) (.fork (leaf 0x19e2bc4888f) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1fe37c6789f)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb1d5c2b6)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ba3544a855)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1422744c821) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1da394668ad)) (.fork (leaf 0xee1cc33837) (leaf 0x13866927e))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xd1d9c244)) (leaf 0x1822f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 5 3 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 0 4 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ae17c2b853) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1e634c59873)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b235c64859)) (.fork (leaf 0xde1b43582b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x9611421803) (leaf 0xde1ac33863)) (.fork (leaf 0x1ce2bc53827) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe61ac31843) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1aa2d44a815) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ca31452865)) (.fork (leaf 0x1e61ec39833) (leaf 0x13b846))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x11d88a)) (leaf 0x1e62d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b63346588b)) (.fork (leaf 0x10615d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x2023e47a8e9)) (.fork (leaf 0x19a2744888d) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xe21bc3584f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x101147) (leaf 0x1ba36c6a8d3)) (leaf 0x1de2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1e636c698c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xea1941a825)) (.fork (leaf 0x14227c4d897) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1d239c54869)) (.fork (leaf 0xf21dc39857) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xcdd94242)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ae31c61847)) (.fork (leaf 0xc21642b849) (leaf 0x12781e))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14622c41803) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1be36c6589b)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x13583a))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1762bc5588b) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e234466851)) (.fork (leaf 0x1ca1d432825) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x13a2540e815)) (.fork (leaf 0x1b62744d88b) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1de39c53867)) (.fork (leaf 0xfa1d439835) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xc658523e)) (leaf 0x1822e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xd619c32863) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x4f01e)) (.fork (leaf 0x12223c46889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021c436851) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x10114b) (leaf 0xb5d64234)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xe21a433829) (leaf 0x107607262))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xf61cc1d833)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1de39c678af)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd55a3246)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x19a324628c3)) (.fork (leaf 0xee1642b817) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee3cc69873)) (.fork (leaf 0xf61cc3583b) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1b235c6a899)) (.fork (leaf 0x1d21a432849) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1b235c2c857)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1de37c6784f)) (.fork (leaf 0xd619c31823) (leaf 0x12c828))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x610a212422843084)) (.fork (leaf 0x1aa2744c895) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea3a472865)) (.fork (leaf 0xf61cc31833) (leaf 0x125643484))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xbcd722e2)) (leaf 0x1622b448831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x19e334658c3)) (.fork (leaf 0xc21742a81d) (leaf 0x1288a0))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13623445883) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ba3546689d)) (.fork (leaf 0xfa1b43582d) (leaf 0x1368bc))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1de39c678c7)) (leaf 0x17e2c4578a7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ce1a433827) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x14227c1081f)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1d239c72869)) (.fork (leaf 0xea1942a835) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xea15429815) (leaf 0xcbd9031e)) (leaf 0x1762cc5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ae33c638c3)) (.fork (leaf 0xb215c2a849) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x2022043c841) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1be3746d89b)) (.fork (leaf 0xf61ac3184b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x14227c4e89b)) (.fork (leaf 0x1762b4558a3) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e234467891)) (.fork (leaf 0x1ca1a432825) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xbe13c0f80f)) (.fork (leaf 0x13e2744d81b) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1d239c638a7)) (.fork (leaf 0xf21d439855) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xc4581300)) (leaf 0x1ea2d452835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1021842f821) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x85)) (.fork (leaf 0x19e27c4780f) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x116a2b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11de34270))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x11a804)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xd219c32849) (leaf 0x105e04262))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1c629451883) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1e23bc738af)) (.fork (leaf 0xfe1dc2b837) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x123816)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 5 6 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ca354668c5)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x820c416829) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1021fc2f83f) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c23646a899)) (.fork (leaf 0xf61b43582b) (leaf 0x10e615428))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023f44087d)) (.fork (leaf 0x1622a452889) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1ca1d432863) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x18620c21803)) (.fork (leaf 0x1b22644b889) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xc0d7a2f2)) (leaf 0x1ea2d4598a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1a2334658c5)) (.fork (leaf 0xbe15c2781f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x19a2744680d) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xde1ac3384f) (leaf 0x1378be))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ea3cc728e3)) (leaf 0x17e2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1b235462895)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x14227c4c821) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d239454869)) (.fork (leaf 0xfe1dc39867) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x122814)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 4 6 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1b232463889)) (.fork (leaf 0x1b21642b849) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x18628c41803) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1de39c578a7)) (leaf 0x15a2944682d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x13e25c0f817)) (.fork (leaf 0x1b627c4d893) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xea1cc2a835) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xc7d8830e)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1be344678c7)) (.fork (leaf 0xe61ac32863) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x6704e)) (.fork (leaf 0x1a224446889) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ce39471863)) (.fork (leaf 0x1e61dc3a873) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xb7d68236)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee3646b857)) (.fork (leaf 0x1d21e434867) (leaf 0x10960b414))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xbe15c27847)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023c4778d1)) (.fork (leaf 0x1021e434839) (leaf 0x13be704de))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x124818)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1c631c61883)) (.fork (leaf 0xb215c23817) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ea3cc59873)) (.fork (leaf 0xfe1ec3983b) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21a432829) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a233c4784f)) (.fork (leaf 0xe61ac33863) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x79072)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea39471865)) (.fork (leaf 0x1e61ec3b873) (leaf 0x124e42274))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xbbd702de)) (leaf 0x1e22c457831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1d236464889)) (.fork (leaf 0xf21642a849) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1922a444809) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1ba36c6685d)) (.fork (leaf 0xda1ac3282d) (leaf 0x115623444))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3946a8c5)) (leaf 0x2f0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e635469893)) (.fork (leaf 0x1ce1dc34867) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1d239c728c9)) (.fork (leaf 0xfa1d432835) (leaf 0x133e604be))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xcad8e240)) (leaf 0x17e2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x2022043c871) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xf61bc3582b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ba3544e895)) (.fork (leaf 0x15e2b45588b) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1c234467891)) (.fork (leaf 0xd219422825) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x13a2340e80d)) (.fork (leaf 0x17627c4e89b) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe214427811) (leaf 0xc357f2fc)) (leaf 0x1ea2f45a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ba3446688d)) (.fork (leaf 0x1021842f859) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x2023c460881)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x1de1bc3584f) (leaf 0x138840))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb2d5e2ba)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1aa3144a855)) (.fork (leaf 0xe21a433865) (leaf 0x1318b2))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1622bc1882f)) (.fork (leaf 0x14e29451883) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xfe1dc33857) (leaf 0x140850))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xd259d338)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 5 4 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 0 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ae1dc2b853) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1021fc3d85f) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f23646b859)) (.fork (leaf 0xda1ac3184b) (leaf 0x10de14426))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023c440871)) (.fork (leaf 0x1622a453889) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xd219431825) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x12620c09803)) (.fork (leaf 0x10f195) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1e61cc31833) (leaf 0x128649276))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xbfd782ee)) (leaf 0x1e62ec598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b633c6588b)) (.fork (leaf 0xc217c2b81f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xe21bc3382f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ee3cc6b8d3)) (leaf 0x15e2ac4782f)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e636c69853)) (.fork (leaf 0x1ce19c23827) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xde19c17827)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1f23a472869)) (.fork (leaf 0xf21dc33857) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xced96242)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ce33c63847)) (.fork (leaf 0x1b21842c857) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1f23d4728b5)) (.fork (leaf 0x14624c41803) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x105145) (leaf 0x1da394568a5)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1762744d81b) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee39c63867)) (.fork (leaf 0xea1cc32835) (leaf 0x13065927a))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc758723e)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xce19431843) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x5702e)) (.fork (leaf 0x1a224447889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021c434831) (leaf 0x1398c2))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xb6d66234)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1be3646b857)) (.fork (leaf 0xf21a433849) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x20230440841)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1021e43a839) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd5da4346)) (leaf 0x37c3f8600bf16c2b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 10 6 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1aa334628c3)) (.fork (leaf 0xbe15c29847) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1e638c69873)) (.fork (leaf 0x1021f43d85d) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c23646b899)) (.fork (leaf 0xde1b435863) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xd219c32863)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe619c31843) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x640a813024043084)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1da39462865)) (.fork (leaf 0xf61cc29833) (leaf 0x126645274))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xbdd742e6)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x19e3346588b)) (.fork (leaf 0x1ba1742a81d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x2023e47b8e9)) (.fork (leaf 0x19a2744688b) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1fa3746689d)) (.fork (leaf 0xfa1b43282d) (leaf 0x11762726c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1ba36c668cb)) (leaf 0x1622bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ce19c31847) (leaf 0x130830))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xda19416825)) (.fork (leaf 0x13a2544681d) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f23a473869)) (.fork (leaf 0x1ea1d432835) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x121892)) (leaf 0x1762ac4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 43 [41, 47, 35] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x19e31c61847)) (.fork (leaf 0xb215c2a819) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x20220430841) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba36c6589b)) (.fork (leaf 0xd618c2582b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1762b45582b) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1a233464851)) (.fork (leaf 0xda19422825) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x7a0d40e815)) (.fork (leaf 0x1b62744d893) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ce38c53867)) (.fork (leaf 0xfa1d439865) (leaf 0x13d84a))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x11f80e)) (leaf 0x1822e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1021842e851) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x87)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x2023846f8d1)) (.fork (leaf 0x1021c437869) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xb4d62234)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1d21a433865) (leaf 0x106605262))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1662ac51883) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd45a1246)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ca33462845)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x12689c))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x2022043f87d) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b235464859)) (.fork (leaf 0xf61bc35863) (leaf 0x1348b8))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1d22c454889) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1c2344678cd)) (.fork (leaf 0xea1b434865) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1322240c809)) (.fork (leaf 0x1722644a889) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe214427849) (leaf 0x11e80c)) (leaf 0x1ea2d459835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1ba344668c5)) (.fork (leaf 0xfe17c2b81f) (leaf 0x129822))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15e27c4888f) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1de1bc35867) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb0d5a2b2)) (leaf 0x1de2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ba35462855)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1822844f821) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e23b4668ad)) (.fork (leaf 0xfe1dc39837) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xd0d9a244)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 0 2 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1a232462889)) (.fork (leaf 0x1b21e42c857) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ea3545a875)) (.fork (leaf 0x15224444809) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x114621440))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x17e2ec578ab)) (leaf 0x3b05e0ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x4207c0e81b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xf21d432855) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xba15429845) (leaf 0x120810)) (leaf 0x17e2f45d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1de37c688cf)) (.fork (leaf 0xd619431823) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x6d05a)) (.fork (leaf 0x13625449883) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e6394718a3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xb8d6a236)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1be35c63857)) (.fork (leaf 0x1d21a433829) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xee19c2b847)) (.fork (leaf 0x1ca29451825) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023c4748d1)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1418d2))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xd7da8248)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 11 3 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12f457c84be863729ec4488b4d111d0c6618a8a86862f137c57f84e0862b29fc4658955126d0c4e46981b886230e5c53d430d83b217fa0b7c16f0e122a02185c59f150d0c2635a8a70860f29ec0df82d3104a225a182ca77030215741154303838a1e4c37c86f28603060426c42fd885e10ac0de42f98e460b4217bc9f313ea0bd60fb8a7685e728ac4f38a5a85e300244f78a4714bd0bbe5438a2514820b92174c7af05a50b9e4498b4b112d0b9650d8a8685bf26044c181b885a7228c44e81be85a31c444c186f2859f046c08e81bc859b0eec1dc81b685970a0456c827c8593225453d42c7876e0ed40db42c59e523ce211cc2391b010b0e11c8d7e858308e46be42bf847235ea15ec2391af107b60f68c96857707b464a42b983da324a15bc1ed19210ad60f68c8e830b061464442b3830a321a158c18519090abe0c28c82855b06146404213842631aa155c21318d10aa61098c66854f084c63242a58426318a14dc00b18b50a6611d8c04852708ec601429184763002141c23b17fd09d60c78be2846b08d45e94273846a2f4211bc2371789090611b8bc284332ed41208219174d09c61208ba284df29bc337426b94da0d42134ca69066109965418a4b106a26ea12aca73014e116c08642538ede1c043a2424b822229ca124cd931b2a08fe41b834d14f508e66ba80011aed08ae0f98a76805f29cc086802f022508a602b8a7a8437021c03f409597b62f7404a8a7c8427317c0e28c60830b31f463f818383061c4c0c28a828307060c53b41ef98da2b4463741ed9916073c64641eb8d6e29e2082cc4b189230745648c1e81f730cc07d8c348017002c6228c33186a06440058223047631140828bf5180a3054005823b031e31140828c47185630b460e8c1f1822300c1248bf283232b1c6044105986a30cc5f58abb17d9002e12581050476301c1118bf904722fa411a8bd9032207b40f78213043607ac0058f371e6a2da2005c00b16ed07ae0f58b84843708a45c7421384362e720f7c213175907b60f68bbc832308ac5e541058476088c0c78235046e306460d8c09180a2fd45fb8beb17da2f945e98bc5020a08640f78ba5174e2e845ca8191172504165da8baf1762041411f424b8476088c0c78c2f1862307460f8243182a30145fb824997c62f6c5598bdc8487307c60e8ac3181109061208b9103822e4a120c1ef172908fe36a8a7284772fec0e48bfc8447063c11c8be6831f08ec11f8223043207bc5db8bb917622e945d38ba1172a063c5c9423f846e2f1a11dc23517a908e611c823704562f2211cc23517ad08de5df8003178108d65e681c3179d08ae0f68223177507b610981ed1755084e10d82131735086e114821b171908a6114822b1e6a3ccc5b3422b80162dd2114c1eb1705088e0f68219175107b610981ed1731084e10d82131715086e10d82231e663cc45b2422380162dca10dc1eb170108660f681ef172d07b610981ed1711084e10982191e623cbc5b1421980162dc2109c1eb16fd07be0f68b8703de084c7968f2b16bd084e0058b6c83df07ac5bd41ed83da07bc7978f2d16c107be0058b6e83db2df40f5ca6d16f1002e5348b6a8013002458e800a83d3002458d800a83b3002458c800a83af002458b800a83ab0024586800a800f002457b800a800b00145518006839f001455080068393001454f80068007001454e80068003000454d8002838b000454c80028387000454b80028383000454a8002837f29bc5358a8e837b29b45348a8c837329ac5378a8a836f29a45368a88835f293c00541ad93f6002a0d5c96f0015069e3fe8002834b1fec005419f8dda000a0cdc6eb000506663738002832f19dc00341958cea001a0c9c673000d06463258002831f1924001418d800e1904002418b800e18fc0024189800e18f40024187800618ec0004173800618e4000415b800618dc0004153800618d40004151800618cc000414f800618c4000414d801218b4005414b801218ac00541498c3200220a3c617001105162fe8008828717ec00441418bf2002209fc577001104f62ba8008827315cc00441378ae2002209ac56f001104ce2368008826311a4004412f88ce0022096c465001104a61b38004824f0d94002412586c60012083c361000903fe1af800481fb0d7400240eb86b60012071c3590009034e1ab800481a30d5400240cf86320002066c3130001032e188800081930c3400440c58616002205ec309001102ee183800881730c1400440b78606002205ac199000902ce0cb80048163065400240af83260012056c191000902ae0c7800481330634002409383160012041c189000901f60c3800480f3053400040778296000203ac149000101ce05e800480e302ec002406f81720012036c0b7000901ae05a800480d302cc002406781620012032c0af0009018e056800480c302ac002405f80f2001202ac0770009012603a8004808701cc002404180e2001201ac06f000900ce0368004806301ac002402f80d20012016c067000900ae0198000805300bc000402780560002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x143e44b8a7a8a13224c53d4507926e29fa25cc4b91501140e0e2815487db0fb453e43f187e229f21f9c3f314f90fde1fb8a7c839f073c3904501838601fa07ac0f514e103b60768a7081df03bc53840f381e629c201bc1c1006d07e60fc8a768983130454044bd897a2a0225dc4bb150112fe25f8a8089c7138c54144e189c22a0a26fc4df1505075e0eb857883eb07d453b41e583ca29d203dc1df14e9000e001807a83b7076c53a44f983c229d20f1c1e314e913de29d8a8489e314e4542430f838a1bca003c007061d0e461c88a7a89df266c54044dd933a2a0226dc74314e9135e39e8a7489a71d1453a44d18e7e29d2266c99f1501132e0f48a5a87330e6453d438f871e29ea262ca1b150d12de50a8a8689671f4453c44b1943a2a1a24cca19150d0aa650b8a86821f043c539410d821a29ca11bc4f109ee2a4201fc03f0cba29d20c8c2a90322314c62a8c4b1892041424c819118a604146248c4b18aa1b6461a8c39184608dc0f58c08893329c40918a73186630e4611823718120a463628a7e832312641488c35186606441488c33096612642588237184a302c14180a9012a09cc120849704e22e7c5538ba089670a44619849914e2307c61184b1046d064660e8c23032208da258c0c718110f5671c83d51c7507760ee8a74895b0dac1b681b6895729dc0da817b0455129653b8175040207f2251ca7305f60144086449f999e1ddc668449d88fe06da089c11314e5125e24b8bb285230a4461e435986b23bf224dc3591df512661488c3e812b02545ef40a981522fba224c0a705f609da1cacd5b03de356217fcd2d1a12344214dcde7114a37a2149c56714f627d42af8a8284eb0604270424380b219ac53941fb83f629da11dca2b144a2a4a111c0a70bda09da109c28504fd07be53c81ef05fe1fc453b41ef8fe629ca0f6c16d04bd063e2248a7c830b0e5453d416f89ba2a0a0b6c16d02de29d208bca8109d20c7207dca7304962ae408b40f9885a10a454840d59bce0eac6f4400b83de12640f68185046a31ec109829304ea002c0c782230476316c6248c5d1812090c07c8c09189631245ed8bdd01aa1b3453840f997c62fdc07d8c09189631245f58bed01f21b4c53940fb980a2fcc6018c17185603ec620427584ea304414d8105184d0a4e14d8105052630ac621800b18b912660d98ca483df32e465b8499194e07bc6544499846a31dc15982bb055706cc6514235855612641488c43046a0a4c616449998b20a4461e8c33186a315c6258acb18910a4611a8c29184e090c11bc219181908d610c8275182508661488499093608d411b84970431126e04a8be0893302a45f844978932125c5398baf0cd62ec224cca7b0932125c5398bb10cd22eba24cca77176201745d74497975e01645d8448f9ace001c6b440059b4200146d1448394fe36bc1b78db088f311e45398e6b08c239a223cce6906ee39aa23ac47515023b3c4f28ecc88eb3b341fa8ece86b30d6477c843f1ded0d66540835885333c640f48f1a80133c840048f22852709d460b82990152088c5fa4275852611d404a827488eb02a45f941b3993206cc64c8a790e5e326a0d9ca75193606cc54242499b2a0924541834f1b2507de53b820500960bd2054cbeb01522fb20f9cde11bea37dc6f38de91bb62c0c6e8408394ee07cc04181f688e307240de446f868a0dac190446d950611d427784dc88d711a43d8832e88d31ed43dc82d288cf103c04f81bc88cb01cc036825a88c710fc540445d8b422a1a22cc41b01c6108222ac74114e9114e53d845b08a3014c1c744458e5e29e221fca310b7a2a1a21ec22d045e06da130c28702ca098221cc5c30516097202dc22f00fd016602d805914ed10de540854708fa12e221ac4eb09da06f2219c495092606da218c8af116a06fa1b7ca8510b20dbc53d4369800a05140a18368882b16d423d85a68823265c540440f84ee09f4049840b851206f21ffc09101d90ff675889cb1d650fee49b8a7e84bf096c557825e87eb152454243eb82ce0c721f4ca8109da059c25f43e795060d0c27583e589c62b5c26e43e392a6256c549405b80b619b453d43558bca0d521f0c6c714fd0f7e53b8a7b06f615941b0838f03e6034c04181bc8627235418943dd94960c1454143db90a206e21ebceff0be63c021acc35914f90f5648c8913037d0bde53b82f70ad20f3e56a81f887270e4c53d43cd99aa33aa1e4cd1d051a347a08ac11514e500e601c8a7114f21ad453f43c5906a27cc18d43c38d6a29fa1deca7703fa2b5c17a43a78e560e7e37d86f2873b3b840eb8ee2872f38e42188e3a87173ac475989d113a606fa1c4c2fb022d0e1e08b8a72822329cc55b81108707382c71041d59cea075473b43799e060de21c0c6b514f10dee53d856507250d361a68f0c86f30d34785436386c629f21bbc96508ba29ea1bac7230e220c0a195c32b103e2a021b3c5bb046216821b2c78d0de50d8e1f98af907e90d8653b856505e90d7e3b8877515250d6e0eb835a86bb3ac42778eb286b7150427385510af10d6677b85cd1df10d5e44c8b25112d0d5611885a686a32454549434d9e0e0764784433b8ab62a0a19bc7990f2e06e2199ca7f109a0c520fec1fd14ed0cc63548a7e865f227c4508a92865b08fc541432594ea1cfc59e873c863f290c5248a92863b)) (q (ReplayFast.packedGroup 6 0x2a0c0b78afd09c118de7498ea48c6b29cc053810c8c67333c3c28cd08c6308fc212462f82d609622dbc5b70b4d18b608e8a728c570d2426c4629813602fa284ca7b0a122d241644627809607d2312cd830656361230bce5d0bb6397a274c4e90c2d188e37a830e8c432c84439461f861e06e230ece311c89020604085008c3729ec16981bf104a144a30ccb3508a9063e0c781bc8c2f139c54845cf99fa3442231c5cf08c5147e22486150306147a30ac5ed03021122309c27b15aa09f221fc5b5087d184653a807b159e0792307ca7d065210ac1fb4281850e05d4140460d8e661cc40dc460b835206da304c72d0e5606e21ffc03b07fd05f60be85028c0f1cac1cf460392ee25e40dc45ff902214aa2fec041009203ca2fdc5e50be612da105c20b04220bf22fcc1b7087a05522fbc48108e6121c5408a2f055117d6408853c850309fc55e8280879f29dc1e782f48be316ec21fc43f0551127623e849c87ff29c416d83fe8bdf0d2419045eb82ce078a1b3c367150d17a61238245036d179e19383208bbf080410282fc8bbb05ec28145cd840208140de43e587ca2a0a21fc43f0b9a2a022edc44f14f9176658f8a71007e251c07685d7812229f22e9c97d12fe06e22e8c97d105614aa2e4ce451c8e0e5c7168e0f1c31171e53c87250fae12ca2e2c6c914f10bce4a181e90fce0bca2e1ca7101ea2ac407745c1950617b42dec17f09b116e604680f08b673a4475142b99d0a398415c45af9c7a393a2d6ce151c5d16ae70a8e288ad737b4701455f9b82375a1cacdc11bb909261ca82488ab3348c69c45579a4634fa15ac2b51a19153e67c8d0c8a9333e468942ad855a33aa0d9c1b3198d123e6568cc6890706cc66042bd995a3302153c271091e37ba138c00509063762002c00504e20a9c15e8d8a800b00146e14271892e09c42af8d50892f11d42ac8d3a88eb0e9c2ab8d24874f0ad42a78d0e856b0ad42a48cfa856b0ab424b8cec855b086c15a8cd6843706cc1568cc28387070c00982c7043506ce15281b3195d0d963988979038a1c4437e8364873b07144bf8797074d0cd64b58670858b183419a4219843215aa054c219187202a423a8c50854b086415282c518750d661ce83588acf0e742b345618ac2159a2d4ceaf1d7d16967568ebe8b473abc75e45a19d5a3af22cfce8b1d3916767458e9a8b37396416045999c6e392a2c7ce351c95162e71b8e488b1338d472445859c16388a2c0cde31bf115f66f28df88af737946fd4579856e373211ccd45047115de6a382388aeb346469745739a3634c22b8ccf31a09002e0058ce28adf002c670456b98720a9210cc56b0432303a2b5cc0b18490026788800885773c3c00442b39e223c52155cf0f1e2906460c88cca84830644664400b8322002c6664235848232c20c8c56b05560aec1598191046a31e22b5c241196915a61208cb280133c4c004434d9e0a0d321accef506b1159e779835889373bc424d45639dde126a1cececb07391586764839c891b3b1c24644799d8a1232161cec305850b0673382c0857f399415f41d59cc6075423c8e6e83ab075473d448f9baa120e0028dbe856f364415b42b19b1e0ac2157cd8d055d09266c482a6800b0af424180051b0e09246cb4005800a3692241c4831b6508e66ab82388507355414142739aa609ca1cacd4f04e10af62af82bd091e35341ca8d5c891f123c6b5455f9a6e156669085579a16153e67b854999d2125e66982b5997e0ab60d98caa854b313c05441b388ea06cc15a82ad18e2313415241b38366327223acc37058b302c61040959742025214ccb9f01290026162800905323c7a004c0091e4d0b16162847505323c7223ac0091e490e761ce8edf08ea3b521cec39d1dd112362468edd08ea3b4a246c39d1dcd0b0e1618edb08ea3b42161c39d1dc90b0616084791ce50b060ea8e7e857f0afc23c8e70857f075473e42b9857211e473642b983aa39e215bc2b7057209246cf42b9800a36b215bc4831b750ac615882b70492367215bc0051b550ac62418db8855f0abc15882491b350ac60028da8855f120c6db42a7854e0abc1248d98855f00146d342a7890636d211cc239054e0e546b242a7891e35ca141c2c305060e546b14283891e35c2139c2c104e60e546b04273891e35ba138c2bf04e20e546af4271891e35b2120c2410572064463a82b0848306cc65040a981520adc15782a718e502a60d98c9e812b0a0c054809504e60904138849689031234541848112f62a0229fced705263b62230c97f0dfa1e4c187437786ee118453942f793e60bda02dc1c30142016a0aac1c5036a05ec0aa453d80022154416880880ff070c042807e8a771b0453c446f800211ba29cc1c30182028403f439f838a0e7a1f5ca8109da0faa1e2c3c514f5094e1298a748a6f07bc3fb4535950e28bc4be8a1685a3071416842f9838a0be2299c42115fe108a031c06300e2107a297c4251572107a0f0ca7f166624da0efca7503be2b340f041118222045218ec31d15010dd64c1837486af0d5c53d40bf839202fa26cc4d9150514b63a38a7487df0fbc53e452b80022022294c9991501148e4e28a828a4326fc54141d983b2295a28fc9bb150514764e18a828a2f223c53d451583d2184a078c0f114e10bc64ad82f08643000419042e785ce29ea289c89914f5) (q (ReplayFast.packedGroup 6 0x96a0b8ca790f2205c428180ab0d9e171c3608a7703f207ec5548a7282c329fc03b836f0d9a058435a8a7882c31b541098a790f2207140b08a71007a29e43c881c500ea05fc27c8a830d621b2436385bd03720b7c1e884b9145e1c1c408859b13c61a7c50f41618a0605840af86b10d921b1c54081b9145e174c50f88110b3614a419689a509b11b560ab86d70a051b3653f82d5070229c234fc9a513411a5e35a8a7e8b7b1b2c316868885ab0574132c2db04b108fe41888330b7a2a0a112c8510bfd088641984d88427088411280f880ef01dc03c84f080ef29e453f86c9038a1b1c0dc86c114e61b2c35a86b109e206d40d4807714ee29d439a80c904ca29cc5388429085a10ac53f8a110f22084c12d828705fa0b3c428823f14e229cc0de82cf008600cc34f423f847e29fc42885ff065a1b3426c423f89721a5c19583d1150614ac079853d047e00b40c242658b8e12cc3f08258826f0b8412c40c983de1b5205dc6b3038a29fc53c86010c0a15fc2c685870b26146c28c851105aa29d41328503085a04dc0a6821301921ad436586c114e229cc35486dd015602ec17e803101f51b761758a7903f603ec39284b30fc2056436e85c2826f29e407c8541150229fc35886c90d8e04dc0dc46dd805a0bf2064c6cf01921a8a367c1ef03f61fb436a8a7284271e441098285016e0972132c1c514f201d413282d514ea05c417e8a790f22071453f83f50dba1b3c2a08a81145e1c1c36f426584b6096405e8a7f0d621b2436381b9026e2a042a080f8827327cc132413794fe21442e9859b01f204dc09c832d09c61b362fa86cc8dbf1b24363865f950206e42e9865e8dbb29e41848a7e8db706e416f883110a214aa36cc6b50d9617f236bc17105f90b562a1815d01f20b5414282628dab029c13b46d38d6a1b2c31680f48da31c9426946cf81f204ec35dca790d6a1b2c3608a7301f21aec53c802d0b8602f405b82450bca09f40538a730d8229fa35dc0fb03de0bb435d46cd94fe29ec0c2839915561b163608a728d6729fc04886b314e1055e0ab82fc8d8725d435fca4b143d18b635a86c10c5a29c235ec16d09f11aee2e38a768d73038c09484c112ea138a35bc0fb016e03e2359c6b514f11ac636483128523089c01784590379031e063829114e5089e539811b013a044a10fcccf19a2087c11381bc8d5f116c356c0a7083501ee0ee80ab00f51aae12c80ad04b91aa608f81211521090e09481bc80bb01741218a7a889f113c53f884d07f51a9605482a5024630ca351c1ef04fd1a8653e86a107d91a0e53e80910d06172c350cb0507dd1a7e08880ef0ce3251c1bb85068c8712cc0f786c1044629ca30bc0c5016e0bd22cdc5d30bfd15a619586710a55142653d89ed1142142229fc6b514f10b0e30b859a8573190c30b82b885330a6416141d58c2e0752124c53f0ad102563128248800b14fc3128095000a3772157c625055d11d629f809508ea34fa158c625056115e63128578848314fc12042358a7e08d20d9c0950a7e06ca0c8c53f032109c629f8625012a09c215ac53f012a0ad21d3c53f012a0e9a153c0950a7e18941538e028907025429f8482892f14fc04a84968d3b025429f84751a710ab629f80950559086e29f809504350a9629f8095054902a629f8095015115c600585708ac30a642b0435985320d622b3c2990acd123614c848c88f30a6423c459f8c86167a2cec6430b390afe30b82be8583185c72d82c08d37190c74346998c863a22195c32b14f91a5e5408a9109d2150425f469594e2047401e80f48d2705fc2814691950206f421a832909751a3e0ee804103c51a360c0827e8d170f24695434f94e6116c089824b0146014c0db432d869e0cb2344c0f3154a03c2343ca750a5a2cdc22a468583ea2b840fe468394fa02442e583ec8d03312c36c8c48843329f47088397043119fe2f6818104f119f675c8ebb07fa3a84752467b812a14fc10d83cd055a127c65e40ef94e203bc55780f28c5f172c31746799ba637dc33bcddb1b7a3712324c2991d5619242d4856708f219d61a6856306f219ca338c84b109e06e227fc9cb09fe2a0a2b7c7dd012229c2005c53f0ade19d465d865b0ce2002a33ac2410015196e31e8ca68c872a1474084811d0514fe636816d18dd0a6629f8a84812b02543218a710cb60a62312c62514f9185e72f8e5d0c2e254453846739e2e0022338c235032119be24f8ca88cdb2a0c1a5866b8ab61362333ca750076151c0b581dc8ccb276c4ec81be8bd708042f5412d826604b421041e1928e0782331c3630c1e06f21a1c343085614ba091cc4b02463122330ca7109da13ac21a82cf0072170a32fc8110821038607380e107dd19760298659807600da023c039008e00da1fac9e507ea2a0232bc34706410c5e21a83168c43188443a4653874206f2129ca750ede1c041298b210a59193e04385388c9b1504548464b8ede06fa201c40308020f92324ceb91d760d7474f8ea48c5f02443174647999e085c6684645950605dc27683168b7f127c65e82bc861b16fc18642199c3204167168e408153086408280a88c870a6401f80948c8337146ed40ed999e1e24668406381e203b40318035037918fe078803501d90d8e53e808d085e0d8a31ecccf04123342220ce39088238ea31dca75037a173401e86108c73) (ReplayFast.packedGroup 6 0x2a0c2f183008beb06c42fa400d86e6003226eca810a522d1426e4203840e080c548406d837a102c047806980d201b435c80be8d3732a42478a7519b2336c31e8cbb05790d46487835080bb29d43b7870309a5016602e805914e51a660488258842b0ecc53e420d841a085417e459f9a3a0a7c68f41d9946e07622b9c5731a1234522ceca81145e1042161c2c30b3d0b06160859e855f0b042ce427384e60aba120c24119b918960c88cde8b3f1a642cf42b78d323a620eac1d51c7a394a158c2b10c4a0adc6e743df8562372a170c2b11b9107560ea869a857f395c15f42dd85ba29d417087e914e1017e02f83de8c53008431446eb94e204741b980f28b3705cc2cd42cb8bda027c1658073083d1ba63608a7e8cbb1a9c53c45eb8bd629d22fac0c30cb9174646785d088ef25dc2fa427588ee0d242f341c39506178c13a400d801a070a32bc36b0cad196602886588d47234c351447d88fa0eb4193846e8d0b1a1453b46e78f1a1be4395830e891f092424745b98b7229c2372ca730136044a371c1c5036d12c652584b08dc3122424581b68dbf1e4415446dd88660c8236bc55314f5195e24486568dab395415f454d9502153427384c083d71bf418740c7818e07ac53846cf94e6044c55481148d970b0c2ce46598186068432c46bf87fa2a0a334c21b055a0f3431e8cba80bb01743348a768d7729cc0898aab070d1ae6030806504b909a619582688d6f3904359c69b1ca20752352c6c114fd106601080190816026c309406f88323892036c06d00e60972034c06900de0972325c7730c9519f602983108ce7008400f8019081618a20a4ca811d1a3a4c75585a90ac20d3433983790ac619f423c41478292051c089469f853629ea2d7cde7160637a21d4c8a5075229ea15cc5af0571104e2098e2487b7214c1ed46898d1229c2347c125037919e65388c1f0d4907ce0f986788c9b29fc59785068c530b3c314440b850e102a321c5bb0b4d18c626c80eb09c1175e46488cd0371163608f8121046e0b3a2a2c6c114fd14862a2864c89fb0ebc2f28414899712242f744a98d8229e21fbc51b0a220bd21d5c2df0d7d0dee051850086e7030406181b686e31a6474b43618fb62784265435b8bae088219dc09114f905c6541855d09b101e6541855d09c100be27e89cb1505001e53f8a790676164c2c68a7f14f2001c03c802f02e10cee35a8a7084471b2436381b882fb29f4194816082e329d40d486c90d8e0b7c3498a82805f284453f8a790afe16342c9802f14fe29e43638a7f03ae0b7c541817d02e229da017c33b0a7629cc0178a7f0d8e29e2017c6c905be2a0c1ad802f03de05fc111435b812229f219dc15514ed043e0868abf021d05f60da817c8443251c1f941d78d9229e20b8ca7f14f21f5c39286c905be2a0c0bf864280f329fc53c86c90d8e174c0b18a80800f001c0e28a7f14f215fc2c385910d621b0436486c714e606e40eb821114f605c42c8858714fe001c53c81c50d621b0453986c90d8e06e42c6857f03ae084453d859300f221442954171814e05c203cc221106201d403c86931505088611f822110620cea11fc32d0a5d084642a852b105620bc29741d794fe1ad4538832b02c105c62108afb083d058653e83f715620fc20acc8310c61055e02b837a826b2a0c2918b3b0a4102ee053842080bf29ec53b804f0aca0e4c02f83608173013408840b781fe1ae2003c00714f901060268114805f29e409b82d509661c9453a400794fe1804302857f0b1a161c2c985910d6602ec017852714f21b240e286c703721b0453986b514e21ac442880b702ae01d436b862d026a053400386cb0d6a02f405c86710c7d001e12d8791000e0b6435d8a74800f29e4316868f0da6171c0208006826b04d42e980f90aa6154453d85f5150504d625f813501f1055e53c850302ae29e436481c50d8e06e442886c10d961ad4358862d02b229e4360816114e50566369863f005a19c4088415782ae29d417e8159015a1e4434f400783de001a099c8310a5502e631686c10d9602f405c86d3005a092a05bc1c5037229dc2b285550aba29ec541882d05be1a8c2b484c107de12e40948141026601d40578a91037a084405b4161849a09ea05bca7700960bb40fe4077945e287a017c0bb0d661804302857f0b1a161c2c9859100ee14c403b816114ea29fc0b8802f05fa10ac1b781c514f21ac435a86cb0d821b24363862d14e606e41b8823f14fe1b0453986b505fa18b436386c90d9610ac4f188110b360cb405b86d900c603cc01680430d6e075c25486a0847f0dcc1e8832b0d8229cc31686c70d921b2c35a86d90c7e03cc01680430d6e0d6c54182df0a7a14ac53d832d047d0dce0b184b886e307140dc8a7114fe0dbc00b800f1502278c408859b065a02dc079803f005a010c43886a104d20b141b9837108b621f41c8423f88b60e4205bca7f128e19c41fd887510f629ec02683ab072100be17e8a7f14f21a5c0178a79016e1b2453f40b794fe232c0e28a790d8e174c0dc823f044900be540840d080a1b2c360862d005e10142068115022600b405b85c2805f00bc539811501f200c4554804d006601641ad8a7714f62a0c366c95507891a8e4be8224844320c4110427b84fe2adc13d469f8d46171a0fcca7703f22aa40fd417182e205660ac85030126)))) (q (q (ReplayFast.packedGroup 6 0x151c0b585cb098500261598008822b027408a44f9859e0e1a25eca8114ea059c25e80b309f109ce6848272857f390415f47cb87be377a29cc2470a71145617185148c3f183430f42258c1a06e40b6830e8353180c11281b882bb06a40ae46f78b760ebc1aa40bb8bca02ea235c6f7061d0aee5418a4b08d50aae15582ba8f930b642e147c581520af23e1cddf0f8337d435e47bd8b76024412e45b39d2a3a9475d847906b20acc004837905323ad475b835d1d1a16ca3d4c3af01f210823bdc7090ef51d5667a8cfd0a921ea2382ce331c89161619683e48aef0e543ce87650536374c2af41cf99ea0e9c1e4842480271c140e7400d8026005400642b18aee0ac211cc239056115e62bb8578869b08e42bc42b3869a0aca155c34d055507760ee85848e13077470f46bd83ba3872120c2410d7906460c886bc8507350c141452399b6148a314c8cb0e1116f63aa8a8286cf0d9c543459b8d6a16f45384569803e18a2242c173030e15a21d6c1530b350676242819c847b030411e4275875a09d2347c0730d1d156601e811d040a012c00140958ab202522eeca730d52177454840b994e6047405c4085810a14e233dc67b1d650ce619c83208f770b3c125469d8d3a0252047c08f017d1e3e3c78eb08e73349c2ab44759a121ce2139c47504e50a062f282808f731c4423047b7879a15222acc2b507921562113ca73044e0a4407d81bd014601140db4105820a0afa3dac72f05f91ece0f18aa509f11a6e34d85228ecb37cc3b247af859e1b3a3cdca8109822b3c25d47798f3629ca238c7af012911a6043837a87173ac4759838b0a1a142c238410f821e29ca0cec19d08d1192675486490b523a4c74783fd0ef11ec615b8ea884df016413747af893615623d6cddb0f391ea61e48d268f4f164c2bf82588ec71d8c53947a59a820a0a3d0ceb1005e3aca3cfccd90a451e766f887648f370bec12a4795857a0f323c9c37707f50dbe1b78a7e84f32ba413c478f8ee23aca3c6c25b159a09723c5c3cd19fd09ae196826a89370f342a7437989360de23c4cdc71bb51e166f887651c311e0e71686b68eff34f4139477d879a33fc688477b9c6216642e486cb0daa16841b88ea90ef33ae423c8566892f125c04a477584621cf23b8c50b0a1a06f2175c2eb02251dbe75886651d65132e1dc84ca8edb027436745dd85da092a234c2450bb90ba623482e88cd319a40db410f814e043a3b5c7110dcd1da66de82a68ecf157c2b54467821e29ca140c28108cd1d1e3a38a808ec71aa407d448b997629dc241848a8e9b12342b3443b888206f471c843b1c75122e1e6866f07ad05760ae848a853f347414f8d1e8e7707240df46f380721d8a33dc9cd139e2a4a334c2cd08dd158e2b1837887af1d3439d866882930f5c0a4464987ae1922312c74d0e7619ea2b5c6f30ad500163a6873b0c4a001223ac73b0e9a11d22c2c6f30b090e0e379838283671cec0d942718e761d3413842b58e761d3415a43a78e761d341d344838e76120a24bc73b0e9a125a34ec73b0e9a1a72156c73b0e9a0ab210dc73b043502a639d80a8879b1d341e645718e9a15c2005c74d001633cc683434d87ae0d321bcc3d706f11d963798e068d7b1d3467845238e9a33ba0eec6f31c11031637c816d0d7a03140ee446b906a148a174c46b05d20cba3b1c045006d19d60af8502854f1d34379873b04e215ac17282a68acf0f5c2b386748ccb00bc0e486648ec3118c3508757812229f23aac5ed02e1155e2ab82728e9f041c1f646df950e28bc36f468f825202d40de45af80e2015434744e580fa1392172cdd10b5e374a151cd1705fd08364dc89af05c9055e0ab8a7a8417082c10680f8853f0a8c14f81bc8bbb057c2ee474d99ca08cc673468b9a123454345474789822b4c25e474586e23aa23a1c85510ae06e2305c1b10c1510962ac80948847108c55e8424852b347414a8d1e8e831cec5398c350246086a39fc1b90bae14aa39ec5e5089119e60b18154854b1cec15286788e773024063473999fe3444329473785c2377a39ac16b0dd90d9e2f283af0b760c2c58a83668d031e343c781b8854b0a94054868118691cce0b6816b08211cbe538811d0e351ab62f686ac8d5f0d2c2f686ae8e53029c38f472784e6349c69e4723875a06da390c0b103791c7e20d8b0508391c7610c86b28b63057c25c42738c4a09ca04ac62501290a0e31282828aef18942bb42398c4a08e2138c62504e10a9e31282a68a2b16c428a471b94e200f42e143b3876629f238cca85090e13c20f9cde103e51af637c86bc89ff2a1c46584b6847b08f41dd80a300fd00be01784ff037912062408a848e2f333c3c58cd08ca70f2469340d59bce37a406a86528e2b29fc3cb82228a5b14b459084d28e271b2453f470f950619ac2ad870b8132138a384c3370d8519ce04586728cd719ac5414171950606040b8428585160a14548470381361aea380c28702f209ea0c2ca7b07322aac0c246ff8fa61fac25944319bce10c46f4456d950615b418046259a960b746a441918c4a064437a8cc48323064466e46f5999e334465e8ae719751bce6ff8dfd076629f2378c5d30c3d1bbe12c80bd04b50e8645283a114f5122e116848b0d251bb604882db04b2095e57482568bb321c42ec88748d73251c11080ff07dd0cf619e83208603) (ReplayFast.packedGroup 6 0x37e53f83810b0e15fc2c88a7706420e8c292851914fa068c53c816f0b2629c40b085df085e001c06f8a0f03be02441f740df94ee068c1b780df14fa29fc3748a7306e602441f786711045077e5388a7d14f229fc558840514e229e41b981f906f6060c0db81c1004e0c4c37381de880b1b0453940df94ee058453e85df14fe232c4aa840d080a1ba422780c70d9e29cc1f780e1059e037c05581e6874729f41d18a790d6a29fa1d1ca7108560582190c32114e20e0453f432194fa29dc53c816f0b2215fc2c98a7f02c210bc00383110d8229ca188c3730cb211a40db4171800e06da0b7c16f06422a0c2658321162a181430085870afe1644188816f09ea29f40678525074613640c184e301322a0c53c800114fe0bf40b88a770a7e10045388a730d92031c363872f10520b6421b43a382c20e8c53844378a9a03e2204c4b30d8e1832190cb150c0a18042c3857f0b220c440b784f514f229fc19080cf0a3214942988529000229e42048a7914fe1c44111440987c210dc16f84088a5314a41bb895d12aa106c0538a728a5329f40008a7f078629c40b08529141e29dc1058a710d82088c53981f903061b9c323807d05fa0bec0fb4529878629c453e844f01220fba190cb150b26161c2bf8591062205bc19041e382da1c1c0f144378d9229fa204c791000220a421b861e880314ec53f432194f20c84204800114fe031c35a86c1044629c40b084011049102653f840902c21ad453844f5802e004400a866914f50eae51786c2847708ec50f42978f2206e416f83ab0f4620820b7ca7906221e4453e80010b2215fc2c38a7f0c02181458a832b01960c8c1938a81145e05bc53e855282df05bc53c8a7f052e29fc0658a790f1a10bc3638a7f0b3629e214bc6c114e505be14b801f0d921ad406386c104461b1c2948a7114e625fc37e82cf0d120f44225852f0d862a0c0b7882709e90a5e53d832715020c8c0658a79000229fc14b8a7914fe1b04363859b14e50a5e51787910d921b0411186c714e625fc37e852f0c521c3c33581bd0306187c027428f8ad20a3c14b8a9090531e440dc85d30dfa187a361c8cb0d85166e1e88327150228bc06680cb06561e4400086c90d6a031c11185290ba629c437e859d07ea166c344802f023e05bc1b28a77034603e42aa84f08f1b20cc53f45538aa6024453845538a7e29fa188ca7d14f229fc18880910d6a29c21d1ca7f128a0ccc198852f14e50c4653e85910afe161c2c98a790c021814414878d14fa032c066832306221e3453f883b14e620c41d18a7f14f2006441743a3906e06f2188ca7b107229cc4188289037a116c026838f0622154c1d1482990520fc241ec183019120ee53f86c114f120e653c86c114fd013e53b81a30aca013a41bc073106714bc110833290630a1c3c6482f8d6a031c53882db0d561a540de482994fe031c35a86c114e229cc16d86ab0f6914a654086c904461b1c2e986fd0a5105be1f2816f14ee060c30f4827851e15a2412c15b02a21e440008983104629dc1b28821086f05b421b482394e6029c17d881d05212086388861e903f2a040b58436895729dc2b28057095511be249846e8b7f092453b8cbd198a16fa3bbc01f0032027417e842080c3018403383f08edb01cc03583f08b7b1ddc1078a76817f10bc04e811b017d04ae3b6812a88eb0a941248cc50f3e11d21a4ca83069212242de456788f2159a3d9c24701091db6539811b0ed91a76684869c8cf719ec75846478f6629d2280ca73186a048c24144c39b7a130a1c8ca7b07222c0418844fb905a17fa044c0890a01087e6678cd1043e29d424f8a770c8e13ea40ec175089102ae03e80ab03f1206e5388a7306e6116c5398057022113fe5438a4b09fd206610a842b02c1205e17e81608ccf29d416d8666809f081402783ce825729cc21a84e900960bb4095824a84e333d468483c904e11d5628383cd90aa088a0e7cc1f14e229cc61a8123039d0e9e1528249198a1e7c15e83cd0eaa33d41d383c90aad1a1e32a868684cb05ac132415794e60b3c0de80970d75034e069815687270e4c069c0d3071d1d6e0f7875a902b030c01b481387061622405c80b0d2e29c21d1c40b07460a12407c1a30b9a07fa406c5f5036d202e53f86c10fc120263eb870709a512ae17d84aa89b71dcc26d4807868206f2353c6a7183d201619684e280d3102c03481bc845b08b433c43dd85f60f7227dc20f037913d627d84f515210b5e548828505ae0972401ca7300ae031c3bc480185f60c123ffc6c114fd06d60dd81b48ffb026405981f88eb7060c3ad822a8ff71f5c09b47f783de12ca150c169059d0a76150829d037916fe2df83a98cb61e7a1d2ca7300ae0ea41d285dc8fc329cc02b82fb0fc11fd6760847880f305dc03c408b8d921b1c0d44069811601a23f9c5e3030209da346c5e30d1916fe247879f0b7e148a3ddca7301061eea3f8ca730fce1eea3f4ca8102d2097c05a84be8fcf034407e839a8e0729cc08d87028fbf0a1c3ef46238e1a188a3f2c0d101fa06123f1c37301711f86539845b021d06d60da81b68fbf05a412f47db8f221f5c3e747d589322d7415447d194e6046c37247cf966212ca141cd2705051f0e17087c285270a4c542474194e2307c3a0463b8036006400e863a8f9b37d40ee44c394f6374414d87668567)) (q (ReplayFast.packedGroup 6 0x1b2406386c701560b7c0c381c50e620dd441087b9036e05b425f803b0c8e0314059813f01f21ea4167823f06ee04b4204402794f229fc01386c114e504b602c8516820300ac06f8a7f14f60cac53c8a8106ca02ae36486c70211027653f86c114f1009e53c8a7f0d92164c035810114e2077c0558a7701be00ac0b785910b0e1804302802707b20f442178437000e00ec375881d05f9009e53f832b14f214bc068826b06a60b1413486c70a8e29c453b81a3150629ec53c8109038a02741b98311036e0b743eb80270bd606c204eca7114ee068c53c8791038a0dcc18881b70a4a02740f784b30e56199a04eca7114ee068c17a85cd040e0a5c04e808d025a0a3a0d8c2cf0b85042616f81b9062614f2080ca790d6a29fa070c0d10a5d02ae53c8a7f0d9229dc02880ab078629e2055c16f00d6028c06f8a7b0b22161c2c98a7f14e2077c21b81b708420714003837702020424189808d089e1a22035c0df14f600ac1958a7902de16442c98a7f0e2601ac53b81a30a8a29cc35a80c70d8e29c4199884d14fa251c0708a810a8e0ca4055802b14fe29e406f8a7b0b2605bc389806b14ee151453986b5018e29f419581a3109a0384199894714e20b6c0d840ab9506084c16f81c5052e02ac0e28525062102ae0fc83cf0306014402586e7036e191c04080ab03790a5e53882010b9a0b3c11dc08d0d11038635a8a710d8e29dc465879101c217441ee84cb04460144371406b80d629fc29f80df14f629e43898955119600ac19587910afe161c58a87ff066621344a1893b14e629f44a383e1018e08ec0c3873109660b743e98297150606c451780e10ba620a437e8a4914860c7c0c1832f13ba0d5c4d0859d065a11b211dc0c714f62134538832b0446084c2e88a831502151c19483e9059e024434441b194e215fc58a8a810a8e0ca41f482cf0b72079a035ca7f0a7e29c406f8a7b14f21c4c015832b02de15fc58a81ef0fda29cc0358373066621344a1893b14fa251c1f0823b14f621343f68a730fde1fac59f8a7111961e440d884611502151c194832113062a0c1f482cf01221a22190c79111961fac3f78a7b109a06c40c3861f0f5629ec42689551196287c521832f12020d5a11dc223042617445418a810a8e0ca41f482cf01221a220d8c759033e142418f823a80d729fc06f8a7b12aa232c53c85910afe161c2c981c5000e1d5404d827d00e601ac11040df94f20c8453e8a7f0362037c53c879102de16442c38593162a116c0ef860b02e2003c00380a3086e046c04680bf084e0d2c54187ff07562a0433a8267018e1b92190c54514e5084e46586da83cf0b3c0b78007037a0dcc38d41e3889613a20d8c0df02de16442c3859314fa078c22d81df0eee06c20f1ca7f14f21b0453941b1800e05c6256880c812f080404b40df94f229fc35a8a70805729f453f802b01be00ac53f89470b2215fc04883ee81bf2514538402b805629ec2c8857f0b0e164c53f80df1196234c53e817114e6116c3bb800703c629fc06f8a7d0b0e232c2c8817114e600ac53d845b0eee001c0d8838114e1078e53b853f14e205840ef84ad074506c653e816f0b2215fc2c9816106220db421b417194fe1b0453c409782ea07ea040c0970101037e53c8a7f0d6a29c43608a73005629ec06f85f502de16442bf8a7d086e058209eca810a8e045206fca7914fe1b0453986b514e200ac53d857f0b262c541b7851907f6037c09e8a7914fe00ac53d836d0d8229cc0b780a2827b04f436386c90f2207141118115075a23f4070413d895a003453e41158b622a02070ca2f0ba6287a06fc02b14f60db453c8a7f0d8229cc0b780a3005629ec53c8a7f06de1e4c3608a730d6a29c406385910b0e106c1bf80df000e1ecc25640a3813a028c0b8402b805629f206fca7302360452015c1b10a62149428c836f14fe037c29f8a7102de16442bf85870b2618043028b1506f6009c015802901c206c4014802b004e07042988a7f01be14fc5388a790f2216442bf85870b2618043028b1511a6235440c8161080218342168a7306421ed416782dd0fee03ea070ca7f0a7e29c40b08a790dd229cc0e08791085610b4214840d08d2061c0b9813d02c2038408e82cf080a01ec10e8a2f03c6278c0f381670cbd04f607d81ef0b8e04f40b984bd043a174c23b85ff0c8e2a0c19680af09c904f617e8213000604f43cd85d308ee20142ff44cb81460032234ca730a7e29c453c8409059e1b1c19044098a7e29e43c885c301f60b740f7840886f716442bf8a790dd229cc21b8160836329f453f8a7906f61ba4539853f14e205bc2c8857f0c02181458a8469099606c453f86e914e629c406186f302c2101423b8a83085a10a420685430aa213c2265c43702c111a653f8a790dd229cc06f853f14e216442bf83a302c110de2c981df085e05c2206ca71018600ec54886a90f911016540879b0a8e12e405782fc874705bc2c98a7f0a7e29c40ef860b14f215fc2c386010c0a2c54217842d000e0dcc0db81c100761bcc17e86c7064329c453c87910c1a0c821bdca7f01be14fc5388a790f2205bc2c8857f0b0e164c3008605162a234c46a8a7d02c21004306842f085a29cc00381df06e6182c0db81c100761bcc17e8321864203242e384b305ba170c03d85430d510c860c1809910521e6a0efc0a30019) (q (ReplayFast.packedGroup 6 0x334540804314f21f1c1938a8114ea278c191800114f229fc35a8a710eae1efc3e784d10d921b1c539803f0de2060c13d840b049a1b4a021ca2f14f229fc35a80c70d821b1c5388a730c121d5c25982dd0d5610e4036863f0da6112c1e8804305ae1e3436b818481472c5400a80170146004433440a381be281c00085870b2629e453f8a7b01ea29dc29d8a73020215fc2c88a79001a29d453f87250d6a29c40b085930b8e12cc16e856f0d56028c1f7410194fe1b24363861f0306032207ac5910afe29e453f86b5018e1b045388101007616442c3859301e9040604883ee81bf037c53b800d14ea00042c3859314f229fc38a86c10d8e088c5398609061e060c22440f594fe251c227833306ee208a073c4070d9d037e53f8a79001a29d439280df095229cc00085870b261c5425986c90d8e20f430f40df801a29d406f85910afe164c53c82dd0fae1f742b786ab07de0fc4051ca7f128e29c429d8a7300761644237842b05fa29ec167884d018e03d43c9802d022100ee0068a750b2215fc2c3859314f229fc3008605162a283c46588d311aa284c53e86b514e200ec29d8a7303be028c08087d70ade04dc3de816d018e1714358861f038a20840c18a830686102c31f86d3089600e414280e7036d04060518a7f1426234c46a853b14e629e40068a750c121ad45388a7d141e15fc2c3859309660324358818306060c3c0b6869881cf154431540df86560c9c20880c593c62a02051c59314fe232c53e8a79001a29d450988d311aa182435a8a710a7629cc0ef8a0f0b2215fc2c38605162a0b7425980c703de03243588183038a029c187839f04fa05b45408093017a0a2414580c5037a0b3c148806b08ae011429081b700f70c9c25c403b94ee00ec53d880314f21b0453f403b94f229fc03d8a770076003453a8a8114f2284c53f8a0f0b0e164c35886070306112203dc6c114e500ee53b8a79001a29d453f88d311aa182450785870b2600ec0eb87db062629cc3738183089100ee53c800d14ea284c53f88d311aa182435a8a7114fa024453b85910afe164c30086050076150403d8a790d8229fa03dca7303be01ec53c86b514e229f453b8169095e0bec0b082fd0416012c1fb407b84b21bbc09b80f909661ac41f883f303de0714073403b94f229fc0808a7914fe1ad4538857f018a29dc06f803b054229dc01d80a314ee00ec0b4816d14e629e40068a75142629fc46988d50c121ad45388a7d012221342c8857f0c02181425a83ef103205844a382cf05fa082c17d807a81472c5453f800d14ea284c53b8a7911a6235430486b514e229f40488a7302d20bec0b1859303be16442bf8027064e13040b082fd009601ac0518a7314ee129c0b0868f0096031c07d41018d8229ca073c32701ce009a06fc6c114f1031653e83291031028e16e825c804f29cc1b9802680f729dc539804b13c61a1407d818301b61bc40018651114a21ba035c4b3018e07bc07d403b8b2629fc53e8a79001a29d450988d311aa182435a8a7114e6077c0488a0f0afe161c58a81370966031c35881ef038a00a43038183089100a653987e9097e12e40838327059e009e0db805101f500362bf859314f229fc013800d150205ac53e80290d6a29c2015c7e502c204940718184801b29fc0068a7910a2213453d816f14fe1ad4360822314e229cc0e2806a801b29f40138a7900561a5c538816f0b2215fc2c98a7f01221b04539800d004e29e434b8a7101220b6c53f80c70d8229cc2c9857f0d561ed2006c2210f2602ec0488a7f04421b0453982d5066629ec0b880a1001900ae53c8a7f00561b04539402b80560cac53f8a790d6a29f401385910afe164c53882db01221ef440c86ab0eda079a015ca7f119629f45028a0f004e05bc2c8857f0b0e164c0158a7300760f0c53c403b94e20b6c0488029047a0b5435587330c1606dc1b983f513c600ec03d87b501c22062035c23d02e100ae53f86c114f100a616d8698804f29e453f80a314f200a42a38a7f1502009c4be897f0445009e53e80290a8e2a04517816f00560cac1fa80df14f629fc53c869714e201ac3c88a1f004e13344d4859d0dfa144428c8add0b22161c58a809d01861bcc11186a304220cb4217802f09c5028e3608a72813b16442c38a7914fe10dc108822280d72a0453c8a7f141e167437e86b08053009c2c98a7914fe1b0453980290c2a29da014ca7914fe1ad453880c7013a251c53e80c502de164c53c8a7f0d6a29c43608a7300d629f40ef860b004e16442c38343013a24b406380df14f600ac19587910afe18043028b150236047c1678007014606dc07c80290aa2087427985c70c8e059c03e810109c103160488688814729e43608a730d6a29c436386c90f220fa42e982111052060c13d80c9015a02c42e38646813b29e453f86c114e61ad453886c7004e01ac06f8a7b02de16442c98a7d03be02740b7859314f229fc35a8a710d8229cc0358a7d03be182c01385910b0e0d0c0638791007600a42e382db00f5027605181b7086e071429986b10e861e4a03dca7100f606c2014ca73068629c40f780c902f20b3c07d8029008a06f416584d50e31009e53e8a8300d6037c53d802b065629e43c8816f0b2215fc2c3859314fe18043028b15004e14fc4f98a71013a29cc05381df0c1604042a38329109a) (ReplayFast.packedGroup 6 0x185c07c411781660b3a079c593023e29c453f80c7007603f408c8a770b22161c079884d06661e4c41140f394f2164c2bf800d14ea010c08f8a710ff600bc58a84b9065612fc53f80c7007602743c880fd023229dc2c885870c02181453d856500ae045c395830f0966060c0f7875b03ea14c405980f30fe1045e53d86c7018e088c1ed852b0f2618841968391074a045c0a08159150502762bf80430b261bbc08f8a7104be29e40068a750ff600bc540811914ee00ec2c8858714fe18043028b15018e1b0429c828b00f6027425c8521089604dc1fc413f950212e425d83ef0a82050c2258a90813b0a1c53b82fb083229fc194832708160b3c04e804b14f60444426808280f72a0428d807b036904de2a080f8826b0cac0b040f3807629fc3c9884d08b629ea017c11914ee161c2c98419023229dc2c38593027e001c53c800d14ea00fc39589e3023229dc08f8a710076161c2c98b15026a132c07980fd05f601dc5178a7714fe031c11180fb10221a8c08e89a1065a2694017413594f229fc363857f0086164c377800714f2003453a803f0e561cb4222811914ee047c538803b0b22161c53f86010c0a2c5430483db0d4602c409a8a790d8229fa09ac2fb14fe020c05e40fd94f21b0453f402f805e0f92079c72b14fe01440db80010445020e53b8a7f0ce21e4c11086b9028a04bc548855505ea020c36c81bc817b1a8c196800106e629dc12580bd004604d4541858d07c902f6125811d14ee1eec14e85550d5102c6000805700a201b453d403f801a29d44f1811914ee047c5388043007616442bf85870b2629e453f86010c0a2c54268803f0ca202c450387910f321e5c19b825f0cbe000433c87df05f60dcc36080bc8163047c538800d14ea278c268803f007629e43e784b3018e07bc058811b01e602fc03281130d7603f2058c4b314f2031c3e7800d023229dc08f803b0b22161c2c986010c0a2c54003813f03de29fc3638a7513c613443288a71007e04dc53b8a7f10a21a8c19680bd016a02c404983e50d0a13ec114413794fe1b1c3788183089229da05eca7f0d460cb4428800114e204d454183e50b1a170c07980bd128e112c338881b046e0fec53d8955044d04d6351832d10222144000818709f6084c53d823f00ae116c1a785af0721046608f8a71008600ec0068a750b2215fc2c98a7914fe1c940d38539051204644f1813514ea278c53c872514fe1e443eb82f30b8e28bc03b81d7018e134c3f786c70e961bc44288811134206bc1af824f127617640d583fa826b04dc14384a909a60c94328825d066e12cc363874b0de1046608c8a81023e29c42c88a7f0b2615fc0068a75008614e40d38a790b0e18043028b15000e08743c887d70b8e075c06386c7049a06dc09a81690e021a4209ac4bf086a198405e81e28233069c08f8a710076003453a85910afe161c541811914f229fc0398221026a061c0b9815310a21e4c3bb821306561db209ac6c90361046629c857f001a29d401d80431506046453c8a7f00021b240d84119834e29fc58a8007036e04640e080b5036212ec25f818702e6214419585190a2214ac08481e68233001c54181a714f2003453a8725023e29c4021803b0b2215fc2c3859314fe2c541b981b7038206c409a8a0d030a29fc4288a8114e2099c13681190d720ca43c984b908b21464288816e830b03242e38137096504d600381b714e20dcc01d85910afe161c53f8b1510a206144288a831502007435c83290f2612ec347877102b204d20c2c1bd059e00e407981e103090976003803b001a29d42c8857f14fe000442888110d4604340db832d037a1ae43c983fb0c4221ec1d08a7b00a60e42126ca8114ea1c9400083270c3e12e43a583f509a508765408a710dde1f7c34881e3064e12e428c85ee83c72a0453881b7007205a437581e3097d043600e800714e200ec53f800110a20dcc0db810d007219c437541e7865a114a0d8ca79066e0be4111416f866600aa08cca71037a0b3c022803902de04620d3c00d14ea010c2bf85870b26096c05380e0830b19c4086416f8ce203ca0b4c039008a146c28c8814827f029c309412d94e20a1c08540778f2201da08fca790d6a29fa062c0c508560582085c53907e60fbc0db80ff037a00e437540fd86ee03d62278a7a81e329c4046803b0b2215fc227842f07e5038653c87910b8e07bc13e40c586560ca4062859c8147077c0db86f305fa06f40708160813b29dc2558419036a06dc25686f30379010e07880a3013a010c07a8091051202fa07ac00706e60092078c0df14e100962c985870afe0244080802503be164407a810d085603c41f8810b01a203f43c6839081eb00942c980910b2215fc2c3811f014e03c407a411f814e044a086c2cf000e06f40db80450221040603e80ad04f503c621583f101a2109a012c091007616442bf837708b629ec22783ef07e603fc21b80c300760ddc22d8a7b089e2ae404885870b26037c012810301e203cc126803904f601f417e40258186024407a80fb004a03ca07ac11d081d037e53c86b514fd032e53d8057018e0432051ca790d8229fa04eca7914fe1b0453940758b22161c2c98085036e001c03a828904f501b653c803b0d4a29cc0c381a70139010e000800d14ea16442bf85870b26180430280df140e028c19383230196))))) (q (q (q (ReplayFast.packedGroup 6 0xdc2c98b1502a900a653c8a7f00520244184402994f215140148a7b01be1f84538403782da010c0b185d3150100a6014803b14f2037c5388a7f109a1ba42c8857f0b0e164c17d8449103a029c0f884670f261ae406384f8805329e453f8309162a161c2bf8591007200a40178047150229fc53c803701fa01e402f8029005e29fc53c80610aba2a0c4c089830445018653c8a7f162a181430085870afe164401c8029005e03f401b804700f22a0403080710896031c36486c705be2a0c09581c280e30fbc30780cd05f60202030ca7f162a18143008a790b0e15fc2c8803b007200a401780fd006e011c03c8a8100c229fc34b8a8112aa0ccc389844f07c21ae406383ef05be0c9c2788081095e0bb403840618b2215fc2c3859314f229fc58a877700f5017e53d84ad0aca015c01582fb0196017c040832700c101ee06386c90d8e0b7c541864504ea028a03cca810a3614c40da8ae100f6179c19383f1098201e424080b680f302bc16780c701cd011e53f8a7912fe25f4111403781220c22014c037008e05b401c85910afe161c53c8a7f162a2a04014807b033603f403c80f314f101e60db80510106255434b877714e20dcc17d809d01f60ca416780790a2212fc04c8685022e092a041c1b700a203f453c8a7f14f612b42b280d3061201e617d8080808f05b401c803b0b2215fc2c38a7914fe18043028b150d921ad406386c10d8e29c401b802903360b7c11183db00020fec0db8051008e0244038ca831502088435c81e300f201c403386ce80f32a0c0de843500f100de53c8a7f0d6a29c436386c10d9205b401c803b001a29d42c8857f0b0e164c3008605162a1bec38385d305f6088c05980010d4606d405880368073003453a803914fa020c53c803b06ee29f401c8a7f0d6a29c436386c90b2215fc4bf82df15022a0c048806b036e014453f8a790d8e1b2416f8a8303762002041c0630df600a2035ca7d064e0fbc32b80f4807329e453f803b0d6a29c436386c1018e16442bf86010c0a2c5411183db00021e4c0db8051007225f44c08a811506011c1ad812f09d2100a01cca7f14f2088c00081b514fa00e422d8a7a808f05340a582ed0ec500e62bf806302da02cc2c9800d14ea00a438386ef04b61bec01d85910b0e29e453f86010c0a2c54426869714e2011c33883e107e60fbc36480c704461194195810900021a8c07881b7065a020c1f2810300721a3a023ca7f00c6003453a80290df629e40238051036e00041114047805200ec53c869714e20bec0068a750166018c37d870702da164c2bf80fd0b22161c3008605162a00da01cc03901dd00de12d8a7f0d921b1c05e82228053031458a857f00c605b454080b3001a29d42c8859314f21804302869714e2011c37c81ed0dde046458a857f00c605b403d859314f21a5c538800d14ea011c37c80b30ff61e5c39584b303de1e9c06386e915020144035802901ca00da08cc1b7064e04fa062ca7b101629e201bc519006d011e01d8a7914fe1a5c538857f0b22161c08c811f085e29e42bf8591007603cc0db8b1500c605b403d80c514fe1a5c53880470445031653c869714e2030c53c869714e2018c0b68011018a027208fc1350421046653c822314fd03ce53f80010445031653f803b0b22161c53c832b01e62a04028803b14f229fc2c386010c0a2c54214820b04460cac242853d065a2a0c1f280c5077903ce1088222818b0bb427440b394f229fc0488308813b001c2c8857f0b0e164c58a84b90976146428887fd0145011e53b80471056146424284b881030dcc0db80510f75011e53f80c70446000441581b7090a011c25c84bb02c214443fe824280db0b742b7825880c729e453f802f0d8229ca017c11f14e2024453f80b3109a29e42c9857f001a29d4021811f14e21fec0178a8100c61504288851b018e00ec07e811914ee16443008605162a04dc53f857f0b22003453a80630a22027453c8791023e29c406280b3109a0fd428d86c7018e03f42c980430ff600bc540811914ee0c9c2508081065629fc53c86c70076003453a8587162a07bc55484b300da18240558585090902060a0804b00a203c4304822309a6071418781b70306020407981f88283144428d8a7f018e15fc53b803b0b22180430287bb05ea19c410583f2826f12ec0b083ef0282112c33885dd0096082c17e809903f103ce2de81bc81e300ec0588484816729e408c8a77101629ea036ca790e560c3c3ad84b280c729fc063800d14ea29e404e879101fa164c2bf8043023e29c43fd802f1502046453b8b15097212fc194832701e6251c0318a7b0aca015c078872b061e12cc0c181ef0eb607d40da80b300d903c608c8a7700c629ec2b285910afe29fc0798221125e29e42c9800d14ea010c08f8a710ff600bc5408b1509720c9c195803b044614ac1968a7b086e0db4229406d8bfa055a031c5910afe29fc0798221128e29e42c9800d14ea010c08f8a710ff600bc5408b1509720c9c194832b097e031c08c8a770076161c300860500c616442bf8a7f01e60884495894714f2164c0068a750086047c53887fb005e2a0458a84b9065212fc063809d0f22046453b85870e560c3c259818303de01b4025868f04f501b634280b30bfa03c40de4063844602ac2428a83065a02c4415806d0aba139c27680630376) (ReplayFast.packedGroup 6 0xf6c0ab41c1950e1e5c27f41bb899a2ce427741b18e0e1d220d7c2b50792155a035c1eb06ca01aa0d6c63d074d06ae4c0882d090906a62da83af0bca169a05ec2df0179069e05386c114e5068653e85b50cc50396072854b1509067e0bd873c833713fc54141998a2e06b428740e994ee06ec02880e8831f0fac0408021023106161d782fd084d05de3f681ef04a905ce54389750dbd05be0628a7281fb0164029805101fa29da0b4ca7703f62ab40fe40ed81da1cec10f4167837220ac39f41638856107a051c0a302ee06f20a5c14b150d05662e986de82af175c007415585be13fa0a6c3af0551052e2e98a2f01a502061f58080828b012c07d414394e6009c0db82cf14ee068417d8051094905065418473062d04fe13c8276817b292c05e8b41096d04de3898a78826b1acc099c3971c81043611987910219023e04f808e81b7193428380c7128e0462040ca81037a10d404040d781ae036c1f7412f83061c443ba8a76825b29d430484d0825708c4140412185f6015c0ff411f9502151c1f5411994e20b3c11d81bc822f1ba453c410f86262a1a086c2db0c5d042e53a81670402191a081ca8306961702014c2a50051040631283d714e903fe16982e681fb1b3453d40f580021052043c151010d03ce1208ccf032208d46548ca715ca3342078c151104103be156847480730ab401c40e9900229da04bc09714ed039e4bb84fa801f25dc007406d8fae01b2072c44d0a29037e24882450d25034e54384c516ae0aa205fca1d150d010e1db8042806f1cc401b408d811a02fa065c47f045903163e78a7880f70db42fa406780f638e2015c02b00cd02f62588a868177007400c821e816f008c00f821e816b0b743ec863e81670bec36240b18dfe29e2056ca7b065e0f8c17340ab873200cc1c74029891600a2051c1fb00e21c8204ec7d5150d026654085cb15020c9c40f408795061c4441089890a39021675a8eeb0e99020e54184e315b2137a040c3290f3501f623981bd086a0ca4159407b9c7611040c7407982da1bb203ac11b0b7101ce191833c807f00fc541407183f600c4115406b830608aa034c2330f220982033c5bf0d35018e2e98a8680c31b740db4043810e14e201fc3410ad900ee71985990d9616842b080090ac611e475c8ea906e21b54017c3971c89005e00b8011059a179420d402b8f3e127c34d4029997629dc53a8ca7093e1e52012c70b09b1003e4088132801b0cb441a841e800f29cc09084570225000653c8a7f00021b0453940018afe164c53c800d0f2200a4000800f002e001c03a8024805329e453f86b514e100962328672800300a40128a7b0a4e164c53c800d0f22164404284ad0f2e28442bf8a7f0d6a088c00081b700a6205453e8091005e05b40f687a7051203a40964029804a164c53c800d0b2202143cb857f14fe1ad43608223005229ec256802a8053164c53c800d0f2216440428a110afe29f4048802f03da0a2401d400d94f2003453a802914ee1c9453f86b514e215fc2c9803f008e12cc16e80430032007c0108068808729e40068a75005229dc01f8a7f008e031c35a8a710a7600942c8857f0b0e164c58a8007047a29ec22d80a70172017c19f8043084d017e20581bd04be01f413d404394f612b422d833f01fe049433e8668807f29e453f86b514e208f40128a7b08b614ec2c885870b262c540f780a7021e09f4026805305120a1c0de8007067e19a407f842680770a1c086840a806f1e5c168402594f229fc36486c7004a0b7c35a8a710d82031c01d800d14ea16442bf85870c02181458a8a7d00c600dc53f884d02da251c2258671062a02ec1e880a7085a1c7c196803f150212e42a080430a4100de030800714fe164c2bf800d14ea29e435a8a710d921b1c01282df14fa02cc031859107de0cac01b80ab02161bec37c87df1501010e35482ea807f1bec0d44025805200ec0068ca714ea16442c385931c9a29fc0128a7d14f229fc35a8a71007625542278043012200fa021ca7d007629e453f86b514e225542278061000e2a0c2c8857f01220fbc02180370259010e53c8a7f0d6a29c453e809100c2001c36386c9005229dc01d85910afe161c2c981ed04b6069c08085d3150201ac0854025804a29f41cb8e251c223a845418d33046a064453b849f197633143cf8d0314f21ad45388123183e1b0461a862519fe345c17f87a500720f7c00585730562113c6de837705363714021857d03e6073c76083830d7a15dc2c48e310432172435986d5056e0b0475485a90b660ae42d582710ad50096030800714fa29e453f86b514e21b0406385910afe164c0128a7d14f229fc35a809114e100961f7803f006e0094096825e807f003453a802914ee29fc53c87d700c2001c53e8a830d6a29c436386c90e4a16442bf85870b262c541f78037021605e413d80b509c2144402f85d30e0e00fa01bc00d14ea29e453f8001064e088c54080370739018653e8a7914fe1ad453880c7001a29d40148a770e4a16442bf85870b26046c04685b907e60b74039806704fa03840f681a703de2844259405f950213b40bc84bf015a09ea023ca790f22171a021ca790d6a29c436080c70f22171c0f780c9014e05e4148403988ea1dfa014ca7d0052164c53c8a7f0d6a077c5384037833e0664031402994f229fc01486c90d8e)) (q (ReplayFast.packedGroup 6 0x344412fc3c90e4d097609986b2837f2554227405d94ea278c02e864b0d0e06fa0cdc48108e6066a085ca750a8e042a0acc159150d091e53d855b048d096e160871d029106be6e281ae84b329c45398123183e30d46998a75093e329c68480948423371c1ca411387621c8a081c8110ba1035606a869e818304e41158ca8814b0d2c2f6845b0e51028624f87c50935027e65d8210811b1f040ff82e51bb5022653980a100ae0b3c0608388809b02941d88088806729e4541834b08e6020c04684350ab6040c019809f14fd00ce539845b009a00cc539836b0d2e1f8c53840338736031c019409f8d8229e2046ca7f011a1b0453c408d94fe29e435a8a7114fa29cc08d845b013e2a0c2ad8473020617b4336847d011a0dcc1338112828b29cc08e814484ab029c30a8ae90cfd04e609c879f0a461bd4105424f8f3e196c0544149856e19240a4420f8b9a06f4107805e81072a0c2ad8082849b0ebc11342478696116c123424b901229d2124c19f0d15091e53d84ad08a206da113c5e30462089a11fc55d101d08e668483c91a220a0a110c7910002052a054c0a90f3e148c37a87c48423021c6628523045632a43e240c982fa067c2b9868b019101ae4bc806a81b7036c53f40f981f229c20d9c087036507fe6fb86bc83f737dc38441dd9bee07720f8c3df0421073e1ef8de0836b0b8410841af85c23782079c0f31a0106a60798d02801703cc0054191832234020cfc1911a0505f60c8800a820304042a441558202153a0a1c10119fd04e6152848e825f0a9412440a98152123a077c0ef035d02f605e8a86820f055454340f581de09ca078c18701e101564c1805481d7232c07540e583f62a1a03ac07514e1038651c836081270a4c110407992f2073a015cd33054a09240c88077005601e2007c8511192003a03cc079012503463538c34812708e404987a481931e9411c40939a061a2a045cd09079215d2043c0a9049101fe68483c903e101e60058d030ae501de5398c35024606ca02fc52d14e901563888138806f1c441ce401d820e12fa003c00714e61b0453f4011802229f200bc10b059d0056264879a802310ac0be400d94ea2a0404c8667036d001e53e8a7f150a0ebc2f2823101ea2a0400086f70902089c00b8a7b000e29dc4f980370d8e005435a8a710d8e2a141d785e5001a08c407a8a8100021bdc24085bb000e29dc35888d3142604bc1ce801101e1005600a80e7044500560c38797010e287a008c07914e900361d7800714ee2a1400085e5006e29fc0068a8108f60932006c6c70d920b7c1b286b100ed001e53f8a7d006e2a1436486c705be08c400885e50892060c0cf80a70c26207417d80c70d821ad453880070002005c53d83af008603d401381b7036a2a0431684a300a20bf422f800d0d46147c11182f7073a29d407282070509004600a80110772015453e4017802e1b0453f401788b6029c2f28037018e005c03f8a7101722a1453f86c70d92232c16f8a7d003a0ebc2f282310b76102c07a808d150201dc02f401d8046007203fc6b514fd005e54280c714fe1ad45388017075e29f200bca7d014e179422d84590172005c0458a7700861ddc0498597092a160c0b8807f00bd024e00086f6806f00dc53886b514fd022e53980570ef101fe53a8a73008e03840f780c901260a4201bc24b14e6292c1188037014e282c2f98a7f04462a1403f8a7b08b60344045832d0e3e29f2068c231150208fc53e407f950a039c540823f14f900de54281a91502093c01b816d0dfa08c453a82db067609642dd8a7c806f092c53980a7018e00dc12383bb00fd00de2f98a4b049607140d4824f14ea00dc06880010dee29f2068ca7314ee0bec05384930b0616540a181ff01a229f2127ca81141a28045ae86070df6269c26e424d846216da0d4ca8508f6000411881a914f9092e3608a7e848b29dc10b8a7705f6189a121ca7d075e205a099ce1114fa16b4099424194f60a6c6e88dbd05c2377c6fa81dd1c4a37146ed879d0ef5065e0cb8516811f0a24217808e847f000427e40e7909a234c0734055800210cc2dd8354806700cc02a8110844f16ec1138001090e169a11ec79d0eca0b942af423b95060d1c2b64203888e110c101423785be2a1a116ca790dce1ac20a9ca830dc219b20a7ca7502a6053c4f18651025905d61d78174830b08446de82e0803b007419f818481ef047401e80f681d70ecc07584228397072c090422b94ee32ec24f8162845317cc2c384b6844f117458a830a844301641c6831a805300a42a740eb885629f2051c0a314ed02ae05581bc80cb29dc54181c3060203ac032421f91960854357421d86ee29fc338864d0d1108462bd857d05ca377a00bc45b014e0d1400b420b854a0af20ffc023003a205c53e41fd8ca61dfa0b1ccc50f3d03460688162837706ec54041fb92ea13fa0b3c6c70d920f340b34169945e17b4541897502d107d661a8331183d04ee179832e81f303e417e82d902761c6a0f9c22314fd07c668a8d2a83db29ec6e8829b0f59079e6678cd10f021e1c54940ed8e2e03b20f1ccf50792125a0d6ccbd14ee29d465481ac82eb178432141698be6179426240a382ea08040b4407194fe0f840844065830201c434687f300ca028a0f0c059060a2a120cbc1970a25077e1918338839f1c3423541578372) (q (ReplayFast.packedGroup 6 0x1b0406382230a0207140f5828d005e024c1428293094a00d445285250ab20a7432c81bd03da0b1c0db83231c32018401d80e31d1a16d40b0402f8022003453f806504f22a1c699863d197a29ec1388c1f025e33143cf86c10a0207ac0078223038a213414886c90c061a0461a80c70086016c74f8e11106a255477681a305f6048c726809703ee019c0178ca913c61824311810300d6060c02c80fd03f20b9c18d805f086606dc104820703a607440e688a5134607240d884f109ee170c2e68863019a033c30286010d5206ec10185d50a0a0da4186402f9ba229ec14d812f0c7a32f4662879f019216041c182490f4a0a342c58d091d8202546e381ed1c3238cc01786d5058605243598dbd011501ce36080c70e05016e0068a7f04f22a1c17d80e9090e016a032c011001a2a0c53f82910aba068c07482fb0d92032c2438065069217a202fca7b12aa213407f401190162a1453a87d70e0e053c4f18a7f001a29ec4aa884d0522032c008872504ee0f1402f8a830ea615742438517065a0c02008c00d14fe0a4453a87d70e0e053c03b800f0d0218240628a750fae1c1c53d800d14fe21341488077001e182402f814f0d022a144f18271025a06e40ed84b3034a34cc0598955106a026403c8ca7183e04e411a819f0d1634240e282791dda0ff465e820b02fa15cc7088a7d0536374476080e11c9a29cc61a8123008608e41588581070600440c1800d14f620d438387d70aba121c4d980e9048a145c30d82c7036e0a4c0f08287039214c4039820e80233a7c139828d015a27bc28b85130c360a1c43381c9042e083c1fd8dbd042a37140f68e1900763a342da8010815b29ec41a884d12aa14dc3fc833504de143c0cc8517060e02b417489a313620d440ec40cb950e1e440a5407780ee2a0c5428a7301d229f402182fb090e016a04cca7b1146064c287408b997a342431e809502661d9c01180d90255016e2f1805b044d01de3608a7e80b70ed411882c70bf205ec128827e804f0a0c121400d94fe1b04006825514e5005e005808a801b29fc3608a7f001a29cc5418017004e029c17d80070f2205a44ba8173045a060c09f401794fa09f43f08a7b053637446998dbd186a021c0be805b049e067c2b9834d0b022a0c0068ec11d1e2a0453981231d3e38941cb80171c223bac1c185891c9a1b2c04c8e4d002e3bac13e87e114f60a6c6e88d331b7a30d4043817d004e016c127819f0ae60d342c08a83001a3b044268e8f1502075c53982fb02463a7c46a8313018e1ad449882df06ea1b9c0a28c1f1a12092465e87a504e60904759838b134601da04cc69701320e5c712827d0fc229ec14d8dd11a6636f461a808702fa016c127819f0ae60d342c08a731c220e0c2c48e8f1c9a1b2c00b8eeb1d82213454080a705f63a7c34b82490f4a090c7188e450daa0dc475485a90ace3ae47588eb30a161434063821c8133307c65380dd02860a8c3d282431c62391436a837102923aa435985a90432159c0f68eb91b8a3ac4759826913a2142c65e80ec80ef26ac0cb405b986a021c03b853f183d005e54280271502000423d86f6801b29fc53e8e9f150600341fe83971c4a09f43f08dd11a6630d40438ca90152067c53a863d01ba1e2c15187a51b7a1cdc0be8573056206d453d829b0f9a162400b8e8d1c22090c7188e45055e168472686d506e23aa475c81eb1b8a07b410c86b31d263a9475a848d06b200241bc8ec10531005e541827d150a29d47268397186a021c65480a9033e18f406e878b054605f42b98d330f4a0ac43f08dd114f63a7c7128dbd053606d439b87cd1c22005c2c482431dd638c40f58e451b8a1b540f68ec104b5003653e8a8504fa29cc5408a750346199c065809101320034089837300b5005e53a8a73033a010c00b42439b7a29ec6e8829b0f85081660f8500821737140f640dd8d6a1d0206bc8a511461564332401794e60bec00b4027950a2a1c0248a7c802f29f41d78a7314ea068c2a3810b0b6a004400b8027064e090c31d8205028a037406b427d854229fa12ac2fb04a909ce0978cc5052e120c13e827281db03b401c42a18d6a29c2146cdd114f61f2c150421d94e229cc167828d0d9e2ac410e428d94e229cc0a28118829b08540a640d59a3e0a3468e40238046008406a418b8312062c21840d98032006c06a40d78d42035c06c861085672a0c54384990bee17cc31842ad950e23440a542a586c60502150c29b0f810a766de8dc4852f0ea409c40e192860382149ca8514fa0a4c5418007009106c63eb89e30c1206c2149ca8514fa121c37b42918d8e29fa147c7b704bd08f611e8e1885173314127428993be1152143c05903061d7434242858526159428941cb82f6072c28142818f222a1a0f5cd0903d509f60a1865b0f1508e6043824904ea18f46538143047109ee1bb895d0c6909e63c883aa84ef29d43a886d084eb1e2c11c42739a22097a138c6b514fd07ee3ce81fa84c31f2c0ff408d9b8a02320f5c78b04c106563c587b6832706540c984d6811b073c04641e586ee19320edc97903d5040e4bc8606809308c41b3403594e6026c08d83868063212c081402d818e29d4016803103ca076c56e8a84806300c40248110805b00b401a811084db151c542426b9a120f2423841ff8cee07fa134c49f0f16099e6998d0904c3) (ReplayFast.packedGroup 6 0x21e195868280d733d40438191013e1a2c65d8a7714ea329c24f87c50199013e6e88dbd0b02026201cc3971c4a04bc01a819f00d60d342c088131952086c02187a50e6e03a4320804f007232ec006c00d14f100fe53a8ca7046a08ac53b849f197634cc0b881eb186a00fc105412d825604fc0964199950a06620cec03103e5066e1118a7882ff098417287c0803329d471c8e3b07aa244448b817f0caa279c00c410b8cee042a050ccbb014229da0ccca7d033201240038a7883332a0c1268a7c81470b74051410794f22a1c3c881d70d8e041a0cbca7903ae1b1c0ac4193820229f2061ca79001a29dc02980c302ed04de27f8291026d05e66de81408133190453d829b1026090c30e809881fb29f4708878501f9020e5418639010605e4403418381b61e92050ca75194e02820b8cd0902e2097a02cca7b06ae01641644181825604b41fe8ea10c6d05fe53a86550ee618640be4081823a046c040417d82fa29d2078c0bd197629dc24180f0824f1b0453f40ab824e02aa0a1c0d903ea050a078c0f10cde1df20bec65509b505ee71283970f0505c604f8cbb14ee29d4653849f0f8a1df209bc13705bd058670880e9872e38940fd81010daa0b043c280e8819f029c22d80ce81331b543c2809881170464716861d0d961adc15f8079011503a671686b702a5022e0b0808b1d3e0d7407441538f62169403281530011026671686b705820582045c08b013105863d885a500ca0aac0a9c061018304ac09680c10c6d0266032812b0131053e36a81498e8a04aa060c0c11d1d002e079800a828b06a40054143804206a206cc1330351008e01180d9053d03f62d680df01f904e66e88a7b0f1204e20a0c211047904fe1ae8e9f0c6d04e614d81fa826b0a6c3c240f59c221e12066c1950199001607a869d1b8e0012010c12f004202f2099c09f010e0a2a096cebb0fe904ae75c87f48243371c0e7405f9d82017a032cec100c901de3e6807682330e0c03b41158f9a1622085c1dd0b11010e02182a281b71e2c151401981b629d2008c01900210416243810481db03b454140958562025201ac0350179041654384730bee0ab4540405980b209ea081c0a70d5a14cc26484cf07a60f443cd41019c4a0e5c30e40ff94f229c435a8a7e81f72a1c07d84b681fb0e5c15f40859d4200cc04240fb96b61262042c7b11d1a0212078c0431a2103b62f6836d095a05fc0a940e19c220382075ce25072e0412074c3fd150103060608e8c81c316b409a40df872e1c12027cca9008633d402781ac81bb0cfc07540db86be0a2454940d78f8207fc01180d9053e1c9a067c71f067e103a066c3c90505004e0098e18809f097c147866f009d031604485a507fa3a82060c35d0d7d02f609780c081672a1c4698534815b06a434540859d723a4c7528089010901be05481f50271015e7078242807704bc0fa8086804302b409c4011803e008406d400d8a8a1f8453f800d018a232c0eb8011000e0f8405e4011816638446e88a7b0536031453f800d0d6a307c0158581070634cc3c88c35010e29cc0918035033e255446580c714fa113c0088a81150a015c7478a831d420d742ae806f019e3934760803b0032007c01084410232162465386cb0086168415180650f4a002403084791d721d1436a861d019a0a3201dca8515060044540855d030200ec0a040cf875e29f2059ca7f018a075c00688cb019e02cc1f080bc8167031453f800d14f62a145418011150229f40c0855d12aa232c22782a5007729fc05980c70075033e53d80c514fe00343c880b312aa232c0638a7d089e00445408a8500ae001c541855d038613b401d81a080df29cc0378413082e0f9c32287ae819b010c13340c5950a012453e40af8f4a090a056c65b02c500d6054865b0069028e0f784b281370f2c1e381148133018415540978b4a02241ae8e9e80f33a4c03c40959ba229ec14d8580812739040ea408b856e168a044c3710b4501e61b88eaa80ef38c42c740738ae215d2035c17d0ae5002e005857280cf15c42b940659dd61582030ceeb0ac5017e776856080b73bb42b1405788f6066a02ac547150901460ad80f080930124543404d845e0132027c0430201012e02a8a82808704e40a1403f8cba307a01dca73023a012c07d403583661e7a017c3830b15004e6de810a80232a140178a7f001a00441b2800f0445004653f86c10022004c01a8a7305f6004c02b8a7f00222a0c0c0855d001a2a1c3c88a2f11960acc11f809b08b6119a01aca830aba06040d18a730242080417d805700f6121c2b6803f047608fc04485e9013605c423381cb06fa1c62009ca830aba00bc0088a7f001a29ec4aa884d14fa1b0406386c90d8e29cc06584870302178c0e1830105f6010c318832d06ae229406b8559006a29ec53f884d001a255454184870aba0c0419683570302178c3188a7305f6070c0d180e10ebe1d4c4fb82e900260b4c0e4823f037a014405780df069206da01ac51700b200d411f402f805e29cc3608a7e805f2a1453e801103460bec53f800d00ca09e45438043005e013c051807b095612b40b88433058e077c03981bc805f00440068a7f00ca09e45438d3300863bb400783fd03460bec65e863d1c9a29ec6e8829b04e225544268835183e3844760812f198a1e7c12480c90f4a16041c1805b1d3e)))) (q (q (ReplayFast.packedGroup 6 0x14fc53c8127002a001c0018e9f042a04a45408123007205ac00c4039872e389453c8e1114f60a6c6e8800d03322a1400c81270a7e307c0158581102639340948e8f0d962a042a38281013a118c61a8cbb028629dc25c81ab007206a40cd403d824e29ca001c0ff14f208540948a810a8e0a0404e8463014e11cc040818f0012051c01e872f01360f1c16c82e302261d1c25c804509d2071c08881310005001e07f8a8514fe14fc00c801514f200340cc812714f629dc05382810d921b1c02c8237150209b40218e9f08e60fac00383eb150208dc29f800d14ee29e4053828101fe07a40d1803f0552083418e81a50449001e00384630cc61cbc171803f063a1e6c0b6832b00a20422003ca7905021b24363823700b629ec0068a77000e213426282a9136e0694498860d06ae02c41974043872e389453c8e1114f60a6c6e8800d0332049c29f8c1f005616044098e4d00b23a3c3658a81186a32ec0a180ff0246010c02f803880870e5c7128a791c2229ec14d8dd1001a0664093853f183e00ac2c088131c9a016474786cb05022a0461a8cbb028629dc07f8123008602c4392803880870e5c7128a791c2229ec14d8dd1001a0664093853f183e00ac2c088131c9a016474786cb05021b24363823700b603fc65d8501017a050c53b80071a66010c1cb8e2514f2384453d829b1ba200340cc81270a7e307c01585811026393402c8e8f0d961b243638237150230d465d814314ee213407f81231276254c1fd81b30ed600e2021c1e7030619ec2d0800102561d1436a82430201005607f8dbd072e389453c8a8514fe384453d829b1ba200340cc8019024e14fc60f802b0b02204c65d8501017a393453b8007109a029c1408d330d921b1c11b805b00b22a040218215160a0efc0a683c1089e072433881a312a602b420e81e70f4a07ac39b864101d23a7c239801480870e5c7128a7901fe2a1453f8e1114f60a6c6e8800d0332049c29f8c1f005616044098e4d00b23a3c3658a8105021b24363823700b630d465d814314ee001c426812313e6010c1cb8e2514f2384453d829b1ba200340cc8019024e14fc60f802b0b02204c72680591d1e1b2c54086c901fe30d465d8143109a048c53b87250e6200e40878e9f0ce2040a021c0b100aa11cc021405594f6066453f8059150229e436486c7046e003453b8281003201540328a7b033203fc5428a7f00b23a3c5408a790d921b1c11b83971c4a384414d8dd1001a0064093853f183e00ac2c088131976140405e81431c9a29dc4f98d33012a006c00f80b7023e14343c780db015e1b2c74f81b90b42053a04aca7903320a040068a77016203fc53f86c90d8e08dc02d844d072e38947088a7b0536374400c81270a7e307c0158581102630d465d81431c9a001c42680a7024627cc5408e8f0d9600fc0214065863a05b40b28223021e06ac21f879a80b329e40068a7706ca039c11140439d3e00e42e3876b0086066409d8a86808707bc111882d00b100e66de83971c4a06646998a7b0536003453b8dd11952010c3d282430c3a1b5401c87450176025c319838b032d00fe27584c9098e0b3c297814709ce03e200cc19914f200643608a7e803329d40068a7714f20a0465d8ca7046a127c0b18145033e034406d8d330f4a02543eb87251ba200fc53f81710d6a09a425981070162019412c8e4d0f961fbc70880191d1e04e43c4802f01461b2c07ace8f15022a0c750835d038102ce2d08196807f29fc0068cbb194e08d453b8a75093e058c0a2819f14f2034406d8d330f4a02546e88281007e1f2c71283970216171c53d8725053614fc36486c704b2393409c87890c3a058436a82c301ea278c383824b0166018c3a5861e81eb2a04747835d039e01e40bd80f4839f02240cb41619d3e05820d6ce1114fa0e5c01740d1841603443e2416f8bb606b207bc5cf039902d653c80b501ee05ba0e6c7271a65037619f80dd0bf61c7a0e0c5a1029200020a7c101029e00020cbc12b000101de0488077150d00661298018820f066408340658332065a01fc00d007d00ae01580fe80bf06641798a868003000402f8064807300e407f4081810203fa0b9c3ff14e105a60cc8169150d030e06180fe825306640b940b3833202ca030c1290381011e0238a8680b7066417740099502151c040868880030024030800100b5001e0038a86833b06745434137826e2a1a02fc00100bd037606e8a8680930004024403180622a1a01bc037150d04360868a868097012c54341cb84422a1a073c0e7150d07261148a868387087c54341ab83562a1a034c069150d04260848a868377084c54341b985762a1a0d9c6b1150d06c63518a86835b0ccc54341a986ea2a1a0d2c8d3150d068e5158a8683431e64543417592ea2a1a0b2c2d1150d04a64c18a86824b1e5c543400180022a12071c3930fce06fc1f6812501c60e6a003c7ef05e100060008a83000e29e208ecca7015233d465d87c5032a1ce468480a080030004243823102ea29f2041c083037a04a43a74041808229ca08ac337150d028e53d84c3053603f203aca7300ea028c3e84041823a010203bc2db02ca01a42f886ec806b29cc61a81230069015e53d829b1ba236f47128737022a01dc1cb805682e3232c543413f811a1f040118738819b1ce4130409985361f02006c00d01fd) (q (ReplayFast.packedGroup 6 0x27405c807d087a17ec067401581fe34cc1e486b5183e36f40068a77000e127c3608a73024630d453e85cb197633d439a8ca7002a3424153401581fe38446de800d19761b0461a80d914ee001c24f81330d6a016c06d8a85003229ec69987a504d2023453e85cb0e6a00540a0803d072e05142bc81f1005600cc53985ad057e0b040068a770d921b1c72680e1008a00e474f803702ae029200cc6b501fe031c00386c114e629f42e58091001a29dc542804d0046151c00c8003008e11f403d8177071a182c24e838509e1008e07f800d19761b0461a8133028a36f406c8a77000e127c02d80db0af209d40da8d09183e0a6c53e839714e6048c7088ca701de06bc015802701fe36f453e8397001a32ec3608c350266016c53b8007093e036406d8275028a15e40da8e11183e29cc0918d09194e03bc015808d150a008c6998015028208440168cf50006041c019402d81fe00f41e48d09053636f40068a77000e127c3608a73024630d47088cbb054e03f42d682c1005a29f41cb8e4d0d6d00b602280391d420074055402381fe36f453e8397001a32ec3608c350266016c53b8007093e036406d8275028a15e40da8e11183e29cc0918d0901de00ac0468e25020202946e880030c82078c01184c31c5a03ac2d582c1012603147508039015e00dc11140279d3e009c07f8a83001a29dc3648a7d00f206fc0258683065601c2013c0150422393405e401d8d9200c4045400781fe29f453a85cb000e000c39a400794fa1b0407f8a73150a29d403d845b08fa02c40b582db0b96024400c843d0066032c053802d000e098c23f840b017e01ac00e400d8a8a00340138a81006a01840078222806b29cc12a8a82804f03fc539800d0fc2095453d8a83109a0324389829100c2251c043809e801b29f407f800d14f61b043f0400d81fe003467a80270122172c00c8ca7046a064403f8e4d079234246de829b00e601bc2e782830d8229cc3f082551ba2015c74f873700ba190405e8e10804f02a436080ff001a33d401d819100fe1f8407f800d0792342467a86b5183e00d42e78e11004d02a605480731c9a04040d686c114e60954008407381fe34240068cf5079201cc6de803b032201fc2bc829b0b02374436087e0815303fc53d86c10fc1019e0a0810101d605ec01f4051846a0644054868b0b9e0a0c39b8e25072e019c2bc81b510261b2c0aa81cd027e064c32086d500a202f2066c1010021032e07f81b70226193a024c135024205fc01e40078092001a02cc04900b1002602480088193012418c40c58092054a060c049033902fe02480dc80ef012403b40bd809203a205dc04901f502160248084816b012406540b380920562018c049006100de024803681630124086404b8092012a057c04901cd02b602481c281570124072406180920182038c04900e22a1a034c04900d1028e02480d28143012405f40478092011a04fc0490375027602481b2813701240d840638092018a04bc049021d025602481a88117012408a40818092069203ec049046d01e6024817080db01240d0406b809205d2032c0490249017e140804994fa0124542405d99ea34241e480f680b708145384055831229d44f18725031a05f402e816d00d901460c587450ede02ca027cea10291008e67a814100461e12022c7b10b4a030400040439ba633d465d800b1c4a01ac05082b1030a046406a80cc807f01e40628181000100f606f8a7c804b138c01280ab073100765408547027a057c00e40399d1e2a0403c8097025a0002011c023092d00be712843b0c3900ae046802e803305ac16d825704c9005653b8cbb04b1004674686d5055e3a7c5418a811d1a0ff40e0400394fa29fc00c83971c4a3844699800d197614fc60f80bd015a1e9407f819914f6045c61a8d0914e6048c07881fd051a00447268e8f0536374409780c90b02000c0158ea1002a022a015ce4d1c2234cc0068cbb0a7e307c05e80ad0f4a03fc08b8c351a1229cc09180f103fa006409780c9072e389453d829b00060664027401980223a3c7268a7b05363744699800d0a7e307c05e812f019216047088cbb015a1e9407f8199022e30d46848a73024603c40fe828d035a1b2c00380f50daa005406f40118022066453c82811c220064148814a803329ec14d8d33001a14fc60f80bd025e032465d80ad0f4a03fc0cc8401186a3424539812301e207f47128397002200247508e4d0006013a008c6c914f1002653c800d14ee04a41b2810e8007045c539800914fe14fc6de8a7b0536374460f802b0b02003461a809f01fe048c72680031d4206646998cbb1a1202b41e480f10f4a1c9c02b87370c8203a47084009833229ec01e80090a7629fa004ca7314f600640cc8a8500062a0c53c800902a2056c0e58a81018e00341408105023e29dc3988a7f109a25540b88011007201f201ec16f01fd00e607f809105b602d2004c19914f600245408031007229fa004c19914f600240188a7f0073088c53c401594f60a6c6e887851b7a1902004c199001205c453f4009818e002429f8a7e801329e453d80ff14fe06fc3ff8a730b9603fc542801900062a0c23980910011000e0cc800314fe001e53c8281026d000e0638a79007a2a1453c801914fe14fc00a8007042a0ec40948a81000605cc24e40038032066454280ff14fe) (ReplayFast.packedGroup 5 0x3cc0038a81001e01fc684800b0b3e007c00d87a1016e002474686b50d821b243638e4d183e016c5398c3500c6008413a805d0246384403b82b103e2329c0f181211a66026400281ad009204d436586d5007e02240bd80010156013a004c0090d8229ca004c015003603fc0078007150229ec0088a830156116c0068a77014e29f4004871f02d20f2403585fb010233d46848e111d3e36f40918dd31d1a1ad436082231c9a307c61a8037002d00560638014801303fc684800f000e2a040088a831c2202ac0068a771d3e36f40918a7d1ba63a34196809b018e005400d82950d6a1b0436482231c9a307c61a8009006e33d400bcca900a1005607f80071502003c0088a830156029c0358a7d14f6116c05f82cf011e06f436080408023004453d8a850ab629f40078007150202b405280bb0bda02ac22d89010696026c0638223038a0134076824709120092008c0ff14fa046c047400f8d9229f407f806d00ca001c54080630d8229cc00a8a7b001e02946e9808b0136025c008800d1976005c02f8cf501e601fc1e48d09003229d465382350456173c14182b114ee127c0918c35023a07c41198e8d150a384413081ad003a1b04539845b14f5007672686970d96307c24b8179007a1b544808d3301421da4063846304ba02e402a876f0109005607f80071502022c04d832d00da019404b80111d42003c1ed805f0032003453b8a75093e1b045398123079230d408e8cbb002e33d4079807f1a12329c11a822b0b9e0a0c158829b003a069c2f68a7d072e1c7c0f28e4d1c22307c24b80a51ba20052008c007150200440078a7d000e2a0403680650d8229cc05286c902ad004653d80af0d92022a007c0650446003453b800715022a0c02f801914ea127c36083c9186a047465d8cf501e601fc6848ca7046a08ac2e78283015e003c6e98a7d1c22098402181011c9a004200cc6c101fe001c540806514e62a1453e80191506057401180c114f601ec5418a7b0ab608cc053845b0bda0d2c0658113084e12241b5842f0049008e00c8ea11506384453e800d1976005c02f8cf501e601fc1e48d09186a04cc2e78283056236f40da8a731c9a029453d8dd100ae0a6c39b80bd0c82017200cc0ff1c2229f402f82db000e2a0419d8069001a32ec00b8cf501e601fc1e48d09186a04cc2e78283056236f40da8a731c9a0194036801914f6374c39b8023035a031c35a86c90d2a055c01780a50021008e06b8d328033001c5408065015e088a00ace2503e2204c3e587890179001e07f86c114e6006453d845b150a29f423e8007001a29dc019801500be075c0238107012a031c36381ef0186))) (q (ReplayFast.packedGroup 3 0x31c53b860d01fe003c0038a8114e602b42f68a7d001202940df80ab150a156c048800108b6013407680b900ea020c0de86e100a6038a009c28d035a1b2c009803d0daa00fc261825c802304845418099015606b40664005884a34ca001c009000e2a040018a7d0d821b24363805914e602d40528a82800300040018009000e2a0436086c90d8e016453980b3015a2a0a000c00114fa01e40068e11197633d4079859f016e1ad43608c1f00b6008406d8195050601740038e8d1c9a0e5c712800d1976002c07986b5183e0084360805b01b60ac40f888130d962a046de8d33011a09ac033400194fa03fc0068cbb19ea) (q (ReplayFast.packedGroup 2 0x18c010812301ee29f470885cf00520a0c15881f1000a004407f800d1976000c67a83c91a121ad460f86c1186a29cc0918029000a008407b80f300fe173c141800b056207c47088e4d000e3a34540801301fe003c53e86c114e6029405685f1014600240df8001030e059c195876080031ad400686c10d8e) (ReplayFast.packedGroup 1 0x29fc53c86c901fe003465d800319ea03cc03f8d090792002c004800f000e2a0435a86c10d8e393460f8a73186a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000400001020000040000008000000000000000480100004a0000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000400001020000040000008000000000000000480100004a0000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000400001020000040000008000000000000000480100004a0000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 55, 58, 76, 87, 90, 155, 182, 205, 212, 234, 250] 0x4000400001020000040000008000000000000000480100004a0000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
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
    exact (j10.mp hpred)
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
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 77 ≠ false
    have hv : Q7.OrbitH7.ext p d 77 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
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
    exact (j8.mp hpred)
