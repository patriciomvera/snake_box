import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x15e23c1780f)) (.fork (leaf 0x1fa1f42e83d) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xf6de625a)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xce595242)) (leaf 0x1422744a81d)) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x124641274)) (leaf 0x1da3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0xb55632c4)) (leaf 0x1622844888f)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x10ce12266)) (leaf 0x1b235c698c7))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xe0dba372)) (leaf 0x1822c454831)) (.fork (.fork (leaf 0x1da1f43682d) (leaf 0x13be704de)) (leaf 0x1fa3ec6e87d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x1ae34c2b853)) (.fork (leaf 0x3105209411821441004) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1015fb260)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0xd85a9350)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0xd219431825) (leaf 0x13d8ca)) (leaf 0x400788ee1d83a068070)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0xc0d7a2f2)) (leaf 0x1422644b895)) (.fork (.fork (leaf 0xf21842c857) (leaf 0x117e2826c)) (leaf 0x10f1dd))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xecdd23a2)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x153ea028e)) (leaf 0x64048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 62 [46, 30, 126] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 20 2 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 8 5 (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(inc h 33 2 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(prev h 1 4 (by decide))⟩,(up h 72 [71, 80, 88] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 26 4 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(prev h 13 7 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨⟨(up h 54 [62, 22, 118] (by decide)),(prev h 39 7 (by decide))⟩,(up h 126 [125, 110, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 23 2 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(prev h 11 4 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 36 1 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(prev h 4 6 (by decide))⟩,(up h 76 [75, 74, 80] (by decide))⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(inc h 29 5 (by decide))⟩,(bitC h 45 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 17 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 46 6 (by decide))⟩,(filled h 35 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x620b414825)) (.fork (leaf 0x1fe1fc2f83f) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xfb5ef3dc)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xd3da0246)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xc217c2e859) (leaf 0x129e4c276)) (leaf 0x1fa3c47686d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xbad6e238)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1358ba)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xe75c7250)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x148e8a288)) (leaf 0x4007f8fa1ec3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x2023f4788ed)) (leaf 0x15222442809)) (.fork (.fork (leaf 0xa212422809) (leaf 0x108609264)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0xdcdb224a)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x13466127c)) (leaf 0x1fe3f47d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xc758730c)) (leaf 0x13a26c4981b)) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x11e635468)) (leaf 0x1d239c718a7))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xf25dd3b8)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x14b8e6)) (leaf 0x3205404805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(cycle h [18, 20, 22, 24] (by decide))⟩,⟨(up h 63 [47, 31, 127] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(prev h 21 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(inc h 10 2 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(inc h 34 6 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 3 1 (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 15 6 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 43 5 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩,(up h 68 [66, 84, 4] (by decide))⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 25 2 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(inc h 12 6 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 37 6 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(prev h 6 5 (by decide))⟩,(up h 77 [78, 73, 13] (by decide))⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 31 4 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(prev h 18 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(pinD h 50 1 (by decide))⟩,(cycle h [2, 4, 10, 12] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x13225c0c817)) (.fork (leaf 0x1fe1fc3d877) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xf8dea3d2)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xd1d9c244)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x13b846)) (leaf 0x1e23b4758cd)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0xb8569236)) (leaf 0x1a62cc49883)) (.fork (.fork (leaf 0xc214426849) (leaf 0x134838)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xe45c124e)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x142e7e284)) (leaf 0x4007e8fa1d83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x19a31446885)) (.fork (leaf 0x13222443885) (leaf 0x2b9))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x104e02262)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x12589a)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x13165b27a)) (leaf 0x10e1f5)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xc3d8023c)) (leaf 0x1b22844c895)) (.fork (.fork (leaf 0xf21842c849) (leaf 0x11b62f26e)) (leaf 0x1d638c51863))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xf05d9256)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x157ea854e)) (leaf 0x2702e03c04005006))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 20 6 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 9 5 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 2 3 (by decide))⟩,(up h 73 [65, 89, 105] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 14 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(inc h 41 7 (by decide))⟩,(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(inc h 24 2 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 36 7 (by decide))⟩,(bitC h 57 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 5 5 (by decide))⟩,(up h 76 [74, 80, 108] (by decide))⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(inc h 30 5 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 18 3 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(prev h 47 7 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0xfa1ec1e83b)) (.fork (leaf 0x11621441803) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x12f8ae)) (leaf 0x1d232462849))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0xd5da4346)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x12c6514a0)) (leaf 0x1fe3c4778af)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xbdd742e6)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0xea15429815) (leaf 0x114e2226a)) (leaf 0x1fa3746a8cd))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0xe9dcc252)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x14685c)) (leaf 0x42004))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0xb2d5e2ba)) (leaf 0x3285509a11822c4100a)) (.fork (.fork (leaf 0x1961342580b) (leaf 0x10a60d418)) (leaf 0x1ba3646a8d3))) (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0xdedb636a)) (leaf 0x1622b45282d)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x137e6827e)) (leaf 0x3f43f87d8f21d43685d07a)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xcad8e240)) (leaf 0x17626c4581b)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x120e3a272)) (leaf 0x1e23a4738c9))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0xf4de2258)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0x1fa1f43d86d) (leaf 0x14d8ea)) (leaf 0x1322240c809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(cycle h [29, 30, 61, 62] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 100 [98, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(prev h 10 6 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 35 4 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(prev h 3 7 (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 28 6 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(inc h 16 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(pinD h 45 0 (by decide))⟩,(filled h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(prev h 0 6 (by decide))⟩,(low h 69 [70, 65, 77, 85, 101, 5] (by decide))⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(prev h 25 6 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(prev h 13 3 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 38 6 (by decide))⟩,(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 7 5 (by decide))⟩,(up h 77 [69, 93, 13] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 32 2 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(inc h 19 5 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(up h 62 [61, 54, 126] (by decide)),(pinD h 52 1 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1a624c29813)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xf7de83ce)) (leaf 0x19a32462885))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x122894)) (leaf 0x1ba2744a88d)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x125e44274)) (leaf 0x1f63ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x11b806)) (leaf 0x1a626c4b893)) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x10de14266)) (leaf 0x1ee37c6b8d3))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0xe25bd24e)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x142854)) (leaf 0x1fa3d46e87d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1d638c35863)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1035ff260)) (leaf 0x1d632c4584b))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0xd95ab354)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x13065927a)) (leaf 0x1fa3d45a875)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0xc1d7c23c)) (leaf 0x1422644b819)) (.fork (.fork (leaf 0xf21842c855) (leaf 0x1378be)) (leaf 0x1d639471863))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0xeedd63aa)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x1488e0)) (leaf 0xf3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(prev h 20 4 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 78 [74, 70, 110] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 33 5 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 73 [75, 77, 105] (by decide))⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 26 6 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(inc h 14 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 126 [122, 110, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 23 6 (by decide))⟩,(up h 101 [117, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(prev h 11 6 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 36 5 (by decide))⟩,(up h 122 [126, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(inc h 5 1 (by decide))⟩,(up h 76 [75, 80, 12] (by decide))⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(prev h 17 7 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(pinD h 47 1 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0xfa1b41e82d)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x181efc5f6))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xfc5f13e0)) (leaf 0x1ce32463847))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xd4da2342)) (leaf 0x1822844c821)) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x13c848)) (leaf 0x1fe3c4778e7)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0xbc571238)) (leaf 0x1aa2744a885)) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x113e2026a)) (leaf 0x3e86f0dc1b63284d05a))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x129822)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x1ee1e43b867) (leaf 0x1458da)) (leaf 0x2023fc7e8f1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0xb0d5a2b2)) (leaf 0x13623c4688b)) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x10960b414)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x12681c)) (leaf 0x3542e8570ac1562884502a)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x13f84e)) (leaf 0x1fa3ec6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x120890)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x11f63746c)) (leaf 0x1ee39c718c7))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0xf3de0258)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0xfa1ec3a86d) (leaf 0x14c8e8)) (leaf 0x5a09406805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(cycle h [22, 30, 54, 62] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 59 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 21 6 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(prev h 10 4 (by decide))⟩,(up h 80 [76, 96, 16] (by decide))⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(inc h 3 4 (by decide))⟩,(up h 74 [78, 66, 106] (by decide))⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 28 4 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 59 [60, 51, 123] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 128 [127, 126, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(prev h 0 2 (by decide))⟩,(up h 69 [70, 71, 77] (by decide))⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 85 [86, 87, 81, 93, 69, 21] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 31 6 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(inc h 19 3 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 62 [61, 58, 54] (by decide)),(pinD h 51 1 (by decide))⟩,(cycle h [2, 6, 18, 22] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e02403803) (leaf 0x13a26c0e81b)) (.fork (leaf 0xfe1dc2f83f) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xfa5ed25c)) (leaf 0x1181c5))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xd2d9e244)) (leaf 0x14227c4d88f)) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0x128e4a276)) (leaf 0x1e23b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xb9d6c2d6)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0x2a03403805109c13024010) (leaf 0x110e1a268)) (leaf 0x1ba36c698cb))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0xe5dc4250)) (leaf 0x1141b3)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x145e84286)) (leaf 0x1fe3ec778bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x2023c4608b1)) (.fork (leaf 0x15226444885) (leaf 0x63e))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x106605262)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0xdbdb024a)) (leaf 0x34c2d8570a814e28843026)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x13365f27c)) (leaf 0x1fe3dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c809) (leaf 0xc4d82302)) (leaf 0x1b22844c819)) (.fork (.fork (leaf 0xf216424819) (leaf 0x11d633270)) (leaf 0x1ea394718c5))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xf15db256)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x14a8e4)) (leaf 0x3906a0cc19021022))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 1, 7] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 21 2 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 9 7 (by decide))⟩,(up h 79 [80, 77, 71] (by decide))⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(inc h 34 4 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(prev h 2 6 (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(low h 40 [39, 38, 36, 56, 8, 104] (by decide)),(inc h 27 5 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(inc h 15 3 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 42 6 (by decide))⟩,(up h 127 [125, 119, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(cycle h [88, 96, 120, 128] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(finish h)⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 24 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(inc h 12 4 (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(inc h 37 4 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 44, 76] (by decide)),(prev h 5 7 (by decide))⟩,(up h 76 [80, 108, 12] (by decide))⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(inc h 31 2 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 18 5 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 49 1 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x19a32c2684b)) (.fork (leaf 0x10ea1b) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xff5f725e)) (leaf 0x3a0680c918c31044048))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xd75a7248)) (leaf 0x16a29451885)) (.fork (.fork (leaf 0x1c619431823) (leaf 0x12d6534a4)) (leaf 0x1e23bc748b1)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0xbed7623a)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1368bc)) (leaf 0x1fa3746685d))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x12a824)) (leaf 0x17e2dc59837)) (.fork (.fork (leaf 0xf21d434859) (leaf 0x150e9a28c)) (leaf 0x5d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0xb3d60234)) (leaf 0x13a2344280d)) (.fork (.fork (leaf 0xda14426845) (leaf 0x1338b6)) (leaf 0x1ba35469895))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0xdfdb836e)) (leaf 0x17e2c45788f)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x13a66d280)) (leaf 0x1fa3ec7a8dd)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x121892)) (leaf 0x1ba2844e89b)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x122e3e272)) (leaf 0x3d03e0748e61c832054068))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xf5de4258)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (.fork (leaf 0x1fa1f43a85d) (leaf 0x14e8ec)) (leaf 0xba1340e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(conC h 6 (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 22 5 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(inc h 11 2 (by decide))⟩,(up h 82 [81, 90, 66] (by decide))⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(prev h 35 6 (by decide))⟩,(up h 120 [119, 116, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(inc h 4 2 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 110 [102, 126, 46] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨⟨(up h 60 [58, 52, 44] (by decide)),(inc h 45 7 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(inc h 1 1 (by decide))⟩,(up h 70 [66, 78, 6] (by decide))⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(prev h 13 5 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 39 4 (by decide))⟩,(up h 126 [125, 122, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 78 [77, 80, 110] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 32 6 (by decide))⟩,(low h 116 [115, 114, 124, 100, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(inc h 19 7 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨⟨(up h 62 [58, 46, 126] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x3205c0a813)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0xf75e73cc)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0xcf597242)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x124e42482)) (leaf 0x1de3ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0xb65652c8)) (leaf 0x1a625449883)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x10d613266)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x12789e)) (leaf 0x1e230458831)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x13ee764ea)) (leaf 0x2023f47687d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x1ca38c32863)) (.fork (leaf 0x3105208c11021441004) (leaf 0x158880))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1025fd260)) (leaf 0x1b63346584b))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0xd8daa352)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0xea19431845) (leaf 0x12fe5827a)) (leaf 0x1fa3d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x11e80c)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0xb215c24819) (leaf 0x118e2a26c)) (leaf 0x1fe37c6b85f))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xeddd4254)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x1546a128e)) (leaf 0x78070))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(prev h 20 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(inc h 8 7 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 33 3 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(prev h 1 6 (by decide))⟩,(up h 73 [74, 65, 105] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 26 5 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 88 [96, 120, 24] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(prev h 40 6 (by decide))⟩,(up h 126 [128, 118, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 23 4 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(prev h 11 5 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 36 4 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(inc h 29 7 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 17 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(inc h 46 7 (by decide))⟩,(filled h 55 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x15229c14827)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xfbdf03de)) (leaf 0x1ae32463847))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xd45a1340)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xc217c2c821) (leaf 0x12a64d276)) (leaf 0x1fe3c4778eb)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0xbbd70238)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x11361f26a)) (leaf 0x1f636c698cb))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xe7dc8250)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x149e8c288)) (leaf 0x4007f8fa1ec3b86f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x119882)) (leaf 0x1922a44c889)) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x108e0a412)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xdd5b324a)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x134e6227c)) (leaf 0x1fa3ec758db)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0xc8589310)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x11ee3646a)) (leaf 0x1de39c718c7))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x12c8a8)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x10317b) (leaf 0x1626bd296)) (leaf 0x11221404805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(prev h 21 5 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(prev h 10 3 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(inc h 34 7 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(inc h 3 3 (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 28 3 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 15 7 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(inc h 43 7 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 68 [76, 84, 100] (by decide))⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 25 3 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 12 7 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 37 7 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(prev h 6 7 (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 31 5 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(bitC h 60 0 1 (by decide)),(inc h 50 7 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x14226410819)) (.fork (leaf 0x1fe1fc3d85f) (leaf 0x1528f4))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xf95eb3d4)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xd259d244)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x128649276)) (leaf 0x1fa3b4758cd)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0xb8d6a2d2)) (leaf 0x16a2644a893)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x10fe18268)) (leaf 0x1b235464899))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1288a0)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x1438d6)) (leaf 0x4007e8fa1e83b05e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x19226444887) (leaf 0x2bd))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x105603404)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xdb5af24a)) (leaf 0x1ce2dc53887)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x13e84c)) (leaf 0x1fe3dc738d7)))) (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0xc458123c)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0xf21842c819) (leaf 0x11c63126e)) (leaf 0x1ea3b4728e3))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xf0dda256)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0x1f61f43d83b) (leaf 0x15b6af55c)) (leaf 0x3905a0ac15021012))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 63 [61, 47, 127] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 20 7 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 9 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 34 3 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(prev h 2 4 (by decide))⟩,(up h 74 [73, 76, 90] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(prev h 24 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 12 3 (by decide))⟩,(up h 83 [91, 67, 115] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(inc h 5 6 (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(inc h 30 7 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 18 4 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 61 [62, 29, 125] (by decide)),(prev h 48 7 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x19231c24847)) (.fork (leaf 0x12621441803) (leaf 0x1568fc))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xfe5f525e)) (leaf 0x3a06c0d019231844048))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0xd65a5348)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x12ce524a2)) (leaf 0x114a27)))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x11d88a)) (leaf 0x16e2644b887)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x11562326a)) (leaf 0x1fa3746a89d))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0xeadce252)) (leaf 0x17e2dc598a7)) (.fork (.fork (leaf 0x106a0b) (leaf 0x14fe9828c)) (leaf 0x54028))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x11a804)) (leaf 0x15a27446885)) (.fork (.fork (leaf 0xa21342580d) (leaf 0x10ae0e41a)) (leaf 0x1ba354698c5))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0xdf5b736c)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x140850)) (leaf 0x110a1f)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xcbd90240)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x121e3c272)) (leaf 0x1e23a4648a9))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xf55e3258)) (leaf 0x1fe3045f89f)) (.fork (.fork (leaf 0xfa1d43685d) (leaf 0x1696cb29a)) (leaf 0x11e22c0780b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 22 3 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(prev h 10 7 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(prev h 35 5 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 75 [76, 67, 91] (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 28 7 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(inc h 16 6 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(inc h 45 5 (by decide))⟩,(filled h 19 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 70 [66, 78, 86] (by decide))⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(prev h 25 7 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(prev h 13 4 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 39 0 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 7 7 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 32 4 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(inc h 19 6 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨⟨(up h 62 [58, 54, 46] (by decide)),(inc h 52 7 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1322540c815)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x151872))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xf85e93d0)) (leaf 0x1aa32462885))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xd0d9a244)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x126e46274)) (leaf 0x1d638c658ab)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0xb7567236)) (leaf 0x1a626c49883)) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x10e615266)) (leaf 0x1ee35c698c7))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0xe35bf24e)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x141e7c284)) (leaf 0x4007e8f41d83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x19231444885)) (.fork (leaf 0x14e23c43883) (leaf 0x2b5))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x131832)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0xd9dac356)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x130e5a27a)) (leaf 0x1ea3545a875)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xc2d7e23c)) (leaf 0x1b22644b819)) (.fork (.fork (leaf 0xb215424819) (leaf 0x11a62d26e)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x12b8a6)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x1576a7290)) (leaf 0x7e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 20 5 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 9 3 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 33 7 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(inc h 2 1 (by decide))⟩,(up h 73 [77, 65, 105] (by decide))⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 26 7 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(inc h 14 5 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(inc h 41 5 (by decide))⟩,(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(prev h 11 7 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 36 6 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 5 3 (by decide))⟩,(up h 76 [75, 108, 12] (by decide))⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(inc h 30 3 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(inc h 47 6 (by decide))⟩,(filled h 61 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x7e0ec1b833)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x1558fa))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xfcdf23e2)) (leaf 0x1ae31c43847))) (.fork (.fork (.fork (leaf 0x14218410819) (leaf 0xd55a3344)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x12be50278)) (leaf 0x1e23bc7386f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0xbcd722e2)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0xba15429815) (leaf 0x11462126a)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0xe8dca252)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x14ce9228a)) (leaf 0x2023fc788c1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0xb1d5c2b6)) (leaf 0x13623c45883)) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x109e0c416)) (leaf 0x1ae34c49853))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xde5b524c)) (leaf 0x1da2c4568ab)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x136e6627e)) (leaf 0x1fe3ec758bb)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0xc9d8c240)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x11fe3846e)) (leaf 0x1ce38c638a7))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xf45e1258)) (leaf 0x1822fc5b8af)) (.fork (.fork (leaf 0x1fa1f43d875) (leaf 0x165ec4298)) (leaf 0x11e21c07807))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 21 7 (by decide))⟩,(up h 99 [107, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 48, 80] (by decide)),(prev h 10 5 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(inc h 35 3 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(prev h 3 5 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 28 5 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(inc h 16 2 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(inc h 44 6 (by decide))⟩,(up h 128 [127, 120, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(prev h 0 4 (by decide))⟩,(up h 69 [71, 65, 77] (by decide))⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 13 2 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 38 4 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(inc h 7 3 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(prev h 31 7 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(inc h 19 4 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨⟨(up h 62 [61, 58, 126] (by decide)),(inc h 51 7 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x1422741081d)) (.fork (leaf 0xfe1bc2f83f) (leaf 0x1538f6))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xfadee3da)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x123816)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x12964b276)) (leaf 0x1fa3c4768cd)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x11c808)) (leaf 0x13a2644a885)) (.fork (.fork (leaf 0x104151) (leaf 0x111e1c268)) (leaf 0x1ba36c6989b))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xe65c5250)) (leaf 0x16a2cc52835)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x144858)) (leaf 0x4007f8f61dc3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x1a2334648c5)) (leaf 0x13222442809)) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x107607262)) (leaf 0x1de33c6588f))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xdc5b124a)) (leaf 0x1622a452829)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x133e6027c)) (leaf 0x1fe3f47d8eb)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0xc6585308)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x11de34466)) (leaf 0x1ca38c628a5))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xf1ddc256)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x15eeb6294)) (leaf 0x1201c02803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(prev h 21 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 34 5 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 74 [76, 78, 66] (by decide))⟩,⟨⟨(bitC h 39 0 1 (by decide)),(inc h 27 7 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 15 4 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,(up h 68 [66, 76, 4] (by decide))⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(inc h 24 7 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 12 5 (by decide))⟩,(up h 84 [82, 88, 20] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 37 5 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(prev h 6 3 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 31 3 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 18 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(inc h 49 7 (by decide))⟩,(cycle h [1, 2, 3, 4] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xfa1b42e84d)) (.fork (leaf 0x18a29446885) (leaf 0x15787e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1005f925e)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0xd7da834e)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x12de544a6)) (leaf 0x1e23b4748b1)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0xbfd7823a)) (leaf 0x16e25c49817)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x116e2626c)) (leaf 0x1fa3744e85d))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xec5d1254)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x1478de)) (leaf 0x43))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0xb45612c0)) (leaf 0x3183305609011a2284200c)) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x10c611266)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xe05b9370)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x13b66f280)) (leaf 0x1fa3ec768dd)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xcd593242)) (leaf 0x1422744a88d)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x13a844)) (leaf 0x1de3b4758e3))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x12d82a)) (leaf 0x118a2f)) (.fork (.fork (leaf 0x1fa1f43685d) (leaf 0x16ced229c)) (leaf 0x12223c0880f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩,⟨(up h 66 [70, 82, 98] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 22 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(prev h 11 3 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(prev h 35 7 (by decide))⟩,(up h 120 [118, 116, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(inc h 4 4 (by decide))⟩,(up h 75 [73, 91, 11] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 29 3 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 17 2 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(pinD h 46 1 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(prev h 1 2 (by decide))⟩,(low h 70 [69, 72, 66, 86, 102, 6] (by decide))⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(inc h 26 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 13 6 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 39 6 (by decide))⟩,(up h 126 [125, 118, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 8 3 (by decide))⟩,(up h 78 [80, 74, 70] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(pinD h 20 0 (by decide))⟩,(conC h 11 (by decide))⟩,⟨⟨(up h 62 [54, 46, 126] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x19e23c2780f)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xf75e725a)) (leaf 0x400608be1782e050040))) (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0xced96242)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x124e42274)) (leaf 0x1f63bc758e3)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0xb5d642c6)) (leaf 0x1a626c4a893)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x10ce12422)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x12781e)) (leaf 0x1e230458891)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x13e6754e8)) (leaf 0x2023f47a87d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1b634c2d853)) (.fork (leaf 0x3105209411021441004) (leaf 0x18c711620))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x101dfc260)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xd8daa248)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x12f65727a)) (leaf 0x1fa3d4728d5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xc157b2f4)) (leaf 0x13225c4a819)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x11862926c)) (leaf 0x1fe37c6d85f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xed5d3254)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x153ea053e)) (leaf 0x6604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(inc h 20 3 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(inc h 8 6 (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 33 3 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(prev h 1 5 (by decide))⟩,(up h 73 [74, 77, 105] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 26 4 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 88 [96, 72, 120] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(prev h 40 5 (by decide))⟩,(up h 126 [128, 122, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(prev h 62 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 23 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 11 5 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 36 3 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(prev h 4 7 (by decide))⟩,(up h 76 [75, 74, 12] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 29 6 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 17 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(prev h 46 6 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x7a0d416825)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x1548f8))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xfbdf025c)) (leaf 0x1ae32463887))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0xd45a1246)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0xc217c2e821) (leaf 0x129e4c496)) (leaf 0x1fa3b46686d)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0xbb56f238)) (leaf 0x16a2644a885)) (.fork (.fork (leaf 0x1a615429813) (leaf 0x112e1e26a)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xe75c738c)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x14968b288)) (leaf 0x4007f8fa1ec3b85f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x119802)) (leaf 0x19222442809)) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x108e0a264)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xdcdb2362)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x1d21e434829) (leaf 0x1346614c0)) (leaf 0x1fe3f47d87b)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0xc7d8830e)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x11ee36270)) (leaf 0x1ee3bc738e3))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x12c828)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x102a03) (leaf 0x161ebc296)) (leaf 0x5209404805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(inc h 21 5 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(inc h 10 3 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(prev h 34 6 (by decide))⟩,(up h 118 [126, 102, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(inc h 3 2 (by decide))⟩,(up h 74 [76, 66, 90] (by decide))⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 28 2 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 15 6 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(inc h 43 6 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 68 [66, 100, 4] (by decide))⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 12 6 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 52 [60, 20, 116] (by decide)),(prev h 37 6 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(prev h 6 6 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 31 5 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(inc h 50 6 (by decide))⟩,(cycle h [2, 4, 18, 20] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0xc216410819)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x152874))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xf95eb25a)) (leaf 0x1ca33462885))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xd1d9c336)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x13b8c6)) (leaf 0x1e23b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0xb85692d0)) (leaf 0x13a2644a893)) (.fork (.fork (leaf 0xc214426811) (leaf 0x10f617268)) (leaf 0x1b235c64899))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x128820)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x143856)) (leaf 0x4007e8fa1e83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x16a2944a885)) (.fork (leaf 0x19222443885) (leaf 0x2bb))) (.fork (.fork (leaf 0xca12422805) (leaf 0x105603262)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0xdadae24a)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x13165b4b4)) (leaf 0x10f1f5)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0xc3d802fe)) (leaf 0x1422644a819)) (.fork (.fork (leaf 0xc216424819) (leaf 0x11be3026e)) (leaf 0x1d2394718a5))) (.fork (.fork (.fork (leaf 0x620b414811) (leaf 0xf05d93b0)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x15aeae55a)) (leaf 0x670ae13c24045086))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 20 7 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 9 5 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(prev h 2 3 (by decide))⟩,(up h 74 [73, 76, 78] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 27 2 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(inc h 24 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(inc h 12 2 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(prev h 36 7 (by decide))⟩,(bitC h 57 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(prev h 5 5 (by decide))⟩,(up h 76 [74, 80, 12] (by decide))⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(inc h 30 6 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 8] (by decide)),(prev h 18 3 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(prev h 48 6 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x14624c42883) (leaf 0x15687c))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xfddf425e)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xd65a5246)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x12ce52278)) (leaf 0x1fe3c47786f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x11d80a)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x114e22442)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0xea5cd252)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x101177) (leaf 0x1468dc)) (leaf 0x4e01c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0xb355f2bc)) (leaf 0x13a23445885)) (.fork (.fork (leaf 0xda1442684b) (leaf 0x10ae0e264)) (leaf 0x1ea3646a8d3))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0xdf5b724c)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x13866927e)) (leaf 0x10f1fb)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xcb58f240)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12163b272)) (leaf 0x1e23a4728c9))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xf4de23c2)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0x1fa1f43d83d) (leaf 0x168eca29a)) (leaf 0xd212414809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 22 2 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(inc h 10 7 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 35 5 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 28 6 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(inc h 16 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(bitC h 58 0 0 (by decide)),(pinD h 45 1 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(prev h 0 7 (by decide))⟩,(up h 70 [69, 66, 78] (by decide))⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(inc h 25 7 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(inc h 13 4 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 38 7 (by decide))⟩,(bitC h 60 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 7 6 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 32 3 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(prev h 19 5 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(up h 62 [61, 30, 126] (by decide)),(inc h 52 6 (by decide))⟩,(cycle h [4, 20, 36, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x420740c815)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xf85e925a)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xd0599244)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x126645274)) (leaf 0x1f63ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x11b886)) (leaf 0x1a62cc4b893)) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x10de14426)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xe2dbe24e)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x10116f) (leaf 0x1428d4)) (leaf 0x1fa3b46e87d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0xf21d434865)) (.fork (leaf 0x12e23c44887) (leaf 0x2b3))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x103e00260)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xd9dac248)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x1306594b0)) (leaf 0x1ea3946a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xc257d23c)) (leaf 0x13225c44819)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x119e2c26e)) (leaf 0x1ca38c51863))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x12b826)) (leaf 0x17e2ec5983b)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x156ea6290)) (leaf 0x7c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 20 5 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 9 2 (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 33 6 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 73 [75, 89, 105] (by decide))⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(prev h 26 6 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 14 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(bitC h 54 0 0 (by decide)),(pinD h 41 1 (by decide))⟩,(up h 126 [118, 110, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 23 7 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 11 7 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 36 5 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 5 2 (by decide))⟩,(up h 76 [75, 68, 12] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 30 2 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(inc h 47 5 (by decide))⟩,(filled h 59 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x16a2cc1a833)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x15587a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xfcdf225c)) (leaf 0x19231c43847))) (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0xd55a3246)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x13c8c8)) (leaf 0x1e23bc738cf)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xbc5712e0)) (leaf 0x13a25442815)) (.fork (.fork (leaf 0xb215429815) (leaf 0x113e2043e)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1298a2)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x14c69128a)) (leaf 0x2023fc7e8c1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0xb155b2b4)) (leaf 0x15623c4688b)) (.fork (.fork (leaf 0xb61342580b) (leaf 0x109e0c264)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x12689c)) (leaf 0x10d1ab)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x13f8ce)) (leaf 0x1fa3ec5d87b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xc958b240)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x11fe38270)) (leaf 0x1ee39c718a7))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xf3de03be)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0xfa1ec3a83d) (leaf 0x1656c3298)) (leaf 0x9a11406805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(cycle h [25, 26, 89, 90] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 21 7 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(inc h 10 5 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(prev h 3 4 (by decide))⟩,(up h 74 [78, 66, 10] (by decide))⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 28 4 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 44 5 (by decide))⟩,(up h 128 [127, 126, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(prev h 0 3 (by decide))⟩,(up h 69 [70, 71, 85] (by decide))⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(pinD h 13 1 (by decide))⟩,(bitC h 20 1 0 (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 7 2 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 31 7 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(prev h 19 3 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 62 [61, 58, 30] (by decide)),(inc h 51 6 (by decide))⟩,(cycle h [2, 6, 34, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0xc21741081d)) (.fork (leaf 0x1fe1fc3b85f) (leaf 0x153876))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xfadee25c)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0xd2d9e33a)) (leaf 0x17e27c4d88f)) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x128e4a492)) (leaf 0x1e23b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0xba56d2d8)) (leaf 0x16a25449885)) (.fork (.fork (leaf 0x102151) (leaf 0x11161b268)) (leaf 0x1f63746d8d3))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0xe5dc4386)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x146685286)) (leaf 0x1fe3ec6f8bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1fe3dc5f8b7)) (leaf 0x19226444885)) (.fork (.fork (leaf 0x18a15422805) (leaf 0x106e06262)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xdbdb035e)) (leaf 0x1131a7)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x13365f4bc)) (leaf 0x1fe3dc5b877)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0xc5d84306)) (leaf 0x3605c0a01322584a088)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x11de34270)) (leaf 0x1ea394718a5))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xf15db3b4)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xfe1ec2d83b) (leaf 0x15e6b5294)) (leaf 0x790ea1cc390610a2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩,⟨(up h 63 [59, 47, 127] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(inc h 21 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(prev h 9 7 (by decide))⟩,(up h 79 [77, 71, 95] (by decide))⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(prev h 34 4 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(prev h 2 7 (by decide))⟩,(up h 74 [73, 66, 90] (by decide))⟩,⟨⟨(bitC h 39 0 0 (by decide)),(inc h 27 6 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(prev h 15 3 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(inc h 42 7 (by decide))⟩,(up h 127 [125, 111, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,(up h 68 [66, 76, 100] (by decide))⟩,⟨⟨(up h 34 [42, 2, 98] (by decide)),(inc h 24 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(prev h 12 4 (by decide))⟩,(bitC h 18 1 3 (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 37 4 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(prev h 6 2 (by decide))⟩,(low h 76 [75, 74, 80, 68, 92, 108] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 31 3 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 18 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 61 [63, 45, 29] (by decide)),(inc h 49 6 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0xc21742884d)) (.fork (leaf 0x110a1f) (leaf 0x188f0a612))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xffdf825e)) (leaf 0x360680c918c31044048))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xd7da8248)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x12de54278)) (leaf 0x1e23bc688b1)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xbf57723a)) (leaf 0x1ae2644b817)) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x11662526c)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x12a8a4)) (leaf 0x1ee2dc59897)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x14785e)) (leaf 0x60040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0xb4561234)) (leaf 0x19a2b44e88d)) (.fork (.fork (leaf 0xa21342280d) (leaf 0x10be10266)) (leaf 0x1ea354698c5))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0xe05b924c)) (leaf 0x1e2304588af)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x13ae6e280)) (leaf 0x1fa3ec7a87d)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xccd92242)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x12363f272)) (leaf 0x1101e9))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xf5de43c6)) (leaf 0x1101bf)) (.fork (.fork (leaf 0x1fa1f43a83d) (leaf 0x16c6d129c)) (leaf 0xda1341680d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(conC h 7 (by decide)),(prev h 61 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 22 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 11 3 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 35 7 (by decide))⟩,(up h 120 [119, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 4 3 (by decide))⟩,(up h 75 [76, 107, 11] (by decide))⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 29 2 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(pinD h 46 0 (by decide))⟩,(filled h 31 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 1 2 (by decide))⟩,(up h 70 [78, 86, 102] (by decide))⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 26 2 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(inc h 13 6 (by decide))⟩,(up h 88 [87, 96, 120] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 39 5 (by decide))⟩,(up h 126 [125, 122, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 8 2 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 32 7 (by decide))⟩,(bitC h 51 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(prev h 19 7 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩,⟨⟨(up h 62 [58, 30, 126] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x3a06c0a813)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x150870))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xf7de825a)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x122814)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x125643274)) (leaf 0x1de3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0xb6d662ca)) (leaf 0x1a62cc4a893)) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x10d613424)) (leaf 0x1be35c698c7))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0xe1dbc24e)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1de1fc3782f) (leaf 0x13f6774ec)) (leaf 0x1fa3d47687d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1ce38c33863)) (.fork (leaf 0x3104a08c11021441004) (leaf 0x158900))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x102dfe260)) (leaf 0x19a32c4584b))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xd95ab248)) (leaf 0x1ca2d452885)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12fe584ae)) (leaf 0x1fa3d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x11e88c)) (leaf 0x1b22844c897)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x13783e)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xee5d5254)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x1546a1540)) (leaf 0x73))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(inc h 20 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 33 4 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(prev h 1 7 (by decide))⟩,(up h 73 [74, 89, 105] (by decide))⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(prev h 26 5 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(inc h 14 2 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 55 [63, 23, 119] (by decide)),(prev h 40 7 (by decide))⟩,(up h 126 [122, 118, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(pinD h 63 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 23 5 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(inc h 11 6 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 36 4 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 76 [75, 80, 108] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 17 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(prev h 46 7 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xfc5f125c)) (leaf 0x1ce32463887))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xd4da2246)) (leaf 0x1822844c891)) (.fork (.fork (leaf 0xc217c28821) (leaf 0x12a64d498)) (leaf 0x1e23bc7586f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0xbbd702de)) (leaf 0x16a2744a885)) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x11361f43c)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0xe7dc838e)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x14585a)) (leaf 0x4007f8fa1ec3b86f0be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0xb0559232)) (leaf 0x1922a444809)) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x10960b264)) (leaf 0x1e234464851))) (.fork (.fork (.fork (leaf 0x14e0bc14827) (leaf 0xdd5b3364)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x134e624c2)) (leaf 0x1fa3ec758bb)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x120810)) (leaf 0x13a26c4581b)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x11f637270)) (leaf 0x1de39c718a7))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xf35df258)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0x104a07) (leaf 0x14c868)) (leaf 0x3a05406805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 21 6 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 10 4 (by decide))⟩,(up h 80 [76, 72, 96] (by decide))⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(prev h 34 7 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(prev h 3 3 (by decide))⟩,(up h 74 [78, 66, 90] (by decide))⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(prev h 28 3 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(prev h 15 7 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 44 0 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 0 1 (by decide))⟩,(up h 68 [84, 100, 4] (by decide))⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 83] (by decide)),(prev h 12 7 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(prev h 37 7 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 77 [78, 69, 13] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 31 6 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 19 2 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(pinD h 51 0 (by decide))⟩,(cycle h [2, 6, 10, 14] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x7a0ec0e81b)) (.fork (leaf 0xfe1dc3785f) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x12e8ac)) (leaf 0x3883906a0cc18a30842044))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0xd259d338)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x128649490)) (leaf 0x1fa3c4768e5)))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0xb956b2d4)) (leaf 0x13a25449885)) (.fork (.fork (leaf 0xc214424811) (leaf 0x110619268)) (leaf 0x1be3746d8d3))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xe55c3250)) (leaf 0x3643c85d0b616628849032)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x145683286)) (leaf 0x4007e8fa1e83b06e0bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0x1e23a4588a9)) (.fork (leaf 0x19224444885) (leaf 0x2bf))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x105e04262)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0xdb5af35c)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x13e8cc)) (leaf 0x1fe3dc738b7)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0xc4581300)) (leaf 0x14226444819)) (.fork (.fork (leaf 0x1b21842c819) (leaf 0x138840)) (leaf 0x1da394718a5))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xf0dda3b2)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0x14a864)) (leaf 0x790da1ac35061092))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(prev h 9 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(prev h 34 3 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(prev h 2 5 (by decide))⟩,(up h 74 [73, 78, 66] (by decide))⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(inc h 27 4 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 15 2 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 42 5 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,⟨(up h 68 [66, 72, 100] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 24 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(prev h 12 3 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(prev h 5 6 (by decide))⟩,(up h 76 [80, 68, 12] (by decide))⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(prev h 18 4 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 49 0 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0xc216428849)) (.fork (leaf 0x14621441803) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xfedf625e)) (leaf 0x3a06c0c918c31044048))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x124898)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x12d653278)) (leaf 0x1e23bc768b1)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xbe57523a)) (leaf 0x1ae2644b887)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x115623444)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0xeb5cf252)) (leaf 0x17e2dc59897)) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0x15069928c)) (leaf 0x5b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x11a884)) (leaf 0x19a27446885)) (.fork (.fork (leaf 0xba1342580d) (leaf 0x133836)) (leaf 0x1ea3746a8d3))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xdfdb824c)) (leaf 0x1622bc5588f)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x1408d0)) (leaf 0x1fa3ec7a8ed)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x121812)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x12263d272)) (leaf 0x1e23a454869))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xf55e33c4)) (leaf 0x1fe3045f83f)) (.fork (.fork (leaf 0x1fa1f43a86d) (leaf 0x14e86c)) (leaf 0x7a0b40e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 22 4 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 35 6 (by decide))⟩,(up h 120 [119, 118, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 4 1 (by decide))⟩,(up h 75 [76, 67, 107] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(prev h 28 7 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(inc h 16 7 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(inc h 45 6 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 70 [66, 78, 102] (by decide))⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 13 5 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 126 [125, 122, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(inc h 32 5 (by decide))⟩,(up h 116 [120, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(prev h 19 6 (by decide))⟩,(up h 95 [96, 127, 31] (by decide))⟩,⟨⟨(up h 62 [58, 54, 126] (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x13a2540e815)) (.fork (leaf 0xfe1ec3b85f) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xf8dea25a)) (leaf 0x1ca32462885))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xd159b244)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x126e4648a)) (leaf 0x1fa3c4768eb)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0xb7d68236)) (leaf 0x1a62cc4d893)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x10e615428)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xe3dc024e)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x14267d284)) (leaf 0x3f47d0f41d83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x13a25446885)) (.fork (leaf 0x18e23c43883) (leaf 0x2b7))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x1318b2)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x12581a)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x130e5a4b2)) (leaf 0x3e83f07c0f51e43906a074)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b809) (leaf 0xc357f2fc)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x11ae2e26e)) (leaf 0x1ce38c51863))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xefdd8256)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x157ea8290)) (leaf 0x7f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 20 6 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 9 4 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 33 7 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 2 2 (by decide))⟩,(up h 73 [77, 89, 105] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 26 7 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 14 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(inc h 41 6 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(prev h 36 6 (by decide))⟩,(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 76] (by decide)),(prev h 5 4 (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 30 4 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 18 2 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(inc h 47 7 (by decide))⟩,(filled h 62 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0xfe1dc1f837)) (.fork (leaf 0x12622c42883) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x12f82e)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0xd5da4246)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x12c651278)) (leaf 0x1fe3c4778cf)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0xbd5732e4)) (leaf 0x13225c49887)) (.fork (.fork (leaf 0xea15429845) (leaf 0x114621440)) (leaf 0x1fa3746d89d))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0xe95cb252)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x14d69328a)) (leaf 0x2023f4788c1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0xb255d2b8)) (leaf 0x19626c4788b)) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x10a60d264)) (leaf 0x1b634c49853))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0xdedb624c)) (leaf 0x1622b45582d)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x13766727e)) (leaf 0x1fe3ec5d87b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xca58d240)) (leaf 0x17626c4981b)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x139842)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0xf45e13c0)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0xfa1ec3685d) (leaf 0x14d86a)) (leaf 0xb21240c809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 65 [66, 69, 73] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(inc h 10 6 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 35 4 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(prev h 3 6 (by decide))⟩,(up h 75 [76, 73, 67] (by decide))⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(prev h 28 5 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(inc h 16 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 44 7 (by decide))⟩,(up h 128 [126, 120, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(prev h 0 5 (by decide))⟩,(up h 69 [71, 77, 101] (by decide))⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(inc h 13 3 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 38 5 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 7 4 (by decide))⟩,(up h 77 [73, 93, 13] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(prev h 19 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 62 [61, 54, 46] (by decide)),(pinD h 52 0 (by decide))⟩,(cycle h [4, 12, 36, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x1c628c31823)) (.fork (leaf 0x1fe1fc3785f) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xfb5ef25c)) (leaf 0x19e32463847))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x123896)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0x12964b494)) (leaf 0x1fa3c4768ad)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x11c888)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0x106151) (leaf 0x13583a)) (leaf 0x1be36c698cb))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xe6dc6250)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x1448d8)) (leaf 0x4007f8fa1dc3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1fa3b46e8cd)) (leaf 0x1922a444885)) (.fork (.fork (leaf 0x105145) (leaf 0x132834)) (leaf 0x1de33c6388f))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0xdc5b1360)) (leaf 0x1d22a444829)) (.fork (.fork (leaf 0xd219424829) (leaf 0x133e604be)) (leaf 0x1fe3f47d8db)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0xc6d8630a)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x11e635270)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xf1ddc3b6)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x14b866)) (leaf 0x10a20c02803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(inc h 21 4 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(prev h 34 5 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(bitC h 39 0 2 (by decide)),(pinD h 28 0 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 15 5 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,(up h 68 [66, 84, 100] (by decide))⟩,⟨⟨(bitC h 33 0 2 (by decide)),(pinD h 25 0 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(prev h 12 5 (by decide))⟩,(up h 84 [68, 116, 20] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(prev h 37 5 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(prev h 6 4 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 31 4 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 18 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 50 0 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1aa34c2a853)) (.fork (leaf 0x3105209411822042804) (leaf 0x1578fe))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x130830)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xd85a9248)) (leaf 0x16a2a452825)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x13d84a)) (leaf 0x1e23b4688b1)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0xc057923a)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x11762726c)) (leaf 0x3b83f0700dd1b43504e05c))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xecdd2254)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x15369f28e)) (leaf 0xc3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0xb4d622c2)) (leaf 0x11718d)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x10c611420)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xe0dba24c)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x13be70280)) (leaf 0x1fa3ec7687d)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xcdd94242)) (leaf 0x1ba2844e895)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x13a8c4)) (leaf 0x1f63b4758e3))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x12d8aa)) (leaf 0x1822fc588a1)) (.fork (.fork (leaf 0x1fa1f43683d) (leaf 0x14f86e)) (leaf 0x13e23c0f80f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 11 4 (by decide))⟩,(up h 82 [84, 90, 18] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 120 [118, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(inc h 4 5 (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 29 4 (by decide))⟩,(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 17 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 46 5 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(prev h 1 3 (by decide))⟩,(bitC h 5 1 5 (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 26 3 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 13 7 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 39 7 (by decide))⟩,(up h 126 [125, 118, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 8 4 (by decide))⟩,(up h 78 [80, 74, 110] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩,⟨⟨(up h 62 [54, 30, 126] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x23c2705ce071c162382708ce031c21381e7018e07119d380e7018e051175380e7018e0d1bfe2294453889d113e223c43d88750fca21da708ce111c0e382c7078e0118e6259c634894712ca25444a788cf11c223c44808917126224444898907121223fc47788df119a2314463810109f61eca634ce0f1c0638147038e0b18e6380468f8c691c122454452892f11762524467892b11c2244447889009c1f383c70089029c1f383c63988f29c1f382c70788e29c17381c70588d29c0f381c70288bc9c0f380c70388aa9c07383470188909c1b22246e9888a9c13382449b4e119c2238046398e0f1c163814703894b129a24dc68f892f18d2245448188f311c6234c45e88a91c1322743f8889e98d324dc483880d1211347e49b891d1022247a708ce111c16383c7008c731c0a380c4998935123a247c68f88bd11a6238c4798903122a245c483890111e2238446788bb18d2224445280cb113931a64448c691115347e7038e03115222ac44f88911a3e222a708ce111c0231cc7078e0b1c0a381c7018dff1232246c483890311e6238c46888d3118a22f445488ab113a224c006887510f5382e7028e0b117d38164598dd5116938467008e111209380647b8ddf11f138466398e1111e931ce4738dd711d138467078e1111c9383e7078e0b11aa235c46288bf116631cc45a4e119c22383c46c4e119c2238044614e119c2238144584e119c22382444d4e119c2238344434e1198ae31544394e0f9c02382c4604e019c0a38044574e059c12381444c4e099c1a38244424e0d98aa314c4384e0b9c02381c4564e019c0a380444b4e059c1238144414e0998a631444374e079c02380c44a4e019c0a38044404e0598a2313c4364e039c0237fc43f4e01989e31344354dff989a312c4344dfb9bf630426fecc0f1bf71f1c6064def9bde2bea6fccdef15f137de6f78af69beb37bc57a4df39bde2bca6f8caf11bdf1ef45774ded801221240054deb8012211c0054de9801221140054de7800a210c0034de5800a21040034de3800a20fc0034de18012207c0054ddf800a20240034ddd8002200c0014ddb800220040014dd980021ffc0014dd780021ff40014dd580021fd40014dd380021fb40014dd18f921efc3ed4dcf8f8e1ef43ec4dcd8f7e1f243eb4dcb8f7a1f1c3ea4dc98e1a002a6e3c70b00153716384800a9b871c1c0054dc18e0a002a6dfc703001536f6380800a9b771bfc0054db98dfa002a6dbc6ed001536d6375800a9b671ba40054db18dce002a6d7c6e5001536b6371800a9b571b840054da98dba002a6d3c6db0015369636c800a9b471b5c0054da18daa002a6cfc6d30015367600586d10011366e00586cf0011366600586cd0011365e00586cb0011365600586c90011364e00586c70011364635380069b1f1a940034d8d8d46001a6c5c6a1000d362634f80069b0f1a740034d858d36001a6c1c699000d360634b80069aff1a440034d7d8d1e001a6bdc68d000d35e634580069aef1a240034d758d0e001a6b9c685000d35c634180069adf1a040034d6d8cfe001a6b5c67b000d35a633c80069acf19dc0034d658cea001a6b1c673000d358633880069abf001c33780049abb001c33680049ab7001c33580049ab3001c33480049aaf197c0014d558cba000a6a9c579000535462bb80029a9f14dc0054d4d8a6a002a6a5c53300153526298800a9a8f14bc0054d458a5a002a6a1c52b0015350628d80029a7f14640014d3d8922001a69dc48f000d34e624680069a6f122c0034d358912001a699c487000d34c624280069a5f120c0034d2d8902000a695c46f000534a623680029a4f11ac0014d2588d2000a691c44f0005348622680029a3f112c0014d1d86e2002268dc36f001134661b680089a2f0dac0044d1586d20022689c367001134461b280089a1f0d4c0044d0d86a20022685c34f001134261a680089a0f0d2c0044d0586920022681c345001134061a1800899ff0d040044cfd867e002267dc009067a002a67cc0090676002a67bc0090672002a67ac009066e002a679c2e7000933c6172800499df0b8c0024ced85c20012675c2df000933a616e800499cf0b6c0024ce5857e0012671c2bd0009338615d800499bf0ae40024cdd856e001266dc2b500093366158800499af0abc0024cd5855a0012669c2ab0009334600282a9000d333e00282a7000d333600282a5000d332e00282a3000d332600282a1000d331e1468000998b0a2c0004cc385120002660c287000132fe0e68000997b072c0004cbb8392000265cc13b001132de09c8008996b04dc0044cb3826a0022658c133001132be0988008995b04bc0044cab823e0002654c11d0001329e08d8000994b04640004ca3822e0002650c08f0009327e0468004993b022c0024c9b8112001264cc0870009325e0428004992b020c0024c9381020012648c07f0009323e03d8000991b01e40004c8b800201dc0014c89800201d40014c87800201cc0014c85800201c40014c83800201bc0014c81800201b40014c7f800201ac0014c7d800201a40014c7b809e000263cc04d000131de025800098eb01240004c73808e0002638c045000131be021800098db01040004c6b80520002634c0270001319e012800098cb008c0004c6380420002630c01f0001317e00e800098bb006c0004c5b8032) (q (ReplayFast.packedGroup 6 0x202c0864f9b8f62112442684409f3300cc04980de9eef3ddc3ad87b69f2f1edc0f382149f2b1c4c6e84f9384fe1f0a7c8ccb1032e38dc3dc4f8f8a2a1eca7c6c5210f66017417f81089f171f2c06180b71b960e3c16783c09f13024c7c3c0a71b953e167c183dd0f9d3e0e3b1876f0f9a0f543dc4f7d9efa1f327c0c38f07753dfe3e6875d1efb1c3c3ca4f7b85021f0a7bcc7cf0bd21db43d14f77875a1f2a7bac1130f65335666a8ceb1926372a7b9c7b71ed6164c0f387b89ee33d2479d8e8c9edf19943e14f6d81ba1f840704f6b84261eda7b4c5f10bd21edc3dc81e704253d9e1e0884b07793d9671d87b89ec70ef43e54f618f6e325464882129ebf08b43dc4ec59d8a1f327aec57d0afe16143da814903753d6e1c987ca9eb31f0c140883b05093d5e3d98513109e14427aac1bb038a32c468a8dce9ea704243d94f51814202446e54f4f8a72163c2d94f4d8f9e1d842f487ab0f453d2e3d9851310aa14527a4c7290e4a37427a3c391072616a27a2c2110f6d3d0e26e84e30fa53a9e2a48ea69e831ec423b8f3f8c1210fa79ec409107a101a79dc72d0e4e3742782c7cd05da0f2c7828f399052101a79bc7b7049a3c9a79ac14d0a7e1ed2799c1471e593cc62c387b89e5f06143da4f2d829205343d88f2b894e16a2742c7b71d0a170a794c4a70a7a16c2793c20f0f6d3c8e3d887eb1e453c9620587cc9e47004c3d84f1b9e362e5a78ccf1917c53c8678d8b989e3f3c6c5cd4f1d9e322f9278dcb931bca2e5278ccbdf1bd62f8278bcefb1b9a162c2d84f158f9a0bb42038cef065d3c4e18682ed065d3b867708baa9e233b845d64f0f9dc22eba786cbbb063a2ef2785c5e50bd217ac3db87cf0746083a784ced10afe38ca783c2f705653c163e682ed0796102a781c7b31df6373426f850e9e0337a41a34eff8afe1f1277ec5dd0f713bee24c84ad1b993be610b87b69def1af435d87cd060e1f0a77acde3071e0aca779c1870f693bc627580fb0f713bbe20187cc9ddb0f342024eeb859a0b146e54ee985960b0c6e54ee7880e1f32772c54f02ea1eda771c19f06f206f2770cba71bce2ea276fc57f0f893a2e2b28e8a9a23344468c81c29dbb344c68d81c29a2f108c68b84269db7075c11981fa9db30d8c37b87b49daf05340fb85a89dab1ab43598dcc9da71ed40a0815d1c653b460ea85810f693b3e3d087ce9d9b161c2d74ecb9c42128c24f8ec982123b1e02e87b09d8b0e3c2014eb999223ae466a83289d7737a438c8eba9b171f3c3ce8d8b0f453b0e6858dce9d8311dc3284ebf8d861e8275ec03508c21ec275dc6130dbd3ae6195832919c6339c6e54eb78f6a0d8475ac03b03053ace197883b06553ac639487c49d5f1edc2e185bd0b163ab66bc8dcc9d571edc2c485530b853aa6710814d03ea16a2742ce851d4f15346e84ea5897a1702751c4470f613a8601980a501b53a7e1c8839b1d3b1e543e64e9b8e661f1274cc15903753a5e1e7876f0f9d3a560e18e93832e067c6e74db98f9e1f343ae87ab0f4636e43ca4e918f721da427985dc9d1f01943e14e8d88521f3a745c567033637446f58dce9d130b241608dca9d0f109c3e74e858f6e15242c485c29d07312462c4e259c4a2dca740ce2516e139fe7128b6e9cfb38945b64c6998d228f273dcc69147539e66348a389cef31a451b4e7598d228d2739cc691465384670889c89c27384c4da4e719c2626ca737ce13136139b670989ae9cd7384c4d64dd99bb2263a734cdd91319399e6ec898a9ccb37644c44e639bb2261a707ce0f12f93986707897a9c17382c4af4e5f9c162572703ce071251397670389269c47388c4864e5b9c46242a700ce0111f9396670088fa98e731cc4764e5798e623aa701ce0311b9387670e88ca9cab38744644e059c0a22e2729ce05116d3836706888e9ca338344464dff9bfe21f2727cdff10f5393662588669c971f243b84e498f921d3a723c7c90b2d39163e383e09c871f1c1d84e418f7a097271fc7b1001e1f740084e3d802e1ec271dc5871c6e38e61d187b69c6f161c2c98e35842a1eda719c18d0f6938c6330872f0e8138be22d87b09c5b0ca466d832c9c571efc3d887c304b2185a714c54b0aa23742713c7610f2138965b48ddd16d531a65178ddb1461383e70589631c1e31a270fc0c5018e1edc6e584bf1bc63732705ce071c16387a707ce0b1c1e24c2703ce231c0e243a705ce071c16244a711c9071212388605187b3095602a43d84e1f925a250c4a28d1f124d381e7038e0111fd381e7038c7311dd381e7018e0711bd380e70e8e031199387646288c71c2f019c3d9847900c61ec2708ce131c2226da709c9a91bc226aa708ce111c1e382c4d289931c36384c4a3892f1262247448880c9120d384e6ec8e111c06381c6398e0b1c02269470d89a7131e38644bd89611c26233446f8e1711de23fc4894e1b932a264c40a89369c3326544c98969103a25aa70bce031c0e31cc7008995132625844b1894f12a2250c4968e13119a237c47788ff121e241c48480fd09ea1eca709c951129e26544c988c5118e03fc27b87b29c23376470889909bb3260c6ec89849c2338447058e0f12fe26044b4896b1c2624444988c6912c238564a7881912a131a663489469c2725ac4b48907101e2422707ce0b1c1e245a705ce0b1c022402705ce0b18e6) (ReplayFast.packedGroup 6 0x99413587d09c0b1ec40bc817d002d38760a181e303f5386607a8dca9c13382449f4e119c22384e7098e191c0e388c7008c731c0638747028e0d114622746ec89a113263974066891c9c3338647058dd91342386c49f4e199bb2268c73489a11c3225da704ce091a3e39744a04e099c1238344518e051c3a380c6398e011c46347c4914e0d9c1a37fc726886510c6393c43a87df10ed37666ec8e0f1cbe25444a78e6112d220644b5505b9da228fa82cc7bb15923eec56350579712378c5c55055a0aa1ecc5d98301176141565d98ef71761414e5eb8de917b141465f487c51db22f9a827cbef1bda2fc2825d04b0f72413c3e68c2d1d2e30aa827cc2b185a412c826c76b0f71412e6168f851855407e609901f0f9a1d2460a4fc1983630747e090499eee1f3a7e0cfc10f95411e17f83011fb138b63d9810d0212201c194832d1c5a334c6788dcaa08b05bc0b287d0a0872bf43058afea0832c44589862b0c3e1f4a81fc0bb017e1f4281ec153037940ee04980a71f993f260198fc8a0733efc7975037892a16b281ac5c10f6d40ce3dc84ef0b223bf2818cdcb19c20f1a7ebc7b90bca3f5a817c0331eda338c7c3502d8f8611dc3048656a057379c6e6502987463fea724c58d03ce1eda7e0cc1b074a3072813c7b3046a3fbc0864d27987e31026b3cdbd1b86371c3e28f6f0e823b646b38d270f6608fc3e68e9d0e92409a796c0ed01ea3a22813c7cb05aa0eea693cd671b861f146de8f6f0e82371c6f687bb10ae3b642c285ff1a4e1f3474e87cb05aa1d241dd4d27846e1ee43da8ed90f96408416a8ffb1a4e0eec1d183a51eb60e343db8f331b9e161c0c581611f853f5e2c38efc9fbb14943dd501f98263d6c60a501ba0361ed26e4c7cd0d6e3f626b3cd670f66370c6de87c51ede1d0442b87b51db237246e38ded0f9604b416a901f1fba3b4481087bb0bfe349c7fd83a3074a0eec74f8fd7065e103c20c90270f6e1ed47ad838f071a3cb47e68dcf03163f040b08fe18b0e3f0a7ebc83b1dee3f5c7f08fd8a04f1f343a48e9ca0431f2c16a83bc9acf370c6de87c51ede37246e38d67203e3f7481087c11fde3b440df90230f960b543e28f6f0e823b648134d819b023732810cdc91b8636f43e28f6f0e8204a480f88570f6a3b446b38ed9106e0a4481081490f623f7c1808e49204d349e1cf8d26a04f0eec3e550258f960e9c1df4e498e923b5c7548e48a04336f47ee8dc703864084811c74907ee3a72810c3bb0f95406611787b89fff027c7ff501f8afa1eea6ccc15f02b61f42807d00f0f95359e6e48dbd0f8a3dbc3e68fdd1b8615bc7688d6705fe04a43a088570f6a3b646e38d991b2a1eec2ff87cb203e336470b80651fde3f9c3e186f90cae1bec6b2843b0d821afc6c38d811dfa3ec41e684071d3e406266cc1c51ea6051c79a8e210b61359e283901d1fce0dfc0df501f8f960b543e687cb1b8636f43e28f6f1da215bc7ee82ff0e82215c3da8ed91b92371c6f6832f203e1f047f781bf038a3d4c1bd8f35027e38846e78f47080e0f142078d2787523fd280fc7cd05fe1f2c1978cc31b8636f43e28f6f1da215bc7ee874110ae1ed476c8d511b9237b46ce8d9505220a5c3e1901f0c623fbc32b81bf038a3d4c693837b1e6a04fc6b38e211b9e1d447a38439080e0f142b5840f07523de42b4501f8f861f3417f8fdd0f6a36f46e18dc91b8e36646ca86f90df610ec36087531ace071470b8fe70cae359435f8d811f62407c2c38cd89acf1f2c3e68f3502921ec47ef8d671ea606e42018f471c933b2c7ff4d678f961f347108ea91e8e359c7244cd98f6e1f343da8ded03860dec7df818aa03f1ee43e087cd05fe1ed41e6832f080a101c189831b203e1edc2c6822f045209240778fc50fa2336466b802f1ea6098c0dc8c6b0311407e3dc824503ce08ba80ec5070a0a3f5a80dcfbf031540667ad90178b5a16bc71088531d9140560b081731b9d3dbe14a8f6ea0270dec6e75011828e070a6e9cdd30fa5403e1c883baa01b198c3a0500b838a1fec0e150099396153c4e64fd19fa2070a7f7c0651fdd401e3f3810ca00b1f0c32a885d0ca5400e17782f91b9540061698fff8076036a7fec43f0f613fee3e78f771fe93b6676c87ca9ff3381470e4ff78f960b541e04fe58f6601747f24ff58f461f3a7f9c2d106513fc657e861515fd3fbe3e18e1700ba195c7f6c6090f613f7e7ef8fd69fd702640588fcc9fd312c425c8dcc9fcf385c0328fd69fcb02b47a94fe38f4a1f3a768ced10f753f8670b81bf038a0dfc0a487b11fbf1f0c42886589fbb159c0d087b89fb71f3c3cf885b0f493f663c887cc9faf19543e14fb18f3e1f3a7ddcfbb1f613f561cd83911fa71e4c3e64fd18fd206fa7e7c5e90be21ee40eb87b69f9b0c341898dca9f97170c3db4f2b8a7a3caa7e4cf87018603727e3c12705fe043a7e2c0eb01e2372a7e1c7b70bca170a7e0c7b90456327c1174fbf82d605746e74fbd880a1f327c3cf6d01b620147c34fbb848e17ac3dc4fb98f8636046c486589f6f1eec29086029f6b148417f8f529f6709343dd8fb18be61eda7d7c06502113eb630d86231e853eae34986951b993ea63d7871f0f193e9e07c8ef11b953e962fb85f10f6e05740f28ef89f47058c0b487d09f4317a43014f9f8f6e3dac10a80bf02c61f427cec7b30216))) (q (q (ReplayFast.packedGroup 6 0x2bb46f750c995d637ba6fccae91bf142a65738df89bef2b946fb50d195c637da6facae11be937ce56f8df4a0b341646f94df195b637ca72bce571be1416672b8adca17b2adc85e50cf956a42f285fcab3217d42ee55890bea1832abc86050b9955a4302869caab21a5435655490d2a14f429c86a50cd954a435272bce572199429e72b8aa6a1872a3c8614f1b951a430a862ca8b21893c8654490c4a18f2a1c8634f1f950a431a86cca8321b1436e54090d89dc33b8486d50d794fa436a72bce5721ad3b8653f8e579cae2982788ca651caf395c5284f0f9cae2952634ca2b18d141565168c689cf728a473d50b3944e39ea73cca251cf142c65118e789cef288473b4e75943e39da78ccf191ce9416e50d8e749caf395c82d4f19943a395e72b8a009e3b281472bce5713cd41464f58e579cae273a856c9d31caf395c4de4e6d9cae2702738c99f1ce139be4ce8e6ea09f413c7364e6b933239b272bce571cd5413e72b899a9cd325e473450ab92ee39a2733c9751ccd39964b98e66a03f407c7324e6392de399272bce571cc5407e4b88e579cae254a704ce5712ad381e7038e089cbb39747044e579cae24e2851c93d1caf395c4904ff99cae2492706ce0d1ff13a0e6228e829f83311c7414e5190c63942850c8651ca137ee6fd90a09bfb37f47e04dfb9bf6428a6fecdfd203d42be85790aaa0a7414c82750afa15e42b2829d05320a142be8578f1ca0a7414c78c50af97aa42ba829cbd320a542d685a90b0a16f42dc8595057a0ae415285ad0b51e1d42de85b8f10a0af415c77050b5a16a2e9285bd0b71745415e82b8ba0a16b42d478f50b7a16e3c8282bd0571e3542d65c390b4a16f2e1485b50579706415a6f8cad91be142f685e90a6a17f42fc85c50c1a18242ea869d0d3219d435686a9058a19b433455190d0a1af29ec86b4c6998d242a273dce7b219139e673c90ca9cef39dc86e4e759cea437a82dd05b143239ca735c9971cd5398e4b68e629c07380c7114e579cae396a701ce031c01395e72b8e589c07380c6394e579cae236c72a88a11ca539467288e4d10f13e167c2904ca2d73d6c3e6516998863114741507180ca41c2848c54521213e362948f8c9f6b14a47da4fc79f8e1eca84ed09d0f69421624f9084a12b1c7c84a507988ca41e28b3cfa10f753da67dd8f689e0f378c7834e319c621f128b2ce1708f9458e71387cc9eef0eec3e54f839f063dda7b3cf670f953c8e7918e3c9a2f345c3e751619bce0ba28afcded06e5457611887b8a2b708ac3dc51599bc204f28abc2270f71455610687b6a2a7108c3e751518bc21ee28a7c6030f7545363a087c4a297176c3dc514987761f2a8a3c79d0f9d451628987b2a28700543d8514180221ec289fc18b0f6944f60c187b4a27716f43db51398bbe1ee289bc5c50f6d44d62e187b6a26716fc3db51318a1e1eca897c78d0f99390e84c8e42a25b3754238512b9bce1aa270fc0b91c3d44a66f586eea24f18dc3e05125884a1f3a891c2290f71448621587cea23f195c3e1511d8c7a1f0288dcde90dbd44663c787cc9baf375c03e5117878a1f2a88ac3bf0f95444e1e187caa22310243e6510f8ac21ed2886c5110f65442e28687b2a21311243d85107888a1ec2882c10d0f65440e08787b2a20304443d950ff85061f0a87ecde3056543ee08587b2a1f3003c3d850f78c761f0287ac6350f8143ce31c87c0a1e318cc3e04d4b9b86352a745c1a51d1543be0ee85950f6d33fe0df81bb033e065c67f8dcea1db02e404a80e0a1d71cac3e950e98ca21f0a74bcf851d2e1ee2873c0b70186372a872cde30cf9438e39787310fa541261d1907c9a9736c46a55099a1324122833c50d1f1e35846c390669bb7376c0e750e18b0e3dca706ce0d1145416e82d8a40a1bf416c52150dda0b6291286dca91152943665488a96a1af2a4454950d595722af2869cab9157d434655c8abaa0b3416456650cfa0b22b3a866d0591595415e82b8b8ca0ab41545da5053a0a62f6a828d05117d5413e8278bf2a03f407c60b4fc19f82307a825d04b185d432e82d8a46a193416c52450c795222a62862ca911535430e5488a9ca1832ae456050bf95722b0a85ecab9158942ee82c8ad0a173416456950b7a0ae2e3a85ad057172142ce82a8bb6a16341545dc50afa0a62f72856d05117d942ae8278bf4a153416c52550a7a0b22b52852d04b1861384e70989c6a147407c60c50a19f823082708ce1113c1427e7fa831d0f4d42761ab816b0315426e6728cdd01c142661d287caa12f0e0c1c28dcea12b1c8438e8e8f0375424e02e8f54a123183c38d86dea11f00ec01e8632a11b01941bf81baa1131ed40669088a1173f14116508983fa0632843c57d0f89421671084a701b600cc3d850838a7a14ec3d8805d1d31420629e87b0a0ff1f3c6b68d710f4141f61e087caa0f7151c29c8dd09db33b643e2507988be119c3d89077813a036a83acc770fa141ce2d78d330b5141c670b906d1f1e1abc833506f8d5e3fa2832c6b720c941b670b80650a1941ae6e885890f6d41a60558dcaa0cf34ec6e650658e3a1e5a6a5cd4b1ba1418e38e87c2a0c31d142d4505f89d23bf282ec7cf079a1ee281bc58b206d3dde7bb84110f4939866998efc9c1f02646e54e4f8b0e16c270ec0951c3937fe26f84e91b99386e22187b09bb3) (ReplayFast.packedGroup 6 0x12c425c91a71eb635ac88b8dcd21323afa8d3d1a7202e16ec84f51958f6a053406a91951c653f2e1e585210a52424c3e587b5029a1ecc17f85711da242343e18fcb0f8246c43048e03015e1ec27e5c7b50a421ecc17f85291f9546c63d9809719261ec48828e8f8c123a3a8d3c729234d46be3dc91ad9d1644e2717ccef1b9546662578dcca3570c6418f87d09ec32d043228b3ea34b2c8c58f9173234946867e6832ea1271ed40a685210f660bfc29385290a3e3a5c849857507021f2c3e291a105ae135419783291ede3d843e787ad0bfe3b4439e873703763b747fa91ab0eae36cc3db90f306c2464a7b0ccef070238840a687b305fe3a5c1e68fcb1ec20c4c8c687c10f7215d46d18ed10e7a15ec8cc81bb21e63a2c70b91ab0c4e18748a58ea31a521f4a8d0c7c50f96424c1c085750f6a053429087b31d2e46843e787ad0bfe1cfc76887371c5e06ec76e8ff506c246ac3ab91930f6d325684e8e94a3430e042ba814d0a421ecc17f85291f961f048d08e2f8f823b4439e81bb21e2017471751979d1633627b0c3cd0f720f241e587b305fe41747d987b71f7e0e8c71d8f611d12465c1974fcb879a1ee471082d106c23f2c2c38c94a357017403287c30f621c4483d51a989e6452a8d3c7b30e4a3d2483d8d470f6202b480b51a5966e2ccc5a68b491ce645de86f8b7d16f645dc72a8bcd1c0146868d087b2992b1f2c3db83cb07920e8c7df8f63192a3a227e5c32f201e103c7e585aca0bb17942f8905ca327464c3da51a3831e373a8d0cf6f0cc63a3c7164c95992a32447a2519f87920f448cec7cf0bd21ee27b2c573037533662c39138a333070c0e385411d8d464e7df913ea1271ed40a685711da23b7429087b3211a17fc30082ff0a523a5c3e287cb2126131c16b832f0652330c6778f6f232638cc6479199213a44fc8c78dcf1db20a646f0914d053a460466c8f650f9e39147a481970a8e3b1c0e24f65879a104c7b24cd99bc233bc0a685711da23b743d982ff1d2e465c3e78e451e92065c2a38ec719b1465e3e587b305fe0e8c7f5919720f9466e874911f1ac2360c6e64fcb9eb6445a8ccc7b70f9614a429087b305fe0b5c1948f6f098e3b4484685ff0c021ed474b913f231e0d5c3e091990b0e162c3dc8fab079a3a547dc83e91d9e464684c907ca33340d484c919920f9464e3e5814d1dba3efc80a87b7226e44ec6a3858721321ee48c9835720fa0fa474a50938f8a14843d987b5029a15c4768908d0f8617fc3008529212638cc01e9190a1271f2c3d987b5029a15c4768908d0f863b7417f8fbf202a424c8ca84c50f6e3b443da814d1d2e44f47e58d470b0e16ec3dc83cd0f9e3fd439d87391e9243c42a380370f613f2e7e59099222646660fc91979eb6405a8cac14d1dba3efc80a913b213240828c9c3cd0f9e053476e8fbf0f6e0bfc74b9117065e0ca41f48cc3038606ec74a8c6f1976017402c816f0fa21ec418f85471e923f6a849ced906c20d5c3e090930cc61ec422d90f0a3233b4489f918f1db21f0433190f0a31f3b443da8f090fe644fa8c6c097015e372a8c5c3ab20f9380e7e6904f9d120cba736cb2d168d41465968b429be32c0c58a4e579cae2c6a6facb03163543368668df4a14f429c6f850d7a19a37c286cca6321b13c4678890d6a15b298c86b4f199e32294a82dd05b14a53c764f48a029e1f27a45045059937e2742735c9bf13ad407e80f8e6a9cc7398c73550cba196395e72b9059214f429c770cee11e233c447878f199e323c748569050a02f405c3d950ada15a39b480f904ea1231bcc8484fc78a423f1a80fce09203d3ea67d487cc9c1b383470151799c1a45e2703ce0d1c0d45ee706917aa19738348654e579c1a395a82cce0d20b1429e70690a69dc338347704f119c1a3c42787ce0d1e1d3c667068f189e3b383478e50519c1a4142856ce0d215939b67068e6ca09f3834827501f9c1a407a7fcce0d1ff1428e70690a29c133834704517d9c1a45f272ece0d1cb946262fe8618a30f1cd42ad51858eea1dca8c1c3b504bd46061f383e4a2ff0f8c1d94e0b87c60e2a703ce071c1545ee7038958a2fb381c8be4e5d9cba45ea8bcce5d22f13fe67fc8954a147428c4aa4e039c0625528becff912b545ee851895aa2f3380c4ad4e099c063822852d0a51875394e8528c389cb3396461c4dfb980a37ea857d0af17f938067008bfca16b42d47294e5b9cb6394a8bbd0b5178945d672d8bc49c4b2d4c7124e2396a6388a8b9cb511c4545c65938b3aa2df2c9459d516d964e2cf26f7cdef161d42f66f78b0ca193432458650c3a18642f2867d0c3219d3c6e78d90cea09b29745394e4d94ba29d2634ca1318d142ae50a8c68a0ab285482a4e119c2227ea734ce1113f1397e72f8e689c17382c8554ff99ff224ea701ce031275428e70190a298e730f46204e5190ea3942850c8752141414e8298bfaa16f42dc6394e53a16e2f1a72ad0b71781415e82b8bbe98e7415c5e14e039c06248a703ce031c0d3fe67018ff8a14b30a48524e59984e4292825cc25209537ee6058dfa9bfb30246fe50af97a242ba700cbcf215d42d65c090b49cb72dfc85a4e2596ce3892711cb651c493a065b18e809ce72d847404e7f96be39fa86fcb5d1cfd39f65ad8e7ca1bb2d6473e50cba1962c5a72bce571609432e72b8b009bdf)) (q (ReplayFast.packedGroup 6 0x3a32742c5871d0947763dc81e523b9497e77d8f171ac616a274dcc011d362ffa92eceb901b9482e17a920aa49b1adc92687c2a4b7067c80c5259962620d4588525795fa096457f525590760cba778d17b12a2253c2768ef0a4a72544275894ea4a327fc74589fca49f0e846e54ee3837a3b8c0cb8dcea49b0a44925d2090651492648e80c5123d3bc649b91791de22472923cb4110722cfa8ffd13b1a6e47fa778c93722f245ec48f894f1de2387a922c7cf1ba23d243ab8ff4a487067402a81bea483428421a8e50a47f2bf43088afea47b1f146e88f490de2453291dc6f30c1e446a713ce270f9948e65a08b3f04e2099c3e8523786ae373a90ec03b243948d67d88dad1d9d48ce07a8f50a4630eac7b54e29939a38a44e5522fa4363f14882522d9bca3f12912ce1724124892906d20d0f9948ae86a8b7b1be6437c5838b4b24532c645974e1f897a387a913d0a1086e3942912c50b1ea534166828d191b9d488e7a98819022948867ba87f92205487e7e291229f5f3ebc3e1521d85b2036a90dc2f3060a372a90cc2d50651485e3319206a42b2d041378b3ea427439c0705211923a12f448f520f8f6e439c7b583af1b9548162769204a41b1d847e9520b85d6372a904cef70d721ecc903c2fd0f8545de6fa8b35169e39cc6f88b31169645da902cfa709c2480e6f28dcca403114c3e951ff897e3732848cde9212147f601d8eeb01b547ee02a805b0fa147e60638dcaa3ef3e9c7af502b897e40ac6e54f938aae3e4a8fac02d01ba47ce6328e329f6b1ec43048fb51e8147ae8f587cca3e33b6489f51ef968209b459f51ed9c2e01948984cc1892e12a46e64ead939a40544e54d8d9b1a3ab263ccbbb177a0c4418a8dcaa34300ec8d0913c9f27154c6e84f7b9ef63e4c63c8cc10fa147ae3b08fd29bb302fc05d8dd921cd47a6600909717fd479e1bc8dcea3cb129c3d851e38f621ecc6e68dff092e3e3a8f0c0e10fde038a8efc4ed09c23732764c49b1d9147760cb90189a6f44ec69b9134a3b737ec72c51d995fa093c57f51d793fe06844fe51d58ece1c5474e4f979c6e3e5c3dc4ecb9d96127c3d951d38bd23f3c3dc82471c6947463e78fb322a540e63f181512071473e6488ce51b9547363d98dff1f1d472e24e87b0a393127c2518ec70f65471e44e803d113d47165268e49149d3ee65a08b3f1f7219043e951c398023cec5ff51c1939a05b44e551bf828e05340a485a909461ec28decb771ede2dd28ddc95101e6253a7dccb410c8e2cfa7c6cf6b1a1a3be2818cf491ff546d621790e2a34f351c6a29138a32b351c6a191349f6b35247514ead9a6a3ab2803cfbf1e4d44263d88e1b10a244227b2ce171ec9424e3e0845b0c1243c26b5c5210f660bfc2948d6b07d21f2c84987b1200e01746798fb519264634744832f19c241f2716c57f0f69424e3e28d6b0f960fa484985210f66128c7169195234e3ddc1b091b50f8138b625187c51c5a3dbc6b583810f960fa484985210f660bfc2948e971f6a44146498cf31d120cbc8d391b90b6218042ff90311db20d8483e9099081e3b3c1bf8f8d0f82116c3e186091c3643c47dc8d3d1f5540c67448f76a34f15fc3da4e2d8f96424c29087b305fe14a41948e2d00ba1ec425191949f1b33cc17f8e97012e02bc7c68e030bfe3b3a8c0cf49229935ae29087b30f8a35ac3d8805d1eb935ae29087b305fe1f2c84985290f8a15f47658f471dde15fc3da85850bfe180474b8d6b0e8e46541978f7706c241f43e09099081e116c76787cf1d7e1b1436191052302469a8cac5210f660bfc29482d10f82116c75f8fb5220a33cc6498e889ad71ecc76585a90b66051c41581bb03f635ac04c80b10f820b448ca836119de40c28dcc0b120fa33846e551b7977646a45de51b588b63afe70b806500ba3afa8d9c7c31e7f3cfc3d851b1828e06ea6b5ce1708b6128c3d98d6b00ca3afe7fe86090f8535ae3d98ecb1fca16a279fc45b1e7d46a636291a8a2ab339477c51a186be0d646e74e4598021ccc5ff5181a20a088c0de8821037d3bd67f987c09f1b372c7448315065d424e29090930f6614f43d8809d1f19424e3da90930f960d741c682d51eed460e2ff8ffaa34f40cc6e65195865e20dc1964fc78cc61f0a803c5210f660bfc29490071f8d424e3e2857d0f8a1f2c29087b305fe14a484991031ea631b467987b5029a3a5c7c6806500b21ec43e185390a8e46547b78ed11dba469c8c187b71f7e464c7198ed906c200f43e0860921e20b5c1978cc31c820a6477a829d230239148d08413081e45528c1cf6f05fe33cc82787b51d2e41747eb8f2d01da0cbc66190451c66390477a8e031b961f3c18a87ad1e923ec2720c7c30f6218541308e410532460c14f51a799e63a5c1e6822301d61f3c0e18e890f5a3d241f48381229a17fc76c8ffb222d465629087b305fe14a416a8328a09f329c073904ea2ab03b47eb9154a08b36648228dcea2ab327c64b91549f97189c30e87d299b31ee474b905d19b146a63618dcca1271ed40a685210f660bfc2948e97212636a42b885ff1da242343e191a91f961f028d4c7b30c1218143d887e7220a07146798223231a1ee48198de51d1646a46e64fcb8f6a05342b88ed11dba17fc290852921261f2c3e28fcb0f9e1eb46d487b305fe3a5c1688361065e464c3db900f232a) (ReplayFast.packedGroup 6 0x3b6488b53459d2e3ce29a1c5e91f654d0611b87b910463cd43da81490f62129c79985b11eb6161c82487b6a67f3af401d933d9e821f02824c7cb05aa4122887d10f0f9a4cf43e287b50afe1eea99ec7c30d6e05243e287b126771c74996c6631d81443e3e687c5221e1ebc3dd510f8f9a1f0c3e087cb0f8a1c7416886b7225e1d2488787b50afe1eea887c7cb06c24522915c3a325a14bee8bd8e651cde4ad43db8a7924923c7c70690b91cc6434473592fb1612281c58e8e751666295c5a78a671ce6436c91590b4a6731f0c99c87c4a66b1edc2f293349adf43cc6b790f09d0b3a143db52d18e9241f283cc7b520f241f4968910ea6731eec99c86b70e3a1ebc99787b502921ec4995932d047e08d47ec87b90b9e453a99cc8231e6a1f3411f82370f724cbc3da81490f62129c3dd933910b2453a99ccf4b0b8e16c299bc7b1094e117c7a05121a24a20bc89053358b0e4be2999c3d91b9d4cc61b082d122914cbe2bf87baa65b129c23b8516a657129c994c4772215410e92b90430f854c9e290849f22154c968b791a49d6b1ed40a38eb4a6473d5468081baa64347ec0e0531f8e920fb498ecf851d394c6e3dd85e5229d3ece3e78fb31d0d4c663dd85f1229d4c5e03081c099bf036c66f80e2a62b0b3c1cc90fca00f401c3db5313a58a0ca2983d3070f654c4659492591be144de3db8f93226d398618b87d098eb411c1908f851d0d449e893885d21e938fe3d88e3f21f245040188c750fa149fe64f927e9a5f34bc730530f81da3862839c5a920e612946e6530d9d0242d45bd930ba1be39fc9238b449fcb1ecc11c8fe4a6130e8c1e351378f6e17947f491369c231f343558e10a60f440440b8f52a60b0c5418891a91bbe372a981c7b90ec244e2980c7cb05aa4522760c7c30c123b0297fd21718d14bf664b8dcaa3eb47d43da4db39b5e36cc7fa52fb93da27bc4f191c120b1350e6d38d431ba14be689a8d7f226d342e6868d0b1d193bae8738eeb01b94bde75e80dc99bb452466e9112a5eb1d2488952f392a2253c9298fa70f714bc65e592efa0a6300a976c91d0172247a6eecddd0fa54b5673792b49dd32a8410d8a9ea5cb09643d852e193fe158c4fe50b596fa42d472a92e0a5d34ba458952e7a5ce4b9477492d4a5d7497406d52e98c522c42973c2eb061a0cb2972cdcb1dd24b8e17a8328a3b33efc0ec8e34a4af495c8ec87b0a5c32f3470052df939a3e4c4e55077806641da96ec3fb0e923f4a8e2ca4d149e47142c987b8a5b72c4c3128b10a5b31edc2c391369f8f0dfc7e387c4a5af01743d8853d1d7d4b2e9658f74a5ab0c4c19552d38f72161c74852d19d4e38e2967c2fb06fe4a3a966c2fd1ea54b2e17c8fc4a5934a941c8912ea58f1f3c3af8fe8a58b3dbc3e252c38f9e17c43db52c18f724afe2f285e9257b1edc95dc3a30f9d404e1bb9012a57312743d94d35a21634d47c74ec399623b0a783c39d1e0d4ade7d9914e9ce31f341e483751e4931a633383289e731f3479c8f24a1971f341e483771e4945de3e685e520ba1ee411b8ee6a52b15f43e252af838a4abc0dd4ef1861a0cba91fd23f1de14a4e949929522ed46969499295234942de94a90b6a38f471c91f90ca9dc3471c91f8ee09cd339a463450ab9cd242aa82ace6920a9383691f8e0ca2f348fc8bc4ff9a47e3fe2851d23f2145382691f8e089cbb48fc72e4e6ba38e39aa80fd23f203d381e7038e70a2f748fc8bd4e5ba52a396a72bd1c7247e395a85ad295216942be94990aea0b3471c82c4e01a5263802829d29320a545d694a91749cab4a5472a5057a52a415a788d1c7247e3c42853d23f238e429a78cd23f238e3c6295ad1c713854ace8e389c49c27384c4ef52b185fa418c95552af9a2a32dc6e752ad99c633bc7a852ab86020bfc89752078cce198c90383289a6b34d46c38dcca5530e6c84c8ff69e53161c79452a78e3e49f40dd52a587361f2a75ecebd007a1ed2752cea50f6d48ce3d991052466488a951c2911ede43c2947d28f0f994a86321863f0fa53b0e68c8ec2a53f129c29e85b2a53b385c23d81baa347064c8d1529b8f8238f48a0803d0c1643c294cc13f0296373a94bc60521c9397e86e8e7d20a3491c8284cad995a373a70ac6af1c231da47ec50ef83c243bc3dc4e699c2639a44f289e31c22272c41289cc9c0f48fc703896b12d2385472f524796aa491c5ab5295973a0b5c5cf52938f8a2fe493e8bf69c27384c8e3c9b91e6a26ea91fc89f247e1f048e387b508ce227291fc89f007e2272708c9dd1c21397e8bd8e5ea3b3476491f87c0a52335a46b28ffca51f0e44777528da27e1fcc7195251a3ae49443dc4f7b817e02ec8738cd71ef54a0e0ed9282a5171f3474b9110a5132bf412a8afea117422c3dc52879baa1f42636cf5318da440a942c2d922914a0e05b8f6aa5033f148ad50a1a14210c4728517d8f86372c90d826921fd397672e8d1f22f949fe64b8f6a9a63441c6988ffca4fb0e0439087cca4f70a4417e8328a4f3452c69d9138a4ef44242198dcca4eb1f2c84d82c71ec549ce0a39094a4e33e4c89a526fa11a1f0a936c3a71c6949ae2c885aca46f0d7491b526986f2067c0df526786fa3d528f3c35d06ae479c93152659a723a8a931c35d06ae3a526e9c19702860712695cb41247234ac6e952619ac635cc6ff5097a12e)))) (q (q (ReplayFast.packedGroup 6 0x4dac3e783a11b96026c0fd92af1942060471e536b8f5a459c76893698f724d9e74981c4a6cb1f143e187cd0476051c1ae8d2d0b4e16949528f391dde0ddc9b287cf0f5a453c82e87b71f7e4cfc78453659e721f341d183cd0f6e1ee442c931a9a43457468d8f5ea66b4064679915c9f5b40946e74e1d965649645944dd38e6e3c567a68d771f61324664887b8a2c70bcc1829078a3633b442be857f0f6a01948d84d2d8f761f1469691630f663c543e187cb254a3b442be857f0f6a08e4032835706ba051c957809f03f534b69528f150f86458c3d987c5222634b4768857d0afe1ed40328147037644fc1be8d0d1ea934b611c87b2a2c7458c11991631e2a1f0c9528d2d0ff60de43e287cb1da21eec2be857f1ba61ed491b93009a5b34b43dd857d0f8934b68b187cb254a3b443dd93011a5a1ed42bf87c49a5b051c93151638f76458c3da857f0f89458e9528f150f86458c3e5904f1da21eec2909301252a426c3a287471db23fdc68382d5255217fc28e8d2d0f72169c2d285a106c23a841ae81470f821f142bd8e1d0376070c70b8e8b1f3645449818d291bfe1f3c7d690490f6e4cd481a8d2124c212fc3e992f7258f198487a4e1d828e0d7484d82d50f721fec1bc92af038a48dc0fd8e8b1c3a02ac98187cf25ce3f3492a509ba1361f328d7d1af0f99426e1bf91af85f63bba8b1d1630f89417e3dc876920bd458e8b1823b0f9a1d1c8d751638f761ee43e585a1254a17fc30092a9209208ec3e787cd0ec23d3477e873709f2458a8d7c1f10f72413c3e585a10f6e1eec29085ff25520b5411d903501c21f3425e84bf1bfe37343b48efc9e2b1eec78a81f1209e1f2c2d385a504721ecc29082d501b64cfc3da857f0f8941e67e28dcb0f7203b4648c7610bd23bf29b1c7cb0582462a78ad2a50b4a169c78a93630f96413c3dd8c9120f20b547508eff0f6941e63dd85210f6641e48d787b50afe1f128d7c1531da21f2c0fd9149252a0d5c1ae805d255d41e616a87caa6af0e843e753638f764a943e58ed126c617fc30093570f820b448a483610f6a15fc3e253578f960b5495285a11e2a1d1c2d285a70e8a1f2c8278c910f624d5c7a087b30c123ff470b8f751ea64c0476c922520fa341c83c87230eee06ec67f81bf02aa46ba83cd07d21321f2c823907921360eac1d087b7258e40d283cd04705f20bfc3e58fc520061ee464f8e270ece07ec3e7814720f14d5e22d846326ad4d8e94a87ba99231f2c16a87cb229241f404f87b31a0e1eec8278521014a1ec40fa87c5252a3b4423b86b70e3a15fc3da8eb706ba4cfc3e08f0901ba198c3048f551d7209f487453618f7237848f3533d861e0c2c3e84d8b9e92362a9aec7b508b611743e0934f86c244f278ac5a70b4a4a9478a8eef0f9a0bfc3d9911119d21f2c82787bb269e3fdc98082d526ba4cf49b087c4a67b0d84750933ca6bb3af497b935d1922036a78ad2a5209e169c2d28f15269e1eea78ac7cd0f963fdc98082d51e2a33f468382d506ee1f146e78e1d26ba4d841b08ea10f821ec47a087b3013e0bfc75f8f52a6c31ed49afc57f0f754d7675e92f701b63394834535ba1360b1c83e50538076414c3e053599b1a3b3a9abc2d501b53ee67dc87b6a33b0f2c1e9919ca6ab34246598dcea0a73af40198fed1ff93ee625f9034a69f1f3429087b305fe08f46b58ee6a6a300cc7adcfed211d4d4e1bf87c299bf038c66f92fca4fb49f43e251b9813246e2709ce1313ed4ace70989f49c0f381c95951bd923a247c9248e1f0f6d4d360f381d70b55482690483090f99413e09387b30a4a1eea917d22f0f6539066478e40a3a717c48e95039a0721ed28d0d1a10f69328e651904ea31f15fc8c75067a0ce1eca99fc033267d4cae99587b2a64f4c9c3d94e159c2a1f3298ac0ab26294a3694687b4a44348843d94f659e6a3d92913d2270f614ad672490189cdf0bb47de8cef065d3f763a69148a67337b46e84e69874e373a9a0c71d225d443e8878823095a3cd42d487470f9a08dc2d887b90b0e1eec11f87b70b1e1f2c3a5874d0f861acc16a904920fa1f3c84c85e926821ed40a487b10f8a11dc3d68f49226217547fa5341a6921f12887c8231e6a1f0c88784990b62164469d87b9046e08d43e686b7226211dc3d881490f6a4d243e2510fa21e08dc3dc87bb26821f3c8db8a9f1046471452f81b7142e06a44fe8e69209a4ce47ee89931c0e4acc709823f12d2494c8bd8e651cde4ad44ed89f7141e42cc52d8a6f219e148449b851d0a462f2456b81b11e6a2d543e1934d0f6a27940a48f3313e21ec450584a71fe242c42d890c914b2161c53587b714f2431478f9249238242ec85c8e0d13aa42a48688e6313da2c2c5849059140e2c8c78e8e7522da416c52b90ad14ce435c86d90d51be62c1c58f8df516722cd47118b4f1ce61f148de87ad0af64d4c9888bc9237a2df45aa8b4b21be2dec72a8bcd1f8231cc3e78e450f6a1f0c3d884a7267e3d6c603935101ba37ec3e5934f06c21f047a084531f722d1486e8b7920ae2f2c8298c031bfa4294611904aa69f4d3c7975311965e2cc49888b2aa6a72d546fa8b35169e39cc3e19293216a2c4c5888b7b21be2d247b08fb90c5a37329a8c2d50f954d3e10283c6a69b4d243e2534b85da0bdc87353498afe1eea9a0d10f0f764d042bf87c4a68f) (q (ReplayFast.packedGroup 6 0x37ba988d04326214b5694492d4a64b4e8499250b5a74242d2949d04327424a4a8e3d1c52512410c8e3501fa512407a731d2891cc542f682190bc9be3410c6f84e5ba742396a72bd1c52512395a6fad0431be945d69d091749e234a248e28f10a14f471494490a6a193410c8644f19a512471478c505ba38a416a82ad055238a4132726d1c520aa39329ebd1c514ad4f568218b06a7a74e845bc4e139c26283a703ce0713b54f467098a10a79f471452c53cda38a296a9e5d04316114f268218b0aa78f4e845bd53c5a7422df287dce0713b147268e488590f754db66009188a22f45ac1c885aea393472488b53af980e482288bce21093e445c17f81251ea5445e88b849f1c424ebc77b81251ea54ace5a792b2a4534b6c9144cb9997238d29d7c7cd1f0a1c747ec51bb92a246ec9d75189980e37ea901c38d06b6094c1bd81571e01445e8e4911705fe127c71081251ea5445e3dd87cd0e3a049488b8ef71d95445e3e687af09461ec424f84a5092a38847ec912f22d6167c02e87cb222e413c2608f531eea0bbc17c92030f9e46243dc907921320e8c9b651898f9e03ac8c451178f961ebc997914f0f6a3b442be8f5d0292071468a9117103643ec9e287b90ec24afc743832520f94f163e580f101d6065c74492372291445e3e58f531eea0bbc17c92030f9e445c3dc92bf20f331d483e51178f96065c91b9116a4071d7c9019078a5974b2c7a953c3829244f29c5ce9322b541a604a9068a34b4e845918b1f16722d347398e25216a46945bd8e1d27154f060a38e94a77f0e8c71a4ee18afe1ed27cac71b1f2945568aa8e34a14341547038e1320864a248e28a0f2166296c537917b1cca4b544ed89f1141642c452c8a6b218a42ec8548b0b13aa27b45038e7514ae299c86390b921a22c2492c904d219e42f48b887b11c1a398c82c8f1d20b6436486a8df3160e2c7c5998b4f1c4a4c345978b191bea410486b90a11dc13fc658c92b3965e4c369d0930ca15701940df5257a58a3bdc1944e5f9cda397a986cb4b261938667048e0d1ca225444a792f3193a38643d950559c26415492b87b921564b8450b52579c26475c82a4e139c0e384c4ec92570f6e4acc8e089e2a4af381c70989d92566402680489e4a087410c3e092571fe21f0a82aca0f20a94ef63078ffca77744f47699236a7730b5c83e4fa19f421eea776ceed0f994ede14782930fa13a6679a931700c2209c74c4e079c0e4a264ca904f13253fc67f892890f614ed624f85a8a7671f343b38fd89feb37146e08ff49b0335dc6c053378f6214f499b53b18f72161c6ff8efca75f13cc3dc4e9189461ec4252849f092a388402e8ecb1d223dd288bc0eb1f8a3a241d09116a75b475c503525996462cdc59c8b2924b22c729d5ca6b1e3d4bc672a9057179a4bc28c4c0f11f9a372c1d08e869c5745a46fe904b186d459632791651c56462423f4e9181da3a449019002a3b7301c8ed53a986fa3a4a9d3cfbf06f2070468d8d191d1948ee3a285472475383e0588e0e9a3b18248cd53a5a74a1f3284bd0970f9d43fe87f8d1d03814b9630892e4a74b3b741bb9110a7471f3435a8743225d4e865bb92c516e947661ae87b723b248da9cfd0991ec54e763108dd0a73749f43bf928aa6a711dc9a95399a1323b648894ec98f66388476453978f6e439c8035395a25e36ec7e953938f76453c98d85eb1c694e463e68fd310be3a728ead1d50f993d5668481bb19fa3d529c7d237071a3c029c6c66318d20bec3e1538b9632437c59a8b48a7133b648a453878f761eac8b351cf81b6473c06e516b8e9245aa9c2c3910f954e0e1bb83d11f79370e6e18dbf22714e063dc920522454dfe75e803326de1ec42a08f40a6fb1edc77c882f1e894de6092937901c14dee3dc85e50b0e3f5c6e39150a6f31ecc17f910325fa0cba9bbd27d0e3a3ef297eccf119c64bf277ac1af22454d3e3da8037269d3dbe7b786631de94dd616a9076a6e700cc06d5365a6ca40529b8c7cd07960bb4773536f894e00cc3d852fba09e453a95cce1700ca4ae48854def94f2381c4ec8e1313e228448598a5b14de3c8485d90ab209a3c6c8548def161645ec73292d513aa27b450690b114b229ac78f90b921a22c24591916d1c1a398c82c8f0f1cea295c53390db21aa37cc5838b1f1672388c97d536da57e40d2984c2d5261146b62e787b89d8f0b2c87e5135865a0ca41658fcc99431f2c1b08f62a5831f3438f8e9ca4131f3c6398e4523b54b3e96787cc9e8f16a47a387490f993bde77b92090f6538be6708e2ea6cb37b47c9536b9c2e4daa952c2d5254949c693887b6a54b1ed469685a1254a452483e8ed906ba0d841ab90990f8a1f0494a814726ca1d143d78ed12582328470b81bb038a4a9c7498d150f7248dc95f8e8b1bc24544981913909ba138c2c1857b0f9e1d9c1d18dd10f6e44d42aa8db10fa619848a64ca19a5a1ebc96087b51da21d140a385a70b424a946508ec7038a4abc74981fb0f724afc8d68d2d0b4e1de404f910a9d8f3b1c3fd87c2994306ec6508ec70ef241b43e152c184664b048a74ca19d2a070c3dc92bf23593b1e38e86630d6e41b48858ec11d8d4d963da9295254a41f49b29148a6d73bdc083910aa6cb1f3411d81470f8a0d5c1ae8d2d0b4e4a9484d87c326ca3bdc17f82f705da442c9958e170f62) (ReplayFast.packedGroup 6 0x42a49e44d1f9e92427a978c06503760df49574d49965e3522920d2410f6140e690a91a4a7773b4c9dd92372071397e0a7934ea1c7348c871526d8f6e3efc9368dcea6174c2c72f92f09ff33fe468f90a2a16b2c7485a5231818648c2665cccb007647840488eea9c4b3bdc8974e239c4638949238b4ca7e31f0c5ab93f0a3fb033c77c5229a36e48a2665ccc9199602848fe5211a422373448e84bf123d43766fa9311166a2d2c5a2930b21ba4bc69e393d325e144062f887b7074e05ac8e95199896e466266bd1e91bc2470a6f9d0ad1be6435c66b5103a2061fdc88053fd9d26373c1ec9018a7f7339c6789102a5074a0c3db53f9939a4d944e553f796822cfc90a827104ce4112732ce6525a94fd675e90f4a7e7447442690f4a7e347bc8d253efa1de3f3c98153ed9b1e373283cd07920b14fae5038e7514cd4fa602e8f5ca7cf17c43e75229a61a48a46e6502b923a247c063902aa7cb017477953e387a2496a779c7b5029200cc9e18f551c654f0e3da803327854a2602e92889e5f1ed479788211de54f861be83791f7d4f7e8bc8e6525aa27544f68a071e1e27fc82c85d91cc625447065273847249ca9eec35706ba4a649b353db9db245329ecc62121e9461639c8f4c9af735ec3d34e4b8bf2392c8c285faa3c3478405b91fca09b1eec2f8914e9bdf3c9c4168f44a0871ed401681691e5d3b2e13d90fca16b2ccc7398b4921be42d27c0c7591b9945063e591411f023f1268ec7c3093634728a0c2c7059e3f12815c91d123e4844976902aa0eb076c9be4cb985de3bc271fd045227d4a8e86b8e912159318e9298e0c9eb74dcc7ad80daa1bf437c9e351c99cc6416263ac7cb18ea47243dd8fbb09a6453a63ac7c510b21eea95ad2b50f713df63b38f7ca60f1d7c7e9527f99e249fc6e553afa75e1f128e4d1c9260e128c76887bb18ea15fc3e24c758f861ec43da8c75047e05248464c758f8a15f43dd4e8996ae1f0c67d921523d23a22983ced10f9a4c1c63a84d3270d43fe1bc837d23254d1e4ff819b13f931d63dd87c50afe31d425187b10f6a05243dd87cd1c42127c8e493070f8a1ebc3e787c305fa017c9a38ed906ae0d7487f92c5051e318c98d812509a2133c88092a31946096487c8e3f02fa468c6ed81c1070e49f48a64c63851e0a4c3d8805f0f6a052463187cf05fa1edc1d18cb90382468c83a910102420c9c3e88d170332373a83acca320e932e63db87b102920de413c8dcf1f7e32e48a050ff89461ec48e487c300be1ed40a482fd0f761ebc87f8ecb09a64c6a87fc7c306f243fa765c7b707461ed41ae87b1200e033c9dd53478f761f3498387c50f5e134c3dd914f257e408263ac7bb0afa1f12983c7b909461ec48e487c300be388424f82fd024a4c1a8e4d1c90f89449e05a80e49f83436c7e05169986e45a289bcd0d2225335e9ea8b1f19394a061cf83a11d264a02744d1a51bf532766fa8b35262235265a78e2526194a6e6588cb320314db68228ddaa5b343749e94db5a06a36d496c4e87a172434686893ca9fe31f0459490411fe14ace4a8930f129d3fc65998ff09cc30c6c7305293a52637d470e8b352565318e3da8c630f6139d673a93d6a76743446f993cb2765465e3dc85e5232d41e67068e62a3ab1f343d5876127213ece6788cf31f654bd61d18f62994703a46514fc1a1aa38f66f993d498c700ac7198c631c794ece9ea91a4a37746ec4a7512da1aa434c54f90ad23ae3a4678e905a9e5b4d9489951c58f6e1d7c8e251c9a39208fc7964e118f960b446504f2d824a1eec2be91c90472128c3d8805d142e129424a87cd0e3a1eec3d78f2d0f7238446e68a9f1d2244b424f896b1c423b442bf87b502924ecc88084d30f962b5c3e687bb0f5e4c6c53c8a5f0afe27943da87b7238243ec4f893d121664f345378f21217642a49e490551e3643247e08fa11a4e453c2f385830af63b4438e8e111e1a30cc3d892bf269e1f04594866325b63eac8b78b21166e4bd4897939123aa41e47c285cf0b9a2f24743895113fe0c348bd8a0b1cca42c496a93cf13aa29ac4f68f1f140e42e473a90d127ae4f2c5338b1d21b62ccc86a8b4f1be638949ea8b19165e4c343e08663184639649b68de52536352464e803d1d12372c87c8cd720f94bd695f92f525a23b64164929b193a3a247e68cf3268541e69c885c90b5d4ece3da84a5092a1f3438e87bb0f5e3cb43dc8e111b9a3a4489684a30f623bdc9588e27276645ac2cf874520f244dc3db8e330bca4c6c7f48037007a40d426887c1213235ec8938c75268d3cb611a91c8a0f31f2c1d190789d231f343dd87af0f9e3a443dc91670bd213442678f2c9d2308d48e4512d8f9a1eec3d78fbb09a6453a6a4cd9f0f82449c6b786210c36188c326864b1ba21f4c6a28d4909e244b26cfcd9f1b5235ba9b6c73926d93cb6252849523921f3438e87af046a1ee47088dcd1bca128c3d8805d093e38843e787cb1c4e1d8477b8e9d220245ac2cf8c911e5a4c3c87e825104b61f043318d6f21ee1ce46ba8d7b228d47166e68fe9238947268e487bb1d220bfc42c87bb1f764bec7654e91a3921eec7dd84a30f62127c71087cd0f5e4bec2be805d1d963dd47ae9289256208748b5859f0e8a1ee474891511d1633f498052899da215fc0e281490f6947163ac9034a7434e848e292892086))) (q (q (ReplayFast.packedGroup 6 0x337c3e587c126fa3b8459489370f5e37949378ed90dea1bc494b82d51dee333404e87b1013e297c05080911c4245247b1931f21324acc2d485ad1d5241ec2c3858d0f72422c0788fbb1da232e46dc8ff5211a40b481352b39ec6426477b89e5199a4acc8bd9055142e1edc53c924923824bd470c90fb0f9e399c82c89d514de27b47908a0d218642c45358f1f217e42f4194832f198633c4188830f27921ee455091d72172281c6fc8e7522e2299c86d90d51bee4fc47ce8e1700ca014c02c87c31f463cbc01690530fa23cd40e8913ea7e31f2c7b1909925ea1f3c8a4931f1dee0cbc18893c918f2308c7688cdd18662b5c71e93f0a52f02743d88ee1013e1ebc16a8797225e38848a483f70b523aa483d8dc51fde3b440dd526f8f960b546f28cdf0f824df404e87b12476027c71087af0b5216b46a38cb90f9e3d248a653f197921adc9f893ae99bb1ee48a48f6307ee0e341d38e95243e3cd49a64de5a6fa3d446f28ef719ba3b648c24cdd9bca3bdc3e5937d19be1f0404e87b124760284048809f1c421ebc2d485ad1a8e380c8c087ce9bcb1f2c9be8f5119be1f0477087af0f2e379476c8cdd282646126f2d12f1ea2379404e87b10142027c7108ed124de1edc2d68ea90b1642343e18fdf252e4fb2937c2c70756439c7b180dd26a205fc9374cdf8f821f2c66f94210f964df416a87c10122028404e87b119be1c743e180650e1e3b8491d87af273a45ac3a3877727124b448a493f32132341c1ae9151239e423c91781031972502c3e78ecf27923eec9c587b8a45f33346f38f9d245e48cc6798cf10f724d0c77e508f86220cba9baced1212a49a494c53f3a7e61f029cecea91da24252819c58f0b613bf63dc8efd2066163c9ce8dcc99bf1c7417e87c29eb70b1c06183ab01ba3d8c8a8c18102fe42529bec7c126fa15fc3da537d8f964df48a880650f86198c16a93891eb545469be916b22a2337c76887cb022a3d4c16a920726ea4c0482880e101b64e243d8835706ba05fc652908f27aa07149728c7723463b1c9db92fd06694df68a88cdf0f961ebc9be8e1700ca01743e187b10cc6182491d93d505aa3fbc88180e101b60cbc7ad8c971d7a4fec76c86f126020e641c78e9d1b8a41ec6e891071a9e16ba9bed15119be3b443e587af022a3d4c16a920726ea414407080db0f62329401c93d51e664f163e582d503760714846837906fa31dc897924b051e4edc822818f246e4cbc89f51518f9645448b5935b05aa485c07093891eb61f0c90d8c97278945463d792b099bf3b443e5927d212a1c7438b87c300ca42ac9e28ceb1ea60b5406d817f260245ac7994ceb829633ac1828cdf02fe05dc93a921b1f8a4c3c64b8c9f0f723c2c74591512296161c3b0937ca8530b54980818101b54df69be87cea84b4214a1285aaa84f163c3dc908b256a0e547495425872e0e64a04921ea6874afc9a14d318f861f0416b937301b61ec475e93d50c123d4c8798e171fde34c4a06cdaf2819508e1cc92fca8430b54634541f9c921ee2a0ecef7020a44bc1fe81baa83717243dc54198b9216b2a0bcec924d53ebe38e90951e663ebaa0ac5870b59504e77b83f9225d504696680651e6606eaa07c7c3202e3d4c2c58e1700ba3fb48cd540d9b8241ea71fce3f0f69502e83e8e2f065d50261c887cd0ec23a7a7aac17b1ea9501e6869322a80b3b748c9538f85fa1f0c3d7871d208d4b568a48d0720f94f3e9868dfaa30b1f2c1608f6319c20cba998d3310f954e669cc9184a43f1ee41d383ab1d26487a9e6d3c90f9d4f2e2838ec0a44701749114e83a57e1f2a9d7d3af1d0548269048e829a4f349c7414c7398e63a0a9e4c7610bd23b3a9e3c5e522c54f1617e806502294f563e186b71d8142ce65c8e029a6334c48cd4e57a38e395c5988b4b1cd939fe50593d099b7275470353fba7f64bf466d8dca9cdb39b473f4df586ee0f44206535ba6b61f2a80fd01f254637d28fcc91d123e4bb48fc4e7b9dba344474650758f6e02dc83a53119bea4c429e9c4f3220932b670f80e0a323464481a5281a5021ee273ec8332245414601680da9cff39fc7008bcd216e4b648288e7c9a431ee41d583a71f8a3484656915ca15f45ac76c911299b7336c0704e5b9cb642ba700ce5b1c0145d68ba8e009cfb39f49e953d1a7a239ea709ce13216541669e890b29c0f381c4f94e6b9c0e27c287dd0fb13e1398e7318e6aa03f407c82c50cda19a4f52740ce81278939fe73f93c69bf337e49e44df79bee4f2a73dce7b279942ce85993cc9cf339e49e750b1a1624f3a733ce6725a93a2667a8e88a6f34de43d953fda7fa1ee267bccf7271d39be73787cc9c834b147204fc9a09e3f228b1d1630f754f5e76893d6a59b4b343d94e5f9cbe1ed2944c57d25114bd697a87caa77345ac9dc4ec989323b229c1d3830f994c4e8279312a8074a943e5535d88b24d72811d27d20453b5e8b58ed6a8034b1414c4def9bde1eda881d1030f6548ee38b923aa24344843e75389a2d64e2297dcfbb25f54d063e686b726814ffe4ff81a513f9491e2bf87b50afa3b4401e935d227a3c243d8805d1ea93bae6618fa2a3c32eec9828bbca2c714848a75259966e496459553d78ade06940e14e779cee4f5a910c0652442458c7a952cd80ca4b3286ed0dd1bfa412a851cdc90f8539ce73993c4a153) (ReplayFast.packedGroup 6 0x3b448a692b3283a4ee485987c30c124d5c8e7917d0b6214e47a49368a2fb16247a4936999721f3a9abc35d06ae3b643e08ebd02fe43cc9ab85b11d7e161c9b453579b5e0d7483d940d1bda36fc7f793dd232e0712859c7cb1bca1f0416b92ff242e02743d88ee10f5e027c04880a124763d6c66e83571db23b448a692b3283a4ee42bf8e2100ca3cc490c8f55246e42cc6f08f511e924d5a798cf35253216c49348f30a1671f2c6f282d70f824bfc90b809d0f6248ec7708cdd0f5e3d6c76c8ed1229a027c04880a1283a4ee4032909902fe48649ee93610f71507671087cb1d5216a42d6941d1a8e3d2485987cea5671ebc6f282d70f824bfc66e8ed91eb61f2c90b809d0f623b848a6857f1da20d7491d80a11c421edc9598f5122fa379c3a393b9245642643e78f491bc214e491b90ab0f8649dc01e92f7040a080c0ff8e3326c2348293bc7c10f6218246b79276a15701941bc926921561ee474592bf0b1e4c0a959c7b706ba0d5c04e87b10f820eac06180dd25663a3c9f3517d8f6e1ebc6f282d70f824bfc66e8ed91eb61f2c90b809d0f623b848a6835d2476028404f8e211ea245f483e83a30f9e3d246f08539246e16ac2c787b9269a0f7c90f517d9bca0b5c3e092ff242e3d443db87af19ba3b647ad87cb013a1ec4770914d0afe3b441ae83572476028404f8e21263e504c1db917d0f864f5430493e701ba02fc05d8f9d00a601641978cb919da0c2c3e78fa30fa21ccc71991a3253206e48af4f9d8f960d5c16b8f9d1eaa3f1479a92990f7216ac6f69150a7cf3b6404e87b11c421f0475e92b31dc743cc7f7940d1d7d45f63e5835d06ae027c71082d700ca4acc7aa8f35253216ac6f692690f7245462c78dd11b5a4d827aacf551c654ace065817d02fe4abc7a24cdd9eb61f2c3e08de505ae4bfc90b809d0f623b8404f8e210f5e45248b5931f28263ebc66e8ed71e8e16b42c68587230a1ee404e87b101420b5c7a88fc51da2448c71391f5032206741978039267933763e58de505ae1f0497f92171c42027c04e87b11dc245247d7916b1ec63d6c52f80a101222ca449b87af0f6e0eac66e92b31ea13ebe29e8f4699bb4bd43e787af22924c7c8b58e210f2e44bc3b08ed119b93d6e7ad87cb0f82379416b92ff242e02743d88ee11f5e454406e835d06ae1c743e180650e1e49f4050809f1c421ebc8be9099239e082c77187470eee4f9c2c584bd0b6244cc79a907b0aae3c229f3cde71b9a32e49f3907ea4eb36c483d4ee39c423aa4771517da0fa4b4476b8ee38b5a3b8c7984f5b9bca0b5c3e092ff242e3b843e58faf22a2037405080910f6e3d6c05f80bb0f960d7438e87c306ae019493e8ed1212a42ac94c91a303464edc8be4faf8f82379416b92ff242e3b8471091491dae3b4484a53758e3a1f0c0328f4d26ea1ee290bc7c11bca0b5c3d787cb242e3b6437a86f30de21ed482893731f5e038406d9389229249d43d880392826509c3db8ca527aa3d4c8818fef065e4bf41cc838f202e3a742c48dc51ba132967688ca4a84f0b5c3da8f6321321ebc8a49413263e4dcc3d8927501c24bd410283a7040607fc76887cf227e3cd40a392991bda3744a1385ab284a48847a98e170356347480c8d6d2791485e2bf87c11bca0b5c3d787cb0f6a4dcc07080db0f623af491d8faf1da2485ca11817f229a3dd49ad907d19d61d1c75287c30c1243cc6b78daf1a623bdc7ef90e91b82385c6e881bb038a378468a92369d4b082c84c835d00ca48640e293dd0f72465c95f85870ed23ee47528dcc99d73b4416b80db00721f0475e93730f6203848288ceb194a42347124f759da20b5c06d80390f823af49b987b101c241448b594131eea45aca098ca5017a496aa11ced105ae1f2c06d80390f823af49b987b101c241448a4927522d6504c65287c327aa18248818d6f281e508c1974ca580ca3d4c08a8f33194a325c90d52178f5e1ed43e08de505ae1f2c9b987b124763ebc76880db1d7a03843db80b70186485c83e9149074605fc3e7914d1e92378491b92190f8618246b790031a6148660328379037533ae3e192ab19d5486e90d925aa42f379416b87cb0f6a038405d87af0f824dcc3d8923b1f5e3b4406d80391d7a41448b59413242e05fc8a68f7524b701949e28114a42f1ebc98f87b51da20b5c0708f6325ea4264102820303fe0e9c3e7913f25323cd490b8f4d24b61ee290bc3a705ae03840ff820322d61ebca09931f01861f049b987b12476036c75e8f49284e50949108f758f8633ae69886091add3ebe6f282d70f96036c93e871d22a21f0c8a4806522d63b4484a8faf21563ccc6758f749bcb1f2c6f28fff0afe1ed27ffc2d9243a0d8401d8fff20ee38848a487b122d616a47688e269bcb1f2c3e08de5258a485c90c4de58f960b546f28cdf0ef23bdc8b587cb26fa3b8405080910f5e4524968835706ba42649378cb926c20cbca0587b919e20c447498ecf1f76456a937cf5119c20cba66fc7cb05aa337a713cf350a7a44f266fcde522d6337c3e587c126fa02743d88ee124760284048809f1c421ebc8a4938925a20d5c1ae8ed1229a389c93787b901e23a4c65c82ef0f9e502c7a491230a7239242d8526fa5a242643d7936199720bbc3e7832f06224f22713d14d01423d448e783a126a205fc3e787c3211a3d2471393609bcb)) (q (ReplayFast.packedGroup 6 0x4a243db85e50b0e481c96890991fc24d8481a9195238a08fc11a914f1b8e1d843b487cf1fd20e847a88cac9b8f3f6489c92571b8e352c6e88dab229947166c292890f6e161c2f292d1213240d49038f350e8e1d142c1857b1da215f43d78de5238a1f3c25a8fe909660e7c3b4904706520cbc962831d278e4a843e180651d7e4b4c88252a18ed21aac9508fe727a644aa903d2071b0a4a243db858726c616c2903cd8525121edc2c385e50e8e1d148b5857f0f6a15f43d78e2118ea379490e9373260208d43e087b11db24b440709207093642647dc914d1fc237346a5876922714d8e6c292890f6e161c2f287470e8a45ac2bf87b51da215f411c81471bca4d8c77592d126620d7484c87c1206a46cc7f481c50ed2465a944c7470e8a45ac2bf87b51b0a15f43d792d12662426495f83a30f823d349b087cf1e921d849e4858f208e0cbc8d491b91d9216c494491a69d933b2411a8d2ea37345ac2be823923723ffa6b3c7cf07563fec7a485391a8a469c3d885e31ace488a6c0c7cf0ec217a43d7858f0b223d247a68d811f614bfe95f92fe9b0b04946c282d50f9536166c287b9046a49a479a8ed1212949a62be87b9046a379463a87cb1b0a1c743e180650e2e1c3c93e8ed10afe46c484a92690f6a3d1c2d8929927ba37ac812906a9b0b04946c252898f963ddc94492bb20f94d3e3da8149269d36166c2857f0f6936163e582d50afa1ee411a8d8525221f2c3a2916b0f5e362c3e08fff22124a2483e87cf19720e847a85109a52245ac9804ebf846a3afa6c5d29122d64cc28e2c7b721321ebc2f89195206a12c47f491c51b16411c19752899da23cd411a8ed906ae0d747499289038a1ec403285390f864b2e7a4900c9a272eec8d58bbc9acf08d402e8d6723193616948916b0f7236149b1857f0f694d8e2be82352662027c7ff4d859b0a15fc3da4d858f960b543d78ed11b0a31d42d8929126c61edc2c487b90f961d142be82351a261f048d9920725963b641ab835d27ba45347498ded24d24a246e887c30f6236bc22d92aaa5973bac9484d13a2d64cc26c5d099083617c46c5536398ea1f2c3a2916b0afa1ee411a87af26c64cc43e08fff2366344c7dd8ed1048a3edc3e792cb0f62116c8848eeb19a63f149c79104a21344249ee4d138afa1f2c16a87cb0f7208d4775835706ba3b4467f8e9327ba344c95a51099bda49a4884538f8f5e4e3c17e875d221344243e14ffd8f6e4d9489d4d858afa1ee411a8de4a5234a443e5518f86520a5c2bf918f227a00bc912ccbd27b70cbc1948cc319561f4275fc065038a4ea40dd4d4f8cc648f2884c6632212353c91e5291a52215fc3da5291824a0b5494887af256215f43dc8235237e3afc1978329258a4f6c7ff857f1da23ada9edcc75013e027404880a101aa16b43d88fcd1a8e151c3e78f491da24f6c7134ebf824a4a4463a87af256215f43dc82350b523afc04f92c91d3e48947688d8518ea16a404f91bf046a15fc92393e51d6e3ff43e052918afa1ee411a81251bc93afe2d485b3013e051c87781fa9ffb1ec411a85a90b663e6c7fe8ebf252234f430881151b9a4c5491652f1a36e4a4a92dc1ed0b5d328e416915aa46348c43db52ff8b923a7c1e351b398ea385c032805d23654b2e02e92cb1acf0bbc0789104a59701748c692caa63b0fcc98e4fe19fc21eda6e3cdc71ace411c1945375a81a43ca7ffc7cb05aa3ffc2bf87b49fff3ffc76c93750f6e1f0497f8de518ea1ebc3e5835719463b448a6857f24b64f948b587450e8e4b443d8909908b64bc40328fef1d7e1f0ca0692ab8c1243ca978c7c10f5e3b643db835719463b442bf93e50f62116c8a68c7525e21f0c95586091ea643cc77b8daf1fbe4e3ca068dc11b1e49dc6e852f186ae1edc63a92f1028e3cc2978c35d06ae1edc63a92f1243207140fd93dd0f72465c72785871f861d9c93a4ca398ea1c743e180651da242549398f309fff3ffc2bf87b49fff4dd43db87c125fe379463a87af0f963bac8df8fff19461bd437891491ec6504ca0387c325563d4c8818e1700ba3fbc79f87b1230a41ec6e28e9d071e4504987937aa5574f5476893e50f61501e0328ed1280e44fa651cde50f963ffc77593750f5e3b4465192ab25ae3d6c3d852d78f863bac8df87b70f824bfc63a845b24764f5430490931ea645247b18d6f099a4b5c75f9099281e44fc1cb859d1e59328e3d78de50f963ffc7688eeb237e0194846912f0afe3bdc89f913d022a328c62f803927894dd69ba857f0f694dd69ba8ed90f9637943e092ff242e31d43d7835d1da215fc8a693e50f62116c91d925b0e8e48ac96887cf1e92378429c92371d7e42ac3e193d524ee3d4c3af9046a4b71f0476c8ed127ca1ec422d914d18ea46fc92d87c327aa4aac3048ee31ea5496e3e58065211a3d548978039005a3bdc92d8ca302294dd69ba857f0f694dd67758ed126ea1ec47adc57f27c93bae8b59148a6eb37943e0845b0f5e1f2c97f92171da231d48df937527aa4aac7a98c6d2206016496b832919460cbc775913ea6eb01940dd857f21fd485e90b8ed11ffe42541ab91bf0e6e48ac968909926e9485e2bf87b49fff31d476890951dae45226f2cde50afe1ed26f2cde51ffe1f2a6f2cde505ae1ebc3e587c125fe485c710809f0122027405087b124763b847ad8cdd1db2) (ReplayFast.packedGroup 6 0x2a7c6198f911f76092c2108d2725ea17542e9895113fe45ec63b91f51ea24edc07081990346080491b913e98ef2ca43e092e915ae43ec82c8a6f1e4242ec8548b21166e282c8588a6b1e3e42e48688b1d16662d3c82a8f1b219245bc7118fb712d639944ea89ed140e39d453390db21aa38f458c8b2f261a37ec6118e58a5eb36cc3d787b70afa4a2493e871d0f86019417e832905260a3c8dc8f3507460cbc18d939925a249ec65c83131c1e16b4768857f1f224adc1259095047e07047e9850725ea47d47a893b718ee440a97ac7af0afa4a248dc8f351b0a49f438e870f0e2e1f0c17e927b0f820ca49628293051e36cc65c832f06260c6c9cc87b707464b4470785ad1a8e3b4484a823f1fa601942bf8f910842349c95b824b1f7637449748b2915ae29e452f90551bd63afc54f8f1b219245bc50b91c113ca43ec82c8a6f1e4242ec8548b21166e388c61981c10b0615ec37891c30b223c346038b571792147c97a835d24a23a2c505914b2162361c5358fab1e3e42e48688b1d16662d3c7398d2b1692437c72a8bcd1cb637ec6118e589a571f0469593f70c3a4fd47194f9183821edc7cb8f911f464b740d18c7b078e464c6818f58a5bb05ec91b81a3038136ce8dc93991e6a4a2438e87c305fa0ca4962927b0f820cbc38b870f1b0a1ebc3e785e90ec21cdc7fd8fb125a20c541888e0f0b5a351c2c88dd123521bc46d9907d1da2425496e8d611aca44728dccee125121c743e182fd06520a4c93d832f0f6e15f4032927d1b0a46e46b48f4d19720e8c189831b1c1e16a47108c75210a414406d80e122063b446bb8e3704964edc7bd8c77078e05fc0e04d7782c605f47bd83c69c1f15f411c8e0f1ffd3d36944871d0f861c5c3878d85237235a42c78dd10b220bf419787b70f5e1f3c2f487611e9248d47a68d770d860c448d48ed11bc649cc2d490731c42484a8dcd2890e3a1f0c17e832f24f61edc6c287af0e8e1ddc9689099257e0e8c9b08ecf0f9e46e48d485911d9216c2944cd850afa1ebc768857f0f6a4a249588329065e4bfc79a9399248e17942c385ad047237947f6908d0f9e32e47f58fff24f60d8472f928d0f8644f43d882610a8e3a7c3b392712132384274fce9d1d3e419478381fb2206327c701508d8472161c3b08e9d0f2e3a7c84687c30d621aac7f491909fdb15fc3da92ff27324a246c292470b0e16b42be82390bca3cd43d792b106520cbc6618ed11fda161c2d682391e6a4ac43e787611d3a3a7c84687c320ca3f943d885471ace41f29ccce2118ea214c9b987b0a48f491c3db92ff1e6a1ebc94492b106520cbc661857f0f6a3b442be85ad04724e647f6c3a31fd60c6c7ff83611fd94e662be9247251216b411c92ff1e6a1ebc9588329258a3b446c287cf0ec23a7474f908d27321f0c8328fe50f623d3c2a38f492299491e2be8a170afe27943da87b7238243ec82c8e4d14f24bfc3d79289256236145e4859d1a8e164452f8a6f1e42430c923823f046a30cc8978e9d15ae2a7c3b387610ed217242ea85d3219242ec3e78d27229e25444ff90a91e1a32e4283917b141625ac8588e6514d6275478f89ed2172281c8688e751646299c8b690db21aa38f458f8b391c46367c83b8ccb0f621f04594854720f62ccc8e192e9169e2c64597930d1846476a6cfcd4706524b147688b23163e2ce471183a31e1a1ed479a8bc918463d9c97a8e111cb23b643e08b29180e3eac5998b4f1b3e37343588d651d1243c47df8ebd1c65367e3da8e1116521f047b38f0d1792367c96d845b1d7a2c643d88ed3165e47a49e752479b0a16442bf87b50f6e4bfc79a87af25124ac4194832f19864b14768857d1bca491c9ef87670ec21da43e78cb907460c4c18d8fed1db20d843e08fff229a3eac8c690f50f6236bc83d4fed8f6a42741e3913d227e323c7f693229b3f4bd47088ed90f82367c7d593d91ba14f7e97f8f350afa15fc3da87b71bca491c6c285911da21ebc94492b106520cbc9628e9d0f2e42343e186b10d5637349ef92930f9e0e8c8114fed80a63e8a811c57f0f6a1ebc97a907d1c223b6481187c11ade4fa47f652939e6a15f484687c30d5636142c886b11b9a1edc8d492930836108465c8f8b1ee54a4e3d78d811d9e367c84c8e10a7bf1edc7dd85e9257e3dcc3e78cb91f154bfe944857f0f6a36146b4858725fd35a62be85b30b5e388463a8239243a3ffa97fc57d142e15fc4f287b50f6e470487d90591c9a29e43d7928925620ca49628d851792163c2c892ff047208fc11a8a5f0b5230cc8978e9d15ae2a7c5378e2118ea42146b487670ec21da42ea85d31e363c8406d921d26e624dc4b58dcd0f9e349c4a889ff219242ec75e87c116521ec492493df1e1a383450590a925b645c491d8e75239242c459091c31ba2299c5368f1d166e188437890db1e3e416c71190f321824354856860921a238f486b8c2316ae2c7494991891cb14bfe6c285930afe1ed43d7928925620cbc768857d1bca31d48df85a925fe31b43e787611d3a3a7c903908d03f64e6488d87c3015a184c3d84c6d8afa37942bf87b50f6e0cbc76887af07463fac1898fb703f63ffc636910307320d848c7927ea40f36142c9857d0f5e3a743cb8e9f211a07ec3e18feb0d62360297fcd850afa1ebc2f492ff0f9e0d847f58ffea51336143d787450e8e))))) (q (q (q (ReplayFast.packedGroup 6 0x493a966c7bb0e3a1f0c38f927d028e4a9c0e18055259a1df47788ecb197606540c890750bca161c89c52cd80c21ec402d80551c2e051c3dd8d85259a0b5470180e120a242148858d2d1d9602cc64d80b703f61edc89383970b0e322c0c9929f1c7d449e9db87d1062e0caa765c2d524aa4b9c1cc82f51d95380e03087b10a424ae2778c2d51dee492c1978ef104f60c6c98a93b71c0600b4893525585aa3f3492a92e6a0c708cc9e0529585aa02943d887c508b6027c3d992f71d724b1494a8ef71076418c760529585aa02943d8845b25ee3ae4962845f1da247d404f87b3252a1eec75e87c50f6a44f41ab835d012a02ac1978cc31f9a32a4671906919de0c449e48f710f864ddc9ea53c98f9e1ebc11d82330f7217a43b093c91f624aa439b8e9c9ee31ed475491fb0ff6468c0e15295a52a1eea7afcf5f104e455a942c7cb06c24a12996d32d0f85504e8b59412a7074e0c3dd4f55a3520cba720cfbb0be217a48ee87b6a6ab4d547b553e59ec61ed41bd83771ffd361e2bf87b51f7e4a6478450959d7a135c06d5383a70621643e25383824a36143e682ff0f960b54194832f270642541bb837b06fe1f142bf87b506ae48dc94c8d871da21f142bf92951b0a1f3411f87b527ca330c16a82ff024a02841c78ec71c8203947848f551952014c02c8d989b0f36143e69095024a0bfc3e582d506524b149c18ed924fa3b443e2857f252a08fc3da93e50f6245346c3914f0f9a0dfc3e187cb06c21f043048377246e37843e2837b05aa0cbc7dd8f711dce45dc83e940b0f6e103c95f80b70f9e39a43dc4f71a4fa3b648b583b707d23dc42a3911aa12b1f2c9c18d850f9a0bfc11f8eef076e0b540928e6f1f7a42547628d8722d636143e6914f1f76467c82e8ed1272e1edc3da90e72106496a9c1cd87270636143e6837b047e1f2c8a7930120420fa41c78fc4a7074e0c2bf87c4a70736143e6823f0f960b5409282ff1f7a42546c3832f0f6a408420787cf22ce1ee49c18ed1209a3ffc3db4d878c021f146c381251b0a1f3417f87cb05aa0ca493e92c5065e4fa471a8ed919fa4534768857d0afe1ed41bb837f06c20d5c3e193e50f821ec43048d6b22d64e141f4838f26ce1edc9cc87b927ba385c8748507202e163477a810126f213648495367876e36143e6838f270a45ac3e187b527ca1ec41b087c10c120d5c94c8ed9024a0bfc16a8329258a3efc9b38e33282e4e6475e935127ce35bc26c93790a0a466a6b5ccc30f960b546c287cd05fe0494773907d1ad633bc956840f19c23d446478e4101c2500476390e7053645fc7214e358f9636143e682d5024a0bfc1948d8727d238d481093011a020fa41c78fc506ee42648b59185201e4b14768857d0afe4f943d891bf243a1f047ff87b719724e643dc91411a9e388428093789a9f1f3c1bf87c307d245ac93e8c5b0b5a35a42a3858d1a9e3bd47fa901ca73345ac6c287cd22b24e647664cb99b0a1f341c7812505fe0b541978cb908323d4494093790a0245627ffc3a71ffd46fe8b58d850f9a31d426491bf18b6464c89f85471ff93f167dd92bf1f8a4a049614e358afe1ed29f4cd85047e1f326c3c6010f8a36143e687cb05fe08fc7778fbd212a049416a83291b0e0cbc9f483b7255a323c768857d0afe1ed41ab802d02fa05fc9318edd0376070c91b8053234632dc0cd93db19b238d2956c0dd255a036a9f4cd850f9a1f2c17f823f1dde45ac7de8e9705aa04947378ec50652361c962832f1da217fc2be857f27d21ed43d89021243a46142078ffb0f823d4439b937928224f2a6c3cd850f9a0bfc11f87cd1ad63ef290fc35706ba440a7e2c7b907563f1490f5103a5323a5263bce4f0b0e4bd669685b298b745ac9c285a8a2b345ac9c29414a6cf1ee43da87cd05fe427479c93831b9e3a4c9b38fbf232647740f291592246014c02c8e330772090462d80ff27b53e460ce81c4a12b1f341c68eee9cd3401c7d28e68a8534e142d65079a0f23c72700cb491e3a437c82d8e01215a2f3486b9429216d441676c91929fe70a447f94ef59dea44126c2cd850f8936ce2dc8a76a8534b649888b449fff4a648c9525b9ee6496c7b54ca3a57e3a3290fc7b9074e487c7498ca29c1f4bf4070528786364a1a75fc199246d36de3248dd09bbb37747d14d43a1fe06ea742cf0b0f7138fe3da8e3f0fa2063c91b53618f361f3a93dd04d0f9d3aa67aa913ca43b48747548eb69ad3162429c85b0a36305140ab8dcea6cf08d49b351b99e6a051c2d852899e6a051c7274d85824a1f2c16a8d850afe1ed26c2cd85251246e48d885870e3a1f0c17e8d6924f60ca49cc92c526c216b28d8c71d0f8649f411c91b0a6c33cd43e085870bca15f438e87c300ca1c5c387927d0f5e45ac3bb92d121324d841d1839f24e23f847428d430de236dc76881c11d7e38cc8cb8ebd06ba3c0497290f2a6c31cdc7fd4d69a5121c743e182fd23720cbc93d8d850b0e15f4032871724fa1ebc6b4916b0eee4b4484c8ce126c2383c7278e2118ea3ffca1482352602036c1ae817f232e07028dcd1b90afe1ed28dcd1b91e6a4a2438e87c305fa0ca4147829324f6301c1978a790f6e15f403287170e1e49f46c28bc9142e1ebc8e093991b663c3465c83a306260c6c9688e0f14be16b46a38dd1238637ac768857f212a070475f89e5047e) (q (ReplayFast.packedGroup 6 0x478e1818dcaa20708dc8815079a2f639947358a0b216227544f68a071cea29b478f90c714ee29a482d924920f144761998813065934ce6998d3b22614a8e3dc8aa123ae4a8a943c317250d395e8bc8e651cd6282c8588a6b1e3e42e486889d513da281c73a8a6721b6435471e8b1f1666384c5378f21217642a482a8f1b21922c8c8b692591c46490427089511cad4f8e9f187b8999f333c69a4d579aae44726ffcbc91cd93fce8278ff299cf33bc6738f249ba71f3c3e68d850f661ee464887610bd247ac74e86b51ba637fa78ad0d5225a2a8463191c8a54f32cc91b51d584665026749900aa6531ecc35b9328a68f4ffc9a39236a6771f0c35b933aa4cb49947c750a3a4fa0de485152ed87221f3497687af0f8939f673e915c9fab385c960c7c30d6e442a667c7b30d6a128488551f7a3ee1ee2976d2ed199e051c96087cf1faa07cc1c887cd1b0a1ecc8b5876123d650248ea85e90d6a1abc3e18ed10f8a4a9c39b8e1700c23c548f152ed8f720e448b587c520ea1f0c7688ccf25da051c96087cf1faa07cc1cb900b1d2644048a752ed8afa1f12667c7b5265e1f12960cfd52582333c2f8914e999f333c3da83910f9a3f549608ed103e60e5c8b592ed0f8a41d42be87c3028e402c62f83571d264c6c3dc4c5f8afa3b44805913f227a3b0c65d8c5f229e3eec8e88e8d1af64a9c98f52eda5da15f43e252ed999e0e441cf87b51faa4b0476881f3072e45ac0a387c520ea1f0c8058e9326361ee2667c57f0f894b060f983910f9a36143d9839722d61edc1d192c1199e3b4497687b5028e42748e981ed1a2209143dc876123d650248ea8eb50d6a49f43e187c50376018439b8e8b0e7a1cfc3d892791ada35c2688c7b7074645ac7b593bf18ca3efc0ae816326463b7468893fd085a475418d831723f61f0a8e9cfbb1f9e17a48e9815d27f94bb62bf87c4999f15f43e252c18f8a15f43e292c1265e1ed26bdc31b1af54b06768814725823eec8b583910f8a41d43e187b7074607cc1cb900b1bbe07b49df4ddf9f7e3b0c68d8e8ca583453c7eacfd5142e0e443e68d850f664b043e78f0d1a4e148416a89371792413c56b81f312d230cc1cc839722d63b443e28c0720ea15fc3e187b513ca495475081471bbe333c668809525da34b43d8900b1d6e4bcc70c80db01c2484c8bc87c11652399c7318039016632643db8a77247639ac4f68e5127f2494466b90591416281c78c8f111c9a42c473a8a6914e229b486390db1e4242fc86090d3218642f485490d11c7a45c492c8b1f1c462ccc5a792cd25921ad43578dcd25b62c64597930d1bf6308c72c52cd828e0b5496692a70f7201540c891269fab15f43e252c1a58215fc3e252c1872245ac96087c320ea1f12960c1f925820e443e68fd522961ee46c2904f0f66148416a87b51bc23e140f9839901b6414401c90010f8a3b442be814723ce44fc827852105aa03843dc8329065e383c1478ca922b61f448fd8f90a2b71ee40c88cbd22b540061c887cd1b0a1ecc82785210f6a400459482d501b600e48288ad725822a844f28fd50eba452c6cb92df21f61ee48eb8e7f1c9a282c4b48ea1244e397473289d513da281c73c8a71219e43241cb8e9b126e07cc619839922d63bdc175941323f2484c93e8e0914ee47247908f1d217639dc8548a6d1e3e42e486887c5180e41d47d48b57142e416c53490db21aa38f47689259163e2ccc5a78e730f6a051c41d8bc924c6418c921913f037605946878d1304ee2c4459f8b19264a2d245978dfb21be2d1472a92d9179a415c5e592ef1bfa394c7788c72a7471ec43d98cc11b9a4994898514ba09e0e443e68d850f66148416a87b51d421ec47ea875f0a4614743e2914b1e921c5c9d192c909fe140c768873b0e72051c75b87c10c1e348c94a90949a471ec48798d6f1d46348c8da8dcca29745ac1c887c50f6a1f347ea875d25821ee40f9839722963bdca098fa924fa1c5c6e88deb1da24f0292ed001007649728a5c39707221f340f992c10f723f543ae87b522d61f1483a87c322960b548278328a2971f1496282910f824e4493e871f0e2e37440a38deb1da23a529c8c7c5247a1bcc8a64fd5a5820e443e68d850f660b54827916b1faa4e4477b86b50d5e1f0c8a593350f6a48c484f832ea66b15fc3e252318f720e443e68d850f66148416a904f03e60e641cb8fbb1f9e17c48809231266a1eda8a5d16b07221f1439b8e9ca66b3a4c99a906924254b061c887cd1b0a1ecc16a904f03e645ac3b091eb281247542f48ef70d6a1abc27f84f90a0649f43e187c525821c5c8a5924d065e1f0484f8f490b1e178c0d08d4d1a8a40f47cd509f87324c147d8909f24aa108420d8ddf1f024a0a81ec0612079452e1c887cd281245ac6c287b323d61f1427c85e90ec207cc1cb914b1d1715b4768927d0e2e15fc74590110f69326e09581230fa138a670b81c0a5bf4b7c71487b723821ed2772c1611dca1ed2837c6b520dd35ee18b91fa9aeb413c16a924a9c1f413c29082d51c1e0cba6b6cd6d27e635d46bd4eb58f6a0d8475a4ca39f76328aa04c3910f9a1eaca044d2d816a03826b8c7b91bfe37343b4914a9adb35b46b887a6a0eb1f346c287b30f5e4d02765c83b276e0c6c1974ef186560c6c8935259964649629dfd3bf0f6d493e2bf87b4a6e31eb483e87cf26e2) (ReplayFast.packedGroup 6 0x42746a1835d23aa3a4c0e08c7506f24f842d6914f1b0e507c7dd80cf0b723be26a1d35d22321adc3e1857f0f6a3ccc9328ed11a8643fc69d535da2321adc3e1857f0f6a3ccc2bd92651da214843d787fb00c2015402d87b1093a4d746c28d5d273641bc6bf84bb1af212dc6be87b70f963adc16a87c11d6a4ed42d68d4724763b6c3dc8e471a7616648059263230e064489e90431e32035c76587cf1e923f8c3ae907b0de244a276dd3cd256e38e275ac7af1d6a3b6c3dc904927993b6e3da82331db6498c06a913c9b0b44646c285211c2e1adc3e180610f6212747c78ed124ca15fc35a935d0ff61abc3da8f3320e247346e68ccf0b5a1ee469c84db04663a8c16b900b032e067c8d087c10f961844976921f1e0244fc88a8d0d20c54d7603087b10f6a3ccc9ae87ca9a77446435b87c30d6a15fc3da8f330b0615ec9328ed10a421ebc6c29051104e08cc3d8914f03824ed424e85391f76385c02a805b0b5a3e3ca0f85cb20e234ec6a093d9263a455c07b84e71bba4e6c9ae87caa737136c349939b0f95377683784bb096e1edc6ee8ef8a7b31abc768873f0e7a44943e5935d1d6e1f047d593d8a23315fc3da8f3324ca3b443d791190f72458c83a912f0f8649f47018c9998be06ea8b1d1190f7215fc3da8f3324ca3b448b151198afe1ed479987af1b0a446464c849f0f6a499476885211b0a442c70b91d31d5200cc3d84c99a4ca3b4411d8c75193216b288cc5210f5e361488c8c7519d245128b1c2370f6a36149938e1723a63aa401987b0993331d464c8521264e451470b91631fa644bc2ea927d2295458e11b87b90b8e458a74dc23b20ea1eea72ec7cd079a4442684d13d1a1238ca8add2411ff138e687085871c71383e79a81ad256a16c2708cc231c2239643e08b291bf64ba46a450a79c12472478e905b215a429a88cc7cd223221847e952799e6a05240a392790f6140067dd87b7277e328c984815d1a3248da828d2651da250344139316a297070441387b89a173efc3db8fbb20ba17c494d8d0aa24f34341e35429a2d650a2733d06f1ccd3d1e9768f46a83f164ca0f52bd8bde17d495e4f3d9e7a1f32685cfbf1b9e1edc82e8d0aa61b36143d982d521094b2673790e6a59b3a343e752a7a54e44f297ad2f50b6136766cb8d9d25bd4ec658f93b0a10342043da5307a60e1f329e3d3c70f75434e93287ba9efb3df43e64d5b9ab2356a788c7cd1f0a3f4a78cc7b50f6e05b42ac4ef18f8a1f3c39983889c8f1edc3dc81e71c8d4ece78793b29d973b2c778521da43a1ed27ffcfff0f694b760bc92dc9ba7374c3dd4fafa5da3eba754cea90f694cce38f9332a1470ddc8514ca38bd2328a87cd0f90f6146be8d787cca37715ec3dd4df5846e37d29ddd3bb0f6933de67a8cf6a427484c3e653e3a7c61ee27afcf5f0f7139f673e87b8a6273bdc9894d5b9ab646ea804ce6b2012336a963d2c70f81326679a81ef0b5138069ff92151c01351e2d48d470b59399e26184c9228946ee8dd91df0f65484e38787651fb131d624f8c749c33017403087b326821f0a979c35506b63a4a999d27d0e3a3a643e153b5a76a16a463acc750f65449638787171ba13f065998e751f81454e3e79153224a0e7c9994f9180a23e42696c57f0f754ff63d787c49ae305f49b78e370b5949e62538e4e9b6736cc53c4e8b807a3b642af913ca4cb15f43e24d379a6e44ec6be8ed4a14f435c85392531541330635687b11daa33049324eb5a5da1f2a833c7b30a8211d483385b09a2342142d44f579eae33a62e7914e99df33bc674832ea3a74d4c9f5ce1708ea06ea81cc7c316ae40e28efc95123be253a631cd491bf54c1e35793069f83299c7e08d48a6c32ef47869360a1f3095c05390f8a403115c9004f0fa2f239944ea89ed140e3c3c8eb91c918c61ee2860d0b921822a7c86d91d727d535265908b19166e35229d9d0fb22f239944ea89ed141a4f445378f211cf229ac78f90bf215239d453390db21823c549d94dd7807204ac0e9805b0526375a6ffc7af0f89395e87d91791cca27544f68a0d27a229bc7908a071cf229ac78f90bf215239d453390db2182434492c8b1f27622d3c7399055218643248b88e232482395c4a790a7238e4c445a58dfea63f095c05390fc9d1b0b549154c5f904e07029d8cb351666387458c53719e461f0a6e5c23724c54d16827832ea7c708dc9f1540d80c23d728f0cf0d23c21f3a7ccc0b71f31460e3e58357074e40828d7c2fb235e20c47924fad8f9648dc7d64e4b9a8236442e78e4aa7373adc3e04f0585e210328c5c7cb058e462a773cef71d2e1e04773509b86c21f043e282d527194e163e69385006600ec9b791010f621f0499f87cf0a72151c11d909b1e0a3bdc17f932b1fee1f143d6932d1e924e6c8c14f058f9a3bbc93e8fc70f8a21647a4914d1db24c02880d10126de4cfc2d28f3500761f049bf80330f62182423b8ebd0f964bb482493011fee1f143db8ed903020e849a086631ade43cc782871d0d6e196ca06914c9e0b08ec9768f05274a41a491b81fb03c6077c9a28dcaa20300ec3e0937f1d7a00cc9b787b10c124cfc2d28f350f964bb416a910126023fdc3e28ed903020e843d790750cc63c1411d8d6f20d24e940fd923703c6077c9b893458f72378c17b85e5268a4ec292ec2d305224972880d0490f6d))) (q (q (ReplayFast.packedGroup 6 0x279495289ed14be419c50393ad14de285c73a8a6b1e42299c78f90bb21b642e485e90d51bf237dc8b88ad71c033a0c5ab87c3242a49645a68e7322e64ffc8bd8e6513aa27b45038e7514ce436c86a8e3d276240e470091b722b647227eacf6123ca1f3487f87c4a6a73d84290914f0f624d4c3e093650f894b069c18f611c2e01849604c5f9c2e317a9b2cf6123ca1f3487f87cb26ca1ee495f93b8a6cb4e0c7b08521265e1ed40a493c70f9647943e68ed118ea4f0c1ab835d1d264d940e090511fa94d967b093830f96148499787b502923b440198e3327860d7476c91e50f9a43fc26692a50e8a1a4c63a927d21461edc9b28fd12266166c92f86af228a40366c88fd8a1473d8493e87b5029200cc7198e8d27764f843e790a30f861e6480653538f621f2c76887c5265e4d3a62fcf3518be3d928ccc4512332136a8f2d1e50f95478e7b081bb26d610328f2cf611da231d429091e50f6a4f1c8a78fbb23c650a41c68ed7283e38dc3dc93e3046e342c89b9353227d38de9c18fbb0bca17a495f8e370b8e1edc7df8ddf1f1e0ddc71451e39ec24f1c290914f23ca1ed43e28ed123c64afc88993831ec217a43e792bf0bca3eec63a852106ba0d5c8818cfb06ee467c6518d051f12070470b936b2216432c3c490fe9f1346e40bc8e36a2071edc6c380cf200d478e7b093c70a42453c8f287b51da21ee411b91e306ba0d5c9a98cff06ee342c89b4cff846e33fc6fa910299833d849c187b10f8211dc99586090cc635bc66053539ec20d741ab8e9306c21f0476c823718ea00f40bf80d701b200cc6e5900b1aea1ec493e93530f8640b4829860926e9478e7b08521229e47947688c7523c603648a451e38f7208dc7dd87b51e5e44f48dc814b283e4f8c6854e719dee39c28f2d32f0f89449e3da8377202648dc89391369fa30b5c8b5909920f933fe7b08e9319fe3f448f2936a9e4f4e0c8858f650b514d568cf919d20ba1edc87393551e4d3c162068f0523c533967b6937319ca3e22842cf61209e0b548424d75a71a1f1288ed2ed03f5450e77b927d07fa44ba65ac2d50f953ede3e683cd2221369e97693009bd33d846a187c10f6a37a46c98d950f72369c11b8233104e1f343a28f331c663efc3db8fb71b4641ec2a1913d1ec21ec43dd8f330f9a48dc65a87c520ea1ebc3e18e19225e3c8c98b91431dee09e488e8d75207649ea7dbcf611c661f343a287b520c2388425387b127863b6491b87c51f6e32d49b84d09a78632d491b4da79ec2350c3e087b51bd21ee46d391371e66342489e87c51d26373c76c8cb51b4a364c6cb8fb70f86402c8488f950f62446c03092e522853ede3038719223536967b08d430f82369c89b8de91e6a34246e78cb30f6a057c3dc8e930f8a44f46d18da90f76364c6ca907b0a861ec49ee900b1f22385c02b87c320ea198c68590e91dee36947db914f209e0b5406d92251eda0cbc05392fd22b936963e288590f75369e6d38da51b42350c3e08de90e8a1d2c78b91378f6a38cc797835725313c5e7b087cd0f761ee48b592a50f6a40547df8d0b0f6e3c5c89b87c51e7a3eac70b8ebb1d513cf67b087cd079a397479c8f3d1f8e3bdc3e1911f21d144de94c8179226d447e70b847b1d513c5e7b08d5d1abe3c5a7d5cf610f9e1eb43db87cd22d63eac3e18663223e43a46c18ee71daa1d647578ece9a871ed43e087b91a861f0c3e591fd0f6a00cc3d8903724761f1281bc233259d47f67b0936f0f7200cc3d8854720c216a43a28faba2d60dfc8d75061a0c21f3271dc19d03224edc730911c9a871ed46a18d931b2a41ec01987b09a873d849b78d42a74f4bb41e34d43a67e3d82741d38312d13d869c187b29d0f41647268a6f1e423c6c85d90c9215242c48b88a6b1e3e3a1c7b05375a6ea453288acd091c6632cc8094ebba4ca1eea71cce2118ea0382650d14d0e4a41f4650916b1c721f0475d858f24794f9676c93e49d8b0bdc76250318f5240c29aecef30f613d863e18b551ec2469471e90d521b6299c73a91d7140d4eb69d68e78a30346043e24e39a22e214ca1452b79f263a9c71953c7a4ca1eea715d30b1c55318e8588e79142e4b845034d9b980e1f146cd92e92386318a6ffd04f1bfe453a8b0cfcd07ae458288cc0611de5499e93381baa1ff1f2c3d790ff0f7244649e387b6a233148487f87b90afe1ed47998ed10f5e446489e92b71f421f3a95bd2b71c724bb49844e3998ea16b40678e38a233148488c90ff0f724d7435b87c30afe1ed479992651da21ebc1ae911518ea16b47418d430f9e4adc9d38e3a9a871ebc29090ff1f421ee2741ce83229d44563d790ff0a421ee497690491f421f3a87fd35d22321adc3e186af0afe1ed479992651da214843d790ff222a1edc84e8d4306c20d743e091d51d263eac0e0849306f24f842d6914f1b0e507c7dd91fca22b1ed4799911506ae0d841ae87c123aa40dc7d551158f6a3ccc89f91151d6e1f0288ac2d71f5640dc9768233222a402c0dd8d0d275143fe9ae91190d6e1f0c35a86af1dee15fc3da8f331da214843d790ff0f6e3fa498c913d007a136c9e191caa6333fa42bf87b524ca3b441ab836106ba1f0474981c118ea0de426d9319246e116c75e87cf0f623c2465a8e052286024c0698279226943fe9ae91190d6e1f0c2bf87b51e66499476885210f5e) (ReplayFast.packedGroup 6 0x3eec9d3839f07424afc83487b907b647548fb837d27d63e3a9d3d3fd229e051c16a93a706ae0d748ea87b927263b0c9c391d0a4ab413c92a4cbb8f8a051c88e80a50f624bb49678ed10afe3adc3e0923b1c42500c3e78cbb06ae0d748ea87b90bd23d3c3b090311fed32ee0a38ed120161f142bf92ed259e4ff46eb911d0156025416a83c7227a44fc84c802d01a2343465d926700aa3acc8d58ce11c5e4f3483482eb19e24f6c7af4d15828e3b448058cb7246e479c68a93d727dd3a5e74b8f850f993d8693287baa8071f143dd932f28054d669ac9034a14f21643dd4e839d06429c7b05279a4f23d82688cd111ec1474e8e98f60a7d74fac7b04d379a6e3d826b8cd711ec14e0e9c18f56a7474e0c9d14d33a70634ca9bfd37f1ec14e169c28f60a6774cec7b05329a7064ca272bce831cae3d82996d32d1ec14ece7b08e83276547de8fb8f609e2b3d847418f14a0f33a0c83c4f0f9ec23a0c7875101a2023d828efd1df1ec14c1e9838f60a6834d047b051c99d064722731ce831cc539967418e649c2b38547b05337a66e3d82850ce8321414e8674193a0a6df4dbc7b05381a7023d829b5d36b1ec14cfe99f8f60a21f443c7b04ec19d823d82995d3832655417e82f8f60a807500c7b0529da53a3d82837c4a71ec13ca67948f60a2174e0c885529fa53e3d82930d2611ec148fe91f8f60a4a7494c7b05205a40a3d827dacfb51ec1471e74191c69b9337247b05065a0ca3d82799cf331ec140b68168f60a0db41b47b05071a0e23d827d3cfa71ec13cae7958f609e974e0c7a54f439e863d827a0cf411ec13c0e9c18f029df73bec7b04d3588e63d8295cc6b31ec145169c191449dab3b547b05131a70644c2960c6ad1ec14b1e35a8f60a3331abc7b050a38d6e3d8298cc4771ec1355e2848f60a2cb12b47b050eb8a063d827f4c4fd1ec1392e27f8f609aa7148c7b04fa58a3a3d827eac4991ec14a162538f60a57b138c7b04f2d89ee3d82952c4e51ec14ffe27c8f60a1ff13d47b051e589d23d827c7d3831f1d44369c1910c9a4b4e0c88553279ec2052425387b09f371f3c3a292d10b1e40c2970c02d18ca0372657cf611c2e11ec0e24cb3996632bc7194e779cea39dc50b92e11e3931d63e2932f18e9346e0e08c991a363b0c65187b898eb1f142c193831ec2148463a8f9b228a4c9c69291e50f9a43fc3e593ff0f6a1f149528f2d0b620b548b5907d257a4a143e093890e8e1d147dd8fd51f4a1f0c38e86631b92354c8a68f851b7e36443cc8e4b1fd2162426d8dd108aa43aa7d2d3831ec2148463a8f9b228a4c9c6928e1723ca1f3487f87b50f9645ac3e292a51e5a16c416a92d524ca4c041ae93ff20fa4afc3dc8e93257a4a143e093890e8e1d147ea8ed11f4a136c6a9845b08aa1ec48b287d302924c5c330927d1aae45327cdcf6123ca1f3487f87b50f9645ac3e28c75254a3cb42d882d525aa4994980835d27fe41f495f87b91d264af494287c127121d1c7ea8ed10a423bdc35786b70f86354c2c18f9b1f4a136c22d87b102924c5c98c90a30f6d3e96a0f926527fe3eec76888110b6e3e9477c817903813e6e7b093830f82385c03090711f1e3e6c3d88d292332116c3e9861b258d3cb69c18f611da247943e690ff0f963cd43da8eb70f820b543e292650e8e45ac9ff8fd518ea148498092d127120d7484c92bf0f723cb426d92c10f624cec7d28c9918be4ae47c78d350ef241bc6c68d7d0f6e43d4915873b1fc53e967b09383102247943e690ff0f961d1c9ff927d06f248dc7d287cf1d1a4032960cf6127061f343e58f351d6e1f043e2874718ea4b049998c99214640363db8fe920de40347334f2d8f963cd43da8eb70f82166c3e2874518ea116c75e84cb0f6238cc9608c9921463cb43db50ff9ec247943e690ff0f894ffe7b08521229d3f567b08521229e47943e68fd50f9645ac16b8ed127fe1f1494c87b71eee38b4968835d246e4afc1d18fbf0f721f3c7d2857f019e44da716c57f0f694a663e28fd50f960b5c94c87c11dd60d8471652999d063d842f287b923ae479461987cd1faa308c2f88d271cb22a843e785ed0bde1f149ff87cb0e8a358c8b582d70d263b848ef8f0d25a245ec1cf83a31cca4a6453b90091cfe282c603930106c20d7491b93f919ae37844ea8dfb278e4e0c7b08b291c9a3c6c5e491d723ca1f347ea874518ea14849a9932916ae1f0c7688a1723aa42c452f8a7114d62b5c9978f211e3e43242c189e5217642e44f690a921a2281c8b892591cea388c53390db21aa38f49d88b1f234a2d3c6cd8b41167e36dc7f853ffa7fe3b843e253ff9ec24e0c74191e50f9a3f543a28ded25be31d4290935326521f0c90a93ff19f633d461187cb1ac62d5c16b8c3325a24afc55093650be21f3c69391e90746396453b87c50afe279495290fb14be35a473f8a0b20aa29bc6e88f1b1e4242ec85e8c071bf63bac1b087c116521a4c97491df20ce2f24786916f22f6285c8b98e652162275453589ed1e3e281c85c8e751bf2299c59090db166e43545a68df721694d969c18f6123ca1f347ea87cb05ae4b4495f87451bda4b7c63a852126a64ca4611916b18661edc53c8f7707460d843e793af0f8a1f04594869326ca2f249978e831ec24e0c55093ff1ac6477c8bd8e6519b639fc7268f1b141627543dc8c750a42)) (q (ReplayFast.packedGroup 6 0x4c243789301204241ec1c68ded1ffd3e3e8a785c71f1d4c268a691811e761f3c98483fb07da4c8c6bd9120a6574cac5ab8ce30a72151c3da92850f8a470c5e48a5f24ca285c979925322f639944f28e6b20b229bc768935d18ea3cd475b8b290f823a6454f893715ae3b649a3914d2302301c50587cf1a4e42c47868a6b218a42ec8548f9123324b1c3c4941524d61edc53c8dcd2492470478f92db1c1a3c3c8e490b916424e8473a8f1d21a22cdc6fd8a6720b62c7486d90ad1666435486b90cd169e4c446f88e7316964c2c6fe90a51846412a7c8d2851a4a44c42ff8f911b6241ec3b38dc30b361e5a6d8cdb11b5a41247f04d55a29a35543e0532ba5e64d7494287c523763b4479a8eb70f82428c99586090cc644c47d2865b257a3e449808ed9229a35569ba8d5524014016768935d1e6a1ed475b87c10f86428c8028e9925e61f1416a933b0cc61ec487493c3006636a43028ed906ae0d74719914d1b823b4c6e78f03212e453c84291311dca3e468b594290baa1e5a84bcfbb257e17a48cf90969dcb31d46ff8f6d040a41f2781c7b70bca161c95b905f25f23c0a769cde11da63b947c8538da5e64d7479a8ed106fe0ddc1bd87c50f86428c9c687b51d6e1f0499d8fc7200a1ec487493c3006636a476c8357246e44dc6c3914d1bc23b946e08f919ba236b47f04e99a5e64d746718e9907ee478c3bd85d10bae16b49c6914f210a1ed274cced124ca3cd49798e991c8215fc3e24e418f86428c72087c49d333cd476882370386067c0cb8221043e089474c87b1250a14f417d87b5081a0e348ac926ca5e73cd49328ed10f7208dc979838d07ee3a547c88e990f6214f43da8dcb227e34348104f919da249943dc92f307ee3cd43e287c3214615fc72052f3a6ba1f1416a87b923c63a5c11b8f3524ca3b4497983fd06fe0ddc9c687b51d6e1f0499d87b11f224f0c7798033246e015c89b815f25364bec912538d9a5a1f12979c7c523c61e0474b82371e6a4994768840d05f634b4720c2370386067c0cb87b51b964f0c8d087b1265a1f028f1d35d23c63cd49328ed1046e39049798e990f6214f43da8dcb26014bce9ae91e30f8a0b5479a92651da208dc72081c318be1f0c85190650b463bac96a8d2525e63a54827938d0f8139063e783f106fe0ddc1bd87c50f860b54832874525aa41f46e78de11c8240c28f1c23726ba31d479a8ed123c60ff41bf837b0f8a1f0c16a90652146168c9018e93195e349482793451e263b7c3da9301205e4e9c3d8520385aa4b528f1c3cd046e4d7479a92651da2317c2068ef70f2e168c8f1904f05aa0bec90192d51d29480e16a938d0f824cc49019080a71b1f143e18f35271a43a43058cf71dfe1ed29aec7af0f8943fe3dc8fd721fe50528e9ce1723a64d729fec7691fa5369e93e8c9899c7338c3da857f0f894f368d493cc9e8718743138f4299c7338c6d352cf9ff6444a671cce3006600ec967823b0f9a4ff463a82330f720b543e28e9b229e413c97690991ba60e8c92a87b721da161c81a4dd38f621f043e694032476374a976d2ed1fed4956967823b0f9a338c01987b1274e4ff474d914f209e0b54759835d06ae4994768802d028e495418d92e705ea4c5413d82790382468c9db81a31d7d3a6e967823325da1ee495f8ff699c7338c3e192cf0f8a500c74d4ce39da21f142bf81471e1244f41ae92cf04761f349fe82330f72051c9328ce3209e4bec8a78fa126364afc3e787b723b2058c9f081691a3635ec68b4ce38f8a375c967823b0f9a4ff463a82330f720b5406e80db03d202540558ce3229e3e8498d8fbb257e1f3c3db920f23b2058c6ec82eb1f664582671c0ab012a1f3416a92550bfe3acc3e78ce30ec241a41888ecf1f624aa439b8e9ca59f4b3c3e193a5280641d43e253a5a5da4e949fe8c75259e440416a90a7223a3a8406d87b101564e9c1e391cf19de0bb4206511da14e4b3c3e193a521464ff4880911d028e413c768914f1ec24a740e19403221a1f149539065033e46b2853d101223a051c3e28ed11a5a44529d2d101223a051c9768f611da24e943e292a79e1215fc95352cfa59e440488e814727fa429c8278ed125f6453c7b087c51f9e402c2bf8cb7227a479c91b87b9257e39ea853d3fd18ea440488e82d503d6036a880d10102fa369a880d101214e1f3c7428ed1028e00cc3d8906f007200b488e90ef05aa500c94f85b3227e15041ab835d20164abc8d18c6f1d95440685387cf22021f0a853ced1028e00cc3d8906f214e34543e193852632414c3e6855d274e44fa9c2cd150f86429c768814700661ec483791d320a6157489f93a727093456853911d1d763b440a392cf0f8a34549a4913ea14f05f46d34e859d0a429c3e24e8580661ec40a3940320de447487785b30a8203348278ed1229e3f3c3e791010f86402c65b8da702fa479c7424dd38f9e1f343dc8dd3241a36069638d80a23b051c88e80ab25da0b5465d87c323aa4e143e2928f214e31d48fb8ff6a51f369c3e292ed028e32ec3e191d5270a1f3488e80a50f6202ac827932b1dee3ce494790a706ee413c3e2835d25f6453c7849355257e342a8fbc7cd239e33bc1768f38a3ab32ec0a3911d014a1ec46d393a786c21f0499d87c49977499496793fd028e447405287b1015602547108ed1201632ec7e69255229e) (ReplayFast.packedGroup 6 0x4fca794c7b50afe1f1288bd1170f6a15fc3e2511798ea445c6718ed11e52179493e938d210a393c8ac8da31e723bbc74b8831234e33646de9049248a1f12794c2d5209e338c77b82fb26961f0c71c8f6d25ee037472794150f623cd49c48f2926323adc3da91310f8247946ba860926a235bc6b193a2a22f338c52f9265142e494c8bd8e6518ea24dc9248e0d1cc6381c82c8a6f05aa354c8278ad720aa29e479090c3219217fc88b91c1210a47244f78a0d18c629ac78f90bf218242a48688b2322da1f14603857b0e6e15fc39f873d13ca3c3c73b8a6721b63c5471e93b119a23f243d892511dee0bec9a587c325ee03743889319267e00ec83d91310f823d0c95552518bfe1f1439b82d5271a494479c8e97205241f2928cc750bfe445c56b8ce314be499450b925322f6399449b92491c1a398c703905914de29e479091c1239227bc5068c6314d63c7c85f90a920aa430c86490c121a22c8c8b68c070f8a1cdc2bf89e51e1e39dc53390db1e2a38f49d88cd1210a3b441c6838f1dae50a4873941f24a20fac76e94051f7e0edc7a2525199c6297c53c9265142e1f142bf89e524a631d449b92491c1a445c8e091c9071a42147a38da324a23c7482d90ad05aa413c2ff8ad722f639947318e0720b229bc79089ef141a318c5358f1f217e42a482a90c3219243048688b2322da301c39b8f0f1cee299c86d8f151c7a4ec4668838f21ce037401c8ed122d6487459487c11dae47d484e8d4728524d1492c8b4f1c4649f45e4938d186a3ef411b8a9f21ae4c445a58e8121c242641d18f791846374490492e91be239b2870d41f0652330c7a290e102c63efc6559225034607049908c712802457c14d841d1c163bc2668cc0119c6421493e82d51792413c9c68c35199233446778f1305da31e47928c73268a45ac7a383111a8e368c8a38fb1213236ec7088dd0a22f1ed42bf87c4a71b3d849c691170f0a1e1c1fd82370f72338c3bf90ff0f6e1f1463782d50bfe1cdc8248ffb20f931be16a914f257e41f287fc7b921fe4c6a9c6c7c5222e1e1c671938d0f624a142d48f351e561e1463a87b524fa3b443c58f27209e0b548fa921d0f82070c0dd8c6f1b46351c3bf9125267637ac17d8dd71d660ca413d8cf71d26468c3dc91971d9646ac91a8fbb257e17a473d87cf196e373a9c6d38d270e1f0a9c6d1170e3a1f1288bc7c5222e4e349798c5b210a15fc3da5117a5e64e3462d92850f6245ac88b83f707f6499476887c50f5e34b48a787b5281a3ccc3e18e41283641929c6d2f324ca3b44671938d1faa1e0ca0c914f1f761ee411b82d50f8a34b43da930125aa0d7467f8e9307e2404c95a90190b624dbc65954198f8a3f543c18c75271a1ee411b92f324ca3b44a0c8df505aa4c0496a94089beb338c7ea878318ea37d43e7904f05aa3c4c9c687b9079a4bcca0c85b1283e1e2411b918b25a24c049988ce525aa0e841ae87c10f623a4c9968e7d06fe324c782518b8afe1ed26facce325e64e347ea8783283216c463a82d5209e1d143dc823724ca3b44980938925aa502477082d525aa4c04a0f87b9046e0d7484d8e93230237842c48dcf0f6e37d41e8918b19aa448aa04c2d5209e036c770933f06ba05fca0487c2a83342142bf87b49fab4bcc67185a91faa42143da857f0f893f5667192f324ca4e342d7941f0b524a143d88fd528321f3c82687b7229e3eec9f191650f7208dc7688f5d0f86428c3cb8e97256a3d7c8ee9205081a06b480987c51a5a4272902c7b705ee4d2c9028f8d221a385c8d84f5d99c64bcc2d49285270e1ec2a0ccce325e616bca0f9265271a16a494287b11faa453c7dd87b9079a3d7c11b92b51da250642068f5d05f61f0aa0cc1af0f8a34b47794f5da1464a143d89165046e103417b9205221a385c7ae87c4a70f0dfca0687c4a36346c48098c989fab1ebc3e2538da5e6338c9c68ecd0f6e3f549c390490f9d3f5667192f3271a16a48428ee10f894e369798ce30f061e243bd938d0f6e3f542d882d528323a347cd87c49eab453c2e391449fab1e0c7ea91671d1a1f3a7eacfd51c421e0c63a87470ef6413c16a8e8d20fa03843e79099257e4d2c7aa8ecea71b1e0c9798ce31c9e4c6c84287b50afe1f12979d2651da2338c79a92f3271a385c6ab8fe91e5a4e0c87594150ef6478c7eb50eba1d61f3c91587b6a1d73b449328f35271a385c9c18d5721d63cb4979935d0ec21e5c8f1859b19214e0e1fd83f7037548ae1d1938d24ca3b44915857f0f8948ae16a8f3523a60fec83e541999c617942f487b70f9e3a34a0c87969aaf4e3470b92f326ba3cd49328ed119c6453c8b3931b1f764afc3e787b71aae1f1416a8d2d24561ed48e9879707f60ffc1f99383078e070465187b11ae234649dd4cb7996232dc9df4d5799c64c6c8b387cf229e385c79a8ed121461e246ab87c30b5a0dfca0f8f6503820fec1f990010f6a4cbc3e2538da71a4cbc3e2538da71a4bcc9ae8c751e6a499476887b5200a4cac3d8806122324f0c019931708020fcc1ab835d1c66468c6588d0525ba328c16a914f209e4d1419491f51eda32a49db532b9da24d7479a8eb70f824bcc671928505aa4cac6ba904f22163e3c3c485aca65740143da8ce3250a1f149ae82d50a72151c7688f351d6e1f0497992652656389c89f8eeb005a50543db909d02c6)))) (q (q (ReplayFast.packedGroup 6 0x413c9c68eb70f8235d4996934524ca17fc960913f1db2372c3e2914d0f72393ca0a91590b0e151c79c8dc31e9241ec3e78daf081e4ee49f952c199c639bc9dd91170f6a4f0c3d88eb70f824cb416a904f1aea42146b492c10f6a05f416a934527764e342ff8fdd0f7208dc77687c51f7a1f3c6a18e97273e347a7eec2d5268a4eec67187b5210a39bc9c6941522b2161c7ee8eef1e720f1c11b8e972132082420793591fad4b0667187b5210a31d416a904f01ba4b0489e8207229a49942ff8dcb0f72393c2c385471b8649c46d6907aa7874eec3da908518ea39bc16a904f271a00cc9b981492786029c9328dcb0f7245648fb907ca7771ed48428c75222e0b54827837f06ee20a43e18ed127763f1c3d8803326e605249e1934f25d644dc05391f5222a426c91b87c124ca32c40ad8ef323a63234028933d268a3bdc1f783f505da43a48988f870c0a4e0299ec2d5267a40ba7e3c7b51da20dfc3e187c510520ddc671908518ea39bc88b82d51f4a413c6b48fc725d644dc96292e1258249942bd8c771e6a151c7138eb71d52460491b87c1191a1f3c0ad86091d8240b477b8d55250e4d1263bcce3209e31d416a87b51da23f1c96092eb258a42147378d6906fe1f0c4148377222e4e3463b8f470f72449c09f8eb70f8237a430491811e7a1f3a960ced92712389c6884fc7a7761ed4768837f0f860dec414837719c64214737911705aa3af401d933f0f823cd47e386091d8240b496092b926ea3b649c4913f1ec650542d68d0b202a42642c58d37227637346b990f6a7771ed4768837f0f860dec1bb9085222e0b547df93bb0f624f9489b8ebd00764cfc3e08fc70c124dd481653bb86ee1ed40198ed1277539be3db8e6f06ee1f149af87b519de00cc76893ba99df338c6778e6f0f8a413c16a87b710520dfc3e192f726963dbc05b9345071e3f343e7935f0f6a4214a14941f22d6351c6888ed725fa0fa41948cc306f6445c6a98fa50f6236542a391232302069c9f24cef9cde1f1482787b718ea4bdc9a582d506f60ddc88b938d1e7233bc2bf87b5210a3efc7e487b11e823b4489b4f419d7a3d0297bce6f0f8a31d43db911705aa413c7b692f701ba38e43d8857f1e830dfc3e182d50f6a00ec99f87c11f8e182481693751da24f92737ce6f0f6e0b548278f411d8a1f3c78983a31f153b1656b938d18ea413c3db8f411d8a08dc54f8a7919c6297c49b924922f239948e08cdb13aa1ee49298e0d239227bc5068c6314d63c7c85c90d120aa3c6c86482d526964d1405b9085179230d48698a171da241645378f21217642a492c8b231e5245b47e4803326e6052481d8cc919ce31e462d855d13ca44f47878e77268e1f146038a671e3a308c86d905b24123c546f94f29a10a4e348278ec5046e1ee43d892f505aa4d2c194934519863ca488b8d531f4a1f1477493491b294bd62c7853925e936567688eb70f821f143d892c501760b546ca8e311d7a3a2c88282931c66151c3e1820519413b1616a8ec5259138c63e087c50f6246ec7688d951d7a3a2c2298e331c621f4c6ea8fa29dd31f1463a82d526964d148e08ce3210a49245e48d531f4a2b5c49b938d186a297c76b91b91dde3ce46738ee9046e443c0db81a9082a439c3dc8ff3142e27f46f1857f0af6494c2c887c1165246dc4f290a118464eba7a0cce3210a1edc7948c75222e0b546a98fa5209e4e347b692f701ba1ec401d87c1265a0ca496287c51e82432c3e78faf1e7246bc74b87b90bd24d2476891a71b2a05fc7bb51a78f72469c8194d958f821ec48828d950de6151c30793bd272243cc70d8d3521c53ebe01d87c10f6e338c8b58c5b1f5e3b5c6a385471da24412865cc7505aa445c82787b71eda1ec406e803b0f824cb49a2802d00724214794938d0746432ca148c5b1f5e3b5c7b985411da2104c888909d21c1441691e91811bda4412865cf39081e432c2099006a77b1ec42a393bc9e831f148278c7505aa445c7b687b101ba00ec3e0932d06524b1497b90851e521f0c760902d1e8218249bf911126323ddc76c9374a63331d416a904f0f6e3db43d88ce325ee421406e803b0f823d042a38f3526323ed4304933722d649ac76a8ed11ade3b64378933920353ca616a838d1cde0d747bb532d9dee0bec99687c49cdf3b843e2511798ea0b54827938d24fa499488b87b9046e3b147378f290f6e439c71c8f6d01ba444470f838d05aa0d747bb51118f621edc3dc82372222316c7d78f351da23252888c7b9046e4e348d791110f860f446f78e1f9dc21f126f7c7b70f724cfc7df8f351bde0e9c7688e949e53445c9328f290f6a42143e287b51c3e0e341ae93009c3f1ed43dc823724fa4e347688e1f1f6e4444945905d07a21cdc90f92ce9c3f1ee476887b5046e49f476b8e951b9644fc68690209e5315fc3e25117a22e1edc7949159210a1ed42bf87c49e53445c63a8f2905da0bec3e18ef71da23e1c2bf87c49f0f1edc2f28ce30b0e0b5482787b524f2421475b94150f824e246ba8f87206a426483e4f87a4c21ec40198f6d018e3e1a930c7c10c124c6489891e524c2387c97b90f09e53338c88b87b71da217942c3927d18ea0b546a9904f271a4d1419492c51e5249e48428e4f282a45642ae938919ce3ce47778eb7205e3a5c41887c10f6244e47eb8d511b7a41ec7a18db524c2) (q (ReplayFast.packedGroup 6 0x398c703905914de0b547d08bc9209e415461987cd0f6a279479991c1210a34444f68f0f15ae47242d68d4724d650545068c631cea29e45358a671e424eac78f90db2186434485f912d219242a471e8b23276245b43e28f7d1b023c341d18eb324ba3e643e0923b20f6470c9fe8d27180e38429fec7c50f821bc416a93fd0f9a1d848f585e91d624b1c92b8d6d1b9936063e687cf0ec247ac74e87171b014afe3e193410f893e863e2932f0f960b547688e4525e21ed4799914f26363e847dd92bf0f6e1f3c8108f67230635c43e28e332682361c0b18ddf0f860de468b8d7b03814bc693287baa423484492487b69c8b39143e253aba2f239944ea8f0f13da28348608e7927553bee671905d282a4ff477d4e458f962164722932f0f69391672287cf25e20e8c63f8c8318fa321463a903f1dc23b4416a802d02d24cbc8a78f371c664c9c2dc91b8a5e339143e792f11dc21edc9278c75005a41743e682d519c63b4499793271e1a2f2456b931b154229dc52f8f61142e24dc8f991791cca40243dc91d7141642c45358f1f2172434459490551e36432482c8a6f1e4242ec854917113ca349c9c68c231cb23b5c9808c0706ba32044e58e33226e052409f87b123d24ca49d38dfb16ae48549d94c81a5e22ca482a8f1b219245c48f98937190a320463f8c7d1b3231ac0b891e9162227346fd8b1d1e1e3f0276bce450f9e4bc477087b7249e31d4016905d05aa338c768932f264e3c345e48b2915ae29dc52f905526362a8478d90c9126e47cc8bc8e6520123d8450b905914de3c8485d90a922e227948a78c85190231fc63e916b1dae4d042d6913d1c661f0c5ab85b5180e0d746cc93f7139a47a4632d3b31bf53b8663a82d523e6391469387cf25e22ca43e0904f1dc202fc6328c6718ba1edc53b8b11249e15fc56b8c75209e417416a80db1c4224dc8bc8e65139627548048f0d1792338c52f905513ca3cbc78789ed268e28348438e7f1cf2285c5378a6b1cea3c8478f8a67218642fc86090db219242a48688f1522de2c7471e8b3319c64e347688f09226e3cd48dc8ded20c216246e88c23216d39166718a5f20aa4e349788b290f5a391463a905d126e1f348f982d522f23994639904f17923b8405f8c6118ca319c62e87b714ee272c58880db20122754710857f0f6a27947978f0f13da4d1c56b8ebb141a301c73f8ed11e12285c73c8a6f226e3ccc0a49279237239d45358f210e8e1ec47288aa10b16299c78f90c321764e9c7048e83236e436c85c90c9215248548568df121aa43448b790cd24b22c7464e93b126222d346fd8c23169239647408e2a9dc303740168ee098e71eb463a82d5190a31fc63e8c831da24cbc8a7904d0f6a3eec3db802d207e05a49938e331df2507c8dc538d986a4e346194eeb977a0c445dd51b79e1a46dc3e750ad817e319453b89cb215947ce48e80c1123d4c9e3da8e21264e47cc06f52f18f960b6497887b506c23b4475b8eeb1e654bc62bf87c49b931f3438e8dc8a7a33c3c87d91791cca27544f68a0d1cf229ac78f90c121a239d453390db1e2a38f458f93d114de3c8485f90a924b2415486190c9164645b471187b915424a8c8eb8e5725e14b6698892d8a51b1cfc39e857f1da23c249468ebd21e542de6cd8e589f9b1d143e5905d0f993a469c687caa15b42b48e48e90a1f30e7c1ab90209f331ec40198f991c3243e47e6525da09e49729fec7cd23324ff296ccb4525b242dc5e68e5b1bf6396463991691e1a437282ed05d265e1f1282ec7c50f6a417467193bb229e3eec768938d1d2a1f0c8898f35264e04fc0a58ed70b62507c67c85e522ce3d549368e710f9d33e67b087b919f208dc72e927b24d9444e74a87c30f6a41749dd914f1f763d84768938d2226385c7198d0b233e33e468d8ca32686179495f806100b601546638cbf1a321edc3d8903f250a3dcc7a54e17a2264eec76887b520ba453c7dd8f6126de385c6929429283e38dc3dc93e3046e487c685913e9a4b4dbc9dd8d251dee41748a78f611da24e347778dcb02fa45dc79c87b91e161edc8ce92bf1f15385e3da80330f62338c9b78ebd27763b4475b905d229e3eec7b08e17193207043dc85e522ce4afc71b87b70f9e16b42d88ddf277e42bc9dc843d227e3c2c844909b21e1444e9dd8ed10f6a41748a78f61071a0d7489e936f1dde385c64c87b9257e444a777d3bb20ba453c9c68d251dee3bbc11b87b9257e444a74ac7b51d2a0e341ae93009d2b1ed482e93bb229e3eec7b08ed1271a3a5499f919f19f2179495f8f97194634647a5936f264e38ca7a5d42923723ce49b581c09d2b41749dd914f1f763d84768938d1a16467c67c85e522ce1edc3e7816902c64d0c74a8f4b0b8e50a48dc8f3926d6346a74aced1250a4c9c3d88d1b00a2015c7304cf999f21ee49f182371d2a507c99391b89a174eec8a78fbf0f6e4c6c3dc82371a1541769dd8ed106fe0ddc1bd87c50f8615fc3da933f1f7e1edc98d905ca67f1ed489b8ebd26de00cc01d933f19823cd48f8505d99c64eec3e2857f0f6a0dfc3e1837b10520ddc8a78fbb1da2417468591371d7a4dbc019803b1982383c8f853bba77615fc3e253bb9da24eec3da90851cde445c9c693c30f6235d476b92890f7208dc777932d26621f026bacce30f6a421473793c30f6235a49dd911705aa) (ReplayFast.packedGroup 6 0x1d5c7b587b71f46058c6894dcd8f761f2c67192850b524bc47998fa10f72450c64c87c51c321ec42a38f7f1f2641ec7958eb70f82317c3e686211b9a4b1c306906d0c5e43926e6c7bb0f96338c94292f11e663e843dc914319321f149a087c31fa616b46e6858b0f6e058c8fd506d8f821eec3e58ce30b5238643d88f7f20f61bc46a385471e924d043e18fd30b5a44bc8f6906d1a6634fc6a98ea322521d546e6873f0c1a43ca7c9cf9302da1eda751c7b10c4237343068ea31a5215ec7e5513fa50a4bc43dd87cb19c63ccc7d087b9228632643e293410f8638643d88f2b22e244fc7e98eb716521f046a385a90a8e470c4f287cd179216b456b8aa1142e475c7098e4d14be29bc86790c905aa24dc61991fb02ce058c4e687b714ee43ec91f858b1e42282c73290bb216227548548a6b13da45b49258a07217239d48688a6721b6435471e93b118463d8c77b912f20da44948278eb3260e4e7c78690b71a4d3bde6038ef7258e46dc6e692db1a9237ec9d78e591a4e413420d93449fa71f348cc8fd31b2247b29cfd3070f960b5420d8f62a60f2b5c7d08aa125e2285c3dc91d71c261eec3e58ce314be29bc799914319321f1470c87b11e5645c489f928526821f0c8fd816314ee3c8485d90a9126e27940b389cd21f6282c8588a6b249642e486892590f6e48fc73289d513da281c73a8a6721b6435471e93b1169e393486790c922da388c2d6858b197a3adc59487c10b52151c3e68bc9283e351c16a87cf260e3d247bf85f1273e3884922914724523a5c18a8de3258e3d7c7d3cfa723d947ee3e587bb19c64bc47998fa10f72450c64c87c51c321ec47958eb716524a142d4854726821f0c02a8dd70b5a507c6a3927d104e0b547228d1323f6326c7658eb30f9e32ac8d58ca71e92455c74b8f831fb63daa689c7bb1c8a4bc49a087c300aa344c3e58ce31c321ec479589e50b52151c5ab8fa10f722f2456b8aa1142e475c7098e4d14be29bc86790c922e20b5449b8c89051e48e49b58cc51cc22c443e7916f1efe45cc96f90fb141642c453590c5249642ec85c90a921a2496458e8b4d166639cc5a490df1caa2f3472d8e20a6d70ccc759904f26d54a169788f3322863e843dc92851da21ec464c8e190f8949f63e592f11e66450c7d087b90f8a49f49b78ed11a5a498c89e527da4fa1f0c3e287bb1e66450c7d087b920a24bc4799914323423b440e151a19da24bc47d087b9033e1f2c0cb917124fa1f0c6eb87bb1c8a06740c88d131792338c3d88f2b13ca16a42a385ad283e351c3e28b571e662b5c5508a1723ae384c7268a5f14de433c86482d5228624dc3e68c9923421f0459490711e2244bc9ca91ed1e4e449496f904f25d243ec765916f141638848588a6b218a42ec8548b21166e388c92590b921a22c745998b4f1ce645d45e68e5521be2d2459f923904ee09d407b833119563d7a925cf1f218e29dc53392491e1e39d2838cb290f821eec72292f11f421ee40ce81910f96338c3d88f2b13ca16a42a385ad283e351c5ab87c3142e475c52f917105aa24dc3e68ef723324b1c90891791cca39ac50590b114d641c476587cf1e923dfc3e78ef70f7206740c88e4524963acc92b93db276e46ac91e8ca9194e1df47af8fb11f063da2838cad71f422a849788a170f72475c7098e4d0f761f2c6718a5f14de433c86490c5217642a48b68e45033a06446898bc90b5a1f348278123229e41c491c8db325b645cc78f8b2121722cdc8688b4d163a39cc5998b4921be39545e68e5b1c7638866198c23275d49f69a087c49ed71edc05d82431ed5450e8a192850f6249f48978e210f9a428c3e183790f8a4cbc3da8ed11e664dbc79187cb1a1238ca8a1d2f10f9a49f489790a30f860de41be8b57258e46649088c070f8a450c8b889371f421ee450b8c331e6a06cc11981b514be1eec56b8cb50b5a351ca0f87cb184615fc3da89e51d5a3adc3e08de92386402c3db909d1f7e361c9ff914f1f763be49df80cd0f9e31a488253ff95421ee48eb8e1314de45e47328e6b141642c47878e7514da431485d90a914ce431c85c90d124b229e486d90d51c7a4ec45a78e73163e393486790c922da388c5e4904f27fe254470691c925464c445a590df25b22cfc1398328a0174bc47d087b91e6a2b5c5508a1723ae384c726823314be29bc86790c922e224dc3e6927d225e4b1c8cc921122f239943e287bb0afe27947358a0b2162428c3e1837906fa1ed47568f0f1cea29b486290bb215245b453390c72172434492c8e2303661f2c0da8eb716521f042bd85830b5a32d45ab8bc90b1637348db92db163a2ccc5a78e73201645d46a48bcd1c7a395486a90df21b62d2453b8db323de453c7e48fa527fe2544850500b8f8a3e843dc8f3504661eec6a387cd24fa44bc85187c306f21f2c2bf81b3036a3adc6f491c30f82308c65a8c07186637ec72c8d27209a3dfc989923c9e6b1eec3e58ce30b523cd43e592f10f8a49f43dd8cb50f9a44bc85187c30ff60de41be8fa10f723b442bf900b0f6a3a4c9ee913f1a1a3d8a8b8cc750f7545b68b691711c3a2c827d0cfa10f76338c3e54d939b26366a7d0c7bb0f963e8495f87b70b0e3b34a0a85e51df6392c84292f9225e4e543da8da31d4d4afe95f857f0f894afe95f8a5f25e2285c929917b1cca31d449b92491c1a))) (q (q (ReplayFast.packedGroup 6 0x29ac4ea8dfb21523c7c4f6916d2172281c8688e7524b2299c86d90d51c7a2c7c9d88d49193a4b6c82092a323be4724706921123324a948a251798f9649f482e87cd0e8e31d416a938d18462f24768928520aa24dc83a92491d1a45e43e78e6515ae453c9978f6122ce41343da89e5142e2a8453c91c11cd63a0492093af20b23c6c78793ab261a29bc8648e7521a23c8453390bb21b642a486a916d24b238f47118b1f27622d3c7d68eb7165248a46ae91df1c1a47249518c9d17763bac9b0902f1e662d5c9e84fada50a415478d90c922da47048b58149029604fc3d88fad265240e47008bbb177a1b148ef5239a4724fdc6ed4e918afe1ed285ed0bd0afe1ed285ed27d250a41545508c750f963a3453b8f1b0f72475c3db923f1cca402473f8a6f1e4242ec85e8a0b05aa3a04759831706360c347488c331846500c7e68f0d2482301c5e48ed122d639146eb90f926624b44980902f261a2b5c75d8b290836105c20c835d0f6242a42bd857f142e349c5ff8e9327f235a48b689e5216239644ea8a6b1bf627b478f8a07218239d48688a6721b6435471e93b11a92366c8208dd11baa37b49b68eca9d033a04594904f18ea3d8450b8d2d13ca1ed48a78ad7102649046038bc924fa4a1482a916b126e3f343a38e910f96308c61990fb0f6e29dc91f85f1263639943e78d270f722a847358f0d229239648eb8f1b20b20d7450590c914de4fe466b90b11e4227546fd8a6b217627b478f90a9140e43048b68e7521a2299c92c90db21aa38f458f93b1193a35246c992a325b647248ef8ff91c1a2474908902b019246649098e8705ea3b1c6e88257244d43ee93e8e911866308c3e5874718ea2b5c4098bc9250a41548b5893720ea49248e08e8d1e1e43ec3e793af1cea41642f885e914ce29bc53c87b91542436c79090cf2756475c86a90bb219243446fc8e3d24b245b458f93b11c462d3c9148d5d23be38348e492a3193a2eec8f0936106463ccc3e18b57263e395a740cd2d0f6a49f48b59330a4831f042bf8e78a3ff47fc3db4e798f6a49f48b5933099b745e47328cdb1cfe29bc79090bb2152282c73c8a6b1e3e42e48689259169a415478d90c922da388c73a8a6721b6435471e93b124522d246ae92411d02477c8e3901f166239b293ed27d20ba1f2a965d2cb0f89366e3e08b291b3541d683a92cd0f9641743dd51e5a3ca47b2966c7bb10b21f1283ac7cd0f7641d43d787c4a0eb1f1456b907515424b3450b87b923ae384c3e587bb19c6297c5378d5b22f6399463a8937249238347318e0725e228349d68a6b218a42ec8548a071cea299c86390b921a21f3493e8745233230cc7d08b5724264b7c8e48e8d0f9e1d7c7ec8bc92692496456b8aa10f72475c7098e4d0f961eec6718a5f14de433c864916d1846357c6ac91b713ca3c749d7905b21b2435471e8b1f234a32745a092a31b1229e439b8fdaa0eb1f2c3dd907524fa1f3474687cf279a413c8b353cd8f9a41d493e8d5f1ab23e843e18e8d05aa1f3c9688eb321324f3283ac7bb20ea1f32966d2650f7541d63d787c49f433e843e687bb0f8a3ccc83a875f259a1f2a7d0c7c50f761f2c42c905c9e671f343d78dc8a5e327b44f789e323824722942d40314bd4b8e16492e2a4fb1eec93e87b50afe1f1293eced124fa1eec3e58ce3250a16a49788f331f421ee48a18c990f8a38643d8924b1efe41ec6a385471e9245c47958f931c663af489f93410f863f4c75b87c113ca2d5c62f87cd0b5a0b5449b8a17186647ec6438c8b283e3eec97d8241229e3acc3db85831f4a162c3ab914723524b1c306912f23da3a8c946541f95ae2a843dc91d71c2639343dd8ce314be29bc86790c9139643ec50590b114d6431485d90a922da01546eb8bc9283e0b5492287b714f23e7c77c915524920edc06680cb016e308c90593af065209d413d8b3f21fa31e49d952459e92507c3dd87b90b1617c48268757248a413c8a38e971d660c547af91a91bc64b1c7d3527da4963e4c3e587c526821f0c3dd8ce3250a16b4a0f8fa10f7249f441382d523f609246ed93bf083e41348278eb2a4972b5c7d08aa125e2285c3dc91d71c2639343dd87cb19c6297c53790cf21923ccc8a18c990f8a38643d88f2b13ca3e4c4e590fb141642c453590c5217642a48b69171126e492c85c90d1227e301c76c928526821f0c7e98eb716521f046a385a90a8e470c5ab87cd179216b4a0f927d104e0b5461987cf1a4e3c348fd82491bb64efc79d923f1cca308c4ea8e5913da37ec5038e7514ce4ba48928dd1225e3a748a68dc5258e4c4c5a09211229e36cc9d952e99e1a49647118bc90f76507c56b92e9163a2ccc5a78d9b1ce638f48ba90d5179a436c72a8a771b66437c1d182191bfe2d2405b8b3f04ea4b9a7c9c7cb227e301c1ae928525e21eec6718f331f421ee48a18c990f8a4d043e18fd322e238643d88f2b1d6e2ca43e08d470b52151c8e189e500aa375c5ab8bc915ae2a8450b91d71c26393452f8a6f219e432449b8c331f261f3c6938f0d23f6321c6458cbf02b6059c0b18cbd27ee41148a989cd14ee37b4186907b237a308c9748e5922de31927c9c7cb227e3b643dd8ce325e23ccc7d087b9228632643e28e190f623cac75b8b29250a16a42a393410f8601546eb85ad283e351c7a48f7f20f63e4c6e691292132) (ReplayFast.packedGroup 4 0x43e493c902f15ae3aec8dd93891652426420b841b08320d749a387b10afe285c81a8bff1a4e4fe473f89e520f239645378dfb1e42430c85f90c9215245b48cc92111c8a2d5c851866324c146663e6919920be38548f28da69c8b49f49428c75126e391485093b3153e3a4c91c507d8bfe45e277fce910f960b548bc904f0f9e3bfc759927d22d641f484c938920ba1f343a38fcd0bfe49948188777230149963e58c750f9e0b54932917924fa45ac980835d209e3bfc759907d25aa3b447228de119c648dc9b98ce502923db41bc830f262e3ae48d181a3276d46063e791811e924b148a392e32609338e3d887cb20ba1f3463a87cf19c615fc4f29265142e3bfc8bc925d16522b5c93e916b26024d1c842938d18464ebc920874717924a1449b8de11b3a4bd46b4923715421edc53c921520ea49247878cda9dff49f48b58c750f960b5483e9099271249047e6905d0f9a45e48278ed10f864cec38e8eff0f624b2c2ff87b502923db40198e33040a3aaa8bcd1790f6e31d491f8e65201229dc3e5927d20ba1f343a38fcd05aa4e346118bc9250a41548b5893715ae453c9978f61209a4c6c2f785ed0b061ed44f28a170f9e349c3dc8aa1180e3a0492090591e1a39648eb8f1b22924c3473c8a6f141643241ae8b291e4242c49fc8cd72176)) (q (ReplayFast.packedGroup 2 0x41f474892d11aa64e2484c87c32676372438e86630f6245347b68ce5029200cc6df8de7256e47fa6a9c7cb24fa31d482e87cd1dfe3a343db91791aa641f47d290bd0b0e494c16a904f1d660c6c186923f1cca402453b8f0d180e49043a38fcd271a308c5e48ed1250a41548b58937210a375c92e92d12602) (ReplayFast.packedGroup 1 0xf7649f442c87c4a4fb1f1493e8c751da245e482787cb20ba0b543e68fcd0e8e490477f8e8d0f6e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x100000100000000112200000000000100010002000000010100200002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x100000100000000112200000000000100010002000000010100200002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x100000100000000112200000000000100010002000000010100200002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 45, 56, 64, 97, 112, 128, 177, 181, 184, 188, 224, 248] 0x100000100000000112200000000000100010002000000010100200002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 32 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 31) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 31 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j0.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 88 ≠ false
    have hv : Q7.OrbitH7.ext p d 88 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 23) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 112 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 124 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 59 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
