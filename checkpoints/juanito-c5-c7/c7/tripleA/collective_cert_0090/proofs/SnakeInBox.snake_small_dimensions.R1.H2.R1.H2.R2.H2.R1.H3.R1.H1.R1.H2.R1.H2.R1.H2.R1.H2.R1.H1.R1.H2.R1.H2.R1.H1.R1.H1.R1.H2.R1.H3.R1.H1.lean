import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0xb155b2b4)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0x1961342580b) (leaf 0x10960b414)) (leaf 0x1be3746d8d3))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x12681c)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x13f84e)) (leaf 0x1f23d474879)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x120890)) (leaf 0x15a29451885)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x11f637270)) (leaf 0x1f23a4738c9))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xf3de03be)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0xfe1ec3b83f) (leaf 0x14c868)) (leaf 0x3205404805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0xbc571238)) (leaf 0x1422744a81d)) (.fork (.fork (leaf 0xba15429815) (leaf 0x113e2026a)) (leaf 0x1c237c6c8a1))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x129822)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0x1021e434859) (leaf 0x1458da)) (leaf 0x1fe3dc6f8bf)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0xd4da2342)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x13c848)) (leaf 0x1e23b4748d1))) (.fork (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0xfddf425e)) (leaf 0x1b635c69853)) (.fork (.fork (leaf 0x18e23c43883) (leaf 0x1816fb2a8)) (leaf 0xfa1b42e84d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(prev h 0 3 (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(prev h 25 4 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 124 [122, 116, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 31 6 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(prev h 19 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(up h 63 [61, 59, 31] (by decide)),(pinD h 51 0 (by decide))⟩,(cycle h [2, 4, 10, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(inc h 3 4 (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 28 4 (by decide))⟩,(up h 112 [111, 108, 80] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 127 [123, 111, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(prev h 10 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 120 [118, 116, 104] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(inc h 22 2 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨⟨(up h 67 [65, 71, 99] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [38, 46, 54, 62] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x11b886)) (leaf 0x1b22e44c819)) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x10de14266)) (leaf 0x1fa3846e85d))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xe25bd24e)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x142854)) (leaf 0x1fe3ec758bb)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0x122894)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x125643274)) (leaf 0x1fa3c4768ad))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xf8dea25a)) (leaf 0x370680cd1943104604c)) (.fork (.fork (leaf 0x1021f43c841) (leaf 0x1736df2a0)) (leaf 0x420740c815))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0xc1d7c23c)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1378be)) (leaf 0x1ca38c51863))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xeedd63aa)) (leaf 0x400608bc1702c050040)) (.fork (.fork (leaf 0x1f61f43d83b) (leaf 0x148860)) (leaf 0xc3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xd95ab354)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x13065927a)) (leaf 0x1fe3e47b877))) (.fork (.fork (.fork (leaf 0x18e15c24847) (leaf 0x104e02262)) (leaf 0x1f23846c8d7)) (.fork (.fork (leaf 0x1a625c4a893) (leaf 0x2b3)) (leaf 0x1822e450899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 76 [92, 108, 12] (by decide))⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 26 6 (by decide))⟩,(up h 110 [112, 126, 46] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 14 3 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 33 4 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 20 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨⟨(up h 64 [62, 60, 32] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [10, 12, 14, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(inc h 5 1 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(prev h 17 7 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 61 [62, 29, 125] (by decide)),(pinD h 47 0 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 11 6 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 36 5 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 24 2 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩,⟨⟨(up h 73 [74, 75, 105] (by decide)),(start h 1 (by decide))⟩,(cycle h [76, 80, 92, 96] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0xb4561234)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1338b6)) (leaf 0x1fa3846e8db))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0xdfdb836e)) (leaf 0x1f23045c8b5)) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x13a66d280)) (leaf 0x4007c8f61d03605c078)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x121892)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x12263d272)) (leaf 0x1f63bc758e3))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x12d8aa)) (leaf 0x1d236464849)) (.fork (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x14e86c)) (leaf 0x11e22c0780b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0xbed7623a)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x13683c)) (leaf 0x400708dc1b034050060))) (.fork (.fork (.fork (leaf 0x820c414811) (leaf 0x12a824)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x150e9a28c)) (leaf 0x42004)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0xd75a7248)) (leaf 0x16e2cc51893)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12d6534a4)) (leaf 0x1fa3d45a875))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0x1015fb260)) (leaf 0x3d06e0d81aa3104a054)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x1887092ac)) (leaf 0x1021f43c875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(inc h 1 2 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(prev h 13 5 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(inc h 39 4 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(inc h 32 5 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [108, 116, 36] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(inc h 4 2 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 8] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 45 7 (by decide))⟩,(filled h 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(inc h 11 2 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 35 6 (by decide))⟩,(up h 122 [126, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 23 2 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [58, 60, 62, 64] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0xba56d2d8)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x110e1a268)) (leaf 0x1fe3846f89f))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xe5dc4250)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xf21dc3a859) (leaf 0x145e84286)) (leaf 0x1fa3d4768dd)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0xd2d9e244)) (leaf 0x1da2c4568a5)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x128e4a276)) (leaf 0x1e23bc7386f))) (.fork (.fork (.fork (leaf 0x18210418821) (leaf 0xfb5ef3dc)) (leaf 0x1e2384688cd)) (.fork (.fork (leaf 0x3105209411822042804) (leaf 0x17a6ed2a4)) (leaf 0x1c628c31823))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0xc4d82302)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0xc216424819) (leaf 0x1388c0)) (leaf 0x1de3a4738e3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xf15db256)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14a864)) (leaf 0x2702e03c04005006)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xdbdb024a)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x13365f27c)) (leaf 0x3ec3f87b8f21cc3585b076))) (.fork (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x106e0640a)) (leaf 0x1f23846c8c9)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x1fe3ec5f8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(prev h 2 7 (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 27 5 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 15 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 60 [59, 58, 44] (by decide)),(inc h 42 6 (by decide))⟩,(up h 126 [122, 118, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(inc h 9 7 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 34 4 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 96] (by decide)),(prev h 21 4 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩,⟨⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(prev h 5 7 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 49 0 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 12 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 37 4 (by decide))⟩,(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(prev h 24 6 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0xb355f2bc)) (leaf 0x13a25442815)) (.fork (.fork (leaf 0xba1342580d) (leaf 0x10a60d418)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xdedb636a)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0x1de1fc3784f) (leaf 0x137e6827e)) (leaf 0x1f23a46c879)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xcad8e240)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x139842)) (leaf 0x1f23c4748c9))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xf4de23c2)) (leaf 0x1ce32463887)) (.fork (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x14d86a)) (leaf 0x11e21c07807))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0xbdd742e6)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x114e2226a)) (leaf 0x1c237468861))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xe9dcc252)) (leaf 0x1fe3045f83f)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x14685c)) (leaf 0x4007f8fa1dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xd5da4346)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x12c6514a0)) (leaf 0x1f23d4728b5))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0xffdf825e)) (leaf 0x1ba354698c5)) (.fork (.fork (leaf 0x110189) (leaf 0x1558fa)) (leaf 0x1fe37c3f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(prev h 0 7 (by decide))⟩,(up h 74 [78, 66, 10] (by decide))⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(prev h 25 6 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(prev h 13 3 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 55 [63, 39, 119] (by decide)),(inc h 38 6 (by decide))⟩,(up h 124 [116, 108, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 7 5 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 19 5 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩,⟨⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(pinD h 52 0 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(prev h 3 7 (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 28 6 (by decide))⟩,(up h 112 [110, 104, 48] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [96, 127, 31] (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(prev h 10 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(prev h 35 4 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 22 6 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩,⟨⟨(bitC h 3 1 1 (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [47, 63, 111, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0xb85692d0)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xa213424811) (leaf 0x134838)) (leaf 0x1c237c6d85f))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xe45c124e)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x142e7e284)) (leaf 0x1fa3ec7a8ed)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0xd1d9c244)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x13b846)) (leaf 0x1da394668ad))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0xfa5ed25c)) (leaf 0x1c2344678c9)) (.fork (.fork (leaf 0x14622c42883) (leaf 0x176ee62a2)) (leaf 0xc216410819))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0xc3d8023c)) (leaf 0x1c230450899)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x11b62f26e)) (leaf 0x1ea3b4728e3))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xf05d9256)) (leaf 0x400608be1782e058040)) (.fork (.fork (leaf 0xfa1ec3a86d) (leaf 0x157ea8290)) (leaf 0xf3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x12589a)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x13165b27a)) (leaf 0x1f23dc5b877))) (.fork (.fork (.fork (leaf 0x109147) (leaf 0x105e04406)) (leaf 0x1c23646a8c9)) (.fork (.fork (leaf 0x1a62cc4b893) (leaf 0x2bb)) (leaf 0x17e2ec5b8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(prev h 2 3 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 14 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(inc h 41 7 (by decide))⟩,(up h 126 [125, 122, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(inc h 9 5 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(inc h 21 2 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩,⟨⟨(up h 65 [66, 69, 81] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [12, 16, 44, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(inc h 5 5 (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 30 5 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(inc h 18 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨⟨(up h 62 [61, 58, 54] (by decide)),(inc h 47 7 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 36 7 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 4 (by decide)),(prev h 24 4 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩,⟨⟨(up h 73 [75, 89, 105] (by decide)),(start h 5 (by decide))⟩,(cycle h [89, 91, 93, 95] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0xb5d642c6)) (leaf 0x1422644b819)) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x10ce12266)) (leaf 0x1c23746a89d))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0xe0dba372)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x13be704de)) (leaf 0x4007c8f61e83a06c0b8)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xce595242)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x13a8c4)) (leaf 0x1da3ac668ad))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xf7de825a)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0x1021fc3e841) (leaf 0x14f8ee)) (leaf 0x15e23c1780f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0xc0d7a2f2)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x117e2826c)) (leaf 0x3846f0dc1b034050060))) (.fork (.fork (.fork (leaf 0x6e0cc11813) (leaf 0xecdd23a2)) (leaf 0x1822fc5c841)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x153ea028e)) (leaf 0x5b036)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xd85a9350)) (leaf 0x1722d459895)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x13d8ca)) (leaf 0x1161f5))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0x1035ff260)) (leaf 0x1be35c698c7)) (.fork (.fork (leaf 0x19a2b446885) (leaf 0x18c7112ae)) (leaf 0x16a2944a885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(prev h 1 5 (by decide))⟩,(up h 76 [75, 80, 12] (by decide))⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 26 4 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(prev h 13 7 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(prev h 39 7 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 8 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 20 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(up h 64 [63, 62, 32] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(prev h 4 6 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 29 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 9] (by decide)),(prev h 17 3 (by decide))⟩,(up h 96 [95, 92, 32] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(inc h 46 6 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(prev h 11 4 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 36 1 (by decide))⟩,(bitC h 57 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 23 6 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩,⟨⟨(up h 70 [66, 86, 102] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [66, 74, 82, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0xbb56f238)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x1358ba)) (leaf 0x1c237c6e8d1))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xe75c7250)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x1f21e43b859) (leaf 0x148e8a288)) (leaf 0x1fe3ec778df)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0xd3da0246)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0x10aa13) (leaf 0x129e4c276)) (leaf 0x114a27))) (.fork (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0xfc5f13e0)) (leaf 0x1e238468851)) (.fork (.fork (leaf 0x2904a08c11021441004) (leaf 0x17def42a6)) (leaf 0x19231c24847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0xc758730c)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0x1b216424819) (leaf 0x11e635270)) (leaf 0x1de39c718c7))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x12c828)) (leaf 0x1ca35462885)) (.fork (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x14b866)) (leaf 0x3906a0cc19021022)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0xdcdb224a)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x13466127c)) (leaf 0x1f23dc7a879))) (.fork (.fork (.fork (leaf 0x19613c2684b) (leaf 0x108609264)) (leaf 0x1f23846c859)) (.fork (leaf 0x16a2744a893) (leaf 0x119802))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(inc h 3 2 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 112 [111, 110, 104] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 60 [59, 44, 124] (by decide)),(inc h 43 5 (by decide))⟩,(up h 127 [125, 119, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(inc h 10 2 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 34 6 (by decide))⟩,(conC h 9 (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [35, 36, 99, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(prev h 6 5 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(inc h 31 4 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 98 [106, 114, 66] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(pinD h 50 0 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(inc h 12 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 37 6 (by decide))⟩,(up h 124 [123, 122, 60] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 25 2 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 0 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0xb255d2b8)) (leaf 0x16a2744a885)) (.fork (.fork (leaf 0xa21342580d) (leaf 0x109e0c416)) (leaf 0x1f63746d8d3))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xde5b524c)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x136e6627e)) (leaf 0x1f23d45c879)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xc9d8c240)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x11fe38270)) (leaf 0x1e23a4728c9))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xf45e13c0)) (leaf 0x1ae32463887)) (.fork (.fork (leaf 0xfe1ec2f83f) (leaf 0x1656c3298)) (leaf 0x11221404805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xbcd722e2)) (leaf 0x1ba2744a88d)) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x11462126a)) (leaf 0x1c237c68861))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xe8dca252)) (leaf 0x1fe3045f8af)) (.fork (.fork (leaf 0x1f21e434859) (leaf 0x14ce9228a)) (leaf 0x1fe37c5f87f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xd55a3344)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x12be50278)) (leaf 0x1fa3e47a8b5))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xfedf625e)) (leaf 0x1b634c49853)) (.fork (.fork (leaf 0x3103205409812022443008) (leaf 0x181efc5f6)) (leaf 0x1ae34c2b853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(prev h 0 5 (by decide))⟩,(up h 74 [78, 66, 90] (by decide))⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(prev h 25 5 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(inc h 13 2 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(inc h 38 4 (by decide))⟩,(up h 124 [122, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 7 3 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 31 7 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 19 4 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩,⟨⟨(up h 63 [61, 47, 31] (by decide)),(inc h 51 6 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 3 5 (by decide))⟩,(up h 78 [74, 70, 110] (by decide))⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 28 5 (by decide))⟩,(up h 112 [111, 104, 48] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 16 2 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨⟨(up h 60 [52, 44, 124] (by decide)),(inc h 44 6 (by decide))⟩,(up h 127 [111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(prev h 10 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 35 3 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩,⟨⟨(low h 68 [67, 72, 76, 84, 100, 4] (by decide)),(prev h 59 7 (by decide))⟩,(cycle h [41, 43, 105, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0xb7d68236)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x10e615266)) (leaf 0x1fa3744e85d))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0xe35bf24e)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x141e7c284)) (leaf 0x1fe3ec5d87b)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c817) (leaf 0xd0d9a244)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x126645274)) (leaf 0x1e23b45686d))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xf95eb3d4)) (leaf 0x1de37c6788f)) (.fork (.fork (leaf 0x1021e430841) (leaf 0x173ee05be)) (leaf 0x13a2540e815))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0xc2d7e23c)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x11a62d26e)) (leaf 0x1ce38c51863))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x12b8a6)) (leaf 0x400608be1782c050040)) (.fork (.fork (leaf 0x1021f43d875) (leaf 0x1576a7290)) (leaf 0x6604c)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xd9dac356)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x130e5a27a)) (leaf 0x1f23dc738b7))) (.fork (.fork (.fork (leaf 0x18e12423807) (leaf 0x105603404)) (leaf 0x1f23646b8c9)) (.fork (.fork (leaf 0x1a62cc4a893) (leaf 0x2b7)) (leaf 0x1e23b4588ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(inc h 2 2 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 26 7 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(inc h 14 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 41 5 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 44, 76] (by decide)),(inc h 9 3 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 33 6 (by decide))⟩,(up h 118 [120, 86, 54] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 20 7 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩,⟨⟨(up h 64 [60, 48, 32] (by decide)),(prev h 55 7 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(inc h 5 3 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 30 3 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 62 [61, 64, 58] (by decide)),(inc h 47 6 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(prev h 11 7 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 36 6 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 3, 99] (by decide)),(prev h 24 3 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩,⟨⟨(up h 73 [74, 89, 105] (by decide)),(start h 3 (by decide))⟩,(cycle h [86, 88, 118, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0xb4d622c2)) (leaf 0x16e25c49817)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x10c611266)) (leaf 0x1c23746a8cd))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0xe05b9370)) (leaf 0x1f23045c899)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x13b66f280)) (leaf 0x4007c8f61e83a05c078)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0xcd593242)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12363f272)) (leaf 0x1e23b4758ad))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xf75e725a)) (leaf 0x3a06c0d019231844048)) (.fork (.fork (leaf 0x1021fc3e879) (leaf 0x16ced229c)) (leaf 0x12223c0880f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a04406805) (leaf 0xbfd7823a)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x116e2626c)) (leaf 0x400708de1b834050060))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xec5d1254)) (leaf 0x118a2f)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x1478de)) (leaf 0x54028)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0xd7da834e)) (leaf 0x10f1b3)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x12de544a6)) (leaf 0x3e83f07c0f51e43906a074))) (.fork (.fork (.fork (leaf 0xaa13422805) (leaf 0x1025fd260)) (leaf 0x1b235c698c7)) (.fork (.fork (leaf 0x15a27446885) (leaf 0x15787e)) (leaf 0x19231444885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(prev h 1 3 (by decide))⟩,(up h 75 [73, 91, 11] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 26 3 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(prev h 13 6 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(inc h 39 6 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(inc h 8 3 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 32 7 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 20 3 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 64 [63, 62, 60] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 38] (by decide)),(inc h 4 4 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 29 3 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 17 2 (by decide))⟩,(conC h 11 (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(pinD h 46 1 (by decide))⟩,(filled h 19 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(prev h 11 3 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 35 7 (by decide))⟩,(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 23 4 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩,⟨⟨(up h 70 [66, 78, 86] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [66, 68, 98, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x11c888)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0x1a615429813) (leaf 0x111e1c268)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0xe65c5250)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1021e43b859) (leaf 0x144858)) (leaf 0x4007e8fa1e83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x123816)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x12964b276)) (leaf 0x1fe3c4778af))) (.fork (.fork (.fork (leaf 0x18220420821) (leaf 0xfbdf03de)) (leaf 0x1e234464851)) (.fork (.fork (leaf 0x3105209411021441004) (leaf 0x153876)) (leaf 0xfe1dc1f837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0xc6585308)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0xf216424819) (leaf 0x11de34270)) (leaf 0x1d239c718c7))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xf1ddc3b6)) (leaf 0x19231442845)) (.fork (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x15e6b5294)) (leaf 0x3905a0ac15021012)))) (.fork (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0xdc5b124a)) (leaf 0x1ee2fc5b8b3)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x133e6027c)) (leaf 0x1f23dc7a8e9))) (.fork (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x10760740c)) (leaf 0x1c236464859)) (.fork (leaf 0x16a2644a893) (leaf 0x1f23a46c8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 27 7 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(inc h 15 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 34 5 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩,⟨⟨⟨(up h 32 [16, 64, 96] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩,⟨⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [27, 31, 59, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(prev h 6 3 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(inc h 31 3 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 18 6 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(inc h 49 6 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(inc h 12 5 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 37 5 (by decide))⟩,(up h 124 [123, 122, 116] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(prev h 24 7 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x11a884)) (leaf 0x1aa2d44a885)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x10ae0e41a)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xdf5b736c)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x140850)) (leaf 0x1f23645c879)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0xcbd90240)) (leaf 0x15a29442825)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x12163b272)) (leaf 0x1de3b4758e3))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xf5de4258)) (leaf 0x19231c43847)) (.fork (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x168eca29a)) (leaf 0x1322240c809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x11d88a)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xb215c29847) (leaf 0x11562326a)) (leaf 0x1c236468861))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xeadce252)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x14fe9828c)) (leaf 0x4007f8fa1ec3b85f07e)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xd65a5348)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xea19431845) (leaf 0x12ce524a2)) (leaf 0x1f23d45a875))) (.fork (.fork (.fork (leaf 0xaa12422805) (leaf 0x130830)) (leaf 0x1ea354698c5)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x1857032aa)) (leaf 0x1ce38c33863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 74 [66, 90, 106] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 25 7 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 124 [108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(inc h 7 7 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 32 3 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 19 7 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 52 6 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 28 7 (by decide))⟩,(up h 112 [108, 104, 48] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 45 5 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 10 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(prev h 35 5 (by decide))⟩,(up h 122 [124, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 2] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [49, 51, 113, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0xb956b2d4)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xc214426811) (leaf 0x10fe18268)) (leaf 0x1c237c6b85f))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1288a0)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x10a177) (leaf 0x1438d6)) (leaf 0x1fa3ec7687d)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0xd259d244)) (leaf 0x1da2b45588d)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x128649276)) (leaf 0x1e23bc7586f))) (.fork (.fork (.fork (leaf 0x1821041f831) (leaf 0xfadee3da)) (leaf 0x1c2344668c9)) (.fork (.fork (leaf 0x12621441803) (leaf 0x152874)) (leaf 0x13a26c0e81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0xc458123c)) (leaf 0x1c230450821)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x11c63126e)) (leaf 0x1ea394718c5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xf0dda256)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x1fa1f43d875) (leaf 0x15aeae55a)) (leaf 0x7e07c)))) (.fork (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0xdb5af24a)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x13e84c)) (leaf 0x1fe3dc738b7))) (.fork (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x106605408)) (leaf 0x1c23646a899)) (.fork (.fork (leaf 0x1a62cc4d893) (leaf 0x2bf)) (leaf 0x1822fc5c8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(prev h 2 5 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 27 3 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(bitC h 58 0 4 (by decide)),(pinD h 42 1 (by decide))⟩,(up h 126 [125, 118, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(inc h 9 6 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 34 3 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 96] (by decide)),(prev h 21 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨⟨(up h 65 [66, 73, 1] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 5 6 (by decide))⟩,(up h 80 [96, 112, 16] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 30 7 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 18 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 62 [61, 58, 126] (by decide)),(prev h 48 6 (by decide))⟩,(filled h 61 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(inc h 12 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(prev h 24 5 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩,⟨⟨(up h 73 [77, 89, 105] (by decide)),(start h 7 (by decide))⟩,(cycle h [91, 92, 95, 96] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a05406805) (leaf 0xb6d662ca)) (leaf 0x1b22844c819)) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x10d613266)) (leaf 0x1c23746689d))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x12789e)) (leaf 0x17e2ec5983b)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x13ee764ea)) (leaf 0x1fe3f47d87b)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b815) (leaf 0xcf597242)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x124e42274)) (leaf 0x1e23b4728cd))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0xf85e925a)) (leaf 0x1da374668cb)) (.fork (.fork (leaf 0x1021fc30841) (leaf 0x1706d929e)) (leaf 0x3205c0a813))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0x11e80c)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xf21842c857) (leaf 0x118e2a26c)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0xeddd4254)) (leaf 0x1822e458841)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x1546a128e)) (leaf 0x60040)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xd8daa352)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x12fe5827a)) (leaf 0x1fe3e47b8d7))) (.fork (.fork (.fork (leaf 0x18e13c24847) (leaf 0x131832)) (leaf 0x1be35c69897)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x158900)) (leaf 0x1da3345688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 10, 18] (by decide)),(prev h 1 7 (by decide))⟩,(up h 76 [80, 108, 12] (by decide))⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 26 5 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(prev h 40 6 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 76] (by decide)),(inc h 8 7 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 33 3 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 20 5 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩,⟨⟨(up h 64 [63, 48, 32] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [9, 10, 11, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(inc h 29 7 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(inc h 17 5 (by decide))⟩,(up h 96 [92, 88, 32] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(inc h 46 7 (by decide))⟩,(filled h 31 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(prev h 11 5 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 36 4 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 99] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 63 1 (by decide))⟩,(cycle h [70, 86, 102, 118] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0xbbd70238)) (leaf 0x13a26c4a81d)) (.fork (.fork (leaf 0xea1642a853) (leaf 0x11361f26a)) (leaf 0x1c237c6e861))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0xe7dc8250)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0x149e8c288)) (leaf 0x1fe3dc778df)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xd45a1340)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x12a64d276)) (leaf 0x1e23bc768d1))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x12f82e)) (leaf 0x1b635469853)) (.fork (.fork (leaf 0x12e23c44887) (leaf 0x154878)) (leaf 0x19a32c2684b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0xc8589310)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x11ee36270)) (leaf 0x1f23c4748e7))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xf35df258)) (leaf 0x1151c5)) (.fork (.fork (leaf 0x1fe2043f87b) (leaf 0x161ebc296)) (leaf 0x2a04c02803)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0xdd5b324a)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x134e6227c)) (leaf 0x1f23dc5c879))) (.fork (.fork (.fork (leaf 0x19616c2684b) (leaf 0x108e0a412)) (leaf 0x1f236464899)) (.fork (leaf 0x13a2644a885) (leaf 0xb0559232))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(inc h 3 3 (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 28 3 (by decide))⟩,(up h 112 [111, 110, 48] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(inc h 43 7 (by decide))⟩,(up h 127 [123, 119, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(prev h 10 3 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(inc h 34 7 (by decide))⟩,(up h 120 [119, 118, 104] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [37, 38, 101, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(prev h 6 7 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 31 5 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(inc h 19 2 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩,⟨⟨(up h 63 [64, 61, 127] (by decide)),(inc h 50 6 (by decide))⟩,(cycle h [1, 2, 9, 10] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(inc h 12 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 37 7 (by decide))⟩,(up h 124 [123, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 25 3 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 0 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0xb1d5c2b6)) (leaf 0x16a2644a885)) (.fork (.fork (leaf 0xba1442684b) (leaf 0x109e0c264)) (leaf 0x1ba36c698cb))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x12689c)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x13f8ce)) (leaf 0x1f23d46c879)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0xc958b240)) (leaf 0x16a29451885)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x11f63746c)) (leaf 0x1f23c4748e5))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xf45e1258)) (leaf 0x19e32463847)) (.fork (.fork (leaf 0x1fe1fc3d877) (leaf 0x14c8e8)) (leaf 0x5209404805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0xbc5712e0)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0xea15429845) (leaf 0x113e2043e)) (leaf 0x1c237c688a1))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x1298a2)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0x1f22043c859) (leaf 0x14c69128a)) (leaf 0x1fe3bc6f8bf)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xd55a3246)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1c619431823) (leaf 0x13c8c8)) (leaf 0x400788ee1d034058070))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xfe5f525e)) (leaf 0x1ae34c49853)) (.fork (.fork (leaf 0x19222443885) (leaf 0x181efc2a8)) (leaf 0x1aa34c2a853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(prev h 0 4 (by decide))⟩,(up h 74 [76, 66, 90] (by decide))⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(inc h 25 5 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 124 [122, 108, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(inc h 7 2 (by decide))⟩,(up h 82 [81, 90, 66] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 31 6 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 19 4 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨⟨(up h 63 [61, 59, 127] (by decide)),(pinD h 51 1 (by decide))⟩,(cycle h [2, 4, 18, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(prev h 3 4 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(prev h 28 4 (by decide))⟩,(up h 112 [111, 104, 80] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(up h 60 [64, 44, 124] (by decide)),(inc h 44 5 (by decide))⟩,(up h 127 [119, 111, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 10 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩,⟨⟨(up h 68 [67, 66, 100] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [41, 42, 105, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0xb7567236)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x10de14426)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0xe2dbe24e)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x1428d4)) (leaf 0x1fe3ec6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xd0599244)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x125e44274)) (leaf 0x1e23b4668ad))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xf8dea3d2)) (leaf 0x1be33c6588f)) (.fork (.fork (leaf 0x1021f430841) (leaf 0x173ee02a0)) (leaf 0x1322540c815))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0xc257d23c)) (leaf 0x1c23045089d)) (.fork (.fork (leaf 0xb215c24819) (leaf 0x119e2c26e)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x12b826)) (leaf 0x400608be1702c050040)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x156ea6290)) (leaf 0x64048)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xd9dac248)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x1306594b0)) (leaf 0x1f23dc738d7))) (.fork (.fork (.fork (leaf 0x18e19c24847) (leaf 0x105603262)) (leaf 0x1c23646b899)) (.fork (.fork (leaf 0x1a626c4a893) (leaf 0x2b5)) (leaf 0x1c23745089d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(inc h 2 1 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 26 6 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(inc h 14 4 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 9 2 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 33 5 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 20 6 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩,⟨⟨(up h 64 [62, 48, 32] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [10, 12, 74, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(inc h 5 2 (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(inc h 30 2 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(inc h 47 5 (by decide))⟩,(filled h 35 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 11 7 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(prev h 36 5 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 99] (by decide)),(inc h 24 3 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩,⟨⟨(up h 73 [74, 77, 105] (by decide)),(start h 2 (by decide))⟩,(cycle h [78, 80, 110, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0xb45612c0)) (leaf 0x16e25c49887)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x10be10266)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0xe05b924c)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x13ae6e280)) (leaf 0x4007c8f61e83605c078)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0xccd92242)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x122e3e272)) (leaf 0x1de3ac718ab))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xf6de625a)) (leaf 0x3a06c0d019231044048)) (.fork (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x16c6d129c)) (leaf 0xba1340e80d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0xbf57723a)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x11662526c)) (leaf 0x400708de1b034050060))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x12a8a4)) (leaf 0x1171bf)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x14785e)) (leaf 0x4e01c)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xd7da8248)) (leaf 0x3643c85d0b616628849032)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x12de54278)) (leaf 0x1ea3946a8b5))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x101dfc260)) (leaf 0x1be3646b8d3)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x188f0a2ac)) (leaf 0x1021fc3e87b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(prev h 1 2 (by decide))⟩,(up h 75 [73, 67, 91] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 26 2 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(inc h 13 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 39 5 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(inc h 8 2 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 32 6 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 20 2 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(inc h 4 3 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 29 2 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(pinD h 17 1 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(pinD h 46 0 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 11 3 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 35 7 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 23 3 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [61, 62, 63, 64] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x11c808)) (leaf 0x17626c4581b)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x11161b268)) (leaf 0x1fe3846f85f))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0xe5dc4386)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x1f21e43b875) (leaf 0x146685286)) (leaf 0x1fa3d46e87d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0xd2d9e33a)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x128e4a492)) (leaf 0x1fe3c4778cf))) (.fork (.fork (.fork (leaf 0x18220420831) (leaf 0xfbdf025c)) (leaf 0x1e2384688c9)) (.fork (.fork (leaf 0x3105209411821441004) (leaf 0x17aeee2a4)) (leaf 0x7e0ec1b833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0xc5d84306)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0xf21842c819) (leaf 0x11d633270)) (leaf 0x1ee3a4738e3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xf15db3b4)) (leaf 0x1aa32462885)) (.fork (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x14a8e4)) (leaf 0x670ae13c24045086)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xdbdb035e)) (leaf 0x17e2e45b837)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x13365f4bc)) (leaf 0x1181f7))) (.fork (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x107607262)) (leaf 0x1c236464899)) (.fork (leaf 0x13a2644a893) (leaf 0x1c2364688c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 77 [69, 93, 13] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 27 6 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(prev h 15 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 60 [59, 58, 124] (by decide)),(inc h 42 7 (by decide))⟩,(up h 126 [122, 110, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(prev h 9 7 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(prev h 34 4 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 64, 96] (by decide)),(inc h 21 5 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩,⟨⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [25, 27, 29, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(prev h 6 2 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(inc h 31 2 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 18 5 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩,⟨⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(pinD h 49 1 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(prev h 12 4 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(prev h 37 4 (by decide))⟩,(bitC h 58 1 5 (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(inc h 24 7 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x11a804)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0xda1442680d) (leaf 0x10ae0e264)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xdf5b724c)) (leaf 0x1f23045c8b7)) (.fork (.fork (leaf 0x1de1fc3782f) (leaf 0x13866927e)) (leaf 0x1f23a45c879)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0xcb58f240)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x120e3a272)) (leaf 0x1f23c474869))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xf55e3258)) (leaf 0x1ce32463847)) (.fork (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x14d8ea)) (leaf 0xb21240c809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x11d80a)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x114e22442)) (leaf 0x1c2364688a1))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xea5cd252)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1468dc)) (leaf 0x4007f8fa1ec3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xd65a5246)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xda19431845) (leaf 0x12ce52278)) (leaf 0x1f23d46a8b5))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x1005f925e)) (leaf 0x1ba35469895)) (.fork (.fork (leaf 0x113189) (leaf 0x184f022aa)) (leaf 0x1ca38c32863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(pinD h 1 0 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 25 7 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨⟨(up h 55 [63, 23, 119] (by decide)),(inc h 38 7 (by decide))⟩,(up h 124 [116, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(inc h 7 6 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 32 2 (by decide))⟩,(up h 116 [120, 124, 52] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 19 6 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩,⟨⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(pinD h 52 1 (by decide))⟩,(cycle h [4, 12, 36, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 28 6 (by decide))⟩,(up h 112 [108, 104, 80] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 10 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 35 5 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 22 7 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩,⟨⟨(bitC h 3 1 3 (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [49, 50, 113, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0xb8d6a2d2)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x10f617268)) (leaf 0x1fe3846f8d7))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0x128820)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x143856)) (leaf 0x1fa3ec7a87d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xd1d9c336)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x13b8c6)) (leaf 0x1fe3c4778eb))) (.fork (.fork (.fork (leaf 0x820fc18821) (leaf 0xfadee25c)) (leaf 0x1e2384688cf)) (.fork (.fork (leaf 0x11621441803) (leaf 0x1776e72a2)) (leaf 0x14226410819))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0xc3d802fe)) (leaf 0x1c230450891)) (.fork (.fork (leaf 0xb215424819) (leaf 0x11be3026e)) (leaf 0x1da394718a5))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xf05d93b0)) (leaf 0x400608be1782e0580a0)) (.fork (.fork (leaf 0xfa1ec3a85d) (leaf 0x157ea854e)) (leaf 0x7c078)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0xdadae24a)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xd219424829) (leaf 0x13165b4b4)) (leaf 0x1fe3dc738d7))) (.fork (.fork (.fork (leaf 0x10c147) (leaf 0x106605262)) (leaf 0x1f23846c8d5)) (.fork (.fork (leaf 0x1a626c49883) (leaf 0x2bd)) (leaf 0x1f23d45c8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(prev h 2 4 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 27 2 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 126 [125, 122, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(prev h 9 5 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 16] (by decide)),(inc h 21 3 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩,⟨⟨(up h 65 [66, 69, 1] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [12, 16, 76, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(prev h 5 5 (by decide))⟩,(up h 80 [72, 96, 112] (by decide))⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(inc h 30 6 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(prev h 18 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨⟨(up h 62 [61, 58, 46] (by decide)),(prev h 47 7 (by decide))⟩,(filled h 59 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(inc h 12 2 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(prev h 36 7 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 5 (by decide)),(inc h 24 5 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩,⟨⟨(up h 73 [77, 65, 105] (by decide)),(start h 6 (by decide))⟩,(cycle h [90, 92, 122, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0xb65652c8)) (leaf 0x1b22644a819)) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x10ce12422)) (leaf 0x1fa3846e8cd))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x12781e)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x13e6754e8)) (leaf 0x1fe3f47d8bb)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0xced96242)) (leaf 0x15a2ac5188b)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x124641274)) (leaf 0x1da3ac5686d))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0xf7de83ce)) (leaf 0x1da334658c5)) (.fork (.fork (leaf 0x1021fc3c841) (leaf 0x16fed829e)) (leaf 0x19e23c2780f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0xc157b2f4)) (leaf 0x1c23045089f)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x11862926c)) (leaf 0x400708de1b836068060))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xed5d3254)) (leaf 0x1822fc50841)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x153ea053e)) (leaf 0x5d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xd8daa248)) (leaf 0x1ea2e45a8b3)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x12f65727a)) (leaf 0x1fe3e47b8e7))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0x103e00260)) (leaf 0x1ee37c6b8d3)) (.fork (.fork (leaf 0x15a2344280d) (leaf 0x18c711620)) (leaf 0x1ba3344e88d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(prev h 1 6 (by decide))⟩,(up h 76 [74, 108, 12] (by decide))⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 26 4 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(prev h 40 5 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(inc h 8 6 (by decide))⟩,(up h 85 [86, 81, 69] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 33 2 (by decide))⟩,(up h 118 [117, 86, 54] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(prev h 20 4 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩,⟨⟨(up h 64 [63, 60, 32] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(prev h 4 7 (by decide))⟩,(up h 80 [79, 96, 112] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 29 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(inc h 17 4 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(prev h 46 6 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 11 5 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 36 3 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 23 7 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩,⟨⟨(up h 70 [66, 86, 6] (by decide)),(prev h 62 7 (by decide))⟩,(cycle h [70, 78, 102, 110] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0xbb56f2dc)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x112e1e26a)) (leaf 0x1c237c6e8a1))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0xe75c738c)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0xf21d434859) (leaf 0x14968b288)) (leaf 0x1fe3ec6f87f)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0xd45a1246)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x1c21842c851) (leaf 0x129e4c496)) (leaf 0x1e23bc768e9))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xfcdf225c)) (leaf 0x1ae35469853)) (.fork (.fork (leaf 0x11e22443883) (leaf 0x17e6f52a6)) (leaf 0xf21a42c849))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0xc7d8830e)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0x1b21e42c819) (leaf 0x11e635468)) (leaf 0x1de39c718a7))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x12c8a8)) (leaf 0x3883906a0cc18a30842044)) (.fork (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x14b8e6)) (leaf 0x790ea1cc390610a2)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0xdcdb2362)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x1346614c0)) (leaf 0x1f23dc74879))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0x108e0a264)) (leaf 0x1c23644c859)) (.fork (leaf 0x16a25449885) (leaf 0x119882))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(prev h 3 2 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 28 2 (by decide))⟩,(up h 112 [111, 110, 80] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 60 [58, 52, 44] (by decide)),(inc h 43 6 (by decide))⟩,(up h 127 [125, 111, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(inc h 10 3 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 48 [44, 40, 112] (by decide)),(prev h 34 6 (by decide))⟩,(up h 120 [119, 118, 116] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨⟨(up h 67 [68, 65, 71] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [36, 44, 52, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(prev h 6 6 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 44 [60, 12, 108] (by decide)),(prev h 31 4 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(pinD h 50 1 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(prev h 12 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(prev h 37 6 (by decide))⟩,(up h 124 [123, 116, 60] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 25 3 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(pinD h 0 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0xb2d5e2ba)) (leaf 0x1aa2744a885)) (.fork (.fork (leaf 0xba13425845) (leaf 0x10a60d264)) (leaf 0x1ba36c6989b))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0xdedb624c)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x13766727e)) (leaf 0x1f23a46c8b9)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0xca58d240)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x11fe3846e)) (leaf 0x1f23a4728c9))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xf4de2258)) (leaf 0x1ae32463847)) (.fork (.fork (leaf 0x1fe1fc3b86f) (leaf 0x165ec4298)) (leaf 0x9a11406805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0xbd5732e4)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0xea15429815) (leaf 0x114621440)) (leaf 0x1c23746c8d1))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0xe95cb252)) (leaf 0x1fe3045f89f)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x14d69328a)) (leaf 0x4007f8f61dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xd5da4246)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x12c651278)) (leaf 0x1fa3e47a875))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0xff5f725e)) (leaf 0x1ba3646a8d3)) (.fork (.fork (leaf 0x3102a04c09011221842008) (leaf 0x15587a)) (leaf 0x1b634c2d853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(prev h 0 6 (by decide))⟩,(up h 74 [78, 66, 106] (by decide))⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(inc h 25 6 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(inc h 38 5 (by decide))⟩,(up h 124 [116, 108, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(inc h 7 4 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 31 7 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 19 5 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩,⟨⟨(up h 63 [59, 55, 127] (by decide)),(inc h 51 7 (by decide))⟩,(cycle h [2, 6, 34, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(prev h 3 6 (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(prev h 28 5 (by decide))⟩,(up h 112 [110, 108, 104] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 44 7 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 10 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 35 4 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 22 5 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩,⟨⟨(low h 68 [67, 66, 72, 76, 84, 4] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [41, 45, 105, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0xb8569236)) (leaf 0x13a26c4981b)) (.fork (.fork (leaf 0xc214426849) (leaf 0x10e615428)) (leaf 0x1fe3846f8db))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0xe3dc024e)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x14267d284)) (leaf 0x110a1f)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c815) (leaf 0xd159b244)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x126e46274)) (leaf 0x1fa3b4728ad))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x12e82c)) (leaf 0x3b86f0d019e3286304e)) (.fork (.fork (leaf 0x14621c42883) (leaf 0x151872)) (leaf 0x13225c0c817))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0xc357f2fc)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x11ae2e26e)) (leaf 0x1d638c51863))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0xefdd8256)) (leaf 0x400608be1782e050040)) (.fork (.fork (leaf 0x1021f43d85d) (leaf 0x1576a754c)) (leaf 0x73)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x12581a)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x130e5a4b2)) (leaf 0x1f23dc6b8b7))) (.fork (.fork (.fork (leaf 0x28c3183305609c11c21006) (leaf 0x105e04262)) (leaf 0x1f23646b899)) (.fork (.fork (leaf 0x1a626c4b893) (leaf 0x2b9)) (leaf 0x1722dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(inc h 2 3 (by decide))⟩,(up h 77 [78, 73, 13] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 26 7 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(inc h 14 6 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 41 6 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 44] (by decide)),(inc h 9 4 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 33 7 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨⟨(up h 65 [66, 67, 81] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [11, 12, 75, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(prev h 5 4 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 30 4 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(inc h 18 2 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨⟨(up h 62 [61, 64, 46] (by decide)),(prev h 47 6 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(prev h 36 6 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨⟨(low h 35 [33, 39, 43, 51, 3, 99] (by decide)),(inc h 24 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩,⟨⟨(up h 73 [75, 77, 105] (by decide)),(start h 4 (by decide))⟩,(cycle h [89, 90, 91, 92] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0xb55632c4)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x10c611420)) (leaf 0x1fa3846e8d5))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xe0dba24c)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x13be70280)) (leaf 0x4007c8f61e83a06c078)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0xcdd94242)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x13a844)) (leaf 0x1fa3b4758ad))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xf75e73cc)) (leaf 0x360680c918c31044048)) (.fork (.fork (leaf 0x1021fc3e861) (leaf 0x14f86e)) (leaf 0x13e23c0f80f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0xc057923a)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xee15c29847) (leaf 0x11762726c)) (leaf 0x400708de1b836050060))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xecdd2254)) (leaf 0x1822fc5c8a1)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x15369f28e)) (leaf 0x5a034)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xd85a9248)) (leaf 0x1722d4598a5)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x13d84a)) (leaf 0x1141f5))) (.fork (.fork (.fork (leaf 0xca13422805) (leaf 0x102dfe260)) (leaf 0x1b235c69897)) (.fork (.fork (leaf 0x19a27446885) (leaf 0x1578fe)) (leaf 0x13a25446885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(prev h 1 4 (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 26 3 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 13 7 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 39 7 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(inc h 8 4 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 20 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨⟨(up h 64 [63, 62, 48] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 4 5 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 29 4 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 17 3 (by decide))⟩,(up h 96 [95, 92, 80] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(inc h 46 5 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 11 4 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 36 0 (by decide))⟩,(bitC h 57 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 2] (by decide)),(inc h 23 5 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩,⟨⟨(up h 70 [66, 78, 102] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [66, 70, 74, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0xbad6e238)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x13583a)) (leaf 0x1c237c6e8d9))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0xe6dc6250)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x1f22043c877) (leaf 0x1448d8)) (leaf 0x1fe3ec7b8ef)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x123896)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x12964b494)) (leaf 0x1fe3c47786f))) (.fork (.fork (.fork (leaf 0x300400410780e018020) (leaf 0xfc5f125c)) (leaf 0x1e238468891)) (.fork (.fork (leaf 0x3105208c11021441004) (leaf 0x1538f6)) (leaf 0xa213424845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xc6d8630a)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x11de34466)) (leaf 0x1ee3bc738e3))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xf25dd3b8)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x15eeb6294)) (leaf 0x790da1ac35061092)))) (.fork (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0xdc5b1360)) (leaf 0x17e2dc59837)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x133e604be)) (leaf 0x1f23dc7a8d9))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x132834)) (leaf 0x1f23846c899)) (.fork (leaf 0x13a25449885) (leaf 0x1c237c6e8db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(inc h 3 1 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 112 [111, 110, 108] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(inc h 15 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 60 [59, 64, 124] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 127 [125, 123, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(prev h 34 5 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩,⟨⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(inc h 21 6 (by decide))⟩,(up h 104 [112, 120, 72] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [34, 36, 38, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 6 4 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(prev h 31 3 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 18 7 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(inc h 49 7 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(prev h 12 5 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(prev h 37 5 (by decide))⟩,(up h 124 [123, 122, 108] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0xb3d60234)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x133836)) (leaf 0x1c23746d8cd))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xdfdb824c)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x1408d0)) (leaf 0x4007c8f41d03605c078)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x121812)) (leaf 0x1ca2d452885)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x121e3c272)) (leaf 0x1da3ac718ab))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x12d82a)) (leaf 0x1ce35c63847)) (.fork (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x1696cb29a)) (leaf 0xd212414809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0xbe57523a)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x115623444)) (leaf 0x1c234450861))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xeb5cf252)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x15069928c)) (leaf 0x4007f8fa1ec3b86f07e)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x124898)) (leaf 0x16a2cc51893)) (.fork (.fork (leaf 0xea19431825) (leaf 0x12d653278)) (leaf 0x1fa3d4728b5))) (.fork (.fork (.fork (leaf 0xca12422805) (leaf 0x1308b0)) (leaf 0x1ea35469895)) (.fork (.fork (leaf 0x19623c45883) (leaf 0x1568fc)) (leaf 0x1d638c35863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(inc h 1 1 (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 13 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 32 4 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 52 7 (by decide))⟩,(cycle h [4, 20, 36, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 4 1 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(prev h 28 7 (by decide))⟩,(up h 112 [104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 45 6 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 35 6 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 50, 2] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [49, 53, 113, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0xb9d6c2d6)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0x1a218428849) (leaf 0x110619268)) (leaf 0x1fe3846f8cf))) (.fork (.fork (.fork (leaf 0xd20c414825) (leaf 0xe55c3250)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0x145683286)) (leaf 0x1fa3ec6e87d)))) (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0xd259d338)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x128649490)) (leaf 0x1fe3c4778e7))) (.fork (.fork (.fork (leaf 0x1822042083f) (leaf 0xfb5ef25c)) (leaf 0x1e2344668c9)) (.fork (.fork (leaf 0x14621441803) (leaf 0x1528f4)) (leaf 0x1422741081d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0xc4581300)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0xf21842c849) (leaf 0x138840)) (leaf 0x1ea394718a5))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xf0dda3b2)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x15b6af55c)) (leaf 0x7f07e)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xdb5af35c)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x1d21e434829) (leaf 0x13e8cc)) (leaf 0x1fe3dc5b877))) (.fork (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x106e06262)) (leaf 0x1f23646a899)) (.fork (.fork (leaf 0x1a62cc49883) (leaf 0x63e)) (leaf 0x1fe3dc5f8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(prev h 2 6 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 40 [36, 48, 104] (by decide)),(inc h 27 4 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 52] (by decide)),(inc h 15 2 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(inc h 42 5 (by decide))⟩,(up h 126 [125, 110, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(prev h 9 6 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(prev h 34 3 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 64, 96] (by decide)),(inc h 21 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨⟨(up h 65 [66, 81, 1] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(prev h 5 6 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 18 4 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(prev h 48 7 (by decide))⟩,(filled h 62 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(prev h 12 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 52 [60, 20, 116] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 24 6 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩,⟨⟨(up h 73 [65, 89, 105] (by decide)),(finish h)⟩,(cycle h [91, 95, 123, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a0940a805) (leaf 0x11b806)) (leaf 0x17226444819)) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x10d613424)) (leaf 0x1fa3846e89d))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xe1dbc24e)) (leaf 0x17e2ec5583b)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x13f6774ec)) (leaf 0x1fa3ec5d87b)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x122814)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x124e42482)) (leaf 0x1e23b4728ad))) (.fork (.fork (.fork (leaf 0xfe1041f82f) (leaf 0xf85e93d0)) (leaf 0x1da3346588d)) (.fork (.fork (leaf 0x1021f43c861) (leaf 0x150870)) (leaf 0x1a624c29813))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x11e88c)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x13783e)) (leaf 0x1d639471863))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xee5d5254)) (leaf 0x1822e450841)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x1546a1540)) (leaf 0x43)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xd95ab248)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x12fe584ae)) (leaf 0x1fe3e47b8b7))) (.fork (.fork (.fork (leaf 0xae12423807) (leaf 0x1318b2)) (leaf 0x1c23646b8c9)) (.fork (.fork (leaf 0x15a2744680d) (leaf 0x18ff182b0)) (leaf 0x1722d44c895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 18, 34] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 76 [68, 92, 12] (by decide))⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 26 5 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 14 2 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(prev h 40 7 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 33 3 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 63] (by decide)),(prev h 20 5 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩,⟨⟨(up h 64 [62, 60, 48] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 17 6 (by decide))⟩,(up h 96 [92, 80, 32] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(prev h 46 7 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 11 6 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(prev h 36 4 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 3] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩,⟨⟨(up h 70 [78, 86, 6] (by decide)),(inc h 63 7 (by decide))⟩,(cycle h [74, 76, 90, 92] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0xbbd702de)) (leaf 0x1422744a88d)) (.fork (.fork (leaf 0xea1742a853) (leaf 0x11361f43c)) (leaf 0x1c237c6c8d1))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xe7dc838e)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0x1f21e43a859) (leaf 0x14585a)) (leaf 0x1fe3dc778bf)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xd4da2246)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x12a64d498)) (leaf 0x1e23bc748d1))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x12f8ae)) (leaf 0x1aa34c49853)) (.fork (.fork (leaf 0x18e23c44887) (leaf 0x1548f8)) (leaf 0xc21742884d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x120810)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x11ee3646a)) (leaf 0x1e23a4738c9))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xf3de0258)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0xfe1ec3b85f) (leaf 0x1626bd296)) (leaf 0x10a20c02803)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0xdd5b3364)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x134e624c2)) (leaf 0x1f23d4748d9))) (.fork (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x10960b264)) (leaf 0x1f236464859)) (.fork (leaf 0x16a2744c895) (leaf 0xb0d5a2b2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(prev h 3 3 (by decide))⟩,(up h 78 [80, 74, 70] (by decide))⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(prev h 28 3 (by decide))⟩,(up h 112 [111, 108, 104] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 60 [58, 44, 124] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 127 [123, 119, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 10 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(prev h 34 7 (by decide))⟩,(up h 120 [119, 116, 104] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩,⟨⟨(up h 67 [68, 71, 99] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [38, 40, 46, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(prev h 31 5 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(inc h 19 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(up h 63 [61, 59, 47] (by decide)),(inc h 50 7 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(prev h 12 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 37 7 (by decide))⟩,(up h 124 [122, 116, 108] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 25 4 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x23e447d88e711d2236c4628d6d10ca21dc4438897114e227c45080cd086e1d4a6b6c8e911ce24b4495885d10be033c21c87529af335046bc89289a83246c6a0891c9af335e46b98d77122e246448089031ada22a44648bf911f235c647387ad11d12fe65fc88de9adb240c480889f0f4a22826bbcd731aee22ba6b9cd7317fe22626b9cd731a7e22226b9cd6f1ae621e26bccd6b1af135be6b58d6f10cd35ae6b58d3d10a535ae6b58d3b1ace20f441f8833106a2094408880b0f0a20326bccd791ade35cc6bb8bff1a7e23fc5fc88df11fa23a4473886710f2222444c88af119222a4455889f1142225c443887710ca217442f80d308761d4a5fccd771ad634f46b78d731a7e2ffc6548bf91ad222b441e88c710a6238443388c310f222a444488989aef35dc5ff889a9aef35dc69f888a9aef35cc6bb887a9ae735bc6b9886a9adf35bc69e88549adf35ac6b788429ad734ec6b588269a77207c69d88209ad335a44674d799af22ffc69f8d771ae634f46b788e311ca233c65488c717f222b444d888b10f621ac42a88411ad320cc3c6883497f3233c44f87a3114132a646788b50f4e22da6bccd791ae635dc5ff8d3f1a7a35ac46588cd116a22dc654885510d621ec445889b115a22bc44f8899111221e4433885317f2209c41e809910652fe640f8bf9104132a66b78d6b1082210c41a8827195220826bccd7917fe34fc6bb8d731a7a35bc6b58d67116222cc44f889b111621ec434886b10ba21544208843106620a400d880b102135ce69e8d7310ad34f64258d3d109935e65ff8d7911392ffe4478d47112135e669f8d79111934fe43f8d3f110135e66bb8d7910f935de6bb8d7310da21bc42e885710962ffc4264d799af235dc4384d799af235a442d4d799af235b44244d799af235c44184d799af235d440e4d7997da2fac4044d779ad235cc42c4d699ada35a44234d6d9ae235b44174d719aea35c440d4d7597d62fa44034d739ad235bc4224d699ada35a44164d6d9ae235b440c4d7197d22f9c4024d6f9ad235ac4154d699ada35a440b4d6d97ce2f944014d6b9ad2359c40a4d6997ca2f8c4004d6797c62f843ff4d639ac62eaa6b2cba91ac71d9c5d34d579aae2a526b0cd571525357e6ab8a909abb355c5474d5b9aae2a326acca8b1aaf1d7c5444d5580121f3c0054d5380121f340054d5180121f2c0054d4f800a1f1c0034d4d800a1f140034d4b800a1f0c0034d4980121ec40054d47800a1e7c0034d4580021e6c0014d4380021e640014d4180021e5c0014d3f80021e540014d3d80021e440014d3b80021e240014d398ed21d843bd4d378ece1d7c3bc4d358ec21da43bb4d338ebe1d9c3ba4d318d26002a697c691001534b6347800a9a571a340054d298cf6002a693c6790015349633b800a9a4719d40054d218ce6002a68fc67100153476337800a9a3719b40054d198cd6002a68bc6690015345600586670011344e00586650011344600586630011343e005866100113436005865f0011342e005865d0011342630680069a0f182c0034d058c12001a681c607000d3406302800699ff180c0034cfd8c02001a67dc5dd000d33e62ed800699ef17640034cf58bae001a679c5d5000d33c62e9800699df173c0034ced8b9a001a675c5cb000d33a62e4800699cf171c0034ce5800e17140024ce3800e170c0024ce1800e17040024cdf800e16fc0024cdd800e16f40024cdb800e16ec0024cd98b4a000a66bc5a30005335625c800299a712dc0014cd188fa002a667c47b0015333623c800a999711dc0054cc988ea002a663c47300153316238800a998711bc0054cc187de001a65fc3ed000d32f61f5800699770fa40034cb987ce001a65bc3e5000d32d61f1800699670f840034cb1879e000a657c3cd000532b61e0800299570efc0014ca9877a000a653c3bb0005329617e800899470bec0044ca185f2002264fc2f70011327617a800899370bcc0044c9985e2002264bc2e300113256170800899270b7c0044c9185ba0022647c2db0011323616c800899170b5c0044c8985aa0022643c2d300113216167800899070b340044c818596002263fc0090592002a63ec009058e002a63dc009058a002a63cc0090586002a63bc0090582002a63ac009057e002a639c28b000931c6144800498df0a1c0024c6d850a0012635c283000931a6140800498cf09fc0024c6584fa0012631c25b0009318612c800498bf095c0024c5d84aa001262dc25300093166128800498af093c0024c55849a0012629c24b000931461238004989f09140024c4d84860012625c2410009312611f8004988f08f40024c45800a08ec0034c43800a08e40034c41800a08dc0034c3f800a08d40034c3d800a08cc0034c3b800a08c40034c398442000261bc21f000130d610e80009867086c0004c3184320002617c14d000130b60a580009857043c0044c29821a0022613c10b0011309608480089847041c0044c21820a002260fc103001130760808008983703fc0044c1981fa002260bc06d000930560358004982701a40024c1180ce0012607c065000930360318004981701840024c0980be0012603c05d0001301602880009807013c0004c01809a00025ffc04b00012ff6024800097f7011c0004bf9806600025fbc03100012fd6017800097e700b40004bf18056) (q (ReplayFast.packedGroup 6 0x1d4a78fc26d1a653c763b58089010234cc187826d06993c6e0398f1980f634ca78bcf1506c61dba78ac71d0e4a1db41b0875a9e27083c3b24f119e1a0c64787c7150ed53c3670583230ed5319e070875298171d9460585b30ec6071c1068c670425302e2da822b0ec5312e6258c6b181634ca785c7591e0213340ab875a9e131dac2ff8edc9e0f1c3c3b54f059d9e3acc6fb4f0381661e0405b4f0182e21d6277fc5410a7a1d643ad815702e13bf61a4876a9df71d646068c0902e13be626084c71def06243ad4e1d9c3a1db277ac76503aa0832779c0590d461d92778c2ab053a0a943288eef8b621d92776c4bd0ad53bae14e836e9bcf0c446f3876a9dd31d941138ee7838e0832772c765041e1efc1094ee38ede066c18c8df29dc317a42ef8d349dbf1d4c22887d7089d3b763b586890e1d3b6e06b87529db301dc0388d329daf0e84350876c9dab08ac3614ed383da1d8a768c75308a21f6c2294ecf8d5e1aac69c4ecd8ca2194c30c862b1a693b2e18884e69d9305bc3ac4ec7884610a43b94ec58ea639c469a842508a13b0e1e883d30ee53b063ae8ebf897a158275ec46708c606ea75dc76d07320d5c75cc3770f820dd275bcd83091213ba75ac399032606ea759c6b10d5a34e2758c68b1d553abe3ac81a71d3d3ab60d081931ce613043ad4eab826a1d52754c6cd09cd3a9e3b682931cf93a962ff8ea384f21d8a750c4cd098239ba74fc16d0eb1392e72587549b1b36343b54e9d8ea21e1c74c4e9b86f21db274cc0230ea13a3e7478b2e9d1b3a345be4e979d1e2cc274ace8f16653a4e7468b7e9d231d4c309842b089d3a3e5958d4d16593a365bc8d5316f53a2e3b6835f06e93a267388d35098a13ba711c4a11c4539fe3ac819b1cfd3a1e0cd87590336064c0d0875b098213fa71cce3916853a1671c8b449d0738e45a34e8196a60acc5aa4e7f863205b2677c7530896113c6778cb51a6939f61aa83729cf71db4148839706aa0de273cc7531ce234d4212844c9cef119c22f80b89ceb35441684e738a621d6a738c3f9081634d2737c1750eb139b631286230eda0a9c3b24e6b9a960c3c1244d2d896a34b47114e698b7216cc733c1f50ec5399609b87549cc710b4065875a9cc31d7422e85609cbf1b143668e5d86de1db272dc35706e539663ae84630ac1395e0f987629cab12d469686a91a71394e0f887629ca309ac1318d329c9f14e42b44e4d84e21d8a725c68b026d39266f4870f1a421a0c69c4e4784ce097c6994e458eba390e2a085689c830dd43b64e3f8d8a1b3471ec3710ed938ee30886171a6938e659f8d4f168138de36887569c6b066c0e04e338eba03e40db4e3185de1d52717c7130ed538b63618d251a5634e2715c48909cd38a63168d349c4f1d5408881171b21336628984ea99a71dbc3a6874b19a633643b94e258e961dba711c4991a71388626084ec9c3f1db46258e1d861e0dba70dcc931a6d38663aa82ed008604ca70bccfb196634d270accfb1a69384e3138d349c231444283875d031e1d62707c49b094a34e2706c6270c26195a705c6e90dc21d64194876e9c130aac15286511c0f16b43b24e05854e187c1b74e03853a0a6c3a983dd0ec93806243847f1a7137fe139827b0ca537f6231875300b201d406b4dfb86b21c943b74df98bf217dc2f880b100861d8a6fbc38f0edd37d66a98d369be70e343b74df185de0d226f7c40309cd37b63ae80f10ac137ae2b0875c9bd31c4c3b54de78d9a1d5a6f2cbdf17dd2fe65fc8b0a9bc72fe45844de197f22c1a6efcbf91609350e6a189ca9bbb350c4e44ddb9a86271a6eccd431389375e6a189c29bab350c4e04d799af225826b6cd6d1299374e6b6894a9ba335b44a44dcf9ada251a6e6cd6d128935066a089269b9735044924dc99a82248a6e3cd41124137166a0891e9aef35dc48a4dc39aee244a6b9cd7311ed37066b988f49adf35bc4604dbf9ade22fa6c2cd85114936f66c288a297ff2ffc44a4dbb97fe224a69fcd3f110936e669f88829ad735ac43a4d7f9afe218a6dbcd7f10c134f669e88509b6b34f44274d3b9a7620926d9cd3b1045359e6b388129b63359c4084daf97c21ff26d6c7690de136ae3b486d49b531da42694da78ece0caa6d2c75f03cd368e328865319d61fdc69a4da18ad21d726cfc0290ea136762608d9b06321d626cdc4c1099a36660b987589b2f1d5c0cd81930eb21d6c26084ea9b2b063c0b94d938b661b0a6c8c13b0ea9363e3b585130d8a1c3a6c6c6df0e21362e3b087510eca07642bd4d898ec6071c11381ec9b0f1d8c2d885b90eca071c0f64bf9960235145814d43937a350c4df4d779ae623ec6bb8bf89b03022c04687591a66105c6a58d349ae735bc6b98d809aef35cc6bb88c89adf36146b788a69ae735bc6b988aa9b0b227c4508d8380f21d4c204807d0ea1360646288db11ba32a445f4d6f9ade2ffc44b4d6f9ade34fc4434d6f9ad635bc43b4d6b9afe35ac4324d7f90ba217c6bacd7507be1d4a6bac05b07b61d426bccd6d1af2253a6b6c9411a92250a6bccd791aee35cc49e892b1afa35b446f88c7119222d44548097113d35b66a08d791ad635bc69f8d7317fe24f46be893f124e35ec48988f91ada219443b8d75110e225c4554d7d925a24ac3d588ce9af724b449589010f5e240a6bacd6b1ade34fc5ff892d1256) (ReplayFast.packedGroup 6 0x1d92852cd4707e136060418d80a1470e2c3b750a187221dba84fc5990ec542761d987509b5b382c6d6509b83721d7284cc1bf0eb9425e0de875ca12b0d2c3b55093869e1daa848c70f0ed5423e0db875ca11b06ec3ae508b86ee1db2844c44f0ea5421e2258752a10b0ee43a85083876e1d42840c0db0ea541fe2748756a0fb139c3ab507b81ba1d4a83cc0df0ea541de1088764a0eb352c1245073842e1d92838c2150ec941be0138750a0db00843a8506b8b2e1d8a834c5950ec53f9e2c987629a6334c47f350678ea6187c23184509e6f1d4c1528f36a0cb1d742318566a0c700f4058506187320e843b7876b0db61c426fdcf171bf61d6a82fcf4d0ea1417604080891a65416e6a585d0a0b31dac1cd8fa9863240027f3cd291fcd382e7058fa899cf112c7908ce71a063fc282bc4c11e1534ee69d883aa0ab34ec41c4fd39fa62742829cfd313a541467e989d4a09f28a4516504d945228ba825ca29145541265288a54a08f294452b504594a2294a7e8cfd114c9410e7e88a66a0833f445314fcd9f9a2c927e7cfcf16993f2e7e58b749f933f245c24fc79f8e2e327cfcf9f17613e867d08bb89f873f0c5e5503f9fa6275a81ecfd313b140ee5148a30a07328a45195037945228d281aca5114b140ce5288a5aa063294452e502f9fa229a2816cfd114d540ae7e68b26a0533f3459450279f9e2d3a812cfcf16a1408e7e58b76a0433f245c3501f9f8e2e3a80ecfd313b5406e7e88a6ca0333f0c5e64d6d9ada257a80bcf9f176540567d08bba9af335e44bb5013894e127469c50118eae32dc273840d1a69315e6318c57016d382e18d8e0b0ed5403e18283071a6d40361d483a70ee5402e02180450b2540267b28188a00f1d4c14b80c301b940166c184050162400e01d8750a0030d343b54fff891e120c69c4ffd80ea02c27fdc3470ed53fe636f8f0e996f1d5c2768cb709cd3fde07784850ea21d5401f807501613fd636f876e9fe735d41ea8fdb0ea136566ca87589fe332fc69a4fef8caa3fae7f5844a9fdb189c3b74feb889e341c7384fe9831e06543b787590dbe1d2a7f3ccc91a713f963b783570eb53ed63ab84c51f693c3678683830e9d3f8e1c0876f1faa3e3265dccb9197639ca7f0c5b10eca01647ed4fdf898213ba7eec3810ede3c347ea874a9fb716c479481c70ec93f66212842b1a693f5e1da87509fab06742a787589b871dac17683469aef1d9414a8f6f03ee07ec3b84db186aa0e326b3c75709de1fac2744d7d8eae141c27784e709861b247674d418ea200843be80249a7b118c23381b69aff031c6994d7b84e202c26b4cd6911ad35e66bc8d6d9ada35ec6b78d8517fe34fc6b58d7f1a7a34ec41c88331a8224e44958dbf013e22d26bdcd7b1ae6350449c8d7d11ad35ee6a0893b1b9624e46bd890e9ad335a46548dbf11b135a66b48d3b107234f46bf8d6b1a7e2ffc6c28ca9117534ee69d8d671b5e1fec3fc8db110161dfc4064d419a8235dc6e088e911ce370c48087ad12053f4e4e784bf13993f467e8875b1fa61d74530819514bd3f467e8876f14c2153452f4fd394c23d5452f4fd194c23d4452f4fcd9642352c5914fcf9f9e1d947e6876d0c362d2a7e6cfcd0ea62d241558b4a9f9f3f343a98b4b05522d227e6cb4b1cda2d227e5cb711aa22dca7e4cb831c622e027e3cb891aaa2e2a7e1cfc30eb63f1c3b68bc91bf62f1a7e3cbc717923f0c7e2c71f0eb53f0e5e48f17178d3e7e5d68f9f0eda38dc5d74fa1976a2edc7d08fa99e1a1dba7d0cfa11f521daa7d7cde71f5d3f0654b857115313efe5548aab0b1a160c3b94fbd810a021c3b84fbb8dbe38ba7dcc07300f63daa7dbcf611d553ed61fa84ea9f6713fc3ac4fb1899639ca7d7c73306dd3eb66a78d349f57131c0ab87589f532ed418d8bb69f4f13bc3ab4fa597ae2f627d1c319069d3e865da8e0b176d3e7e5d68de7175d3e763b5827306913e6e3b5831f06953e660c5875a9f2f30546994f958232048c69b4f8f9f1e1dba7c9c271008602c27c8c3b10ea13e3e36f8f869f1b1dbc7868f869f1709bc3b54e318d1638c43b54f899a7a35fa7c3c74d0edd3e1654b857715313e0e5548aab03ba07943b84f818ade1d427bfc7530eb63d9406e8187031a0d7c6068d329efb31647804f7b881e104469a4f798e9e1dba7bbc76f0e921fbc3a74f758e921dba7a7c0c101b93d567aa8f4e9ee71cd43b64f718b6619427b7c76504221e1c10b4f6d897e12f40de4f6b855e0ac46994f699e9a391c7b3cf19011202ca7b2c0bf018634ca7b1c76b0bee382c3894f61823e045c69b4f5f8d421a947aec3730ed93c6678180b10f3a3c627adc76b0a063c943ac8f5986320d227abc15709dd3d560d2853f0eb53d4e3ae850f08ba159a7a8c1a1034e1d747a7c5430eb13d36040807301713d2e3ae839d033606e27a4c76b0dba1c5a7a3c03b01621d5c6c184e89e8b15fc2c28ec69e8703247318d3299e3195467886509e8315242a08759022e054c7374bfd8eca08345fe82169e7f046c08e87709e7b1d647808173010e046c3b84f3b87f63ce626584e89e6f1d4c06c87a101b53cd63a883b90faa0eca799c03b00e602d2786cf0d0dde1d62798c7e50d853cbe3ac815702e53cb676786c30cfa3cae34a8d389e5316c42dc8f27841a1d92792c5111e4709cc3b54f2188a6))) (q (q (ReplayFast.packedGroup 6 0x41ac6568fd6a237099484a51198ca633e46d1511784ee17e43b55115958a2b7a889cac515b5444654e8aac9b7336e45594d5d953a2aca74bce971ab941068208d5c9ab33a5c6ac504da08235627e7cfcf2099443e4fd904ca0973f3c825510d93f6412a7e9cfd313c53a4e74989e8a21725fc4ca5021a042266a6b5c97f133540be4ab89689b9f373c4b74dcd92ae25ba80bd0171b9937166e28dcca03b40746dccdb9205e3a5e74b8e839d063f3e7e79027a04e3a4e7498fc99f9240868108fc79b9e3f1a7f7ccf11fdd373e6e7901fa03e405e6b49016a1f71a843b64d3b9a7643ea82ad0551ad536de82a8db69adf41546b75109a0aa43ea80ed055203936e682a8db8a05f41548174e97a0aa3a5a741d0551d053f3e82a8fcea04f41548134e93a0aa3a4a7e4d0551f91408682a90209f8f41547e34dcfa0aa373a80fd055203d405e82a90169f1341547c44fa1a0aa3e826b4d0551ad143f682a90fc9b7f41546df51078aaa1bca882c6350af9440e35c83caa2031c9c26a50ff835207aa6b9c2b903d135be6b78d72a1f735bc47850fd9ade43f26dfcdbf21f536de6df8db69f133e244764fa19f4223b26b5cd6b11d943f67c488f2a1f73e844794db79ad623ca6b4cd6b1ad1406680c8bd297ff2ffc5e94d63973a358a6decb9d1b79408e8118b949b0b36145ca5029a05236da6eacdd51b6d43e68148b5ca1ef37545ae4bf995d62fe2829caeb20a543d65749052a1e72afc56950f1957a2b4a818cabf15a9355e6ab8aa6a08b41145535037a06e40c2816d03720593a5674a902ca1df27d45054f9f93e6282a6e5c9f31419350e4d28d429af335e44c64dc19b82372a6b9cd731f3d3f166e08f9e9f133e244694d6b9ad6234a7d0cd6b1f4136be5ea8bd89b67202c6d94db5901a36ca80ac80b202936ee40690149f973f2c5c9502ba05636ea6dbd02b16bd34fe8158b589f9b3f345ab4dbb9f9a2d6a6b5cd6b117535be6b58d6e9f1335ac7c45019978a40625ffcbc320313f0e5e08fc29ac72e946b14dbd9746358a6b2cba11ac9408e5b590229b0b2da48115029963240a26eacb1720512fe657f8bf8a0a72bf45fc4de395f6378a828caf91bc5378657b8de0a07f2bd46f04ddf95e6377a81ecaf11bbd407680e8aae9b7336e454f501d9b722a6a6abca871aad41165428d569ac32a0c6b04fd1950235826afca7f1abd410e53e8d5e9abb29ec6ae4d5b94f23572817d02f1ab5356653a8d5a9b7336e46ac502f9b7229da818ca4f206140b65269030a067292c819501b949240ca81aca4720693a3e5229034a08f290c82350499482411a74bce972091410651e90489b7336e48204e979b7228fa81bca27206d3a565129036a073288c81c4e39944240e281dca1f20753a1650e903aa09b286c826504f94324132741ce83209d412e50a904e9b7336e48254e83942e36e66dc89f89f9f27f46dccdb913c1409e6dc89e49a8726ec6a14ddd93723772812c9b71bb9376e4da8dda9d1b26cc6ed4dd9936237626ebc9af1bb13a4e7498dd69fa726ac6eb4db99b723f4a749c9ad1b7336e44c94fc9932e36e66dc897ca04326046dccdb912cd3f1e4b58db99b7225526e7cdb912b1374e49b8dd29ba324d46e8501fa03e373a6e6c9311b9d36e66dc8dcca03f36e44994dcb9222372a7cfc90f1b9537264868dc89b8f242c6e45017a02e371a6e2c9071b8d36e66dc8dc4a02f24246dccdb911d535a66dc88ee9adf35bc6b44dbf9b7e35a26dccdb911a13e8646a8db99b7222e27c4cdb9117934ee69d8f88a0ab41547c44de597ba37926d9c7f91b6540563fd8db29ac7358c80a4d659aca3e826b1cd63202d35966b28f9ea047408c80f4fcb9f963f1a811d02320413f2e7e58fc8a047408c7494fcb9f963a32811cb6f20453f2e5b68fcaa05340a4812502ba056409a7e6cfcd1f9d40a68148e82a05740ac7424fcd9f9a38e2814d029167940ae8158b3a9f9b3f3459c5029a0523a52815d02b1d2d3f367e68e8ea0532c7c814502b963a40aa7e6cb1b1f9935665398d58a06340c480d5033a06640b281ad035205d411e8239042a09341247e85041a08228ec822504b9426412a6a1cd43203937766ee903c9bb7376c81f4dd99bb241426ebcdd720a53f4e7e989a91ba937364978dcc9b8b24146e24d6b9ad636126dccdb91b7935ae6b58bfe9b7336e46dd4d6b9ad634fa6dccdb910e636dc41b8db49b6736cc6d7880e9e2f3c5c7e250ed8bea1d8a875c6c721d3379c3b650e797b62f746f24fef9fde1d4a744ce890ead3d6e2888f5a9d9b38347664e499c921daa704c29d1c1140161ff90049fd3064c7f44f3b9e761d5a775ceeb0ed93bfe7aa8efe9e1b393c3ae4df19be21daa710ce210ead361e2d98d869bfb11b46fe4f159e2a3c3275aceb50eb93a7674e8d9ea1cb353c14650e39a8e01ba870cd5505fd437e0c6875aa1bb061c3ad50db830a1d6a86cc3890edd435e29a875aa1ab159c3ae50d38aca1d72868c5630eb9433e296875aa19b14bc3ad50cb84261d92864c1ef0ec5431e1a3876aa18b1d1c3b750c388a21d4a860c0250ea142fe09c8754a17b04cc3aa50bb89f61d6285cc7110ed542de38b876aa16b14cc3ad50b389f21d62858c5010eb142be27e8758a15b13b43ab50ab89d61d5a854c44d0ea5369e7058da69a8b35142d350a78b42) (ReplayFast.packedGroup 6 0x459e8b387549b8344246e05187a30e47ec3b14ce98dba34d2675cceb19d23e42923c75b0ede491c7c351df9aea477a93ac6df1bd142fe85f878f1b2149ce39e8652a4e31b7485c526f8f76424a936c76d1bf60a947ae526b808609c405d515d916a457445b52698eda37ec84552678d2e1a6492f8764a4cb09846995263952e074454c5009a0121d6a930c275218d497e3b682a51cb949760a1875aa4b714e42b55259867e3c1a92bc0b1017231646098d32a4ab28e40c18a36a02b40541d58db2a2fb0bac8be5253a2163f4a87ec63f1ef136fe6df8ca921f948ce35e9232a4a31d44927c1c720d941de78987b720ed49362cf859b2105492e2348650a49342dc39e8f309d273a4c3b752479c4a347c7098e23219a32fc85a5245997a3304739506187421dac33e9060a48349043ad52438ed6315c1328efca483388c85a523f9e1e1fd47174c8f991e36627f1cdfb1fc548f66a3923b8c4e3b8291cc2a50ec93f567a88fd4a2ab1abc8aa8d2c9fc33f843b1523783921d8a91ac29705464172919c73d0cb548c618f8d98a45f1b9485c522d899642aa915c5a90c5e196a914c2751b85489e67c8e86a3e70ba48f95225898a41fa911c6550fe6195a65ad087196a42228d3c75307aa3b7c8438d07234d48863a983d5080a421a807d00f1bed460e55d8acf20a641c45b08ab724162b2c56c8ad715ce07fc8288d37162a455c8c150f995762b3c572905120a62c5487c91371b0a2a845b28d5b1a7e4124589904f207e27fc57089e71596375c55a899915562aa42c5916ea43f46ac8fa807f1a65482e5b0920aa43b2aac3dc8aa8a4372a5c0ec8a98a433443482652178336423290ac18f2119460e55890f9158e361457191829b03442447488e7085e3602909c8e9085a239a8c5d0491332462c827521193ce27fa8c5d18b13fd483e5a98b55241b0adc15a8d32a3e32d848f8920ba0e244da904c8b5011622da6c0c8cf1b6e360445a520795b21ef456b52058c62116432a52039c2619526c0c8cf1b6e442445b88e71cc63602900c76f1a723b3c3768f86a3ff128424c867f0d0a34e28fed015075a36ca8fdca970aea2a628fcd0c90f6e394a8fbce131dc2196a8facad915ae08040fc8770a3e70b9469b51d5808647528f8cb0f0b722c328f7c7e720fd47b68f68f74a28b45143ad51ed9a4a38928f5c3211e0147a61908f0aa3cf3b3c3758f78a3cb2aac0f08aa8a3c7474c7b290809ee73dcc3b64d81882a36028f0d015075e36ca8efc4491db547766fa9012a3b7321c6508d36a3b33b6c3d680e2a3af319c3c9907aa3ab09d405851d3852a0a8469951d183261dba8e7cad903fe2b5a8e6d05d016d472e70a90aea39322d420a88b6a38f1d6482e8f01064e34ca8dec42f237947167698c8b1a6d3dce38d8f72a38732f479a51c1a0ba1d62899cd5d159a2b9c828911115922b8c89951bf890a1d428decf43084e353469a51bb8cfa1b9478751b980863944058507196a618cc5aa4c9b993641c28dbc08d1a6546d684484ad219d46ce80984b4a3633d0c77b51af8d2e1a9c69c51ad8db642da7eacfd50edd3eb620b8fad1a65468624991a0a3572b640fe8ad6a35309ac8bd4dad8d7a190c7bc51078aa6441c6d651a787ee101c69a51a592ca3e544b14e159a0e38528d1c0431f8a42f28d0c4911a71466e1fc840b233639c28cfc76b0bca3d228cec5e10bd63f628cdc5e122ed46665cc900f172d465e2f88f70a32b02dc3c580b8a3271dac2f090b919f2195a8c8c7570ea617ac2f08d351ce242ac8c7ccbf2185463621784271a69462e6eb89e6a31336f45ff5187952e072454c51859a0e34d28c1d03f16ca2c4c69f51819b363cbc3ad517f8ea63d9483d517d838a39d28bdc1c320e945e63a983d507fa421a8bbce130cad315672b8c551da545d63b183d507ba1d443b28d89807e36228b9ccfb1b4545c67858eff1ea21dba8b7c9912026263a7dbc78302263eda8b6cc0918c634ca8b5c7531fb23c828b4cb99172e0c2c1848770a2cf20cc0228834a2cb27747d589dea2c72e647598b96a2c338c434490bd00861d8a8afc9650242258a89fc313227d384e3158e12a2bb02440478d32a2b70284780515991d2031447351579556078c5544ee79dce1d928aac48109163b3a858ccc5198642c270accb91c29454e7b08ec8a2a31a243b1514f9ec23a7a8a6c56f1fcd452e7f28da0a29338b438c51479ec21d628a2cd390992126485a51439e0e34847174e939a723b3c74951358ed617f476e4e938db63e1a877cc631cdd3f1617582e71a6d407e5cc86b7172d34ee7e38d3b1b8e37444ad901f1b9a260c6b58dd71f8a374c4ae8971131235b46bc89751316350c4d0902521de409c4ce8e8d13e227b47498a07140627fc81690392076443c822901b1d1e41248788fd12086356c5528aa315422ae455a8ab1159e2b2c563905315ce2b8c89a514183ae39d289fc1cb20e944f67168f0ea2531d6c6fd8fe5225144de55d8ab721ea44da89dc67d0db63c3a89cc67d0db61c6289bcacf15962b945709135a0a244ce81f8b15162643e469f8b651b0944c61908efc9fcb14e42a08fe4a24f449c3aa512f86a60d74896c76f0a7a1d6a895c5450a763f92894c4c12169449e7b090bea24b0d5c3b78ecf1f0d448e01f8750a243330469a511f8642400288ec7630786)) (q (ReplayFast.packedGroup 6 0x38dc3b64e6d9cda4c143a953458c3e3dc28d0cd5523414d0e8978fe5228d4d061d08ec0a67b35d499e533f85d23d8299ece6d01aa421a99dce6d1c060a7484353398d4a1a8c9948764a66f3e6c69b5335825a3b22999cac3243a2b02998c32104c24252997cf611cdd4cb635286a124bd4ca6994876ca6571a943949268a6530a6c72e53278eda379c3e09268a64b4c0c2ad93239faa42327f3c7631fce427c2c09282a6433ea43ac531f8ed6097488f531d85da42f27c0c0431f021d8a98dce151c4944b61aa835f22594c666468c231a6d391e05880b90102391a7c0d28f00763e047c853179a5e389298ac7530d8a1db414b907b18e638fa805c03b1f02402a989c75b1c463f6486b87f1219d4c468de818f21bd48e61ea92389d4b17c47528763008602ca90bc399242d4c3e1cc83a11b1a1dba986c4431db53bae3b683a31dd54c2e05c8c5919554a5e7a68e50a4f700ec3aa50a3a1b2428c192927aa1f33f0487c4d6d9ada262a6b7cd6f252d4c260ab907ea60f12243ab53058c420aac3b6530381e21d4c23280fb0eb94a2e945876ea3c7478c3a95239a4721d4a7dbcfb70ea9468e8d18754a23b44743a84ce799ce1d4a980cfdf0ead4b5e96b876ea5db4bb43a952eba5d61d4a75fcebf0eb94a069408752a5134a243ab52678d36499a93bc0430ea948a6914876aa1d743ac93b4c9399261daa85fd0bf0ea9475e8eb8752a3c347843a852ff86b60dea97ec75b03260d5c7cc52fb863e34da97cc35d21154bde264907ea3d341748f44d7b81f235ea97acdb5002636ea96acac715924b5456152f38ed62ef43628bcf17fd4bc6148829920b93ea63b582731f514b5e0d192d6a143428c3da90a09807300c3b852ef85da09bc8634e298c5238a2976c40507ae421a7e0d21b1f821d92975c45d07fe421a974c4630c3a1942973c7550086047c1738e64a5cb00ec6c852e38ea6117c84352e18eba14e486a52df9f9a2d9a96ec75d08d214546f54f518ede3d446f952db8eba14242a090d498b302c462c80b8a29f453c3ac52d98eae360c03a91bf20f94b5e18c8df6a2e345c485552d5958248748884f7b8eb23dec85752d396264aaa6bfc0c11afd4b466f192ab16264b3e81f8de1240e2b72966c6e321714b2e0a18df4a593351c6994def890a37ba6c4cd890ec545e63a9845d22f132ae6078d329987260c4c2897922be40ba68ecd1d198634e27f3cfe71956427a649d0b70fd642e264bcc97192637da963d05d1ca202ca962c7531db6319c1518f649aef4a3c05951d3810e022404080850eca474c6bb80591dea4172814c61f0cad43d687a8ae520a22c54570903f162640a456e903d162240ac8118b651d032d9c5b08e811f994b0e47488e724263d0c3ad4df5a2de4a7c6fa5253a092411c51c910d256a494a731c8e91cc6239a960c98f22de4a7c6108df4a57f359495ecb631f973f2c5cd52bb8ea236d400b8dbaa53322d404188b69ba3374494c52b981de03ec8444e759cea075c3a852b783b21d4295ac9910946263a955cb15205234fc95552afa55e2aaa959c75308be45e2958c4011a693d2e3ac80f91e954abe2c58aa8a55b13246b350cb8bc217ac69a4c9f993e432a8c3c757090a101495387e720f9486e90d91870ea14aae5b28d84a55325948d08962a0071224242900321793ff601d8ffca0231d5c2429010a54f1d5c242840520fd4a962fa85f11df94a6e3ab929b1a714a8e30f84630ca145964ee89df22ca13343ad52a1898642b294fc991131e4a7625181490eb54a6e70084c92159374e3ad86e70dca3f6471190cc9a872aac2c38aa89a77063c0e051839bf639ca8b9c5390a7a1d6418c876e9973421c65c8f20996732cc8b986529c37308470d5185a11232d48c24f4f9e9e1d4a93bce31067a3c1a6c0c03d1ecd459e8b38d80a4f349e493b9182a26749dc93c9132a41749e493b920aa3e349e493b91f0a26f49dc93c9136a1f349e493b90f8a3f747ec93c916724ee34ea815d279205540768fd916720393a0e8fd91671d05409e8fd9167204d3f268b391fb1f913f1e8fd91671f8d35e66bc8d42a0ab459c82a4db7a2ce36da7c4d1671f113e868b38fa09ad3459c6b44dbfa2ce36fa810d16723f640826e7d1671b9d37368fd8dcca02f459c80b4d6f9ade374a884d1672211375693c8dd49d2f47ec8b38e969b7347ec8b38db89f9f47ec8b38fcea05349e48145023a4ee408a817d1fb205d361693b8d849f9749dc7e550f7a4f243da69fd2791a7d3f3693c8fcca09747ec8b3904a9ab3459c8fd8d58a53347ec4ad5297a3f625726b6cd6d12e94a5660f906ea52731746368ed8997332e46818d34a523382c19b90b8a30b194467886550bd64612947c0450ea94a3600887709bcf379c3958dfb1c814a2e7098d350e463892944c3ff0a0a42aa943c7531fb2430a942c6e71bd14a0e24f84970ee54a0602c82a51db548e66ba83d924723b6a93fd05d016949f63b786df2189386e6508e1aa19b1d6c86687e9219d49ee1a98d36980330043b84dc19c421d626b8c56d20b5444e90391129c0f0a9470352658ed6370c13492649af335b44bd8d789adf459c6b78903120235c46e0520795da481c5775279966a49e43b19117166d49e659a85f5166d49de3528b909adb35b48fdd1fb0ea21d544a9811512a147ee4a9848d12a1) (ReplayFast.packedGroup 6 0x4e866c180751da1320624386c920f9302685e8e2723e5313638185f520013bae3158da29cb71db41cb8e5aa4d7089411687709adf35bc6f3c92d260624aa931cdb71b8e3724480915920a948469c5875722ca27dc4cc8ddb13d6280c7428e8f20862a8c89b8aa11ab64124885904f1bb248427c2cf8524c61d4295fc75709824a227e1cbd120e23f0c7e692bea35f1a843b652939c6e1b148454fdd99f234d2982c72b24d14d3e6da80191b754e7e5a98e2916a9432621a875aa123269c746521d95762b3c5688ac1243a2ad295ecd3f1f9a2d9495e535d862e37ca701ce0326b9403e807876ea56f15d495b52d395c22b746f18de125a54e2e58785b916194e9e35087570c9a4e9c3aa85b30ec609c4021938b212243242428d870ea143263aa80f90eae4e9c2d98763008609c4117864d271642448648ed3273e1db41d1934f20fa0a7498292d9200a3f7462d917f039a1d42848ce3105da42429c5c76d074638dc9c5539f81f21d5c9cf876f0eda1d542d9876304e20e8c322875b252638c49a7829d235e38dc6f392290dea38947ea853d211946be07c8757274e1d542d9876304e24a4c718934f00864b647c98def1b0e1d42949c75701f21db49d387550b661d8c1388043045e0e8c3269293212246bc176907d269e3b4c6c190051fba0a74982926b20f61d440e68caaa5271db41d18e3727153f766c184031f254d6670586df1df94e9e9d385b30ec54e9e2d8876d07461d9414d93a70d4a3d729d3c76d074609c407c822f0eca0a6c15e87570c8a193c3248dfb18da4e9c1b49359211a3f7480085070a261d543ac8f93008636040598751252648829acc51127354e9e3b683a304e203e4117876505360af46368dfb273e1d5c3229329274e4d6484685591c4a1d547059348a6b337ec7ee93830ea94e9e13885070a261d543ac8f9300864ea6628905d01654e7e3aa939f0b661d8a9cfd39f27521d5c9d3876d01f20bb43b585070a22485c3ac539fa7524e9c3b6839d0eae03e42d9876304e208bc0218ed30b621d9414d939f03860af49ac8f6b0a0e144c3ac808101654ea69d3876d01f24ea42d9876304e208bc0218eeb1da638dc6268c090b621d92604c763073a0a6c6c482bd0ea23dac6f78f93181202ca775d3a727521d5c3b6934f053a3baa9a7c64f0c9248843a8803b1b0d3bae9d493a70eda0e7432780f91dd616cc9a78e410ec60d5c1a9822f00861d6c15e8ed306fe0e1464093a1272616c40e18764a7534ea49d28757274e1db41ce864d0c9e192407c8e3121d6324c78386c90d9616cc3b18271045e16c43b2829b1d764e7c15e875b05623ee493591a91a6641746a387590dce1b942608d3526be3f549d04fb985623ee476c92210ea14ea69d493ab85da4e5a9d4c273274e0e7407c93a906a20c643ac864f275616c43b253ab8eda0e7414d8ebb1c821d6c1c093a0a7534e9c3b6830f1c6e09cc3ab839d0c9e192407c85b30b7216c43b187651b120a6c3a882bd1bde48847b5807123a94e969d3876d073a03e43b582730b6616e42d887630eca0bb4021922927064e7c6c48e37061e1d446f7916ca74f0e743aa93a7274a1dac13980f90b6616e42d887630eca0bb4021922927064e7c6c48ed31c6e1d440e18def22d94e9e9d2876b04e60e743ab80f90b6616e42d88765273e1d549acc7630ed60bb402193831da60c640e187590a0a45b29d2c75701f24e949ac85b30ec54d669ac875701f24e9c9d493ab0ea2100c8ea8754a7574d649d58273007a361a9d5c2ed0ea94ea69ac82730eae1b148d7907ca74f4d6413987570d8a360c83e91af8eaa0bb40218d87237d4d663ab86c501f219349ac8d83274a450c855907d198a46ba9d2c39d0a0e14443ac819b21194d663ab80f926b2144c3aa8f930b661d8a9acc7570d8a03e432685b30ec609c47838e3126b202c46c38def0ea14e8e2d68762a743423429c9356a73f0a3c15782bca73b1a943969268a73748a43aa53999eee1d629cbc5b30ec54e567058e310df6424a9c9c75920ba453a9c8c75301ce02f48404c9b99363c9a8bdc26b054245ea9c7c6890ec6010c3aa538d897e12f4847538b8d424ce29c4cab1207e2b34570538786ae422a9c2c75300ea3b6a776c53d1dd9485690a875c9d4717d475150e9897a15aa8b6c0b122da02ca71bce3721d14e0e3b582752691300e350876ca3171d6c51b92b523154d2e3a9861d26953c4e3b28f271e26088c6015381899634d29afc75b1c464d7c920537d9eca4df270dc75b0ede4bf41ab8e1b1bed4dfe1af8f5ca6fb0d7c77b537b9e621cdc34f9240a493492432d53799bf60d5c73953778c2639c29bacd7507aa448e8919250a6e70a4c7ae5371a492194a9b7c35b1eb94db62d88650a6d7333425a4ff5831e064c7fa8758a6d31d6473787b51d914d9e6078ef6a6cb4c2c83d5363a60603e46f5536185261d9291fd23f0ed54d7e68490d6a6bb39b414e92ea995731bc62e8caaa6b71d547b090bea6b3010c3aa53578ad6435425f81c0a6ab1d6482e8f009bdf37bc3ab531d8eaa00fc98e5353807602c29a8c0ef1bd946868d08f94a69f1db41aa82911c814d36202803b0ea1323e70d8c8e9e1b142c786534b87ba421a9a4c76b05da3bf29a3c043016946263b78daf203e462283bc765193a329483b530581e60af2765d07d1d96)))) (q (q (ReplayFast.packedGroup 6 0x4f8c71c91f51d0a27fc80d8e8f209e355c6b0925321e24f5474b8d5f27c24f5c90551c9916a22dc04691c8a337111c2208e0d233550fe36f8e24a87b50b43ac543b98b21d6c804900724ad503e3b585f1281d50e636e8c92a86f4c0c07790d4a86b1cfc64954338d421db2a18c76b196e42b486584c91c914ece9d9876aa85f3a8c951501595821d8c467897b0eaa48248af9014a85b465404091b8a7632b9c9d8542b816e0cd47804cad81de1d7266bc75d0a82140c86a4cb1828634da926ce9f0f663b2271dce131c76488a88dc3212235429e3aa8037023a3aaaa13c441284d50a63a88e6d054a0a5c1518e0928521d9482e846b0ade02e4853928f249a32c466b906b195a1dcaa14ce6d053a196aa13c3f90816111ca12ce132445474e01d91d30171508e01b80870171303e8ca8c0f237150868eb80591f5a0a5476d541f84ca09b47b24fada6a600ec136930a9dd73bac32951c9916a22dc8e492991f5950769078d47273d50566e29414a8371a9472e5419861e07541369074a82f3f4c8865415a09a40bc6e8910ca827379ca08cdc71b92240c9099054a07f40fc9e951af9b8a40baa06cd8307fe1a8c3b284030ea20164a0691af054a03bc76d540f8ed61a242d99119192550363ef9404a81700fc6c3540983aa39aa9aec76f06ae4d728f3c76f0932479c7114c47a126311c77e52db8eba11a496d5405a80a1d72a03ce3d0fa23d72a02c4691d814fe6577876518fe473c8cc93f8a80735e48848dc71bce35bc4c393dd204a4f64503902d208a2aec81890551b8a37344c1902f1ad6375c9f189ff209e41246ad93e1156e4aac5688ad915ae4fdc0fc904d1b6a44347e48fd29907320c8364c15982a3b22a00c32104c23bf29ffd0dd184e3bda9fecab727ed4fee9f189a71bad4fe69558dbc99d33dd4862872319d14a8669c8e01254136d63a88dbb1b6a003c0098770a7ef357456692d527eb2b9c9fa534fa69e1d429facbf925a14fce3ee84b4984730846118f98a7e340f49ef53ef9d1e4fac87c53ed9d1e4fae82193d6a77f1d8c5608fbf277d4fa63b18ac121f14eb64748d7f11cd4efe56593ae9f0b25ec3aa89991bae4f8c4ff903b1f0a3a3c82490431ab64f5c9f093bea26744cc6ae9333159a4eb297ac991131e051c97a53e79bae4f8a9f2d0551b894b2e4c892cb131d4e9682a8dc527493e7e18c8efca1eb356c9f052f582821dc27c1d3cf130e4f7481293d9140e38e46db8dc71bce25b44c1899f1d1a4f6c5018e8520663f449ea89991bae4f8c4ff904f206a410c9eb8abb159e35e481b904521e61d4482a8dc5205e494c6ad93e1156e2b2c5738bf925a22b1c5588d5d1f064bd46ac50c9a192239a6e8d10b1fa5462e3b5826f2691484601f90bc9d5b066c3ac8d071a0a3ab27e0cfc1242145968b2918aa5ab3f0496a4de79bce37429c5d38b21e9494e8b29252a4f34e2c93c51339f824e2c899520ba716482a89bd38b226d43e68b2938b21f147ee6f38fc1271647ea80ed1651bce3f0480e4e83a2ca379c74150279bce409a7e4cde71f913f1e6f38fc6a043379c8104dcf9bce373a80bcde7202d37166f38dc49aaf3f046ab51119f8244426ead38b1ba93a5e8b28de71d2d36e68b28de71b7135767e08d5c9f9f45946f38fcea1ef4e2c87b504b9bce45948254d59a2ca379c6ac50459f8241127e9d1651fa535e66bc91651f3d372e8b28d791b954f8e8b289e6a7c33f0455053dfa7162c426b6cd6d134135be6b78972a7bb35b44d153dba2ca27aa9ecd16513dd4f5e7e08aa2a7ab3f0455253d3a7162c4a9e8d38b16294f3e6b78970a79b38dc85653cb973e46229e4caab0b1e2aa29e3cacb15624eb657393aca78b04440898d36a78709a49e1526fa4de4002864c8e922b243226d5ce371b554f0e0e68e6aa783458464953bf957640c495553bd8be617ec6e187629837306c60e8f98a7774c1c83f87df21594e263a881cf022641b28a5d14b0eb94aae9c58abb156e2b44572905117f24aac89b8b1326664e229dcd30308d24c2c8eb4f2b8d3e3caa9dbc5f1216d43be8778d98a76b41749a353b38be23b729d8cb6120e24b4280acd791ade35b47e08de722ca268481289ef140e44246e38dd112e6261c4ce8e8d13d6280c81c901b1fa22a944b689831332375c4f389ff20763a3c8218aa3243a3e7c8168d5721e61d4482a8dc5205e442c7e9910f2092356c5508ab715962b9c5fc92d1158e2ac46ae8fbf209a405474153af95624eb656392d1a7164b42956d2ad0ead4d7e231856aa6731a8499c52d195c64b42969c75b017e3bda9d2cd6f1af235b48b28fc12716268481289ef140e372c816904512f625cc4c3899d1d1a27ac501903920363f4455290f31b9a260c4cc8dd713ce27fc81d8e8f20862a8c55d8acf0eaa3e148248d5b15422adc5658ae717f24e945589207158e4b4a7c2d1651f093ee63e48392a74b35bc6b68d7927163f048b28f9f134240944f78a07205a4114878897b12e6261c4ce8e8d13d6280c81c901b1fa22a9455c8acf20a61d546e689831332375c4f389ff20763a3c8218aa3156a2b2c573905125562c4c81f8ae3158e2ac45508d5b20923e16827910f141e3f4c8af902f221547e68fc8762a437388c2c492829af335b44d38d789adb35bc4bd8d6ca2cb45943ab4fc19f821d8c90d8f850ec9) (q (ReplayFast.packedGroup 6 0x1d5c4fb937b14de50cc9a08da11bda118c7aa85410a7a1d643ad8a39280e37f41af8751090a3e9c7ab8755198601dc8f48ed89987240c46791590eb2482482a8dc522be40bc9318de71b9a330c152839f20e22d844d3942b1db6021402b9090a3cf1dac722c76d0d461d94152875d26f61d5ca11853d0eb6144472287591eaa37b4a198c8123ce409c6fe8751090a33fc83e8fa706be37ec3658dad199a133c25a8e13247201dc82e87551e163a9478acf150d764a426d6c6951e5a34e436d8daca04f1d743ab876d26f650cc1be83950ed614448f386a30eca0a9467f8dfd0ea14dee3b7937b072a1a843b64dcf8fda434a9bdc75d0ed64dec2888756a6f74dec3b594331b9e1d5c24286c520f9373e9bd876f28661db43e98cff8eda1d5c242907d0d4638dc3b282a50d4a38f26dfc60f0c2a34d29bdc6a10ed61d743ab85110ea201d472c8ded0eda4a043518764999336f49c2d1991a92458a80ac75708fe4ab2a10c76b0bce49c292ac3011e25477e73691dea86b406c7e85415a0aa505298acc3b2629364e1d08d930be250d284ac15d21294e8e75182752746196aa0bcdc51ab640bc9f0910b156e505aa18cd6d204a4f649e791091b8e379c4b68989133a3a349ed8a09119e3e246e2902f130a26646eb93e3140a40e480d8fd127aa442c7e98a0120763a3c82193d725564f846ad9049209e3f3c9048a0ea20f441c2a8524f807a493a637cc6518de41ea98ac265239950cea198756a6e31dac2d9868926e1474e2dc91d2a49316cc924519b9b421f8486950838be63dc297ac76515de47d49554fe19cda1942a13c9652342258a735c67f0d8550ee6e38de6a45f1dac340922e9c1f427c3ea9068a85346ac95554119b6e50429d2c12526d131868848dc71bce233c0468c61116e2aa49d25417a82e4fda9dfc763146e4f3c4c393dd0eb64ad44ce8ddd27b2281c71c901b1fa24f546db8dc71bce25b44c189991bb64f6c5018e851d1e410c9eb921d1af23a548228ac121e645946ad93e1156e4fdc565904d15ce44345fc8fd3221640bc6e2905511d2239c2198431277d381e7039428a1a33d540d790d0a29b45343a852e18a164b828a6c043251e4e3c8a68762a7cb4f948175433a81a233c4bd87551bca50cc3528e0f28760e841cf83950fa22e7c3ae8a6f16c21dbc7aa90710a8214f43ac875b147248248af915924c641546f3896d130639ac98180ed01ca269c35086a30fca2f3c3b28aef23ce0a945df89f71c7a4624848902f1b8a240c1fc84050816111ca138e130ea23f8432a509192f61d543ac915f279e261c9ee899f1bba4f646e5909127b628248169045142238e480d8fd127aa280c7428e8f20864f5c55d90311ad6375c9f189ff209e41246ad93e1156e4aac56893f715b22b5c826820103f2443479f8fd32216263c97a817d010e39ba735d43328760e843ae8e0f072a1dbc29e875b0a821d647aa839f0fa21d54a0686a51b0647543b19427200e1a8435187e50d3e1d9415291d725023b6c71e941f0ea235d4897817f016247343ec83fb081a12d49478e6b1c2615d40e990831ec2333c6cc8ecf1e2950ee3b5943b260603bc3ae84bd23cd50ee3b594330eaa360c35187e50eca50ec3a89281281a11047fe8ea323ce0e8c1cc919b0edd479e3ae85111bd5505ea0b904ca87710341fd84050fb21a8c3b2869f0fca1dac7079433281a1d546c1923923ae12d4a1d875d07321dbc6fc8e1323ce303c3b18689286a364a8f3c76f1a9e401c69a875b0fe2479aa1dce0f0fca1dac3aa940d28661a9434a86a30eca0a943ec8d83080a475c6fc943b0fa644b43b78c0f0ec616cc3448c930e7e1b0aa1dc76b0a2238fca1d93b30ec550ee7aa876b0a22010c058826b287614e43ac942d1a9e4c54a184e0f8d4a50cc6f2940d0eaa360c35086a30fca1a7c5e787651c1e0e841cf8395173e1d745378da121a6508c5b0930308822efc8c4925528421d428f6d1ab27dd49564fb89a70a061d646c1940d260611043b7907108b611ac26c83fb081a384c481875523aa1dbc1529421280e475c6fd92551eea47b435a916f2482456480a4e0f8fca1daca1180ef28661f943b5942307321dbc1d187550d461d941528d831c1e1d446fc805923364e12a11c75d0a223682707c405120610341fd87d9177a1dac3518aef0eca1a845e7869f0fca269ca198de5281a233c4bd87551b0648e494091d7096a383c3ae8a7107460e645cf876f231237e47099423181e1d8c56085b30d123cb432d8c931a2612648f08cc9199a1b749bd86df22de28e46df89651a6a45643ac8a111ada371c9e78cff241240946f3898715b2373c813904b27b226744c18dcb1d1a266474a93db1bae411450493e31c722814500901b1d0a413c7e88e8f208e4f548218d5b21e64f5c9f091f0a8471dbc91c8d4f200e34d43ad86dd22aa4312707c6a30eca360ca1982a51db6015c8eb928112062ef43b58aef0d422f3c34a869f0fca269c3528de5281a233c4bd87550a22368487483a3073206bc5cf876f231237e4235845b20c2388c8b78d391c1e1d6c51c8d6d23c2332424a9159200e02f48128dbf12ca3e2460793d91b8e4f3c6e287631582372c6f389871b9a40bc9d986891f7e26744c18e3f1b1a4a44746899913ee05fc3ac8a111b324f6c6eb8a072412508c74a811b1406) (ReplayFast.packedGroup 6 0x47848b784b5202e35d41ea8f8523c64e44877811d23e9356e34f8695202a14a428e8e92a8231d5c9bd83a10ed6364c8f392d90a2229c44fb89a7286625ec3aa85070eb2457c9e7898727ba40949ec8a071af2284471c9037208a482403b83a316c20e6407788cf0eb628dc95a90152822406c4ce8de71fa23a344b693d527b6260c50191651d0a356c74793e120864f5c55d90310ede41c45de876b1bca1a843518f2b179e1d9457791ad27964aac75291ab20b9479e8f3875b1b264dec1d083990ede0e8c3aa876b01de37e48d6875728661a9434a86a31e5638043b2907d20fe0a9428885071c22133c6668759213212d40a781511aea48e476d87510886474c76651e79b264dec1d083990ede1d543b580ef1bf246b4a1990151e5546b63b5867d235933a66898e929b274dec6c98ed70ed5364e3ab937b1b2612fc07794330d8a1fac36486cb0eda0e6425e909909623fde7ea876f0eae359c7fb8759031e1d6c80a84cb1d9e384c6744d939b261db49bd87570d8a3b5c3b55105a20a1b62939c3a10ed61a2485c83a307321dbc1d0876b0b6649cc8134d939b261d8c9bd83a10ed61d5c36586c90d8a1fac71b91e71eea1d627fbc7570ede3e9c6be84c51c2649f27bad37b07421dac1cc876f0eae3dd47fb847f1d463cb4360930e9eeb1d5c9bd83990ede0e843b594331f4e35f426286a31c261d947bb82a51bf61a9471e51e79b262b0c3b1937b07421dac3ab86c51c6e03bc46789a7286648246db91e714e23dd43aa915f1c8a48cc9e78c41052e4eb482a8dc91bce25b44c4920713ee4f7481293d9140e2e7c1cc876f203e0e846f28daf0eae4bcc6de8d790ed61b243f583a320e22d843ad8a37256a4054816899d1e5a3b3c8228e8d0b624f6c3b28aef140646ac81c901b1fa24f54879897b130626646eb93e313fe40ec747904327ae44dc9f08d5b22ca28447c7927d26021c8431f90611c013dd68f38a71119e48246db937b1b262b0c3b18b9f07321dbc80f83a11bca36bc3ab92f31b7a1dac36486c507462d8471b80ef28661d548af8e4524664f3c6208297275a41546e48de712da26247ba920786be1a9471e4f7593ee269c9ee902527b2281c6bc90710eb628dc95a90150a9640b44ce8f2d1422411474685b11c724f6c3b28aef2036280c8d58fd11d0a4f5474790f320864f5c89b93e11ab645944bd8982a3cf4dec1d0876b0eae1b243f583990ede50cc8f3853d202a3bb47968ecf0c86192c7ba90610e4234e28f3d37b1b261d8c1d0876b0eae1b1471b80ef0eb61d54919835f052e1a9471e52339c8a010ca168071258d364e9bd83990ede0e843ab876b0d921fac1d194330b66409c34485f11e5a1aac3578d9321724a4498786a524661cdc7368e3f0eb21d5c23f80ef1f4e45147d58ccd031e0d7c25a8f0123ce2fe603b905ca6f71d7425e937aa0a7414c5fc920715c950a63b28aef285147b62dc86529e4f35d47934f379aea0f6479b87649bdb50b43b14e45987a30fc03b91b8a57b341432b503d8d461d92967cd5d25aa2b345718add259e40f49e993df2579479e6ba8e6d08923b6a9bdd37b0eae1d74234850f1d814dee350937a9c871d742818e42a5ef380497b50278d1216cc798537b979e1db4352937b1bca1d74a19875713ee409c8f3839f0fa22e7c5b086950d461a7c722876515de2efc15291891bda140c3aa897b0eb228448f68485277e501c1af8cc30f4201dc76c905d04ca446c19080b3025a4932661c97b0eb21d548af88cf241228449df92631bce25b44c1835f06ba456482a82a520e229bc3ae89a719864c0c07680e521a63d5429e8a39212240bc6e2901712060f5406884b521f247847678d391cd61d8c13a917b276939ae2d98e6aa1f31d643aa90f904ea4f0c9da50f98eaa00ec4d3897b0eb2457c9e7898727ba40949ec8a071af2284471c9037208a267c74693db14063a148198fd127aa28e4747904327ae2aec81890710ec62b042d990f915b22b5c10081f91e7e404c3618e311cca044c9e2831f1f3609b49c950138d5e3b3c3a190131a9237fc86f91f3212a02d2661c2a523aa48e43b184b50b66330c79a8ccf1d9e37f2661c05919854efe53789a722be4f3c4c393dd204a4f645038d791c7240dc822920920e2233c3ae875b146e4ad429e9411203626748698de71fa23a34981846b08c625b49ea93db1206260c50191651d0a356c74793e120864f5c55d8ab720622b4495593f7235641348868fd3221640bc6e28d69277e01d476c91e122363b3c71893ab0d854efe467875b256a269c51b93cf130e4f7481293d9140e35e471c9037208a406c7e893d5133a3a349ed8a031d0a3a3c82193d7157640c4a088de712da260c8b28d5b27c22adc8388ad127ee41348868fd3221640bc6e2905511ce35a48ea8fad0ec64efc8f085b30d6a37f67358d38a3db1d64904875522be28444bd876d054a41c44678a6f0eba269c3a8807500b247b48ac9263280e37f46f3835d06be434c4b68f550a7a260c51c8cc301da0394848902f202e4d3c95d91f3223650646994cc380ea3eb407151ed94de269c9e7898727ba40949ec8a071af238e481b904520e2233c3ae875b146e4ad429e9411203626748698de71fa23a34981846312da4f549ed91d520f2260c501876315823eb474290f323d937b63b682a50eba))) (q (q (ReplayFast.packedGroup 6 0x3a1474793eb15762adc5688ac115962b9c9049055235e442c7e9910d209a35745718de320e22d846bc902d208a40c49fb8d63222e1d8c6db941312da260c4cc803b01461d4472a876515de487481f92cf1a6634fc8e78b651ec23f2c7648b63182e3f346d993f1203a445272ac76327e615bc1ec84991caa1aa47f3921b1a3e41ac1e19283245618bc2ce8d44a5e71dac3ac83190eda3a6c800909306a60d54136826505ca0ba49798d32a26f11fc2438eb31cd63caa5fcc0b117f202ca6ebced920f54bce3ac808123c71d6469b8f6123c5481e6a48f2aa61b35d49864dc99db245fa987c6af22894a2e3ad853d19764a2a7bac30d1c6e0d4c1ab8f610eb6367485551d39cda0a947778654a47338dc83e51e382b24da27a0d14f1e824bea931d3e522153616570910b207e3f4c6c2910d16ca4134931902a9f0b384c770865299634a746585003a0061d528f0cd8320f94df667d90aea4c74fc46ae8adc9e3f00ec7a68f1f1ff945c66c1809922e1418e13a90629ab71d6482e8f0b21594fe678590aca2530d5c894541d8ede3e94a0e93f917fd4fa688b93e8a8233d8492653e99e4a3dc2797c6af1cd53c568b99056a0873b648e64c6b8ede0c647824c679e0a35248074deda00e37b289dd13b0ed544868428ceb224146ee8dd876aa3d747ac3ac5083a1061d8a779cef300ea319c76d8c6b1f594866666907ea43b1d948d58aef27ce281474290331fa243cc4ff904f1d1e494c9f590f5243a50a455b8ae51ac641447e992189bcf00f46c34dc7899e41fa707ce0f0ec54a8e2d992a2a7233eac3ad4f298c52189c6f981a30edd3fde8968c7320ca41ea8acc0430161332e26090aa9913431c6449000a5df4bbc3b54de5887a3e8293cd2791bc94f2e9e58de4a31346246f24c53a31237927d2cfa51bc936be6d78de4a43348649674db9a03a36e45648ae31bbd32ae4ce93dc9adf25b46b74c6f98de32ac6298d32a7b730ac69b4ddfa22a377a656c991131e4a7c65850eda22e43b281ecd37060240f297fc30125fd4e369c684bd19594cb699686a30ec93e5e76d8c67052e0a8c7cb524fa49e1d928dbc8b5116e4a648db53d998ba318c7a853d78d4a1a8472e50f795862aec5679053156e483c87b53d58d4a1a847ae53df9bd615ac7ea93dea7a7432c85b53718be24dc29bfd05d246a4dfa73ec2971cf932667ae8c991bed4f461a9835527254b56897912d2725453601d914c9abb357496a502588d2145486a521ba43616047114ddda41a37ca87bd1e521ed45768848db711d2239c063915ca4f31dbc93c93caa34b26646b5929f234a46ba9efc0ef03813df63ac876b06423df477e4dcf8eba4c0c6e793509bbf37846c28b652056444e9f891131bbd43b62dc82bb0ca1445e88b90eca04748346a38e28a1ef34cc9079428a49f493c3a84c5398a602da96fd2df21ed37566ea9022a1ef43dc8114d859baa36126efcddf27bd4f769ee8ddc9adb35b481253e1a7ba40926b7cd6f131137366b78986a79f4f3c4c35017a02e37326e2cdc51b99410682093e09bc7378c9e84de19bc24f4a6b0cd6127a9357e6af93d69bbb37749ec5025a04a4f626edcddb27b53a3674693da9f431d4c6bf907aa7f331dc9fc5357a6ae4232851d0a30edd364e1d1908a9d4b17dc7524fdf9fbe1d5a786cf0d0eb94e8e13993a29e6f0f5479b52e1a5c21d72998d3310ed55006a00876a9f3f3e7c3b54c4d9c6e3132640cc810ead3ee67dc8df6991f31d46474ecb9d961d5a9c3c399270d485e90b875c9d534c1c7544e2b9c6e38aa926d24d0eb1466e8cd875ca80f501c3b653c78d421db2937d26f0ed54286850876ea64f38dc9934faf9cda3eba995ce37265547963b18ac323ca4f1a93ec5e30bda34d29f1cacf243a2b0a6eccdd927c54c5e709876f0dbe4c5c93e5051a0a24f427e8cfd127a94fd656393f4a3fb47f43a8537ba6f6364c76b876a9813473c9554e279c4e30248f98fb69fbf14147ef53fda0624ff29d7c509195148c63ac8f61246234da6c9d37b1dae364c350876ca3332aec5679053233236f455b93f9159634dc5739157275d32a62a0856a9f133e246548fa09b271d545de8d92a8671dbc2a58f8e9b2727dc4d3937b1b260e8c2fb87570a264184a198c8122de35b481293d9140e35e41cc876f20e22d846f286a50fca1a8434a86a31e562f3c700876515de40549e5907d1ace0a943ad8a391c6e1b2c71f84c31f56332c66684cf22b240b47fb835f06ba1d645088965096a384c8848e39279e35d480d8d571e524c0c234845f14e2426448193911fa2053c0a88dc727aa379c4b68989133a3a349ed8a031d0a3a3c82193d7157640c478a8f2f1e1604945fa8f6112f647d48be898327d13ca635187650d4a0e8c93986530ec61b04794929103864d52a1ad43527a93eee2838fbaa3cf380469651eb811247aa6c9cd930d421db26c9c7e50eaa4dec3ab83a10ed6364c8f392d90a2203bca088e11213205440a7943300ea1d4424285070eb24c248ac907f241229c403b807107460e643b7907116c22ef44fb88cf1bca1a84351869f179e1d9457793cb054a356c51c92631e5646b4752808926fa4172931ca11134e25ec3ac915f279e261c9ee902527b2281c71c92631bce25b44c1899f1d1a4f6c5018e8520663f449ea8d79206e41143a88d13199a) (ReplayFast.packedGroup 6 0x4fe63a8803b002a3a72721c3d507fa3c827fbc7631e8a383a8eed29d23b9323e6508c8f1a6d4976251925ca7c72aec9f154378eba115c2a390d2a04b1444930c76b05da4982900cd0b1a22344c9004d219a26342c6888e930ede1abc7c693830ec616cc7c38d211e6148c63ac8d4909921d6c7d5835d031e48c2875d3070ed643ac85e52dd8a2e148c7c6525fa62a1d5c28886a10eda497c71b833f061e4b74812943725b21d5c28886a10eda02dc8e692351fed4b7698a925f06661a843b6830f25ba12fc3ab85111eaa390c8018e37279a13dc9fc4e438d421db491a905d225a3d7292fd3150d421db472e925f1cda0a5c15192350eca390c98184691afe445c13293a31db2190c05c914d0ea9390e15182971c860d4418c83210ede34cc6a391d30c4e432c77851d3853a474a96ed3150eae1444350876d25ba3964a118deb26a23d5422d8bf91cba422c14b82a3246a3f948958d7f222e09d419c82650ec63c0476c8f97017235d493d8e069aff35fc1a84bf98eae1444350876d1c6e0cfc187833317f21d6c9bf80b3016e360c8b884f721552fe6350876d0eae14e429e876f1cfa2fe48b891cca6334c6478053158d4a1dac98a921d22ba3d9419786a10eda0c3c18687d127721a843b687571eba43543ac8503097a452a86ac6a10eda0d741ab8dfb26fe1d548f98f611a92493434f869524013d963ab921d1eca1d6428184bd1b413d96350876d1eca0a5c14e8e6d0eae487486a915d0ed64c5418787d126fe44c476c8d331a8e41ac98187551c863e7c9a3876f0ec6488c91d8e089c87445c778506b8d421db4152876506d60a5c736875721aa0c3c3e88e37239a465405c8755222e0cc49d18763251e00ec70486431e521d442b7906b19ee34d4206905aa1ab143c23490d49ecb45743b586a10eda4c5418787d1243a1d5c7ae835f06ae1dbc7b284bf21a6390c98184630eb244c46e44f65a2ba1a843b6876b262a1f447ae83570ede0d7c1878e37243a1d5c7b287590a064b6ca1b9065283e372477e92d918ad3d968ae86a10eda1dac98a87d11eba0d5c3b7835d06be0c3c186921d0eae4dfc8988f651db234cc0aa90e322fe4c0c66b8755224e3d8460f92fb249945fe8bf84631ea6335c05b8755066250428aec76b0d421db498a830f0fa21d5c71b921d22ba12fc6d090d32336140c98184630eaa1d648d28e31067604c417693ab1ffa1b0c0598bf91a561d8c3a892351cfa1dbc7978fff20f146968d2876b0d421db498a87d10eae48748ae84bf1b42140c3ac913121a64c0c1878ef30d421db43b593150fa23d746fd8757243a457425f8da10a061d64898875521a6118c981919b0eb60c3c1868e3722a63bf47fe8f9f2086382c18f8f8d0ea21dbc1ad8e251a6e1aac357863b0c82352469c8fff1e76384c2bc905aa2a71dac350876d0fa21d648988755061a1d5c71b8331182a0d6c6398f6120f6026c0558ec91cca1334983907e982b1d643b586a10eda0c3c3e8905d1db234cca09907b025230528aec4bd22b93fde7fb8f5ca2bb4c543b5915d06761a843b6830f0fa248743ab8da121a6466c28193030eb24ee47ae91531b0613648e68c411bc94ee6350876d054a1a8c3b251538ed645743ab921d1b421d549d58e310d8634ac8cd90d326064c5419d8ffd0ea21d6c350876d061a1f4471b8dfb0d3e12148a2907f0d5e13348a9876ea2bb12f43b586a10eda4c5418787d1243a1d5c6d090d30a064c0c3ac9131234a4574779c4d91bc94696350876d054a1a8c3b2515d8eb61d5c98a8e37243a368480186a10eda41fc2668a6f146e140c50889f712f61d643aa915f21a6118c481876b061e466c467915d287625b44c192090fa244c49d69055061a46948d792b5221637644ff904f209243d49818ef30ea22efc5e78f5d1bf6454c351876f1b5e1d945ff93b906b631cc7b0907b1e6e1a7c755809922aa3e3476453b9a03e1a843b6830f275a118c48187570a061d644bd8755119e11ac22d9303146e1d6c4fb830d14de48cc76c904327721d8c79283310b66358a6f2cd830eda3d746f29182a2631dac1329130a2a71d5c28187590eaa1dac350876d1cfa0d4c18c8f1d22a54c569bd9314a0173f6492290a58996429298ad21d0eae4c543ac8503097a368298ac6a124be1d943b68e5d05460a5c7369269243a48d425e876b0d421db43ab8da121a6466c981845b08c611ac3aa93152466445c13293a30ec63b6478f8d330c8602e43a88d47251e402c2b78e31272a3e8c3b78e13081a35c427184db223a3f5c7c08caf1aea334c96290b4a43b12f43b586a10eda48741878e371eaa1d5c6eb85030a723f942a08dcf1bd64b64a03846908c60a5c77c93cd090a1d543a8803b1f5a495c77b4ef98eb60c3c3e88757098e3be480492d318de4d726ebc76b0d421db490e8dd7280e0a9435187649baf1d643b586a10eda0c3c1868f55225a44bc82e8dd70eb60d5c3b78f410ea9375e350876d225a44bc7aa876b22e64e4c3aa521da6f64872a0fd41f04ca375a90ec6a124be1a8c3b24e078ea212147034e55a22e099413692c91d994c563b590011aff0c8482150798eb61d5c34f8f2f1a5a388c6ba8f2b099241fc86b8d8320f235fc0639314a8271a843b68f1d1db202e26b1c9a7256a35b45038a111c72406c7e8875922be4f3c4ce8e8d1406)) (q (ReplayFast.packedGroup 6 0x4eac3618d2b0d4a506c69d8c6d1e5e1ce49228cbb06ba422c71b8dc79c02371c7954cbb85ca0ba469b8d491e5549163ad9245197642928dfc7550a221dac8c582ed0ec617a42ef876d0742157435282e90a061d642ac8e6d1f5e39747ae8e1d065e37ec7b28e0306ba1dbc3ad91bf0c263f647d88ee0a37f15742af85110ed6143c8c5875505da1d8ca0d85030eb215648df533b8a221dac3b683a10eaa462c17687630aba1a949d5855f0a1e506c17485030eb215647b886531cda3ebc67e8e5d1eba38741978dfb1eca380c1ae876f267646fe3a980ef1ffa46fc83c533b8ca618ac3ad8ecd1ce24ceaa0dc2731d460cec1a08f711cda1a84a0d518b8a1e140c3ac85110ed6157c2ac918b1f4244c48638efd1f3e382c3b790fb061e0c34350928b18064eb46fd8f8d1c4a469c3b187550eb21abc35585b322da05840b38f6106b634cc6a38d3b01f2474ca114d3b9ee217a4901516d9bf61d543ac916d1d5600ec3a8869f244245140778d3aa2db1d640d681b122da417469991cd181a39ba8b6cdfb06be1a7c8a251a79bf61d5402191a71d5606c48b6835f0d5e1aac34f9144a34f059c7b0934706b63b646998f330c56469c3a852eda0ba34cc799875125da03bc8214c038ab21444281850f23163e842af876b0eb2431c3aa8f9f0ede43ec350928b061e44c4601923d0eca4d84840523d85360a4c9118f71247a34ca840c7530b5e31b41ee908698db0fe4802840b01f2480a9d6c6a5280d4a2e863876b061e1d647cf8efd22622844736928b275a1a94a0353ad8eaa457c4bd93cf2412233c6db8903287625b44c1899f27ba44c4863876b061e1d4c9d69055235e35ac6ed8a0913ee35e471c903714063a148198d5701de3ff43a890431a9e39b45e7830d1f3e1dbc77e8e0b1c6e2efc6fd8c7306b631b41af8e2520f642047b08b530eb628dc315863d1b0635d44d38e8f16c212148b292b51ac241fc79d8d5f221644846df8abb1fa64a3c6bb8765206244347558087010a015c820814f22994a2e736876f1c16186430986a51eba37ec712862b1c2639c46a38d3306be1d6c945900aa14b3f648524fa18a221dac1d086a10ed9462e288876b23160e84350876ca3171a94288876b0abe140c3ac918b0d421db473687551cba0cc47d0518b84ea1d8c1398ea31ee1300e736876300860bb413a8c03074a03e43ab85110a06143c8128f5b23161d648ea80b31c6e31243b7832122da312c0b1815d25e23dcc6348ef69807300c3b183a11e3e40943ab4f1f87421d8c13a855f0ab238dc187836b0eae1444281850f27061d641908f1f26c303bc14b90429e3f1d5c3b1827505da010c7368f1f1b0e48843a84f1f8ea60c643b787570ec609d40218e6d0caa33c47f786271ce2430c78f81b122da0f749b04f1f86421d4c18c876f0eae1d8c17680431c323aac983816102b641fc8d884c90a4e3e3434f8ece9f43157c3ab85110fa24e0c77e87631f421a847ae8e6d27d13e863ab850f0fa214449c187631dfa44c42af85590a060c341878dfb06d60db47018e7b0ede1d4c0778fa11ec20d741ad8d331e3e3b64a0993e90b66351c7a791df008a37fc7098e7309ae33aa7d0c7570a1e1d4c077830f061a140c701876f06d637ec3e8851127061d8c77e91310ab215747d081ad182a46041af869f1e5e49027d0c75301de3aac69d80a301561d6c7648fa1099a39ca7b2c30d061e38c4176832f23e61d8c6a485b30d86380c3b786af1e55380e0cd93d09d7f3d5429e912d225e1d6c82e8f409cf7501c3ab87d10a223e7423193830ec63bf4281830d061e16cc73d876f27a23d540cd84bd21a539ee2318ea31bf63b3472a83f906be44b43ad933ba48a32ec21290a4a5ab3d548b992d4a4bf4c5419e925e9f53118c7d48751080a1db499d8e5c9f533ea42888e7b260603e475f4e7b807639ec3b68f691c063972723cd8307fe391aa0bc75b24264ad4a0b515d8eae1d4c24283d51ace12d42908f20a43b3edc85e5171890a359a6d8c2af1b614dfe14f8d329c0f0d54a0ac2931d3547763a98d350c264a1a883cfa30ed5498e884943b1b9a2674746896d130626649f38a051d0a40ec5078a011fa648249315417946e4424a1d8dcd195626747468a0912da260c4cc93e7140a40e480d8fd11b9640b482289ff20763a3c9f58abb20624f8c3ac8a112412459482a9416a5d316c49744db99b6e50ec6e6899d1d1a280c7428e8f27d625b44c1899927ce27fc827904921ea2adc5658d6d140e38e480d8fd11af23a548228abb20624f8c82991fd084e23a46dc4cd599aa349488352b187e64ac292ed25d23b947966db943b1b9a26747468a031d0a3a3c9f5896d130626649f389ff209e412487a8ab71ada281c71c901b1fa235e48169045157640c49f1905323ca4fdc96194149f2f46f447352dfa07e44549f8902b20e24b7a5fccf5502c62fe2895c3010d461d92990c5110a064c829f2d109287637349f08a07133a3a34501903920363f444b6898313324f9c4ff903b1d1e4fac95590f52092413c8878a11141e3f4c28492092216233c9f24bf9a1a64c0c05951b1a3621d6aa11c3a501f20702935d26b1edd40a630f922320521d8c88b870d2691474e09480b2a29b4bd49e553a38ec6427484281c9251e3b4a6bfc75319be338c1f99286a5534aa43ac915f0ea9) (ReplayFast.packedGroup 6 0x1f449788f9d04e6140c3ac918b266e00ec5fc942f0ea6118c3ab876b1d460c3428782730a061d643aa87d126424b549788f9d1eb61dbca1b9337007644c4a17918b21a6446c78180b102ce399498393c5003e00748959085196232949f98ee4a2370c3c3ac875504e6319c699829106be00ec186875301ee03ac8428cb122363d0c6028c712742021c0b38e651d564c1c9e28c2d27e644ac93553a1807609cc3ac8e6f016a3d0408d811d27423274935d26b0ec9446e3aa8759223639bc7a0811b023a051465290e50ee1446e3aa803b02ce399475593c5185a05146528fbd21cb0ab487250858a7a0c3c3ac875518ce34cc1af8f98a66f50bc3a9918b266e3d5423190d2a66f1dac751830d0eae140c3ac87550fa24c8496a8751266e50bc3a983d5096a32c42028e3720fe1494a1b92f122620c3c8428e6f20ba446c1af90daa237446c3a950858eae50bc3a98751080a3a8c71b933720fe4b541ea84b50a4a50dc28785030eb21dac3e892f122621d547ce8273061e0c340b38f61210a0d7494e80b321b64c0c7a18f20a10b1d5c3a893370a061d643aa876b1d460c347b092d506ba1f449788f9d02c250bc3a984051c6e41fca1b8e0b1eb61dbc898830f008a010c3b183d50d3e12d48428f910a4a333492e8cc10ae6436c7678f431e42155c70990c4a2373d0c2318f20a66f12143ab54378eae1d54287876b1d461f449788f9d0a061d6496a82731c6e50bc3a98fab02b60574a1b803b254e1d42a1bce65016a4c1c6c19308a5e34b543ab85030eb21d543b58ea30fa24bc40a991f306ba1a8c3b2829b1ebd4bc6a17875323164bc47aa8463097a434a978c76b0eae140c751832f1e024b543ab876b1d460c3c281875920ba4bc43e8835f1ebd319e0408f32a6431dac172831f1f394b563ad876b1d461f44a178753231612f496a8f9d22e6118c86952d58eaa1dac9d58e3123161d5c3aa942f0ea61d6c25e876b04e63a8c71b86c325aa14f499090d32606401296ac76b0eae1d548c58503285e1d4c3ad869f1d460cbc25e830f061a1f4423190d31eaa4b5463353218d3e1a543ab86af25ee3b3a751c76b1d460e7c99c4ea38eae1d54281942f0ea6118c75193210ede269c4bd875922be240428788cf241236dca1d896d130628444fb876b231629bc25e90d30a7a1d6c51c943721ea412482789ff27ce26646b58991131e4a7c8d7814320aa47cc99b88e911ce446c7a181810d461d94181829f0d4238f2a1bd3210ede1d5c3aa8503231650bc3a984630ed612f4869853d14721d6ca1b8ea3134e1d648af850f241225ec4678a1113ee2efc537902505da4cc47cd8fa327961a845e74fa380864f3c4808db7287625b44c1899f1d1a280c7428e8f27d62adc9ee8a071c7240cc7e88d79206e411455d903127c641c45b0875327ee41348868fd31f4648843a8940b0caa19447f7874307ba1b0c3b28aef0b2212b40e392ab13223b4c56b91e5040601ec8d44fa3956e4f8c829907116c239b430c86130c3a1d94a148fa315862b2c57392d1158e2ac45558c4f20aa46bc8858991131e32b4253849d1aa2071469c8ecf1da6348c76a4c4f91d2239c96184272352313c7098d351da633cc8f64fa38b663cbc34f8f8522de351c8858d33235e46a46b4807b23f940969e789011b6e50ec4b68983133e3a345018e850ede14f451c8e8f27d62adc9ee8a071c7240cc7e88d79206e411455d903127c6414c2a284bd20e21d4c2318b610ec62b042d98f2f0d3e2b2c8b78ae70d422f3c9e593f725a24134563910d15623f4c5558aa92216160c2c691af1d8641547f788e911ce186430984271f093a8e990918b14de1d5c2818a1113ee25ec3aa875922be4f3ca1789010a1e233c9048db7287625b44c1899f27ba281c71c89a71d1a280c74290331fa235e481b90450ea62efc3b5827504da099456092c321e641548d78d6b27ce27fc827903524a64fac87a82750ec609cc3b785b31d454c863ab87550a061d64a1787530ed60e5418c9321204a40047d1876308c64fa43528e6d25e53a8e838846316c209d47518e550ec64ba495194291a572f3c9e5523d9cda0a7c91e51e38eb21dac1ca831906aa0d4c88f910720023c7417482e504da478c69953378ed647cc99b53358bd23dc2a17d18b26293e8e3b58fa306324eaca179000a317462c3ab511f8ed6099488f541b8ed6424c800926f28361d8a926ce6d1bf61cbc7205311a6221d6a99dcea71a65462e2af85590aba1444281850f0ed61d643aa918b1c620bb4174876328364cec1d2924d0ea61a842d9876d266a1b0c3528d2b053a30ec190931f1eba3d946fd8e0306ba1dbc34f930ea49b03e43b583a50eaa0bb43b1941b0eb21a8499a808906424c7c0598f031c6e04b43a8924d1d921d6c26692a6a66b1db407c876b074a1d543ac93351cda0a6c148829925da1d9299ac7550ed61db435287591cba3d7470e832f1eca0d6c78e8d33239a02cc6069334a6771a84288876b0eaa462c17687630aba38c49d586c31a561a942af850f28360ba428187590ab21db41d0933b0bbe17a48df92231f7234ec79790a50ea603bc7fe87511ffe319472e8f5d1eca38dc1ae8f3b0eb5319615286a30ec93ee63b5876d07421d643b7831920b2066c18793d1280e3ee47718c65060a4e4a852c2ed0ec6488c3b683a11c62))))) (q (q (q (ReplayFast.packedGroup 6 0xa9477750858b661d8a895c4850eaa1d44176940aa48b0fe49224f5b8c3e3d6a9dbd3b70ed54d9e25e9366a4b74bc492d50c999ba432288dc75d27a211a46f55437a51e0f12652c7550ea200ec1e34da98eb21d6c0ab8da8a463130c91852a1a5421d5a64ecc9d1949491666f92449eb738143b64cd58e7e335278acf551e2936c66d8876ea0db41b43a84ca9a5e232a27fccff90ed54ef62fb93bca5ff0a4c97f4e7d9cfa1db27ddcfbb0ed5389e7138754a4b712f492d4d939b261db2874d07721d14c36981930ca60b38dc9825387a70e1db298ad3150eb9432667090c8a5e3142c9784d1d9a523472727c75d20ee393a96ac72d24d94c864bd8dcca05303e480252198eae11fc90c84b498ff1d7483b84631d8130963aa90bf217a30947e252e98ea2014c8914d858072021c05953b78d124eda9eed209119e24043a98763158636049ee529fa53e473c6c253e5a22e45da662d07d198a42aa8c4d303222e107405850c9a19236e43a94fc39a8234caa06c3ff281a1d4a873cdbd17fe439c7e18fa4a0cf19442f69202a7fb2aec87a93fc9c9b1d8c5619278a6cf4f447304c1398264d9a784cf091c993c9e6e6899d133e26444c184a7255225b2a0cc07b283145e68bc8e6d0d4a1cc472e4ed19e423b4479352a3a0ba4cba6eece0d1ce13abe73682a5244135668268d59242628e27acc75107ee3c8465e93a39e6a4e8a8c2c7530c3a46127a0c7530eae10147a8c7530eae12141ea8ce71f4d4f4628a92f0983b1b6c34087189f2f3e5c4745073a00a41f25fdce6d0d42397283bc51125e138567ea8e151fb21d6c0c790b2a13b3e44653909c994b1d94652907717f641cc11182290ee130263b28aef181131466fc8ea518a2417273dc76b0ede338c2f0862b1e921b7476686bf21893afe2658d669b7323a48c688e69bb74fd46de52f1a5e21a843b6506d83aa01ec83653f595722ac456793f4a7bb4f3c6db943b12da260c4cf93dd140e38e44cc8ddb14063a148198fd127ce27fc827903527d64f8c55b8ea315ce41446bc9037208a43cc82991fd1b72239c6ac901d1aba2b8c96f51b180f641d2751cacd15964ccc558542f808200dc8fa52f1a5e23d54a17875308c6462c25e90d2a5e350bc3a992f108c62d843b58ea3061e0c343e887570a0628444fb897b0eaa1d648af89010a1e233c9048bbf231629bc25e90d323621d8c9c182ed06320c7c8b9876f147241c475f8e7b183a4f2c3508bce983b269c94f91e49cf71d543b180430eb23d8469b8c1b1cc946c6a17875325e2118c99a84bd231650bc3a992f108c61d5c869876b1d460c3c18687d11c6e1d542818759236239ec60e922318f61dbc18c93d127260ad47a84c1d8eae140c3ac87550ed63a8c1868e7b1ec2462ca178753061e1f448d88c1d097a4bc423190d31c6e184c7a083191eb24f447579181010241fc1fc85b31bfe3e146ee4f41a85e1d4c978861d15de1d943508bcf1cf6462c53787570a0628444fb897b0eaa1d648af93cf1202143c46792091b6e50ec4b68983133e4f745038e390ed63a8c18787d12362307489892c320aa46bc6b58ddb14063a148198fd1097a118c869830d1af240dc822876f0a7a1d6c51c8f411d1e41749f591ab157640c451c876f20e22d8450889f7177e269c9f389ff209e412487a92ab279539ee8c587570a061d64a1787530ed646c460e84bd08c6434c73d831922e61d6c51c92a298f71d5c3a992230c4e384c3158e71231e41fa71dc7530c3a16b41ee8feea5474bc43b7942f1d4638dc95185df1c7631ec351876498f731ec3518aee9c771d4c23187571c760fe483f8cbf20cd31ee3ab850f0a061d643b58ea30fa244c43b7942f0ea64bc48e78b9f231629bc50889f712f61d548af93cf1202233c9048db7287625b44c1899f27ba281c71c830f258641548d78d6b1bb6280c74290331fa235e481b90451d1e4fac55d903120e231ec5b0830d177e2f3c8c489a727c94a8e5cf918b14de1d5c2818a1113ee25ec3aa875922be4f3ca1789010a1e233c9048db7287625b44c1899f27ba281c71c87530ed63a8c18787d122624b0c82a91af1ad6376c5018e8520663f446bc9037208a3a3c9f58abb20624bc43b7907118f62d841868bbf25464ba45e7876515de46244d391cf27cb32b49f24e7ba85e1d4c97891b1183a1dac75187d1254a16cc974876506024bc43ab876b1d461f443aa92a50a061d64a17875308c619443508e6d1cf5307625e918b285e1d4c97884630eae434c3b58ea3061e0c343e88e370eaa140c718832f27561b0c3528c1d18fe44bc80787432052488c7368f5ca7d3133c7954c1d8eb21d5c7b091f3272646046cc8d49225a41fc60e8c2b1e0a360c202934d0d3a3a743b251b1897a462ca17875308c61d5c869876b1d460c3c18687d10eaa140c8d88e31065e4eac3618d1927d247cc9c98d49225a3c129f4c4bd231650bc3a984630eae434c3b58ea30fa244bc23f8f04a3631d5c2709307097a462ca17875308c6434c3b58ea3061a1f443aa85030eb212149a587510eca00ec7328f61225e0c048d88e6d0d423d728d8c7570a061d643aa876b1d461f4489884bd231650bc3a9846321a6430c8d893e91df946c61868f61225e0c3c8b9815b23612fe66789286a66b186499a53378c5a37ca978c4bd0eae1d54287876b1d46) (q (ReplayFast.packedGroup 6 0x194c99a8e2899b31d5ca068cd8990f1dbc1cd93370eda1dbc18a839b06ae37dc6438c9118e9508e88b942298eb1dbc1cd835726063bf488b839b284639b47af4c918eda1dbc18a839b06ae37dc6488c8718ea31f480790270d461d8c3b2827524ee47e26acc3990d421db26b4cd69235e442c7e9910d1ab137a60a7819f212d4cde99b81c09bf340143aa4c97a10e339c7d790aa98473d843ac8f551fca15046118c96a54b38dc8554d198ed60c6478e9056a847508c8428650a8470e94a1180f9266f47848465391899a4e42892cdfb2249463e3a98463231e45da8e0ceb91cba31a47f291c0a6e70d6c9b951e18eaa1a848f050c78eae503483e51e18eda06cc8f090c7266e3464352908a9a334cdc68c81b123164a946fc87569dbb39b47af4df988c638dc91c8d8307f24014a068df9067e3b746f487631f264462952c1b3254a1d4a99bcd190362462c25f93371c6e0dac34f935f0ea61d5c96c92391bf23b6c83d940d215a35d46398c0f096a1d8c666868922914d7e8c58d19266e38dc0d8935f24b241ce8398756a6bf462c25f935f1fca1d648968d1903621a243b18757285b50b491c5337836606c48c584bf266e1d647f2935f265a1d4a99bc4bf265a1d4c9af912d0d461d9423193d717f60a7c82e8ea4a18f1db468c81b3035a06c48c590c7266e4d5c7f2912d225e1d648f18753239a360c76c9239223d478e0d981ad0362462c99b93571fca1d64897876b1a32478c9e68ecb061a1d5c8028f61066246028f1c6a30eca06cc0d681b123164cdc8f1935697f71a9499c8bfb0ca1478e7f287592452478c88f87630ede48f49eb51cd8ed634640d981ad0362462c99687570eb23b2c187830d281a47341989392a66f37ec3b58d19036606b40d8918b097e156c23184690ea61d5c34f93371de20dac9e6830f061a41ec986923118e64c2c25a8f2b025204c492e8d21248636747bf4ef1a65a1d4a99bc4630ea634640d9918b1b0648e499650c78eda06cc8c584bf218e4d7c3a992a58d461d941528f5ea18f47843b68d19036606c48c5855b218e1d8c95293370ead4a9675c86a30ec94cde2ad876b1a3206cc0d681b1231638dc765830f196e360ca069337222e3b840588d4f0262445c05b876b24864a948b98c13982634ca99bd18b1a323b2c71b8cb7036606b40d89337200a1d4c77893d4a66f0cc41398dff1dd64cdc6d150c78ed6431c76591d50ead431e3b582ed218e4bbc72091171fc147863b68d19036606c48c584bf0b6216cc3b2876323c21dac3ab8c0b287a3ae491c91d59b0650348ea4c0b8ed64d7c2b5875308d247549308e3725b150f68c58fe5225a1d64a169239245150b66c1940d285947868f087569d733ae43b651e19a3247843a981b30362462c25f943d07aa1d4468c91e10ea612fc8c581b1036650f40d686a50b661d8c01f85b10eca071c1ea8d75097e4d7c2dc876d1fe6302c14f91952472422c7f2912f1bca31540928eb7025e4f148dc918098ab1d643b1803f038e3504860917d1a663d8462a90ef18563f126f2c7590ec600fc0e383d51aea4dd49c4905d025e4f148a791b9992a395a8cacd83281a4654837543da87a1b0471b923924b2401264bcf611a6e1d647f28c96a32b465460891b89a3312cc68c86a51bca1dac35081b30362462c25f86a30d2a1d943ab848508fe38043aa87510cfa50f471b933b227a00fc2d98762a87b1a8c3b286a50eda4cb49eb933921161d4c736829325d6118c9af9197210e3f943b18d8328794cee3b5867d1c6e4964783913b237617dc3b787591d4e3d9a6f2c6a1036606b40d8918b097e1d5c35286950d461d946f284ab09661db498384851c021d543a88d53267631c4940845d23b239b47af8e5d275e44a43b753af8d4a39b470e876d1cba0c347af86a30eca4ebc776875b06ba34dc9fc8faaa3b34a0422e92eb08aa016415291d89f571a943b68e6d1f5e3d7c855835f1f5647ac6994c718d4a1db403a809d0ea64bac638845d1cda3ebc3b78eed1ebe397485593af0eb60d741868fab265e1d6299dc75100761a8c3b286a50eda4cec03a8e1f00e631c43b7875308c64d7c79790870a821d8c73687591ebe44b49634c718ea61a8c3b286a508c6421c7368e0522523d7a6f2d3071b061d5c242940d1c021d5499dc75126a6475401d826504da1d8c74e80b91e5e304499d876ea2533dd4894875899331dbc3b683531931301675d875aa10b09d48424f43a2561d8a777ce51210947868f086a10eda06cc77787570d4a397a8f0c1b123161d5c8f08f432472503460286c124b1301605885b324ee1d8a92cd11724b13d0e350876d03663bbc3528e5ca5c3066c0c98cb0a50b432c9424cb199624c0c3ac875b01de4b8267ec65119fa194a658c6a10eda32c43ab87590eb613049bd8f430ed6301428290770eaa1d7484793230d4a4cb43518e37061e1d9483f82a51b063794921813118b130169bd8cb10eae1d643ad84c1279a4cb2882d1051b553d0e65887570eb21d6c2838e2126f638dc9964ee58a724c8c3ae4e4f8a0a50342784fdfa81a3f7a658d37b0eb61d643ab8cb10eba12f47274cb18eb21d6c350876d19624c8c3ab84c10d4a1a8c255876525aa42d2658c7590eb64c0c07792e1a5c24c5268acd0f1a2a4aa2688cd0b1a224aa2751cab71d454c8e29c93229ddf) (ReplayFast.packedGroup 6 0x3fae9bd8feb1cb1493e72c8d7507ba493a975cdd9256a442a87dd0fb0ead43a61818d36a1f743ec72c845d21d24bac9b383990ede14f42a093d1281a45cc91c93410ed60e8c2fb92730ec6151c25e90d10eaa010c85f8f5724da1a943608e3d1cda492a936d37b1cb21d5422e90e925d64d9c1cc876f0a824f4493693410ed60e8c2fb92730ec6010c25e90d10a8e14f48b990bf1eae38c4a06921d0ea23e9c72186c1197e3b327abce5926f61d6c3ac940d1eae4d9c9a0876b074617dc939876307321dbc706934b0eca4a44a108f072172365478086cb19aa1d040938d350d4a1b0c76a86571cda02947f98d871eb142fe9bd8e5926ce4bac22e93d126821dac1d185f724e61d8c3aa8043281a45cc91c934b0eca43a41cc876f0a821d6493690bf22c242f464681171b1e42e4175903d26861d047368656a2e739649e8936725d611749a0876b0bee418423f8f2aa5d74dec72c940d08ba4bac9a58764a5d7396422e90e925d645cc89793d4a2e739649bd93d108ba50348b9876b277a12143a8875500764c1c93690bd1b2243a48a385fd0bde179c3b181c7184a0bac611916b1aea43028a3ce5927a211748b993bd090a1d443aa803b260e49b485e8e311b2243a497590eb1b1e3ae472e8fe50606451a975d37b277a39b425992eaa77b12f49e8940d24721d549de8e60a43b44bc7f2921d0eb14ef672c845d0d824ef45fd4e61a7a250347d38e5926f64f448b9876b281a48e473086a30eca1d5435286a1277a42e4705907d0d9611742b58fd509ea30148bc86c30ea216e477a875b1d764ca47d7918f0edd3bd672c937b27221d949e8940d2472117429e85170a321dbc25a90c31c0e35d47368ef526a9301634f86a10d7a1cfc716876f202a30128b9ce5926ce4dec72c875527a249b4a06845d21d23f548b99337015a02bc050934b0eca3bfc9de8ce91c36361c3a88eaf27ad386e72c845d17f53bfe7ea92a5061a48e47159391200636441978eff1c3545ce72c845d21d23f5425e875527a249b4a0685390a7a45cc3ac876f1c6a38dc91c8f75198a400c2438f051c624eac3614e359cb21174874853d0ede14e43ac91730eaa4f449368e5908ba38d4a0d80af06a217dc674d3ab17f549b672c84bf23c2398271ec6a11c7931f63508e5c9f1f0e842f8876aa30b4dec8c24ded9cb209cc8145319a25e44b47f2875920ba4c6474f52d9874603e499b4f13a0ba0a7c789525f9cb2187c73691e1027a4d0e8be93431c794cb67678ed4a30b16c48c2511b81f24cda9a8cf0326a6318c78d4da184e63c22744ce5919c633947444c83a6f6240272cd37b0ea54c562678d38a6f74dec3ab93150eba41dc25e8e590eba320c3b78da10a7a1d6c2a087590eae41dc25e935122361a943aa86a10eda4cb471b925f25b24ecc6f65315a62a1a9464186a10eda1d5c7c785070eb203bc63e8d0d1faa1a7c35186950eca49b467492d49f1f4c547c793df1c6e4cb29efc75901de4f7c7af8c830ede48543ad869f0d2a44ec94d53df9ebe478425e80ef18fa34349ef8fd50eb6499c96c923f0d3e31d291fc75519061dbc8a186db222e107491f9158a4cf1a943aa8c830ede1a843b687571c6e1b2436593051cbe499c8a292350db63a9492390b89ebf1a847af876c9f1f1a843b68f5f262a3e3c71b932c9f1f31f47ea86a519061dbc3508ff90d461aec3b2926d1f1d4c5698a876b0d423d7c3b64bf397e630dc94652e1a22e17dc0584c838d421db4641839925c231f273ec67d08fe3caa760c54127b1320e350876d19060a94351876499071d743ab907719064c0c7604c83a6f6320c350876d1cfa32c41ab8e411c6e1d5c3ae907727661d8c3aa875d00861d5c83b86a10eda12f472c940525b2391480393649cfb1d5464193150eba1d5c83b86a10d4a39f472e8e5f18a24ecc7838763271e48cca16911b097e43aa641cc830eba1a843b68395262a12f478687590d4a497c9965159a2b21d8a641c6a10eda0e543ad83570d4a3d726d0c7570eba41dc3ae84bd1b4132166428c8298f300f405a524b8bee492a98bd3170edd34360c793369a1f1dac6878d0d0d92392296ad37b0eae1a9496a869f0d2a45128d1d1a318f24d6a61fc3a1187a30fc1879264a127382c36f90929ebf0e843518765054a3d7c35086a524da4cb471b86950d3e4e3463e92e11faa03bc3ab91e31d263cac8a2818f02f21d648eb80e30986016495387509d271dbc6898f2f0d5e3a4c3b18f8d04ea4d243aa51e3874231f4970876f0d461d9435086a524da1a5434f938d1faa478c6898f2f0d5e3a4c3b18f8d04ea4d243aa51e3a3c60e843518765054a3d7c35086a524da4cb418686950d3e31f47ea87571e5645146a4835d06be384469b8ed904ca0c743aa8cbb1df9478e1d086a30eca1a84352926d265a38dc34a869f271a31f49708fd50eae478c3b78d131e5e1abc74987631f1a09d49a48754a3c73f548a2818f25421d629abd1230ec549667ef87569f6b14147da5149934e3a32607c4cf1c2531ce36e8f789c87390c3a9518b9c160c6485c5367a6ce1d72869d0d3231615aa83dc75d03260e6484b4ddb973e344c95791631bb545d63b1826f05da45d2916d22d0ead323685e8c8d1b213b6e4bd8982a6bf345c6964f93897e12f484d500fa81a1d5a63ec0ef266d31d634a929a9923))) (q (q (ReplayFast.packedGroup 6 0x1a843b693410ed6434c7aa86a5270e14743b78ca9254638fc77b8e6d237a430a673c6a10eda363c3ab907726821dac2f092a50bd631fc34f86a5097a3d5c673916b0c8e3e9c3ad847f270e3cb43b752a5a4724a942598ce6a2c343ec0218d8f0eae41dc6f58c7f097a1a843b693410ed6434c7aa86a30eca1a54352937522c238dc7d987511d3a4ba489181c726c6015472491170bc24b8405a81b501d24dec73893771a9e3a44a0d875b1d8216e43608d871cd20a7c1898f6f1e1e0b9c7ae8c331c163f941ae93db1e79392671b90eb1c924dac85651618086363c3ab90771bd61a843b693410ed642e48b0912d1e0d42e63ab8c7f097a43ec6c786a10eda4d043b590d30d461d94352911725c202d40da91c0a25b363c350876d26821d5c83b8deb225a1dbc25e876b278231fc8698f5525b21a8c3b286a522fa4dd402191611c1a42e46778e0b1cda497c71f91a926314f063b585e10dba4f02896c6a30eca4dd487d80431b1e1d5c83b8deb18fe1a843b693410ed612f486986a51d760e643ad912d282a3a443ac8fa918fa45847838e050d96464c73c4ddf930a331e82a91aea03b28dc4d392a90eb6484c82a91af256a442c7e9910d209a40748888dbb255e34e46638d2ca05740ac6ef52a38eb20d741af92a2a383470414f8e5ca14738a48514e19a4421d427d9c757090a508483e4dd5896a14847904c7da22e02d482e829f18f93a067e389a71ad64f9c4ff904f209243d455b93f7209a44347e9910b1f9234448b74dd1a35e37429b1c27126c643ec9a94ddf9bbe3a046ea4cb58c8e32d29a0cd8f0d4a12f48698f550eae41dc9a08deb0d423ecc98390031c321d8c6c887591fca1504a0a832f226e37da6c8c7571f6641dc6f59307090a1d443aa803b1b2212f48018e190ec6121c23f90d31eaa4d0499f8d55225e38047af832f1e0a39aa7afc4bd21a61d5c7d9875520ee37ac8019307090a1d4401d8d91267e44bc9a086a121153ece25e90d31eaa43ec3ab90771f664d0435086a30eca3d7c7d390ad279a360ca108751225a50543ac8c131f5e508c93d80b4a82b12f48698fe52115304e0448c12a25b44b4a0a4f5f8d461d9425e90d30eae41dc9a08f5f0eb614e478a93df0eb1304e82e8f1b04da502614f9408a7bf1a849ef8e1d20b93d7e3518765097a434c7aa90fb0eae41dc7d993410d4214749ef8e1d1d823d7c7f2908b280e48e47368d83284602d49a687549d833d5482e87591fca3b046094e1d853e38727afc75720ee1a8487d84bd21a63d543518765272214749ef8f5f06ae1dbc1ae91eb268239bc91e8e5d061a308c3aa523da1f61d5c757923d0ea21d8c78d8c7984ea31e27afd1eb0eb24d0484594071c6e0c3c7578d5b1a661d441988c670ea94f7e350912d0526501a78cc03b1e06023478c52d5861a0c3c9c9541b9b1e3fba7bacd8f1bd712fc8f08dea9e2f1dbc1ab92d69bf737ec78b876ca4e73e3c9394e359eae1a947d753138db61b74989524d8eda38dc993924d0eca4d547ab4fb38eba12f46f5531ba6363eca70dd18d21bd33a675d934b0ec9325e3b5919d217139661cc819b266d35a636f8dd31d6a1dba8f7d1ef20f949263b586892491320e6418d691cb137e66fc8e58a0e741cc72c537ba6f6325a8bad1751cb132466488e589c2b385472c4e7b9cf639627cbcf971cb13fce7f98e5898ff31fc72c4ddd9bba3962768d37b1da13d469bd8f50a7bb4dec9ee4f41a6f63d02814d0291cb146368c68e5898f74dec63d4c6d98da3962958d2b11cb13fde7fb8e589aff4dec6bf5335a66a3962922d2451cb12fe69bd8bf89c8f391c72c52639906498a8eed37b23b9505e64194171cb1479672c8c8323c94c469888e589b7336e472c4fa99f52396271dd37b1c753d6e7ad8e58a2bb4dec8ae51af990646ba6e2cc831b8950ee641943a98c3320c6305431990650c27c1cc831f05500e6419402a57f4afc72c5375a6ea39629a5d37b26954d369a68e58a6ef4ddc72c533da67a3962971d37b25c54c4e9898e58a68b4d1472c4e639cc6396265cd37b19714a9e9538e58a5674dec9594dd39ba639628c3d1871cb14b0e9618e58a50f4dec9435289a5123962843d37b210d48169028e58a2cf459c72c5213a42639628dad37b236932d69bd8cb4a37b46f472c516ba6f645aa8ced19d1cb146469bd9190a3f7320c8fd501d99064072741cc831d053f266418fc89f8f320c7e35021990640827e7cc831f9d339e9bd8ce69fdf4dec7f75005a00a39627eccfd91cb134f669e8e589e8b3d1472c4edfa6f63b7a766cecd1cb13af675e8e589d8b4dec7624ec79d8e3962761cec31cb13a469bd8e909cef39dc72c4cefa6f633ba73cd37b1cf139c67388e58a1874dec86150a9a6f642a277fc4611cb14d561ee8e589c1b383472c518f8c32396277ac6131cb145e630e8e58980b187c72c4e6187aa3962612c4451cb1451e2058e58a77b116472c53438fc6396281ec45f1cb1363e2318e58991b10fc72c4f5988ba396266ac3f91cb136561f98e58a843101472c529188723962721c43b1cb148762178e58a49710dc72c4e3d88563962936c4251cb13c869bd8f20a1134dec8444f57a6f6421a702ce051cb12fd601b8bf5016542fe9d59172a1a300ec9d59172a4434dec9105173a10a361a9e8c4bf0d6239aa9b3cecd1cb1) (ReplayFast.packedGroup 6 0x4c1c2428487259626649f389ff20763a3c9f590bf1dea30a4508904f209243d4a0e8f611b3e05540a98d331a6e47cc1908c8727ca3bf2a0ecef516c22efc5cf86a319ca33749cf941d1812480c8bb93cb2756445c7cf4c299dea1d5c2428751260e1d543ad818f0d461d946a78c291aaa38049448f991dee328490e92d72112430c7978d751b064d5a944c15702aa057c9448d3304ca00ec05a8d8309663d5a614c7550eb61d5c6a78f611b3e05540a98d3323e644c26cfc7551f323bdc90e9089218635d46c1934d1b3e399461491f2a17f1db43ad818f25b14c263b686a30eca40ac3ad8eb9061e38dc8f092152606063c96c875b031e1d5c6a78cdd19ca3bd491093090ea2360ca06934d217e417477180b51c52445c8428658a6131d6c66e8ce121864c246b051f58ea22b5c8e791f50412081c69b8035001a306c86051c19cda0a6c7b851998be216cc32d4d5f8bee40f47064d61a31a3bda7bcc6db0d5e3de2a1fd43f0edd49fe66e8ce51c263bd471e8d4f19c238348ee8edf2446445c2fb8d830ea21d8c01e927ea87f152ca1f50a39dea33746728e0d2146195a6abce3d1dea3b7a7c7cf8f0b66196a869ce6126c53b766098c789d7743ec0c79096a2c30e841cc8bbd27961a845e753639c7a42a26c0c03d252f4a5c6c04bfb87421daa913c5b326cd42fe85f9202a3a312848e84f59a6063d6484751d19faa14dc86b872123a1385e87d90969d5b451c7568e17244e39c28b8d42122e14c4e689847f26bd342e9f190fb14e2269c92990f5156e3a8c68593f722de320a727c4c308fe393a6f0c99d1d19340e6818f20a22b44546f053818dba4e0498953b3897e12f40db4ea9a512461c7548750981b305c6068e9c9eab1d8c1378f549d53304c13980f91e054cce8739341242e03e43ae50f382364bd2818d03121e64ccc55c52198336446a91bcfd91e41342e6858dda9e971d742838f4aa1cf1a843b653f195ba4fc48734c6b9c0211fc3578c6aa7df1d8c56093ee9ba33a1481d8a0f1402457c6e852b7a56e48da7aac76305da36226eec6570eae18ac6ee907d1f4e430c3658cbf22ed496e92d86a30ec9496e34a925b0eb640ac341867d1a7238c434491f90ec638dc7aa84bf0eae38049508759218e063c6ef905d268e360c90c8d671cc23c2c75487509bbf0a4c1af93d4a18f1d5c28990c6a5431d5c28392a0a4b740ac341867d1c6e12fc3608e231a721d5c94d90151c021c1c8029029096a4c0c61286509d53317c78d4f558d421db2815d0fb0eb94ea69d480b0a5d73a3c81a8a39209e4bac4ff518ba22e09c48a8918aa2274c0c6864fdf9fbe1d5a6f0cde1222640aa8edcb5516a60ad4838876e9da3430c7368ed0984f309c8ed52eb9ad64baa7b4c03b1ed131fe8d7910a998f4abc88853efa79e36dca1d896d1306267c7468a031d0a40d49f593e1140e372c71c9037208a40cc7e890f315de1d948e78c0927de43d451c92532426331a87dc75521f6233c6c7869f0d2a4aa44d389f718fe1d8c7aa8ea90eb6484c92d91090eb22844a1d920922ca25b46ef4c7f8eae31fc83b8d8f0d421db49a0876b0be216cc9d992731c6e2fea754c75720ee12f46c786a10eda4d047548d83284233543a893631eaa503c56191609eab1d5c63f86a10eda363c9a090771d5212f46c194210ea24d8c7aa92710ede0e6435187651d760d5c71b8edd1e0e1b04328527199aa1dac7668ddd0d8249c28b0c9f7134e45843ab8ea928421d44089869f022237d46b68a07097a360c83b86a10eda4d0487d8d8f26c62d848a38cd5273e35e45de88cf21a61a8c34a92a9179e2e7c3ad8a372426496c29e902d22121d64508876f1f4a50ec9048e3917fe35bc82a901b133a46bc6ab8e8d14063a147478d611abe43cc8cc9041221a3f4c4bd910a9eab45843ab8ea928421d44088811319aa360c87d804318fe41dc25e8d8f0d421db49a0876b21a63d5435187650d3e1a54352911725c2432c05a81b51a9e470471b90ad0eb6496c29e929b0eb21dbc6a9867d20ba3c4469b829f193142b63ab9161260e41dc350876d18fe12f487d8d8f26821dac0218ea91b064b8435187650d4a445c05a90d3036a470471b90ad19aa432c6a794210ea204446f5851d1d820a7c7ae8fe506ba1d647e28fb69d53458498380430eae41dc350876d26821dac6c78ea920fa3e9c36592a50bc23d4471f87510eb6044c654807b21714a96350876d26821dac3ab9077260e41f43658fa71d5231fc25e8d8f21a63d5434f8695254a4c5408987511cc248847908ef51fe14a963ab876b0eda1a9467192cd1a724ab43ad93870ede4b6436e8ecd0d82324a8b0c0431b1e1d5c83b8deb0d421db49a091611b064a948be90eb247145f695291611b06363c3ab90771bd631fc350876d26821dac35187650d3e1a54352917d262a4b3469c8e01255a1d6c9c393c10edd4b363b5867d25994c563ab8c7f20ee363c35187650d421db434a86a5262a12cc7008f5720c23d6a98ac75718fe41dc25e8d8f0d421db49a0876b21a63d5435187650d3e1a54352907d1f4e1b2c71f875b270e32a43b792d9053e383472e8d3520c24c52952d1611b061d5c83b86a10eda4d043b58d8f0d461d9435285e10bd63d443a8807b254a45f467384b320fa3e9c654875b1c7f132c8ee4ca98eae4e4463f84bd1b1e)) (q (ReplayFast.packedGroup 6 0x43243ab91dd1b0640ac3b590d30ea23b5c6ab83191a9e3c7463c87630336346471e8ef519ba339498185b32406488c7148df306ae46d26abd02b0ed643247b493030eae1a8c3b28d4f19ba3384672876f1aae03e477a91dd278e434c6c194250ea23b743b14d57a1923da4981875719ba3384672940d23b9509666e8ce51dea5092815cf6901f23da48158d570ec617c498185b319f940ae87383a3073240ac3b74d579ed2432498186a30eca1d546ab87511b1e0444603ccdd19c233948ee8e911b064dd26c7c7571ed21d5486486a30eca38f46708d8f180e360c9bb93752571301e7b49303219233746708ce523b9363e7b480f90eaa3da46c79303035643243ab90e71aae1d44089812500761a8c3b281c7029e1a846038e3d1a9e33746708ce520563bd48ee8e910ede41dc6c18d7520de03a487693c5064a305c3528f12982f02d40bb8c171ca13c4e35187651a9e021c78950eda1ce1a8c3b28d4f06020d4c8768f5d268e0a7c82e4d8f9b1e385a876d0e70d461d941808ef5222e43b464f90a298b300fc3aa4d8fa1ce3da40cd876f01f240ae8158f69a19238f43ab8d4f1dea41dc86987511b021d8c3ab90c91dea434c3a88e3d20ee353c3aa8f6900763d9c7a691171b1e360c62c8d3304da1dac680927f1dbe1dbc1cc819b1f263bbc328869f204e32343448c931c5a349489fc47f1a5949fe350876c9b1f363c350876c9b1f33848648cdd0eae33948ee8d4f1c7a3bd483b875521a61d4401d8f670d461d946c7876b1826099478d8e769b1f33848648cdd19ca47746c78edf242e1dba76fcd4f0eae432471e8ef520ee1d5486987511ed233746728e132331434ea1090d2a05733746728e131dea34048648e3d0d461d946709303257240ac8ee8edf0cae49fc6ba87631b061d4488b829f03aa44fc01e9251252a471288dcf931e593bbe01d8f4d1ddd340687d875ca193432487d875ca1931a7c864876b1a021d6c0c7875722361d44a108e611a06439c98190fb242e3374672876f1c263de484c84bf1dea3384854918d090a45c40ab91b321bd3de67bc876ea2371d5c88d94211cc2340c981875b21ce43ec0c78cdd19ca485c96c876f252e384c77a8f8ea2371d6c87390fb031e4b6477a929722364c0c7c792171fd9446e3ad818f21ce4b6494b8ef5223643ec864876b0d461d946a78cdd19ca383488b85f11ece1d8c07a81c71e521dbc70986550b723b4c7338c8b1dee0d748d88d8300f63c6c04b90c318be4c447e28754a6231d6c0c78153262230840bb51b18eb60d743518765038e353c66e8ce1016a417414f913f236234dc1b2836902a6425c7b78ee717fa30cc6ba8fbd211230b470d4ef7a1921dac3ad818f21ce4b6470685f1222e1a8c3b28763038e446c77a8cdd19ca3ca43b78e130caa16e47698e671916353c94b8f6701d23bdc05a905d010e0a7c89f93ff243a4ae46ba924f1836326a9ffc75b27fe437469b813f19393bde864876b0eb6063c77a8cdd19c2360c68190c3231a3bdc0ab84b31acd3ca6351876521921dac3ad818f21ce4b6470685f10ec6071c6a792972236445c7b380e901ea3bd487d8cdd19c20d5c83d8f291b063c6c68190c31aea46346838ef721ba19540ab8c2d0b72359c733930703be076c60090c09e531d6c87390fb20f60d5c0748763031e4b6494b8ef50d461d946a78cdd19ca02d482e8087053e44fc7948e130caa16e47698e671916309c90e92b91aea493c60d91c4984f4ffc86e8d37185a3272794c7630d461d948738d4f0eb6063c96c9297016a417414f913f07320d5c77a875719ba33847948fef211216e48c68ed31dee4374613815d1bed3ca63b186a30eca439c6a7875b031e4b6494b80b520ba0a7c89f839906ae3bd466e8ce51aea493c60d91c51c523ca4850815d02d6323c97e4e0d8eb6063c87392d91dea446c87d90c90eae1a8c3b28d4f19ba33846728e0d0ede0d5c1cc921720f603d407490751b06195c3288e291fd63ca42dc90a11aea382c6178c931c6216cc3b181c71da641bc72b8bf31ca141d677a90c31a0e195a94bcef521921dac3ab903d0bee41dc68386569a07340c7ab511b80761d52680d0e721921d5c6808d09223641dc94b94210ea249ec68087570eb63414a1087511f1e41d488b8656a0eb340468487570eb63414a1087511f1e42246ba8d831bf6063c35187651a9e339405a905d053e075483a906d190a306ca0791c5993616e432a4c9b9cce326c8e24f8f9a9e4c0c8898f8f24ed4a5e3ab8d011a12446c83b8d050eb6439c6a790c321524c0c8898e611f1e1d4493bc76324ee4a5a83bd40d207a430a88dc75b21ce063c1d1911aa1931d6c86490771dae3aea83bd0fb0eb943263ab90c91dae1d7483b8f74a0574c0c2f88e0ca1931d6c86486a10eda40ac8f0921526061d5c9848ef524421d441ab876f0eaa33746728ef521a2480a984d02b0eb61a843b6818f25b145060899140a1931a843aa86a30eca40ac3ad876d1d724324199833d067e0c340c7875726124c1c23f8485090e3c143a8803b1cca3d846aa8e010cfa361c79850c98eda1a8c3b2902b0eb63ae44fb8d79061a0c3c71b91e1242a4c0c5e78a71031e12fc51c875721924424a1d8d4f19ba33943aa897b22be37344b689a713064f844cf9149140e280c8169039208a406c7e890312612) (ReplayFast.packedGroup 6 0x9d43b15119a10a1d5487483390686445c87d875d0eae446437c913719aa4754272876323323bac3288cb319221dbc6128e8721b146663ab91d50ec6139466a86cb21d20ce41a1911721f61d749a18c8d0cb64664714876f1d5a43667c9909b21b24f449af51378eae446436586f921d20d0c873911721f61d7489b93011f4e1d649c884cb219234d4978903d2686196c13a826d1c2638a467d8cf720d21dbc7718e871c1e4a3c1aa905f238d4bc63ac90e921ce445c87d9367242e1dba89bc757202a446436586c90df21d54874834521ce445c983848509ba1d4489b8653007642f479884bf1d9e4bc43b784b31ece4df491b51378eae12143a890e921ce445c87d875d207a4d0c32d827509621d8c9788f2d226e12cc3b78f4d239642a288cd0e7222e1c6488c907d19024054603876f1d9e3cc288cc75521d21d5c19c90e7222e43ec3ae8cd5228e44649a18c8d04da196c8cc8cf90ede39e46038ead1a9e38846ad52f18d8634a4795529ba74e1b0a874d0e90ead3d2e8648758a33f3b3c86250e9a1ce43a471b839f267143a687390e926821d72874d0e90eaa37b487390fb073e03e42838759242a1d6c80a82730e1a1c2c8cf8f4b0ede4a6c34f8ecea5374e9c79850e981f2439c87d839f04e637e46408cc5274e43a43ad8eb527663cb43b750e9a2723682784c2731e11376e3b18ac11bb53c263b58f0921f61ea490b90e9253531fe82a8c7e9e131d6c7848759072e1ea487d92149e133c2497887a91d693c268748f08a5374a6c3ac522f8eae144c60390c6a1d31ea4139876b0eae09c43b190fb1d6a0e5c34490e90eb21d6c260876b0fd61b2c3649117192648bc3738e231fb23b9486b50e984e21d8c139876b0d121ea43ab87eb21f61d543ae8eb50eb61b2c3648267072e445c864819b21d2462c64993811b62417482b8d67269a391a94dc7570a0e4e666038e20a33f439c07c83a321f648543ad87572192467c81493a7202a1dbc25f8c2b1e561aec9998d251925467e25f8757233e40a49d390150d3e3cb28cfc75704e609c48d687630d12467c73890151e5544e63aa8757222e40a4665922d0eb243248654da181f236843aa875721ce41cc23f8c070ede44e47954ff59fea4cda8ccccd5228e37b48ea8e1323321d8a8e4d20923921d6265aca0f23c9422631f8647211232d48648d092731332e6658756980f43ec3ae8757180e355c3ac4c07a1f61d743aa83990eae13048558c071b4240a2603c757098242ac95f8c070ec617c43ab84c12156335487d875d090e11fc34485b30e32446471686e52606492c25f929b23a2426a603ccd51b061d54242875108fe4c1c795867d23761b9435190630e321d949818c0721954dc69b89343249146169aa918498e71dbc69a8e1318e549ce1cc876f07424dc43f59272a1ef335473890cb28714db68bc936c988b4f8c7518ae723b6311461e876515de43dc8d5905115c240fc69f93f0a1d3355c3ab52ff86aa4bfc874837a9aaf3d9c07c8d570732066c23f84870d461d948648f1723823acc99a868921a617c42d993c70ca633e47388e531a693ace7598399033611fc35187651aae3d9c07c8f172382432473e8f2b0966450c65accb52195450e64991430dc61d6c7388f571e42463c7ec514388fe0e641ab86a51e56303494984e122853ace561839903361a8c3b28d571ece03e478b91c101d203d45779209134e46747598e0b0d76121c23f8ecf1f4a2ef48b18b9f16c212143aa915f12f643ec53890c9192617842fb90cb0bd639c46dc88cf0d4212cc2558f2b179e3fbc79089911a4e2ffc31b926d197a2aac6de8b55147236ec4fb91fa9ca712fc2578ebb1e4249b43ad519d88fe12c46154eb38ec61214243847f0eaa4c1c7598ecf1e0a43646fd835506ae0d4c8d184bf233a394c8158f2aa33b12fc3ad848708fe38c40958e2d1b3612ac649919d219d394e3a88763038e1d5401d8e651ca6316c61a8f1b25d23cfa8e0c4850ea21d5401d848708fe4c1c18c91c10ec64b9c1768275096239948b98351022e30ac1868fc31a6d470699a85f1204e16cc8e086531d663b3c86c941920453c5e3aa8399033612143a8803b090e4c1c3b5831927061d8c2d98f17217a389c7188d5506a631ac7984f179ece03e41cc87550ed60c649c187630b66355c99a9307033611fc24287510d461d9486484bf226e446c86c8f171bee1d6c6fd835506a6304c8f9830f061a4e4c8118653189a3b842ef84f324893d9e87d921698571b0c33e8f2aa3e70c643a8803b223e441c78d812b23e63a746158176a2373cbc7954f4d86320e640cd85b300763d34813911b23323c1486c8355241a09b47b350d38b661dac34485f121a5355e87d9303242d40ae88b82750ed619f4869ce2d19253f0e1a98f04a67b0a4c99e8fc2981b12cc9ea8e6d1ead45468a88c929df73bec6068e9d18223c02626c5df1dc23134738922ca78f1dac2f88c92a7e32d949f8528799ba338405a80b31b064c0c9434f69810a03a405950c9a19243ec3ae4c198ea2056400a817718323a72864d0c91ed24c0c3ab8cdd19c233949e3940d23b94f1e9e3875721923da407c8ef521a61d44670930319ba33948ee8d8320561dac6ab83191dae353c78e8c790ec616cc68c8d050cb2445c05a803b0ea934667b480f91dea3374672930319c2)))) (q (q (ReplayFast.packedGroup 6 0x1f9434f876d07421d6418c8f0127061d6c3b18f2f22361d5c70084c920fe34b48a38c25191a31ea78ec30d05d24502a14ce35253e1d543b586a315de1d9434f86a50eda0e845e789a712f61d648af93cf27c2233c9048db7287625b44c1899f1d1a28246e58a111c7240dc8228bbf0ede3e940cd831917fe3c043ad8a3724264ad480d905524c626647e891af1d1e4f9c818910b27d63f4c9f18a0120a6413c82490f51d462b9c82894291e3a39fc63b914f267e0c348834c779c6a269c5cf897b13ee31daa14d29f0eca1db41d08b9f23b6381ca14830d19913c0694f87550ed61a8c3b283a11bbe4a7c3ac876b07423aec18c819b1e3a39fc780812b02aa44c46238d329c33266470c51778eb2141c7fc5341a53e1dac1cd831924dd38d687d8a70a53f43ec3ae4f35a28e33549cf51939cda0a6c8c98ec4a01b1d44730900d09023cd263bcc77253e332270cd03b27f627faa1fc76f2192189c391943f0eb1502e88b864728163862901cecd219617ac77a920299033c248144fdd8ed6432c9db85b3266a3f743294f398eae1d6c36f86dd0eb243249c08d351ce2121c79c51379d064132913cee1244d46169a1865aa72f360ca0680b8a5f34be43b64de79bce4e5a874c7e50969465e8cb87010e1643a47d98750a1d3465c38490e9230a44dc98187571902335471a8eea9903465c3858701230a38c483e8cc519021d54983803b217a12fc8b98f2ca0b7463c82d5197a32e4d048749185226e4c0c3ab9147284233543a891771c2617c432a8763007a301a8cbd34121d2461489b93031dea1d5ca108e7119aa1d442f08eeb1c6b43a48c291372606489c3b1803d180d4d069a087569e8712cc7ab5341a26e4c0c873918526821d741d08f431c6a1d44640919708fe1d54767803b180e3cc28cbd1971e863b2c87393410eba0e8473693d69c6b3ecc7308e349e873d0c89b930321d24d2c3b291850e0a144c28387551b8e16e42d585b70b6642149d587632256379c021907f0ea23b4c73092b71e424e8c7c8909d197e3344a1b83c9220236a48ae84bb1d8d371e7988ecd0d5e1aac6e351979e8643a489b9303244219448cb87510ec61d540218c069e871c0c3869117230a3314640907d1d9e3d0a8c2c76f230a45e43b28c051cda439c1ca93410eba1d5c3528e051cbe38747ae8ea706660c341a983570eb64e643ac819b27261d529ccc5072731461689b93030eae48843a890e90eaa00ec60391850e1a19428c2d13726061d5c91087510eaa00ec3b78c0721d246143ad91910ca1301e3aa93ab22e54646873913726061c0c8c88c07219237028c2c75521ce1dbc9a0875d226e4c0c3ab92210ea20e5487483570326465c8c294230ec61d94176940b0ca2195438191910d4218a475c83331be544de8748b610eae27dc6bc89a721f61d7453891372232144c283875512f6233c3ac8a11241248548af8db70eb628dc9e7943b24264ad474a93e112da41549319045140e260c8d78e8f1c72459488593eb203643d47e98fd1156e3a8c886903127c62b9c82690531aba2b8c6f190b10ede36bc83886a127622f3c84d8199032e451419f8b9f239e407c6de90191aca50bc96786a315dd50be8d5942f275145168a291cf8d461d928a2d09b223243ec3ab875d226e141c3ac921521621a8437e90fb0eba3f543b791371d7237ec7c386ab0d5e1a7c8a2509ba1d2446487390fb0eae1d7489b85070eb248543ad870521621dbc3508bcf14e228dc28989a7119e4ad44bd875522be484c9318e8f27d628444fb92091b6e50ec4b6898322ca43d475193cf27c2281c71c901b1fa24f8c6bc8e95208a40c48299055235e442c7e9910d209a35749d890711b5e2b9c5718de3156e2d8484d8151029e2e7c351901f0eca2bbc6de90191aca4b3c56c8ad72356473c0fc82011f7a4b54785833926a202cc3a881291d4245c2785c7571e163a7c8a792a7025604941818e74a5ab0ccc96a50b1a232439c87d87570a0e485c3ac51198eae43ec3ae913722321d6c8738ff51d6a4ecc846876f1faa1a8485893171902331483e8f2d223644942d887630eca44ac19f8eb8a62f1d5c8588fb30ea243ec3ae90e7226e44643ad908d1faa48543ac8eb50ede3fd46c1940d19aa451c831931724f61d8c9708c1d0e321a1c95050b18eae1b2c3648e3721f61d74873913722321d6c8468fd5242a1d6475a876f27663fd48588e891c264e747f450b1a162446c7968763210a44aa89bc3a121cd446688c875721ce44dc6409015233e336c66e86cb202241f43a89307180e1dbc76790270ec644ac98e84bf1855467e89b8757202a320487d90e7233e41f4665922d2156301c3ac876f219248547098ecf270246628cfc755226e1d5c80a8c8121f6439c88c8e370d8a1be4380919f0eb24c0426084850ea23d0c767876f1d6a339469490af0d461d943528e071e3240f420891dc9a531d5c3808f431a523caa672c75924da33946988d1d1a5e4332672cce50eb242bc7bd84151e05467e38091370eae405464090e7223243ec3ae919f0996359c6ab876f1d9e3d0e79890271e85467e86486f9226e1d5c80a8c8121f61d748739119233e3e4c7b3876f1e5a446c7098ecf0ec646648958d66a333431428d8c72a33f3f540cd876f1c26467a89bc757223240143aa51f7a68647da88cd1190d12) (q (ReplayFast.packedGroup 6 0x3a345019039206e41145cf8bbf203e3e943508bcf17fe1dbc3528757230e1d4435187651e3a4e146de803b16c2233c8688c4318ce01cc79992bb18224b0c50790211d3a3f1c7e48e8525d64f9c98381111fa640cc9f589ff23de37d48878fd127c63cd4641925327f9434694f90fb1c6a1dac3aa8ea91bfe3f3c18791b7134e3c048b3943b26424f844fb8a071b9625ec34a869f255225b44c1899f1d1a280c81c9037208a2e7c5df901f1f4a1a845e78bff0ede1a948c387510d461d9478e93851b7a2bbc868839b16c234cc9078d4d062e4e0c77e876305ca31843ad8a391d6a064c1ab8cad20364c0c07480f51bd237dc6f994071fa230e49068e6d23ea40c46da8659286217a46dc4c61a1f64a7c3aa876b203e1dbc1cd831727061d8c6a68ea91bfe3f3c187920f12f63c048b3943b0d2a1a7c954896d13061d5c8c387510d4a4344350803b13ee269c4679213256a41544cc91af27ce442c4ff8fd3221e318451b8eb503260d5c9818df3280e483462e8e6d0cb24a1c2f48ec498c34a7c71a87550ed64ad44bd86950d3e4aa44d388cf2426498c81a93eb1e02459ca1d932127c23aa46ff89f7140e372c4b68983133e3a345019039206e41148198fd12062407c3b7839b062e4e0c5608b9f177e3e943508bcf17fe1a948c387510d461d9478e93851b7a00ec5b08c61209202d487a8d831d46376c97b4fcfa53e38d43aa876b134e3c048b3943b26424f847548dff13ee281c6e5897b0d2a1a7c954896d1306267c7468a03207240dc8228bbf203e3e943508bcf17fe1a8c57787650d4a461c3a8803b0ede0e6c5b088cf270e381c3ad8a3724264ad480d92631fa23a3c81893eb27c6414c7e790011912416418b8a0f1e36459405a90f51d462b9c8289299281234ca94cc7550ea200ec4679299257630447e38e9d18ee4f127e7d29f1c6a1d543b589a71e02459ca1d932127c23aa46ff89f7140e372c4bd86950d3e4aa44b68983133e3a345019039206e411435086a5203e1dbc9c38a3720363f44818875b256a233c90992631d1e4fac9f1905313324f9c4ff839b24c22b043b186a30eca381c5cf8bbf1f4a2f3c5ff8757230e1d4478e93851b7a2bbc5b0826504da34cc8db92bb1d063f3c8239041209a3a8c55b8d5d15ce4fdc57190511e6a445466392f69bff1a843b6501fa53e407c07493030ed6439c1d08ea91e021d543ab89f7230e1d4401d8dff2756400c912876326920bb48f78d8319aa31b461293471dd645e49bb90e918c605ac3b28cf519e647e40e38c9517ee3b4c6188da521fe35cc04a832d0126369c608838707063a7483793c50416081494e90e0a3df47bc3ab52258eae509491391f724494eae3aa93ab1bcd400e94f8e350eaa1dac23f84871d9e4c1c3a8803b01ea03a498183a120e22d844d38bbf119e25ec3f28f3122361a8c7188df10d421a5425984ab0ec62b0c3b290031cca2f3c9548fef132230fc8fc814f02d239b48c78c5f27aa283c8e492c307063e0c9e54dff8eae445c842827526ce1d8c66a93530fca446a8fbd14719aa47dc7c2501f8fca4a7c71a87551e023aa45b0876b230e1d4401d89a722ce50ec99093e113ee281c3ab90e70742407c6e58bbf119e2e7c4bd8dff0ec62b0c13a922926920bb461f91d51e060c347058c6302d64d448b993532586283c71c9037208a41cc98384871cca3b3ca138bf525823cc4351896d24c61a847958765130640cc5e78d2323f2071c6ef8fd115563b4c3ad8a3722ca40c4618854b1d1e43d49f58ab1158e3d5462290c4a0e71d5c83987e71e8d3d5664a93530eae439c79886a31e561d946918ddf1b4a1d6c6b9854b09820cb483f8da709561cec85a4dff8eae1d542d9911b26a6451c66a90051c26445c8c28dfea6a71d5c261847f20fd3aa694f8e350eaa1dac4d38f0122ce50ec99093e113ee281c6e58ea9141e38e481b904504e60e9407c8bbf119e2e7c4bd86a10d3e1a8c3f286950eda2f3c3b28aef25520a6c4b689830eae267c6f68e8d230e280c3a88e8526a601ec0398f5520663f448188e5b0eb628dc8b284c125ee36c474790f520fe344c957876f1f4a4fac75184b322c62ac47b58bff27c62b9c15e8dbd20a641441138ac1158e2b8c9c59115235646dc80e4e5ba53e1d543b586a10eda1a8c3b2829b0d4a09cc1d280f91cb6377c96c93d526a23f546fd835d1f3a480465d4db18fca3cbc97b4ea9a1f64a7c3aa876b1e0209cc1d280f90d421db490a875b0d461f943b293a70eae461c6f684c10ea24bdc7548f031eaa19fc0b2816b1b621abc3614f01a1f64a7c3aa876b0eb21a843b683a11e0203e490a875b04e61a8c3f287650eae37b497b93330d5e3cbc3b191751eaa4d243a88319090a4a9c96e84b4a6671dac3ac93330edd4bde3ab869525ee3caa780ce35253e1dac3ac86a10eda0e845e7875522be269c5df88cf12f62d84a1490711e024f2c9659261223e1d8c70e89f7282d387694f86a30eca1a943b683a12192377c8898e1d1a66351c91352cb9c6a4a7c3aa876b0d461d9434f83a10eb2457c4d388cf12f627dc187830d0eae505c0c78ddf22264b2c19883211a66055463392a30ea23abc9ea52cba53e38d45088755134e25ec3ac915f119e48246db943b12da260ca0b92cb13324f9c4ff904f031e4e0c9f793929e034a7c3aa876b0d2a) (ReplayFast.packedGroup 6 0x32fc9d3d0c921954fa63ab9203197e359c615c487233a11fc7674d099e024e147dd864b0fca34247988c2b0e0e3312684cf011f764e14684876f0d561d5c70091ef1ace1d6486493e92195342633e876f0d5e3cc43258647218618fc7bc8d09219632fc84484b31acd4d4e94f8fbb1e024d4c3ad93a70e0e44e29d3d29f26a61d6c3b79385274e3cc435792f6a6a743ec94f8f0121ce0e8c07c92150eb24ecc3b79385274e1a7c9a98f2c9f771a7c780876f232e4e148d692f7253e1dbc7809197235a45bc3ab8fbb0eb2269c6bd8b6120e227dc695818f21ce4e1485b930326961d549b8920922be28445de88cf14723fd47a49133213216e46db93cb0d422f3a6dbce3512f6233c6db943b12da260c8b7899927ce27fc827904921ea4f3c4cf8e8d14063a1481a93eb27c228246e58e39206e411480d8fd120621d943aa876300864794604826b03863b4c9038fc4a2674a7c71a897b0eaa457c9e792091b6e50ec4b68983133e3a345018e8513324f9c4ff904f206a4fac82490f5156e3a8c9f08a091b9638e481b904520363f4481893e320a62bbc5618763219212fc7b6916123ca44cc60493f51a96320c8d191571a6a4f148fe4ff59c6a4a7c3b78f01232e1d5c7dd8a1113ee269c4bd87550eb2457c46792091b6e50ec4b68983235a45bc4cc93e713fe413c51c904921ea4f3c4cf8e8d14063a1481a93eb27c228246e58e39206e411480d8fd1206235ec5b090711a56063c8739385216e4c0c9a580f501d24dc43b180431c623fd425f8f6d214e3ac487991609feb1dbc78087571af64e1485b93030d824266796920308fe40ce2678d66a16f43ec71a929f1af62d843aa8f01270a1dbc3ab93710ec6010c4d3897b232e3eec3ac915f279e4f8446792091b6e50ec4b68983133e3a345048dcb142238e481b904520e246b487390b70d0645bc4cc93e7140a3a148198fd1206227dc69589ff031e4854827909922c240d43518151029e4fac7fa8a3923ca412413590f51ed2361497a4ff5a70a4bda85bd29f1e021dbc8cb90b71e9235ec5b08755270a1d5c9b88fbb0eb2457c5089071134e46b4873897b13ee34ac7fa91610d462bbc34f916f187a4bdc51c4c3d9c6a233c9048db7287625b44c1899927ce27fc8278763219247948248d4b187a09ac87a93dd1a6935ee94f90fb1e024e143b78757232e3eec3ac91ad21ce03e41d1921525ee1d6a9b8d29f232e46b487393b726e203e41d18ff525ee1d6a9b8d19726e14e163ab929f1b063c0487391970eaa451c9a6938501f20e8c8148c811af6445c3b787630d1242dc7fa8f38a70b27dc94f8f0128421d443aa934d1b06465c9c2876f22ee141c9428fbb1ff23bd488b91891c62379c6365177a28e33549c2876f1c263c048cb87592192432c87b91770d824612695ce350eaa1d648af8f01232e2ef4467897b282e1a846955385a53e38d49c28f011ab237848cb89a716c23cd4a108cd5228e439c467897b0d3e1a5495491e7281e1d8c56192a11892505c28391ba98934a7c87d8e3512f61a7c34a92a9279e406c7e886a315de1d9435086a50eaa3ad49c393d501d203d46f48c4923923e5c6db90551f0650ec6e291af131e4ad44c18d6b27f63c9c51c9149140a500c74292eb27d54a8694f90fb1c6a1a7c34a92a90d421a946ac89a721ce1d54467897b22de4a8475a938727aa03a407a8de9189247247cb8f82a54338d495489a71e02233c4bd92a1282d479e87d8e351e02465c34f869525521f949c289a716c23cd487388cf12f64c0c6468eb50eb6505c28391bb23cd4e1687d8f01232e1d549a68d83177a439c5cf86a10d3e1f9434a8bcf270a4c0c64691891d6a1d6c89f8dbd17fe3e948d691e6a27f2e645cb91630d6244fa9c2d29f1e02465c35187650d422f3c34a869f28421d443aa934d19aa360c5de8b9f281e1d8c8bb8fa517fe36f45cc8b97270a0c2418586b102264e241758e9d25d2399402a92a117e21d648b48fbd01d24e5a9eac35727a945de66a919724061b0487b90c922ed4a162838cd5232e4a126f0ccd5232e2844507850721924a169428e70a0374f845038e39203640cc51c8e85256a37845014e19a03640cc51c92b51c313c0694f8e351e021d543b58ea91bfe461c3a889a722ce50ec99093e113ee281c80f876f07363e945b08dcb177e233c5cf897b0d4a1a8434f86a30d2a2f3c954876515de2ffc4b68f1d13064e144cf8dbd1d1a280c81c9037208a3f3c73191db2356377c3ad8a37256a406c4cc92631fa24f9c747903113fe4fac95590f5209245948878a0f1fa6482463f4fcf9c6a4a7c3b587551d5237fc7e7830f134e3c048b3943b26424f844fb8a071b9625ec34a869f255225b44c1899f1d1a280c81c9037208a2e7c5df901f1f4a1a845e78bff0ede1a948c387510d461d9478e93851b7a00ec5b088cf236e434488b826504ea0cc478d8d3325861d8c56092bb1f8e3f248108dd91fa627fc887903b206a40cc9f58fd120624e7c6858ddb141e43d40cd80811832411c6fa8e82a73f351c3ab9187273e3cd48c7905b23de4adc9838f431d32304473b4ddb9d462b043b192a90eae27dc4bd8d0b1bb64fd45078e011a86432473891eea1a338d43b587551d5237fc7e7830f236e269c780916728764c849f089f7140e372c4bd86950d3e4aa44b68983133e))) (q (q (ReplayFast.packedGroup 6 0x1a846b3876b04ea4a7c71b8d670ed61db41d08dc30ea9359e3f286c91ace41843b7943f26263b3c79690c90e4650cc3ac4f2da87e359c830876f26261b2479686c11e56465c36d8c930d96432c27285e1246d50fe73090610ede359c36487eb287e454437f86f721964c1c23f8c971e5945468a88d6720c250fc25990610ede359c36587eb232e3afc69a92cd1e56380493892aca2a3359c830943f26aa39843a88d750ede1b143b686cb0966432c8cb8ebf0d4a34d477486dd22a1435e93690d6a0c3359c83084e51aae12cc77a93629aaf4a7c362876d20c2355c3ac8d6708fe13943658e071e5648dc2f08e5e9c0f12cc83052379cf24d0c91b5061a53e359c75f86a520c21b143b683990d961fac8cb8e370d461d947038e3d1a6a4b349af8e011e5613249568c251c8646d46fd8e9b1b26464c3608cf09c7b4a7c70386a520c2359c362876d0d921fac8648e3d0eb213049808e5f0eaa4a4c711935f1902433c61292bc9c0f4a7c362876d07321a9471b86a30eca381c8308d670fd6445c8658ce1219238f43ac84c11fbe4c043aa91711b064d343a89189016a17c4748876326ee35d425681c7236a41bc86b8dfb0e46304474d93d926fd3afe66a8ebea19717848658e711d7d325e8cb8c970be2191c32590c30ec6360c9275061a53e1b1471b86a5270d359e94f86c51c6e1d6c6b386a5270d359e94f8d6720c21dbc3ad8fa70d961b243f5919721fa4c9c76790331b1a1d6486491131a6a4d9c35f94389b1b465c35d8d8ca64f1dbc7d386c50d961b243f586a30eca4c9c7bc903318e6384c7bb503399aa40ca7bcc76f1e5a3de432186391bb943f68308e372671359e830875b0dee1bfc7d386c50eda1b2c3648e370d461d9475c932706ba359c87e8f309acf4a7c2f88763222e1dbc7678d671a9233547098e250eaa3f14814932528164582830c76f0eb63e9c362876d0d92418488b86ff1e824c0c3258f2d0d8637e46b3cd671afa133c9d387589e834a7c362876d07461dbc3648f410d7a45869018cd521313d0694f8e350d8a1db41d190610be21d8c37f86a30eca1fac2f08f410ea2071c2fb88cf134e1dbc83886f716c245843ad8fa714721b2c36489f71daa3cc4352863f211212b434a8ff3218a26449548367053e3f548e48ed11ce243244bd8cb49da3359c76893911ac13e9e362876d0d9238dc272847f19d21dbc7968fa720c2191c3258f429f4f11fc3648e370d8a1394674876f1e5a1db47d3924d1ef218e47a14f799ef23caa7d3c6c908fe38dc36284e519d21dbc79684dd0eda1a94325929299d34a7c3b68ce926063d8a72fd1970cfa1b946494e018d2a3cac7009313191a4ab2949d0612526397c63493051f5e45c43a886cb0d921fac71b929f21f640f498191971f4e11fc86987631b024c943ac8d691926449433e92409f4f4a7c7d3924b19aa4ce4607865b1c261dbc9929378981f43ec8cb93030d82303c6498357242e374c3ac5061a53e0e641d083a30ede1dac3f586c920c249cc3f28ccd1b4234347d386c121ee36347a54d0d88fe3caa6d0d3430cb63cb4315862708fe39c47d34c0f8c863e9c66a86bd18e63dde7bb8f4a999b4a7c1d083a324e64c0c3f29343207a1dac3f590610d961b241cc876f09ba1a946668c0f0b661d8c6d08ff2981f196c6078f2c9b4333349aa87651cc21d441498f2b098636043ac5273a53e0e841d1876b0fd641841cc876f24e61d8c3f28da109ba1a946868e6d1bb9368694f83a307421dac1cc876f0fd641846d0847f1e5536863b592711acd343636484df09ba33347f99098999b43a46668f2aa49b1cac926539b9c6e4e6a774c76505363ba2687cbbd232e2efa78bcf17253d44d678091350a261d5a89ad29f226a343c686875b1b424a7c89a8d0f1a1a3c0487392751cb21dbc3ad9197235a4cdc8648fd5207a39ec95892f6a4eb44d46878d0d0eb63c0495f87589a1b4a7c8738f011ec634343b792750eb1343e2fb8f009ec743ec75a5275a32e143493a51358eae4a7c78085f7232e1d5428991351e0e38bc7b187631c62010c687876f0dbe33648639391260e42f40d5915a9a1f4a7c78085f7232e144c7838e311ec6343ca0690e7245e37bc8638d97198a1d6c3a883571e0a02bc6f3919c9e0343ec94f8f0121ce3eec1cc8757270a37a43ac91ef27321d6c75a8357260630326f4d0fb253e3c048738fbb07321d546f48757270a39640cd930301d203d484b8f6d2696355c3b291ef1ace4e447ab8d751cc21d4490c803b0d121d8c82e81c726ea04946cc9369064a025c04393c524aa41ba9bad0fb253e0e6473087510d121d8c0e387550336425c6ba905d007639649ba8e4b25ce350483680a7022e471c92d92fea0bb4a7c3a881c70086066c14f829320b9486687d929f270a3c048738fbb073248643ab87551cb24c0c9a58765232e43240cd8f6d1aae359c9db87631eae39843a881c7008635d49c891ef212e1a943508ea727aa0a7c82ed1c720ba4e946a053d5a53e1a94780875721ce3eec1cc9385232e4f547ed875b1e624bdc2658d2527a53d5e94f83991eae375473693d50eb54ede9db85b31fba1a7c2678e2c9f773eec780876f270a34243ab935321863bd432390cb185641f46b38707099e3cc434f8ecea6a7342478093851f764d4c3b793e90c8e3d0c8f78d670eb2) (ReplayFast.packedGroup 6 0x465c28987569f173e2c3b14d9ba5b24d8c6cd4f8ba1523e2a75dcebb253d343e6878e4c9c6b38d4a0b52799a1e49e287ace3521e94f2e68793ca98a7343c6295325a64a4a7a7eacfd5253d413671a904ca1f743ec71952d983364a7a84bd0fb212d41661cc929ea11f43ec8474d8987464a7a7c5cf8b1b113c2694f8f0920b13fde94f8ff717f64b6480091171f0a3c8c3b18ced0ede064c75e9345270e38dc7804ceda5b233b471b8f0099db43ec7fb90011e463e143b185b319da411488b8bfb268619449818eb5253e3fdc8008f231f0a1d8c88b85b317f6411467693430ca2444c3ac8d3d25b245bc71890931f0e3c029a1c5b31cda463c9a18c051d164b24a124f87a53e1a949ce86bb1f5e3e1c9928650a2df343c94f8e35134e3fdc8008f231f0a1d8c25f8f2f0d3e45bc6b68ced208a4b0c884911b1a2a35bc4ce8e8d1412372c4b6814f02a216cc8388b611582445c96c88cf17f61a8435186c3179e1d9457786a527ae1acc35a93cb1d72381414992050ca2196c8db87571dfe444c75e862720aa283c0c8817b23ee3b6c8d78e391472403481b943500763c6c4bd90311cee487c7e05001a5b23fdc5fd90011ff63b8473c90a91e021d8c71b907b0ede12fc88d86a11a921a9497c8d36a0f74b647808e370d424e1a7fdd2d91fee2fec7fd8e371e01400696c8ff717f640047fd8e371e01400696c90011c6e3c02800c757200241ec87d8ff717f6423c98192211cda4f5a910d22125ca1d4283dd0fb1fee2fec3ab907b0ede32dc847930321521d8c9138e7925b2335471d876523861d449e2835d0d423ae28e1d3071fee2fec91091c31eb60c049e251c39cc2470c79050018eae43ec7fb92d917f641ec84793030ede32dc800922726da1d8a800d0fb1fee4b645fd907b19aa32dc9b68f010ec638dc7fd90011c623b84705929f21f63fdc5fd908f2606425c83d8ebb253e16cc3ac84c519c6337c3b78fd51fee2fec71d924d1e621d9471286b30d6a18c48d08f952166104c7618cb8a3434a7c71b8ff717f60d741808eb91c0a1b3c86191a11c294db69308e371e01335687d8bfb196e1dbc84793030eae3354913876324c238dc78052d9a1f63fdc5fd92d9207a4db488b8f85015e1d8c75a908f242a16cc3b784bf0eb219447978e6d1c9d4db63ab90fb253e3fdc5fd936d0ede064c83d8eb501423e7c2828ff717f650341ab903d19d2303491c4f9f8eb24d8c7cf812b1d3d4db687d92d91fee2fec9b68765267238c46f88ffb17f21d5c84685050eb248547f380ad1bce3b346a38ddf1a65423694f8ff725b24db43b28bfb267238c47fd908d031e1d6471b8fb5230e3b32846d0fb0eae503471b903d17f6425c84684bf015202b466290ab1c56379c88d8ecd0ec632fc9278f20a6db4b6481e936d08364d2a766d03d1d9a419c77a927ca6734ce40568ff71bce4b647fb8f3117f61a94350869f1d9e35246e38ffb19124be47708d369b8f40f471b8757281a371c2108cc49bcf2fec2dc85b30ec649848548e371bce3b4c3ab8751256e50342428e611f66107c7c8518797f616cc8c35339a1f64a7c96c903d1fee2fec75a9215211a1d647ea93391e621abc7958e4f1cda419c32a865119be3654268873d0e72108498d90c2a6732fec2d991878ec649848548e371bce461c3a84e4f97f64f5c7958e371c9e1d5a96cd29f21f63fdc5fd80f91d6a485494f87590ede2fec65b84bf25b23f5479193391c6e50ec3ab8505281a393c7d992391c561d44243803b1d9e4a6c7188df126b239947f191a121761064606529ba5364a7a99ccbfb26713fde94f8ff7074644d471b9338996f43ec7194ff79fee32dc3608f06996f359c3ab4ff79fee17dc7808d670ead3fde7fb8d670ead3fde7fb86830eae4a7c780903d226a0e643b78ecd1b2a144c8559099196e32fc2578f209fef3fdc783cf071e013fde6b387569e0f17dc8cb85130ead465e8cb8f069c5f465c7174fe786421daa676c2650ed539e6172876a9dc30ba43b5536386321daa854c2ed0ed52fe6187876aa8770c343b54bfb97f64a7a822c26d0ed53e1613a876aa13342643ab533d853e4cf29c0d3810eb55096a128f84a49f39849274fb59f6a1d5a81bce35206e4112816ce35205a411274ace351d2a4112884d109287550d671a9434a7db38d49f65227a84a489a99ac5b3266a2fe29c3d29f0d4a4e1a9dec497093212843b193431dfe4ef4854936324da3b8473c8ced0da63f9a73cc7631cf23fdc7a2909f1a3644146c54fe79fce34e2674c6a119d14cde350929f266e323487493031ace1dac3b683a128423d8c28f852b276648049af5421a53e38d46b3876b266e323487494210ea2360ca06930320c61d8c8ff8ac10eaa37b477f93bd093e125c7df9213221250ec99089a727c24ad44ce8e8d141227dc5019039119e451c802826d239241546e28edb1c323f4455c8acf12f626649f38dd11b9640dc82290f1210a4d348c48b611e6a28dc74793eb1a2e343c24c8b9f12f61d543b188cf256a2f3c9098dab22c6486c6e186d720d23e948818bff194a36f46538dbb202d4cdea0684e51e0137ee94f8dfb266e4c8c0bd8e729f8f4a7c98293252481405e71a89a7221250ec80b89831f8e35ac9f389ff22163f4c88790491d0243d45078ab727ee457c89b4dc39b861d8c3f2911a9b87)) (q (ReplayFast.packedGroup 5 0x372e3f28dcb1fbe4fcc3b24fdf8eae372c7ef875914221a84a06909717f61f94909910913221a94a1d90c91c6e27dc5fc907f0eaa25ec7fb915f134e38cc351896d25ee2bbc4c1916521ea4e443b793731b9a04947b04dcd979e1a945fd8bf90eaa4e443b78ff7146e28444fb9213221225ec6e68cab140e38e4a1a89a7133a3a345018e8527da35e474a90310ea21d648548e651e5e3e2a9b9c03b0ea142a68548f2f0ec53d867fb8a37142244246e68cab140e38e4a1a89a7133a3a345018e8527da1d648af896d1306459487a8d791d2a40c45fd86a50256045c7b093732262310c7979278a2631d648988d32a7234e443ac8ea726c64b646cd8125025604a47be8efb1a653e2e7c58111024a366c68750c98eae372c7ef875921921a84a068bfb0d4a397493493291cda4acc81e90770ea235fc93e87551ee219443b186bd007e42a40e3940124de4d049cd8f8d267a14649dd543b97f61a94a1d8e5d1cda4acc3a887551dc245026e5c4b30fca1d5c3508755134e2644909910912f637344ce8e8d195628247fb8a371b9640b4351876526de11fca068bfb0d4a3cac9718e5d13ee50ec7268d10a5c739b49714d1195de1d547fb8a37221225ec6e68cab133a3a345048d1112da260c4cc93e7140a40e4a1a89ff20764fb49f18a1122ca43d47518ae720a2372c816903120a64abc55887590cfe354c242875108fe121c5cf9307179e2fec7ae8ca315822b1c571932d1a6e4d3c7c491af22163f4c886904d22223c5c3b792df18a54cb61a98f2f0edd328e3b28755007e42a47328f6106a6328c3b7932d1edd4dbe4d387551fee28dc242875112f611fc983940d17f6484c88486a50ec62b0c01f90a91cca071c81e936f1a8e310c95d8e61267a3e248438f2b1cba37148c789f7287639344c191dd14061d645089165279240e474281171ec243d4878943527da49e29b7cbfb0d4a4dbc72e908b18d249929b7c751038e42a401f8bfb0d4a2fe4a1d8e4d0eb250047b0933d26de34ca93cc7510ec600fc5618bcf17f61a947c581c7207a4d2c99e8aef1eba0d4c93c4e619cc21d446ba930718b2350284bc75717f6425c7ea908f0eb239349ce9416a11f1f947198751281a2fec84b8fd5211e1a9475d926d1aea4d542598f590ec63ba498284cb25b21dbc3aa90a9007e3b340578d86a60b2fec85a930520fd3d663f28bfb212e4b643b78ebb1faa3d6487d9211244e132486b52119e5e3caa87dcbfb21f549b65fd909725b21dbc3f28e330ea250347ac84b51e424c1c93692110ec643ec9134e339cc2121425a52118eaa42a49085417898242d47fb87549c9b38dc95f529f8bee) (ReplayFast.packedGroup 4 0x755226a1a94350876d253e2fec7fb93291c6e3c027fbc7570d421db494f8ff70eb62fec9548f0124c21d8c89a8e371d721a947d7932b09821a7c35191b50eae1d8c2d9875b09821db494f8f0117f6359c9818fc7264a4cdc6fd867f216a4a449de51b58eae16cc3ad91b5266a390c7f752a993ee1d5c350876d253e3fdc3ad8bfb1ace2d844678bcf0d3e1a5495486a5134e25eca1490e720e2370c9958faf24c238d468984c90ec64f2c9208fc70e8a488a6b3c7571ace3c025fdc757253e2fec6b38f00a1cf3c0494f90e6a4c31d5c71b8d6724c144d63518764a53f4a7c3ad8ff70ea94a7e3ab929f1ace144c89a90591b121dbc6af903d0bee465c71786830eaa3fdc9c08cdf0d82480a89ad29f1ace44d294fd03d253e2fec8078e6d0d4a3974602900fa01e1dbc3ab940d210e430c3ab940d1b96126425485211b8641fa807d00f253e3c243ac9259253e403c78487590eae50347a186a517f63ebc95f500fa01e4a7c5fd903d0d4a4d2c3b28e05207a421c8618bfb1b9612a4290907f2736420a94fd29f0eae503471b8dcb1e4212ac83f4f21a07a4a7c6e585210eae50342568f20a53f38dc89a90591b121dbc81e929f0d061f943ab940d0d8242628cbc5f7232d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x10002200200000000100021000000000000010000000000001110100002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10002200200000000100021000000000000010000000000001110100002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x10002200200000000100021000000000000010000000000001110100002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 44, 52, 56, 60, 112, 168, 173, 188, 225, 237, 241, 256] 0x10002200200000000100021000000000000010000000000001110100002000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j12.mp hpred)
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
    exact (j6.mp hpred)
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
    exact (j4.mp hpred)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 112 ≠ false
    have hv : Q7.OrbitH7.ext p d 112 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 118 ≠ false
    have hv : Q7.OrbitH7.ext p d 118 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 53) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 120 ≠ false
    have hv : Q7.OrbitH7.ext p d 120 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 128 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
