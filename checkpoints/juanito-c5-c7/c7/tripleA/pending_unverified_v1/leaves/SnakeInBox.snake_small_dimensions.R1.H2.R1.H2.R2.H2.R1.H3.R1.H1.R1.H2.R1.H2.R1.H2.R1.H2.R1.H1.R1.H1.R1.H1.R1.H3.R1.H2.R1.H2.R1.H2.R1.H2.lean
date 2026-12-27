import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x12581a)) (leaf 0x1be27c4b88f)) (.fork (.fork (leaf 0xa213424811) (leaf 0x12ee5627a)) (leaf 0x1de3ac718ab))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x105603262)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x173ee02a0)) (leaf 0xf21d434865)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x12b8a6)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xc217c2e851) (leaf 0x147e88288)) (leaf 0x2023fc7c8f1))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x119e2c26e)) (leaf 0x1c23646b899)) (.fork (leaf 0x1922a44c889) (leaf 0xc0d7a2f2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0xe45c124e)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x140850)) (leaf 0x1141f5))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x10de14426)) (leaf 0x19a32c4684d)) (.fork (.fork (leaf 0x104a07) (leaf 0x2b7)) (leaf 0xb5d642c6)))) (.fork (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0xf95eb3d4)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x1576a7290)) (leaf 0x11221404805))) (.fork (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x125e44274)) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x3605c0a013225044018) (leaf 0xce595242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(pinD h 12 0 (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(inc h 36 2 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(inc h 24 3 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [50, 52, 58, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(inc h 43 3 (by decide))⟩,(up h 128 [127, 124, 120] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 30 2 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(inc h 14 7 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(pinD h 39 0 (by decide))⟩,(bitC h 57 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 26 6 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(start h 3 (by decide))⟩,(prev h 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(prev h 20 7 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 47 6 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(inc h 33 5 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a05404805) (leaf 0xdedb636a)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x13365f27c)) (leaf 0x1e23bc7386f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x109e0c264)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x181efc5f6)) (leaf 0x119802)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xf45e13c0)) (leaf 0x17e2dc59837)) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x14fe9828c)) (leaf 0x6604c))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x11f63746c)) (leaf 0x1be36c6989b)) (.fork (leaf 0x1a626c4b893) (leaf 0xc758730c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0xe8dca252)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x142854)) (leaf 0x1fe3ec6d8bb))) (.fork (.fork (.fork (leaf 0xf21041c837) (leaf 0x113e2043e)) (leaf 0x1b635c69853)) (.fork (leaf 0x1fe1fc3b85f) (leaf 0xbb56f238)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xfddf425e)) (leaf 0x1822f45a89d)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x165ec4298)) (leaf 0x15a2ac1682b))) (.fork (.fork (.fork (leaf 0x18e12423807) (leaf 0x12a64d498)) (leaf 0x1d639c71863)) (.fork (leaf 0x1b62ec4d81b) (leaf 0xd3da0246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 10, 18] (by decide)),(prev h 13 3 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 37 4 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 25 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(prev h 59 7 (by decide))⟩,(pinD h 0 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(prev h 19 4 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 45 5 (by decide))⟩,(filled h 37 (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(prev h 31 6 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(inc h 16 2 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 60] (by decide)),(prev h 28 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 63 [59, 47, 127] (by decide)),(inc h 3 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 22 2 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 51 7 (by decide))⟩,(cycle h [21, 22, 85, 86] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 3, 99] (by decide)),(prev h 34 7 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 10 2 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0xdc5b1360)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x130e5a4b2)) (leaf 0x1e23b4728ad))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x107607262)) (leaf 0x400608be1782e050040)) (.fork (.fork (leaf 0xf21dc3a859) (leaf 0x17aeee2a4)) (leaf 0x17a2d4568a5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0xf1ddc256)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xc217428821) (leaf 0x14be9028a)) (leaf 0x4e01c))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x11d633270)) (leaf 0x1f23846c859)) (.fork (leaf 0x15a27446885) (leaf 0xc3d8023c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0xe6dc6250)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x13b66f4dc)) (leaf 0x3ec3f87c0f71e43986b076))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x11161b268)) (leaf 0x1e2344678cd)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0xb85692d0)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0xfbdf025c)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x15e6b5294)) (leaf 0x19e23c2780f))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0x128649490)) (leaf 0x1c236468861)) (.fork (leaf 0x1762744d88b) (leaf 0xd1d9c244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(prev h 12 5 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 36 6 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(inc h 24 7 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨⟨(up h 60 [59, 58, 44] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [82, 86, 90, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(inc h 18 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 48 [46, 40, 16] (by decide)),(inc h 44 4 (by decide))⟩,(filled h 13 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 31 2 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 5 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(inc h 15 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 39 6 (by decide))⟩,(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(inc h 27 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(prev h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(inc h 21 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(inc h 49 6 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 34 3 (by decide))⟩,(up h 112 [108, 104, 48] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0xe0dba372)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x13f84e)) (leaf 0x2023c4768e9))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x10be10266)) (leaf 0x1d2364688c9)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x15787e)) (leaf 0xb355f2bc)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0xf75e725a)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x15369f53c)) (leaf 0x3905a0ac15021012))) (.fork (.fork (.fork (leaf 0x1821041f821) (leaf 0x122e3e272)) (leaf 0x1c23746689d)) (.fork (leaf 0x1ae27c4c897) (leaf 0xcad8e240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0xec5d1254)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x1438d6)) (leaf 0x1fe3bc6f8bf))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x11662526c)) (leaf 0x1ea354698c5)) (.fork (leaf 0x3105209411822042804) (leaf 0xbdd742e6)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x101dfc260)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x16ced229c)) (leaf 0x19a32c2684b))) (.fork (.fork (.fork (leaf 0xda1442680d) (leaf 0x12ce52278)) (leaf 0x1f23c4748a9)) (.fork (leaf 0x1ba2f44e81d) (leaf 0xd65a5348))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(prev h 13 7 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 120 [118, 116, 128] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(inc h 26 2 (by decide))⟩,(up h 100 [104, 108, 116] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(pinD h 62 0 (by decide))⟩,(prev h 0 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(inc h 20 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 46 5 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 96] (by decide)),(inc h 32 6 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(inc h 17 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 127 [119, 111, 95] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 29 2 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 23 3 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [37, 38, 101, 102] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 35 5 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0xdb5af35c)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x12fe584ae)) (leaf 0x3e8770ec1d63285506a))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x106605262)) (leaf 0x1822f450841)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x1776e72a2)) (leaf 0x1ba3344e88d)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xf0dda256)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xc217c28821) (leaf 0x149e8c288)) (leaf 0x2023e4788c1))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x11be3026e)) (leaf 0x1b235464899)) (.fork (leaf 0x19623c45883) (leaf 0xc1d7c23c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xe5dc4250)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x139e6c4d6)) (leaf 0x1f23dc6b8b7))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x10f617268)) (leaf 0x3b0680cd1943104604c)) (.fork (.fork (leaf 0xfa1ec3a85d) (leaf 0x2bf)) (leaf 0x11b886)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xfadee25c)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x15aeae55a)) (leaf 0x11e22c0780b))) (.fork (.fork (.fork (leaf 0xaa12422805) (leaf 0x13b846)) (leaf 0x1c237c6c8d1)) (.fork (leaf 0x17627c4e89b) (leaf 0x122894))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(prev h 12 3 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 36 4 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(inc h 24 5 (by decide))⟩,(up h 96 [94, 80, 32] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [70, 78, 102, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 18 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(inc h 43 7 (by decide))⟩,(up h 128 [124, 120, 96] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 5 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 15 3 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 39 3 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(inc h 27 2 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨⟨(up h 62 [61, 58, 46] (by decide)),(start h 7 (by decide))⟩,(pinD h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(inc h 21 3 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(prev h 48 6 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 2] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 112 [111, 108, 104] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0xdfdb836e)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xf21842c855) (leaf 0x13466127c)) (leaf 0x1fe3bc7586f))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x10ae0e264)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x1857032aa)) (leaf 0xb155b2b4)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0xf5de4258)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x1478de)) (leaf 0x7e07c))) (.fork (.fork (.fork (leaf 0x820fc1c821) (leaf 0x120e3a272)) (leaf 0x1c23746d89d)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x120890))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0xeadce252)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x141e7c284)) (leaf 0x2023fc7b87f))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x114e22442)) (leaf 0x1b2354698c5)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0xbc571238)))) (.fork (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0xffdf825e)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x1696cb29a)) (leaf 0xa213424845))) (.fork (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x12be50278)) (leaf 0x1d239c718c7)) (.fork (leaf 0x17a2844e88d) (leaf 0xd4da2342))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(prev h 13 5 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(inc h 37 6 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(inc h 25 7 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 60 7 (by decide))⟩,(prev h 0 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(inc h 19 7 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 46 1 (by decide))⟩,(filled h 61 (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 16] (by decide)),(inc h 32 2 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(inc h 16 6 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 41 5 (by decide))⟩,(up h 127 [128, 123, 63] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(prev h 28 6 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(inc h 22 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(inc h 52 7 (by decide))⟩,(cycle h [34, 36, 38, 40] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(inc h 35 3 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 10 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x12681c)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x13e8cc)) (leaf 0x1e23bc758cf))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x108e0a264)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0xf21d434839) (leaf 0x17e6f52a6)) (leaf 0x1a2334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0xf35df258)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x14685c)) (leaf 0x60040))) (.fork (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x11e635468)) (leaf 0x1ba36c698cb)) (.fork (leaf 0x15a2344280d) (leaf 0xc4d82302))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0xe7dc8250)) (leaf 0x15a2ac5188b)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x13de744e6)) (leaf 0x1f23d474879))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x112e1e26a)) (leaf 0x1e234466851)) (.fork (leaf 0xfe1ec3b85f) (leaf 0xba56d2d8)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0xfcdf225c)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x161ebc296)) (leaf 0x13a26c0e81b))) (.fork (.fork (.fork (leaf 0xae12423807) (leaf 0x12964b494)) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x1b62744d81b) (leaf 0xd2d9e244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(inc h 25 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 60 [58, 52, 28] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [98, 100, 102, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(inc h 19 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(pinD h 45 0 (by decide))⟩,(filled h 31 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 15, 63] (by decide)),(prev h 31 4 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(inc h 15 7 (by decide))⟩,(up h 85 [86, 81, 69] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 40 4 (by decide))⟩,(up h 124 [122, 116, 60] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 28 2 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(prev h 2 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(inc h 21 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 50 6 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 3] (by decide)),(prev h 34 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 9 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0xe25bd24e)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x136e6627e)) (leaf 0x1f23d45a875))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x10ce12422)) (leaf 0x1b63346584b)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x158880)) (leaf 0xb4561234)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xf85e925a)) (leaf 0x17e2f45d89b)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x1546a1540)) (leaf 0x1201c02803))) (.fork (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x124641274)) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x1ae2644b817) (leaf 0x121892))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xeddd4254)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0x145e84286)) (leaf 0x4007f8fa1dc3785f07e))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x11862926c)) (leaf 0x1b235c69897)) (.fork (leaf 0x15226444885) (leaf 0xbed7623a)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x103e00260)) (leaf 0x17e2ec5b83f)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x1706d929e)) (leaf 0x1b634c2d853))) (.fork (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x12de54278)) (leaf 0x1da3ac718cb)) (.fork (leaf 0x3705009d1342504601c) (leaf 0xd85a9248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(inc h 14 3 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 38 4 (by decide))⟩,(up h 122 [124, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(prev h 26 4 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 63 0 (by decide))⟩,(inc h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(inc h 20 5 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(prev h 46 7 (by decide))⟩,(cycle h [1, 2, 3, 4] (by decide))⟩⟩,⟨⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(inc h 33 2 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 17 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(inc h 42 6 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(inc h 29 6 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 4 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(inc h 23 7 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [41, 45, 105, 109] (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 35 7 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0xdadae24a)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xc214424811) (leaf 0x12f6574ac)) (leaf 0x1f63ac718ab))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x105e04262)) (leaf 0x1822fc5e841)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x151872)) (leaf 0x1d232454889)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xf05d9256)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1c21842f85d) (leaf 0x148e8a288)) (leaf 0x2023fc788c1))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x11ae2e26e)) (leaf 0x1c23646a8c9)) (.fork (leaf 0x13623c4688b) (leaf 0x11e80c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1288a0)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x13966b280)) (leaf 0x1fe3e47b8b7))) (.fork (.fork (.fork (leaf 0x1660ec19823) (leaf 0x10e615428)) (leaf 0x3b06e0cd1943104604c)) (.fork (.fork (leaf 0x10817b) (leaf 0x2bb)) (leaf 0xb6d662ca)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x12e8ac)) (leaf 0x17e2ec5983b)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x157ea8290)) (leaf 0x5a09406805))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0x126e46274)) (leaf 0x1fe37c6785f)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xcf597242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(inc h 12 2 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(prev h 36 3 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(inc h 24 4 (by decide))⟩,(up h 96 [95, 94, 32] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [68, 84, 100, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 18 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 48 [47, 46, 112] (by decide)),(inc h 43 5 (by decide))⟩,(up h 128 [127, 120, 96] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 39 2 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 89] (by decide)),(prev h 26 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(bitC h 60 0 3 (by decide)),(start h 5 (by decide))⟩,(prev h 1 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 47 7 (by decide))⟩,(cycle h [2, 6, 18, 22] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 33 7 (by decide))⟩,(up h 111 [103, 127, 47] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 8 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a05406805) (leaf 0xdf5b736c)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x133e6027c)) (leaf 0x1fe3c4778af))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x10a60d264)) (leaf 0x1aa33462845)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x1558fa)) (leaf 0xb0559232)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xf4de23c2)) (leaf 0x1ee2dc598a7)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x150e9a28c)) (leaf 0xf3))) (.fork (.fork (.fork (leaf 0x10413f) (leaf 0x11fe3846e)) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1a626c49883) (leaf 0xc8589310))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xe9dcc252)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x140e7a284)) (leaf 0x2023fc7d87f))) (.fork (.fork (.fork (leaf 0x2702e02003906c0d014018) (leaf 0x114621440)) (leaf 0x1b634c49853)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xbbd70238)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xfedf625e)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x14d8ea)) (leaf 0x820fc1c837))) (.fork (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x13c8c8)) (leaf 0x1ea394718a5)) (.fork (leaf 0x17a2844e89b) (leaf 0xd45a1340))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 10, 66] (by decide)),(prev h 13 4 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 37 5 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(inc h 25 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(pinD h 60 1 (by decide))⟩,(inc h 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 19 5 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 45 7 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 1 (by decide)),(prev h 31 7 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 16 4 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 41 3 (by decide))⟩,(up h 127 [128, 125, 63] (by decide))⟩⟩,⟨⟨⟨(low h 28 [27, 26, 32, 20, 12, 92] (by decide)),(prev h 28 5 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 22 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 52 1 (by decide))⟩,(cycle h [27, 28, 31, 32] (by decide))⟩⟩,⟨⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(prev h 10 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0xdcdb2362)) (leaf 0x1c230450899)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x13165b4b4)) (leaf 0x1e23b45686d))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x132834)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0xf21dc2c839) (leaf 0x1538f6)) (leaf 0x1fe3dc5f8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xf25dd3b8)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x1c21842e821) (leaf 0x14ce9228a)) (leaf 0x5b036))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0x11de34466)) (leaf 0x1b23244c859)) (.fork (leaf 0x13a2344280d) (leaf 0xc458123c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xe75c7250)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0x1ba1f43085d) (leaf 0x13be704de)) (leaf 0x1f23dc7a879))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x13583a)) (leaf 0x1e2384688cd)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0xb956b2d4)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xfc5f125c)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x14b866)) (leaf 0x1a624c29813))) (.fork (.fork (.fork (leaf 0x18e13c24847) (leaf 0x128e4a492)) (leaf 0x1c234450861)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xd259d244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(prev h 12 6 (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 36 7 (by decide))⟩,(up h 118 [120, 86, 54] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(pinD h 25 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 60 [59, 44, 28] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [91, 95, 123, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(prev h 18 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 48 [46, 16, 112] (by decide)),(inc h 44 6 (by decide))⟩,(filled h 26 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(prev h 31 3 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 5 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 15 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(up h 46 [48, 62, 110] (by decide)),(prev h 39 7 (by decide))⟩,(up h 124 [123, 122, 60] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(prev h 2 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 21 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 50 0 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 99] (by decide)),(prev h 34 4 (by decide))⟩,(up h 112 [104, 80, 48] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 9 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x12789e)) (leaf 0x1ca2a452885)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x135e6427e)) (leaf 0x400788ee1d834058070))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x10c611420)) (leaf 0x19e3346584b)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x18c7112ae)) (leaf 0x11a884)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xf7de825a)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x153ea053e)) (leaf 0x3906a0cc19021022))) (.fork (.fork (.fork (leaf 0x1821041c831) (leaf 0x13a844)) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xcbd90240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b807) (leaf 0xecdd23a2)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x144e82286)) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x11762726c)) (leaf 0x1be3646b8d3)) (.fork (leaf 0x12e23c44887) (leaf 0x11d88a)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x102dfe260)) (leaf 0x1fe3045f89f)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x14f8ee)) (leaf 0x1aa34c2a853))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x12d653278)) (leaf 0x1e23a454869)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0xd75a7248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 82 [84, 66, 114] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 38 2 (by decide))⟩,(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(prev h 26 3 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(inc h 62 7 (by decide))⟩,(pinD h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(inc h 20 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(prev h 46 6 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 24, 96] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 7 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [3, 27, 75] (by decide)),(prev h 17 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(inc h 42 4 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(inc h 29 4 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 23 5 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [41, 42, 105, 106] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 35 6 (by decide))⟩,(up h 116 [120, 84, 52] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 11 2 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0xdbdb035e)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x1306594b0)) (leaf 0x1e23b4758ad))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x106e06262)) (leaf 0x400608bc1702c050040)) (.fork (.fork (leaf 0x105177) (leaf 0x1528f4)) (leaf 0x1c236450899)))) (.fork (.fork (.fork (.fork (leaf 0x7606c0980b) (leaf 0xf15db256)) (leaf 0x17a2d452835)) (.fork (.fork (leaf 0x1c21842f821) (leaf 0x1458da)) (leaf 0x42004))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x138840)) (leaf 0x1c236464899)) (.fork (leaf 0x19a2744688b) (leaf 0xc2d7e23c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0xe65c5250)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x13ae6e280)) (leaf 0x1fe3dc738b7))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x110619268)) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfa1d43685d) (leaf 0xb7d68236)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xfb5ef25c)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x14a864)) (leaf 0x13e23c0f80f))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0x127e48276)) (leaf 0x1c237c688a1)) (.fork (leaf 0x1762744d893) (leaf 0xd0d9a244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(prev h 12 4 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(prev h 36 5 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(inc h 24 6 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(bitC h 58 0 2 (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [76, 80, 108, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 5, 29] (by decide)),(inc h 18 5 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨⟨(up h 48 [47, 16, 112] (by decide)),(pinD h 44 1 (by decide))⟩,(filled h 1 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(inc h 15 4 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 39 5 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(inc h 27 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 21 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 49 0 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 34 2 (by decide))⟩,(up h 112 [111, 104, 80] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0xe05b9370)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xf21842c849) (leaf 0x134e6227c)) (leaf 0x114a27))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x133836)) (leaf 0x1131c5)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x1887092ac)) (leaf 0xb255d2b8)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x12d8aa)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x152e9e53a)) (leaf 0x2702e03c04005006))) (.fork (.fork (.fork (leaf 0x820fc18821) (leaf 0x121e3c272)) (leaf 0x1c23746a8cd)) (.fork (leaf 0x13225c49817) (leaf 0xc9d8c240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x12a824)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x142e7e284)) (leaf 0x2023fc5f87f))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x115623444)) (leaf 0x1ba354698c5)) (.fork (leaf 0x3043085109211421842083) (leaf 0xbcd722e2)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1308b0)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x14e8ec)) (leaf 0xc216428849))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x12c651278)) (leaf 0x1e23a4738a9)) (.fork (leaf 0x17a2844e81d) (leaf 0xd5da4346))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(prev h 13 6 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(inc h 37 7 (by decide))⟩,(conC h 9 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 26 0 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(inc h 61 6 (by decide))⟩,(prev h 0 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 46 4 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 16] (by decide)),(inc h 32 4 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 41 7 (by decide))⟩,(up h 127 [128, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(prev h 28 7 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩,⟨(low h 65 [66, 67, 69, 73, 81, 97] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [36, 40, 44, 48] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 35 4 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09402803) (leaf 0xde5b524c)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0xee15c29847) (leaf 0x132e5e27c)) (leaf 0x1e23bc7586f))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x10960b264)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0x1f21e43a839) (leaf 0x1816fb2a8)) (leaf 0x2023e4788e9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xf3de03be)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x14ee9628c)) (leaf 0xc3))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x11ee3646a)) (leaf 0x1be36c698cb)) (.fork (leaf 0x15a2744680d) (leaf 0xc6585308))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x129822)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x13ee764ea)) (leaf 0x2023e46c879))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x11361f43c)) (leaf 0x1b635469853)) (.fork (leaf 0x1fe1fc3d877) (leaf 0x11c888)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x12f82e)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x14c868)) (leaf 0x1422741081d))) (.fork (.fork (.fork (leaf 0xce12423807) (leaf 0x129e4c496)) (leaf 0x1d639471863)) (.fork (leaf 0x17626c4981b) (leaf 0x123816))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 18, 34] (by decide)),(inc h 13 2 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 37 3 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 25 4 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(up h 60 [58, 28, 124] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [116, 120, 124, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(prev h 19 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(inc h 45 3 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 31 5 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 6 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 40 6 (by decide))⟩,(up h 124 [128, 108, 60] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 28 3 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(pinD h 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 51 0 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 3] (by decide)),(prev h 34 6 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0xe35bf24e)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x137e6827e)) (leaf 0x1ea3545a875))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x10d613424)) (leaf 0x1d63346584b)) (.fork (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x2b3)) (leaf 0xb4d622c2)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xf8dea25a)) (leaf 0x17a2ec5589b)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x156ea6290)) (leaf 0x10a20c02803))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x124e42482)) (leaf 0x1fe3846f89f)) (.fork (leaf 0x1b22644b889) (leaf 0xcd593242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xeedd63aa)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x144858)) (leaf 0x4007f8fa1ec3b85f07e))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x13783e)) (leaf 0x1ee35c69897)) (.fork (leaf 0x1922a444885) (leaf 0xbfd7823a)))) (.fork (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1318b2)) (leaf 0x1fe2fc5b8af)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x150870)) (leaf 0x1ce38c33863))) (.fork (.fork (.fork (leaf 0xc214427849) (leaf 0x13d84a)) (leaf 0x1f63bc758e3)) (.fork (leaf 0x14227c4b88f) (leaf 0xd95ab248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(inc h 14 5 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 38 6 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 26 5 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩,⟨⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(start h 1 (by decide))⟩,(prev h 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(inc h 20 6 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 47 5 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(prev h 33 3 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(prev h 17 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(inc h 4 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 20 0 3 (by decide)),(pinD h 24 1 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [49, 51, 113, 115] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x12589a)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x12f65727a)) (leaf 0x1f63ac718cb))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x105603404)) (leaf 0x1822fc5e8a1)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x173ee05be)) (leaf 0x19a31446885)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0xefdd8256)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xc217c2e821) (leaf 0x148689288)) (leaf 0x2023fc788e1))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x11a62d26e)) (leaf 0x1b235c64899)) (.fork (leaf 0x15226444809) (leaf 0xc157b2f4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x128820)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1408d0)) (leaf 0x1fe3e47b8d7))) (.fork (.fork (.fork (leaf 0x760cc11813) (leaf 0x10e615266)) (leaf 0x3b06e0d019a3104604c)) (.fork (.fork (leaf 0x10617b) (leaf 0x2b9)) (leaf 0xb65652c8)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x12e82c)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1576a754c)) (leaf 0x3a05406805))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x126645274)) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x3605c09912c25044018) (leaf 0xced96242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(pinD h 12 1 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 36 3 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(prev h 24 3 (by decide))⟩,(up h 96 [95, 94, 80] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(prev h 55 7 (by decide))⟩,(cycle h [66, 70, 98, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(inc h 18 2 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(inc h 43 4 (by decide))⟩,(up h 128 [127, 120, 112] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 9] (by decide)),(inc h 26 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(bitC h 60 0 2 (by decide)),(start h 4 (by decide))⟩,(prev h 1 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 47 6 (by decide))⟩,(cycle h [2, 6, 10, 14] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 33 6 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05406805) (leaf 0xdf5b724c)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xf21842c857) (leaf 0x13365f4bc)) (leaf 0x1fe3c4778cf))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x109e0c416)) (leaf 0x1aa33462885)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x15587a)) (leaf 0x119882)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xf4de2258)) (leaf 0x16e2cc53897)) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x15069928c)) (leaf 0x73))) (.fork (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x11fe38270)) (leaf 0x1f636c6989b)) (.fork (leaf 0x1a62cc4b893) (leaf 0xc7d8830e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0xe95cb252)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x1428d4)) (leaf 0x1fe3ec5d87b))) (.fork (.fork (.fork (leaf 0xf21041c835) (leaf 0x11462126a)) (leaf 0x1ae34c49853)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xbb56f2dc)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xfe5f525e)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x14d86a)) (leaf 0x7e0ec1b833))) (.fork (.fork (.fork (leaf 0xa212423845) (leaf 0x13c848)) (leaf 0x1d638c51863)) (.fork (leaf 0x1422744d88d) (leaf 0xd45a1246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 10, 34] (by decide)),(inc h 13 4 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(prev h 37 4 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 25 5 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(pinD h 60 0 (by decide))⟩,(pinD h 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 19 5 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(inc h 45 6 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩,⟨⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(inc h 31 7 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 16 3 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 60] (by decide)),(inc h 28 5 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(prev h 3 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 22 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(pinD h 52 0 (by decide))⟩,(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 40] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0xdcdb224a)) (leaf 0x1c22844c891)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x13165b27a)) (leaf 0x1e23b4668ad))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x10760740c)) (leaf 0x400608be1782e058040)) (.fork (.fork (leaf 0xf21dc3a839) (leaf 0x153876)) (leaf 0x17a2ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0xf1ddc3b6)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x1c21842e851) (leaf 0x14c69128a)) (leaf 0x5602c))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x11de34270)) (leaf 0x1f236464899)) (.fork (leaf 0x19a27446885) (leaf 0xc3d802fe))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0xe6dc638a)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x13be70280)) (leaf 0x1141f7))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x111e1c268)) (leaf 0x1e2344668c9)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0xb8d6a2d2)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0xfbdf03de)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x15eeb6294)) (leaf 0x3a06c0a813))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x128e4a276)) (leaf 0x2023846c861)) (.fork (leaf 0x13a26c4581b) (leaf 0xd1d9c336))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(inc h 12 6 (by decide))⟩,(up h 80 [76, 72, 112] (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 36 7 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(prev h 24 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨⟨(up h 60 [59, 58, 28] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [89, 90, 93, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(prev h 18 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 48 [46, 40, 112] (by decide)),(inc h 44 5 (by decide))⟩,(filled h 21 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 31 3 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(prev h 15 5 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 39 7 (by decide))⟩,(bitC h 58 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(inc h 27 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(prev h 2 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(prev h 21 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 49 7 (by decide))⟩,(cycle h [9, 10, 13, 14] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 34 4 (by decide))⟩,(up h 112 [108, 128, 48] (by decide))⟩,⟨(up h 77 [78, 69, 13] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x12781e)) (leaf 0x16a2a452825)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x13f8ce)) (leaf 0x2023c4748d1))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x10c611266)) (leaf 0x1d633c668cb)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x1578fe)) (leaf 0x11a804)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xf75e73cc)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x153ea028e)) (leaf 0x790da1ac35061092))) (.fork (.fork (.fork (leaf 0x820e418821) (leaf 0x12363f272)) (leaf 0x1ba3546689d)) (.fork (leaf 0x16e2644b887) (leaf 0xcb58f240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0xecdd2254)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0x144681286)) (leaf 0x1fe3bc5f87f))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x116e2626c)) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3105209411822042882) (leaf 0x11d80a)))) (.fork (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0x1025fd260)) (leaf 0x1fe3045f8af)) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x14f86e)) (leaf 0xfa1b42e84d))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12ce524a2)) (leaf 0x1e23a4648a9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x124818))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 82 [84, 90, 18] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 120 [116, 128, 104] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(inc h 26 3 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 62 1 (by decide))⟩,(pinD h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(prev h 20 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 46 6 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 24, 16] (by decide)),(inc h 32 7 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(inc h 17 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(inc h 42 3 (by decide))⟩,(up h 127 [119, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(inc h 29 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 98] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(inc h 23 4 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [38, 46, 54, 62] (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 35 5 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0xdbdb024a)) (leaf 0x1422744c891)) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x13065927a)) (leaf 0x1e23b4758cd))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x106605408)) (leaf 0x2023045e841)) (.fork (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x152874)) (leaf 0x1da3345688d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0xf0dda3b2)) (leaf 0x17a2d4598a5)) (.fork (.fork (leaf 0x1c21842f851) (leaf 0x14585a)) (leaf 0x2023c4708c1))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x11c63126e)) (leaf 0x1f23646a899)) (.fork (leaf 0x15a2744688b) (leaf 0xc257d23c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0xe5dc4386)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x13a66d280)) (leaf 0x1f23dc5b877))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x10fe18268)) (leaf 0x370680cd1943104604c)) (.fork (.fork (leaf 0xfa1ec3685d) (leaf 0x63e)) (leaf 0xb7567236)))) (.fork (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0xfadee3da)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x15b6af55c)) (leaf 0x12223c0880f))) (.fork (.fork (.fork (leaf 0xca12422805) (leaf 0x13b8c6)) (leaf 0x1c237c6c861)) (.fork (leaf 0x13e2744d81b) (leaf 0xd0599244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(inc h 12 4 (by decide))⟩,(up h 80 [78, 76, 72] (by decide))⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 36 5 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(prev h 24 5 (by decide))⟩,(up h 96 [94, 128, 32] (by decide))⟩,⟨⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [70, 86, 102, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(prev h 18 4 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨⟨(up h 48 [47, 40, 112] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 128 [120, 112, 96] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 5 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(prev h 15 3 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(inc h 39 4 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 27 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨⟨(up h 62 [61, 54, 46] (by decide)),(finish h)⟩,(inc h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(prev h 21 3 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(prev h 48 7 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 50, 2] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 112 [111, 108, 48] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 9 2 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0xe05b924c)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1346614c0)) (leaf 0x1fe3bc7386f))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x10ae0e41a)) (leaf 0x3883906a0c818a30842044)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x1568fc)) (leaf 0xb1d5c2b6)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x12d82a)) (leaf 0x1ee2dc53897)) (.fork (.fork (leaf 0xda19431825) (leaf 0x152e9e28e)) (leaf 0x7f07e))) (.fork (.fork (.fork (leaf 0x1821041f839) (leaf 0x12163b272)) (leaf 0x1ba36c6689d)) (.fork (leaf 0x16e2644b893) (leaf 0xc958b240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0xeb5cf252)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x14267d284)) (leaf 0x2023fc6f8bf))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x11562326a)) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x12621441803) (leaf 0xbc5712e0)))) (.fork (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x1005f925e)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0x108a0f) (leaf 0x14e86c)) (leaf 0x19231c24847))) (.fork (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x12be5049e)) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1ba2f45089d) (leaf 0xd55a3344))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(inc h 13 6 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 37 6 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(prev h 25 7 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(pinD h 61 1 (by decide))⟩,(prev h 0 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(inc h 46 4 (by decide))⟩,(filled h 62 (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 96] (by decide)),(inc h 32 3 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 7 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(inc h 16 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 41 6 (by decide))⟩,(up h 127 [128, 111, 95] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(inc h 28 7 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(inc h 22 7 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [35, 36, 99, 100] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(prev h 35 3 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 10 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05402803) (leaf 0x12689c)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x13265d27c)) (leaf 0x1e23bc758af))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x108e0a412)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0xf21d42c839) (leaf 0x1548f8)) (leaf 0x1e23a4688c9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0xf3de0258)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x1468dc)) (leaf 0x43))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x11ee36270)) (leaf 0x1ba36c6989b)) (.fork (leaf 0x19a2b44e88d) (leaf 0xc5d84306))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0xe7dc838e)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x13e6754e8)) (leaf 0x1f23d46c879))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x11361f26a)) (leaf 0x1ae35469853)) (.fork (leaf 0xfe1ec3b83f) (leaf 0x11c808)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0xfcdf23e2)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x1626bd296)) (leaf 0xc21741081d))) (.fork (.fork (.fork (leaf 0x18e15c24847) (leaf 0x129e4c276)) (leaf 0x1ce39471863)) (.fork (leaf 0x17627c4d81b) (leaf 0xd2d9e33a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 10, 34] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 37 2 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 25 3 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(up h 60 [58, 44, 28] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [100, 104, 116, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(inc h 19 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(pinD h 45 1 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 31 5 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 6 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(prev h 15 7 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 40 5 (by decide))⟩,(up h 124 [122, 108, 60] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 28 3 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(pinD h 3 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(prev h 21 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 50 7 (by decide))⟩,(cycle h [14, 16, 46, 48] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 34 6 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0xe2dbe24e)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x13766727e)) (leaf 0x1ea3946a8b5))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x10d613266)) (leaf 0x1d63346588b)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x18ff182b0)) (leaf 0xb45612c0)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xf85e93d0)) (leaf 0x17a2ec5983b)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x1488e0)) (leaf 0x2a04c02803))) (.fork (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x124e42274)) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x1422644b889) (leaf 0xccd92242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xee5d5254)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x146685286)) (leaf 0x4007f8fa1ec3785f07e))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x118e2a26c)) (leaf 0x1be35c69897)) (.fork (leaf 0x19226444885) (leaf 0xbf57723a)))) (.fork (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x131832)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x1706d95b0)) (leaf 0x1ca38c32863))) (.fork (.fork (.fork (leaf 0xa213c26849) (leaf 0x12de544a6)) (leaf 0x1da3ac718ab)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0xd8daa248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(inc h 14 4 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 38 5 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(inc h 26 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(inc h 63 7 (by decide))⟩,(prev h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(prev h 20 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 47 1 (by decide))⟩,(cycle h [1, 2, 9, 10] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(inc h 33 3 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 8 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 17 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 42 7 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 29 7 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(prev h 54 7 (by decide))⟩,(cycle h [49, 50, 113, 114] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 35 7 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0xdb5af24a)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x1a218428849) (leaf 0x12fe5827a)) (leaf 0x1d638c658ab))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x105e04406)) (leaf 0x2023045e8a1)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x176ee62a2)) (leaf 0x17a2b44e88d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xf05d93b0)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xc217c2c821) (leaf 0x14968b288)) (leaf 0x2023fc708c1))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x11b62f26e)) (leaf 0x1c23646a899)) (.fork (leaf 0x19623c4688b) (leaf 0x11e88c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0xe55c3250)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x139e6c280)) (leaf 0x1fe3e47b877))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1348b8)) (leaf 0x3b06e0d019a3284604c)) (.fork (.fork (leaf 0xfa1ec3a86d) (leaf 0x2bd)) (leaf 0x11b806)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xfa5ed25c)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x157ea854e)) (leaf 0x11e21c07807))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0x126e4648a)) (leaf 0x1fe37c4f85f)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x122814))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(inc h 12 3 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 40 [36, 48, 104] (by decide)),(inc h 36 4 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(prev h 24 4 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [70, 78, 86, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(prev h 18 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(inc h 43 6 (by decide))⟩,(up h 128 [127, 112, 96] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(inc h 15 2 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 39 3 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 62 [61, 58, 54] (by decide)),(start h 6 (by decide))⟩,(pinD h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(inc h 21 2 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 47 7 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(prev h 33 7 (by decide))⟩,(up h 111 [127, 79, 47] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a0940a805) (leaf 0xdfdb824c)) (leaf 0x15229451885)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x133e604be)) (leaf 0x1fe3c47786f))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x10a60d418)) (leaf 0x1ca33462885)) (.fork (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x184f022aa)) (leaf 0xb0d5a2b2)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xf55e3258)) (leaf 0x1ee2dc59897)) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x14785e)) (leaf 0x7c078))) (.fork (.fork (.fork (leaf 0x820fc1c831) (leaf 0x139842)) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1a62cc49883) (leaf 0x120810))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0xea5cd252)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x14167b284)) (leaf 0x2023fc7b8df))) (.fork (.fork (.fork (leaf 0x108139) (leaf 0x114e2226a)) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xbbd702de)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xff5f725e)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x168eca29a)) (leaf 0xf21dc1c837))) (.fork (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x12b64f278)) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x17a2744d88d) (leaf 0xd4da2246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 18, 34] (by decide)),(inc h 13 5 (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 37 5 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(prev h 25 6 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(inc h 60 6 (by decide))⟩,(prev h 0 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 19 6 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(pinD h 46 0 (by decide))⟩,(filled h 59 (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 24] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(inc h 16 5 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(inc h 41 4 (by decide))⟩,(up h 127 [128, 123, 111] (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 3 (by decide)),(inc h 28 6 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 22 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 52 6 (by decide))⟩,(cycle h [27, 28, 59, 60] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 35 2 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0xdd5b3364)) (leaf 0x1822844c821)) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x13e84c)) (leaf 0x1fe3c4778eb))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x108609264)) (leaf 0x400608be1782e0580a0)) (.fork (.fork (leaf 0xf21d434859) (leaf 0x17def42a6)) (leaf 0x2023fc608bf)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x12c828)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x1c218428821) (leaf 0x14d69328a)) (leaf 0x5d03a))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0x11e635270)) (leaf 0x1be3746d8d3)) (.fork (leaf 0x19a2b446885) (leaf 0xc4581300))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0xe75c738c)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x13d6734e4)) (leaf 0x2023e47a8e9))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1358ba)) (leaf 0x1e234466891)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xb9d6c2d6)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0xfc5f13e0)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x14b8e6)) (leaf 0x16e25c1b817))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0x12964b276)) (leaf 0x20238450861)) (.fork (leaf 0x1762744d81b) (leaf 0xd259d338))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(prev h 12 7 (by decide))⟩,(up h 80 [76, 96, 16] (by decide))⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(inc h 25 2 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨⟨(up h 60 [58, 52, 44] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [95, 96, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 48 [40, 16, 112] (by decide)),(inc h 44 7 (by decide))⟩,(filled h 28 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 31 4 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 15 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(prev h 40 3 (by decide))⟩,(up h 124 [122, 128, 116] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(prev h 2 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(prev h 21 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 50 1 (by decide))⟩,(cycle h [11, 27, 75, 91] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 34 5 (by decide))⟩,(up h 112 [128, 80, 48] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0xe1dbc24e)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x13666527e)) (leaf 0x1f23d46a8b5))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x10ce12266)) (leaf 0x1d636c668cb)) (.fork (.fork (leaf 0x1f61f43d83b) (leaf 0x18c711620)) (leaf 0xb3d60234)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0xf7de83ce)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x1546a128e)) (leaf 0x790ea1cc390610a2))) (.fork (.fork (.fork (leaf 0x18210418821) (leaf 0x13a8c4)) (leaf 0x1fe3846f8db)) (.fork (leaf 0x16e2644b817) (leaf 0x121812))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xed5d3254)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x145683286)) (leaf 0x4007f8f61dc3785f07e))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x117e2826c)) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x15226444887) (leaf 0xbe57523a)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x1035ff260)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x16fed829e)) (leaf 0x1ae34c2b853))) (.fork (.fork (.fork (leaf 0xbe1442780f) (leaf 0x12d6534a4)) (leaf 0x1f63b4758e3)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0xd7da8248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(inc h 14 2 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 38 3 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 26 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨⟨(up h 61 [62, 29, 125] (by decide)),(prev h 62 7 (by decide))⟩,(inc h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(prev h 20 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 46 7 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 96] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 17 4 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 42 5 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(inc h 29 5 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 4 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(inc h 23 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [41, 43, 105, 107] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 35 6 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0xdc5b124a)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xb215429815) (leaf 0x130e5a27a)) (leaf 0x1e23b4728cd))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x106e0640a)) (leaf 0x400608be1702c050040)) (.fork (.fork (leaf 0x106a0b) (leaf 0x17a6ed2a4)) (leaf 0x17a2ec4e89b)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xf15db3b4)) (leaf 0x1ea2f45a835)) (.fork (.fork (leaf 0xc21742c821) (leaf 0x14b68f28a)) (leaf 0x4c018))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x1388c0)) (leaf 0x1f23846c899)) (.fork (leaf 0x19a2744888d) (leaf 0xc357f2fc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0xe65c5388)) (leaf 0x1d22a4538a5)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x13b66f280)) (leaf 0x1fe3dc5b877))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x110e1a268)) (leaf 0x1de3446788f)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0xb8569236)))) (.fork (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0xfb5ef3dc)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x14a8e4)) (leaf 0x15e23c1780f))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0x128649276)) (leaf 0x1c237c50861)) (.fork (leaf 0x13a26c4981b) (leaf 0xd159b244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(inc h 12 5 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 36 6 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(prev h 24 6 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [77, 78, 93, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(prev h 18 5 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨⟨(up h 48 [46, 44, 16] (by decide)),(inc h 44 3 (by decide))⟩,(filled h 11 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(prev h 15 4 (by decide))⟩,(up h 84 [83, 82, 116] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 39 6 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 27 5 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(prev h 21 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 49 1 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 34 3 (by decide))⟩,(up h 112 [111, 80, 48] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0xe0dba24c)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x134e624c2)) (leaf 0x2023c4778e9))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1338b6)) (leaf 0x1ce35c63847)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x188f0a2ac)) (leaf 0xb2d5e2ba)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0xf6de625a)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x15369f28e)) (leaf 0x670ae13c24045086))) (.fork (.fork (.fork (leaf 0x1821041f831) (leaf 0x12263d272)) (leaf 0x1c23746a89d)) (.fork (leaf 0x16e27c4c897) (leaf 0xca58d240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x12a8a4)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x143856)) (leaf 0x1fe3dc7787f))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x13683c)) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x113183) (leaf 0xbd5732e4)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1015fb260)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x16c6d129c)) (leaf 0xf21a42c849))) (.fork (.fork (.fork (leaf 0x19616c2784b) (leaf 0x12c6514a0)) (leaf 0x1e23a4728a9)) (.fork (leaf 0x17a2744681d) (leaf 0xd65a5246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(inc h 13 7 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(prev h 37 7 (by decide))⟩,(up h 120 [119, 116, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(inc h 61 7 (by decide))⟩,(prev h 0 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(inc h 20 2 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 46 5 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 96] (by decide)),(inc h 32 5 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 127 [123, 119, 63] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩,⟨(bitC h 0 1 3 (by decide)),(prev h 3 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 23 2 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [36, 44, 52, 60] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 101] (by decide)),(prev h 35 4 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 10 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0xdedb624c)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x132e5e4ba)) (leaf 0x1fe3c4778e7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x10960b414)) (leaf 0x19231442845)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x181efc2a8)) (leaf 0x2023fc788ef)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xf45e1258)) (leaf 0x17e2dc598a7)) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x14f69728c)) (leaf 0x64048))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x11f637270)) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1422444788d) (leaf 0xc6d8630a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1298a2)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x13f6774ec)) (leaf 0x1fe3ec758bb))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x113e2026a)) (leaf 0x1aa34c49853)) (.fork (leaf 0xfe1ec2f83f) (leaf 0xbad6e238)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13807) (leaf 0x12f8ae)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0x1da1f43682d) (leaf 0x1656c3298)) (leaf 0x1c628c31823))) (.fork (.fork (.fork (leaf 0x18e19c24847) (leaf 0x12a64d276)) (leaf 0x1ca38c51863)) (.fork (leaf 0x17626c4581b) (leaf 0x123896))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(inc h 13 3 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 37 3 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 25 4 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [119, 120, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 19 4 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 45 4 (by decide))⟩,(filled h 35 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 31 6 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 72 [71, 70, 80] (by decide)),(prev h 6 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(prev h 40 7 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 28 4 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(inc h 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 3, 51] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 54 [62, 22, 118] (by decide)),(inc h 51 6 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 99] (by decide)),(inc h 34 7 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0xe3dc024e)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x13866927e)) (leaf 0x3e83f07c0f51e43906a074))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x10de14266)) (leaf 0x19a32c4584b)) (.fork (.fork (leaf 0x10317b) (leaf 0x2b5)) (leaf 0xb55632c4)))) (.fork (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0xf8dea3d2)) (leaf 0x17a2ec4d83b)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x156ea654a)) (leaf 0x9211404805))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x125643274)) (leaf 0x1fe3846f85f)) (.fork (leaf 0x1b22844c889) (leaf 0xcdd94242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x12b826)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xc217c2e859) (leaf 0x1448d8)) (leaf 0x4007f8fa1ec3b86f07e))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1378be)) (leaf 0x1c23646b8c9)) (.fork (leaf 0x15226448889) (leaf 0xc057923a)))) (.fork (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x104e02262)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x1736df2a0)) (leaf 0x1d638c35863))) (.fork (.fork (.fork (leaf 0xc214426849) (leaf 0x13d8ca)) (leaf 0x1de3ac718cb)) (.fork (leaf 0x13e26c4b88f) (leaf 0xd9dac248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(inc h 14 6 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 38 7 (by decide))⟩,(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 26 6 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩,⟨⟨(bitC h 60 0 1 (by decide)),(start h 2 (by decide))⟩,(prev h 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(prev h 20 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(prev h 47 5 (by decide))⟩,(cycle h [2, 4, 34, 36] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(inc h 33 4 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(inc h 4 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(inc h 24 2 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [49, 53, 113, 117] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1942663c6a50c7d331634e852a99871a741b64cc18d460cf265fc6a3061532f634680290d7200aa65dc4170d1d32e62898698996f00c43464cb588f632c417d869499671a5c19780e7028a0602658c47b090e32be0ac8694995b138c655c42b092132a60ca818d0d2a1a5c23d84dd092d329e34783810781329635586a906a60a0c1b24ca3837a1a625c8c29917220a72650c43d088e314a64fc69f038a07fc0f24c9d838a079262fca3118be28ca643c8dd18ba237a648cc8d102a32446434c8d9912323464e4c91991a32443f64c898f9232243e74c8d991232343e94c9d8fd61fcc3fd4c8999122d543df4c89991231643d74c89990a32243cf4c85993632143c64c9b8f0a1e1c64bcc970d220e541ce868d00a61a4a64bc04f00ae1a341cc869299273254649886a992b2174631885e9927324464687f319261ff43f687c90fa1324e6478c93190a322462c8c8d16aa21643f9885b107e32644158813192a1e343cf8c970f5e1efc3e94c99908a210c40c86dd1035325e6428c8918b22d5440988150ff61fac64a878d0f3e1ebc3df87c90f9d32564018801108a210c3c28787012e0f8c3484c93991e324c4204c8f9066316c41a4c9399263234648882f1062206440d87c90fa21fb464388131917200436c8802990f1fcc3fe4c91991a32443eb4c8d991a2d543e04c8d991a31643d84c8d991232343d04c93990a324a644cc8519121e3a642cc8518ae1dea642cc85190632043b287670eb61d743a687390e661b0439a4c93992632246468c9116aa316440b87f30ffa1e3c3d087b10f821f5c3f687c90fa132466488b550f8532466488c590f6532466468c910f4532366448c8d0f2532266448c570ef932266428c890ed532166418c850e9d320e3a38c550e91324e64987f30ffd324e6498c8d19222d5462c8c570fde1fc43ef8c830efa1e4c3d187b30f861f243ea4c83991232143b4876b0eba1d3c5e987489927324c5aa8c591922323462b8c89190a32043ec87db0f8e1f0c3d987a30f221e4c3c2877d0ed21dac3ad8751003e1ccc39c4c8d98ae32343bf4c578ee6315c3ba4c9396aa324c3e24b558f6e31843dc4c9398b2324c3da4c598f4e31643d44c939922324c3d24c91992232343ca87970f0a1dfc3b98b550ee9324e6498c910f31324e6498c830f05324e6498c870ee1324e6498c8b0eb1324e6498c8f0e89324e5a48b470e6132466418c8d0f01320e6438c830edd321e6458c870ead322e6478c8b0e85323e5a38b450e5d32366418c890ed9320e6438c830ea9321e6458c870e81322e5a28b430e5932266418c850ea5320e6438c830e7d321e5a18b410e5532166418c810e79320e5a08b3f0e51320659f8b3d0e4d31f663e8b0898ff2c1c63ec6a3160931c663889b298f731c44d84c7998e226ba63bcc71135931d663889aa98e726a4638c69b134d31be00486ff001531b600486fd001531ae00486fb001531a600286f9000d319e00286f7000d319600286f5000d318e00486df0015318600286d5000d317e00086d10005317600086cf0005316e00086cd0005316600086cb0005315e00086c90005315600086c70005314e352869d0d6d3146351869b0d69313e34e86a50d65313634d86a30d61312e303800a989318140054c478c06002a622c6010015310e2ff800a988317f40054c3f8bf6002a61ec5f9001530ee2fb800a987317ac0054c378bd2002a61ac5e7001530ce2f2800a9863002c2f18008985f002c2f08008985b002c2ef80089857002c2ee80089853002c2ed8008984f168c0034c258b42001a611c59f000d30862ce8006983f166c0034c1d8b32001a60dc597000d30662be8006982f15ec0034c158af2001a609c577000d30462ba8006981f15c40034c0d8ade001a605c56d000d30262b58006980f15a40034c058ace001a601c0070aca0012600c0070ac600125ffc0070ac200125fec0070abe00125fdc0070aba00125fcc0070ab600125fbc54f00052fd623b800297e710840054bf1883e002a5f7c41d00152fb620d800a97d710640054be98802000a5f3c3ff00052f961fe800297c70e9c0034be1874a001a5efc3a3000d2f761d0800697b70e7c0014bd98712000a5ebc38700052f561c2800297a70dd40014bd185a600225e7c2d100112f36167800897970b340044bc9859600225e3c2c900112f16160800897870afc0044bc1857a00225dfc2bb00112ef615c800897770adc0044bb9856a00225dbc2b300112ed6158800897670ab40044bb1855600225d7c2a900112eb600482a700152eae00482a500152ea611f8004974f08f40024ba5847600125d1c23900092e8611b8004973f08d40024b9d846600125cdc21d00092e6610d8004972f08640024b95842e00125c9c21500092e461098004971f083c0024b8d800a08340034b8b800a082c0034b89800a08240034b8783f200025c2c1f700012e0e0958000970304a40004b7f824e00025bec12500012dee064800896f3031c0044b77818a00225bac0c300112dce058800096e302bc0004b6f815a00025b6c0ab00012dae054800096d3019c0024b6780ca00125b2c06300092d8e030800496c3017c0024b5f80ba00125aec05b00012d6e000805900052d66022800096af010c0004b55808200025a9c03f00012d4601b8000969f00d40004b4d8066) (q (ReplayFast.packedGroup 6 0x3a6674c86911536095c54c4e99953635ac54c4e97959a31ac5674e958bea2b72749cae318de2b92748ce910d2e1aa45928d2116453a465928def164539be73786a89ce32c4c58a8e711cef37a43554e719ce239dc3534b8f9b920d3a5c8c691014202743698299053a2e445c78e8f974a3132746c9b50a3a26da745c011001a1ab2744c69517322e5c0aa4e878d3203040dd4e85864e1b9c18f4e8389661a52740cdd30d2539fe215846a9cfb06ec34c4e7b98d2313a73cc48102821a5273bcb1305fa2c5273ac42b093539ce5998b349ce32c4c6958b149cdf2c2c6e48b0c9c3b11ec70e4e6d83021a5a735c3c30d1d39a60ee86ac9ccf1a5c0ce8141030137761018ddc9ccb0b6c6284e638fba0edc3ef4e6190fe11144404e5f88821aba713c6931c4e048272ec6c30141396e0b186a69cb31a842a387190a89395e1378e3c9cab02343564e5386e21a32728c6ab1bd23922727c22d0d4d39360b185f10d4d34260f386bf1a11392e62b8c9a9c6f1a440258e369c9319f43554e47845a0a62722c37906e1390e4da8529136d39064e489cb03aa07843564e3f8d221a5c70f80a302fa060c19a8b61189938ee71d8241049638946268e3d84420a6a71dc29d0532089c7124dfd9bfa18d2718ce311c592e4e5c98dda9bfb081c6fe869e9c730eac1da8c4e9c6f01b46e04e358442089c70f4e338cfe1aaa718c6a10e061532717c6ab0cf21c5433f4e2d8a8e1a82705c6790d5538467088e0a9c571aa4120834e9c5310343484e278d261b1408f4e2584c609ac6264e23896a1a52710c42f092132ee65d82530145387e04080851899387634a84e50969386e34b817d16d2060270cc3510d51385e17d83209c2b04d40a0849a9c2714cc29d86ae9c23067c27686969c1f10341298dc09c1b066c0d086991c1713c434a4e0980aa0272703c5830b12313a702c08f1aca31326f4cde90c9e1a52701c69502820562700c60d18a537fe0f986a09bfb1c6c31a4dfb96ee039c65886969bf303846284df787f61a426fac68f0702164c1e04df3881a1a440258253013937c602586909a9b0bb40e58d4c9b3f367c34a4def9bda0cec3554ded8cc61aa419b86969bd707d43504de79bce1afc65b4de99a560c143534de78d1a2d7c5b3802a9bcb02943484de3878e1a3a6f0c6951bb6121c0a086969bbf36d46d18d1a9bbb15643504ddb82ae1a526ecc3230e020c826ebc5f50be2375619086a69ba710ac2354dd188f612046e7c17f0d2d350e6a186a89b9b325c0268d9d0d41372e129834e9b930bcc31c86a69b8f1a840ff8dc5838a07ca6e1c5850afe313a6e0c09d0d2136fe34a847b09f212d26dec1e50d3d36ee34883f70e120fea6dcc4e309ba1a4c34b86a9066a09146dbc2dd06a136d630f861718a536ce17882f3092136c6314862b18a534ce21d8d329b5f1aa417883529b5b1a64345850c9b571aa417883549b531aa41978da786aa1bcc1a94da5831a06f26d1c6210c3a314a6d0c19b031a35bc6cfc47b0d2d3676349861308d534d634a8d350969366e217849a9b1f363c53b4d999b1e29ca6cbcd8f14e936366c68ad89b2b363c53c4d939b1e29ea6c8cd8d15b5363e5378c6714e1363656a8c6d15ad362e354833506a53626354824106a62e8c14f4d8784c6090414f4d85832a1a540ca818d03361a5c23d84b29aa335445494d839aa22a3a6c0cd51152135fe6a88a949afb354454b4d7b954e09dc5544d79849608426bbc32d06a135d60c681ba9ae70f3c6b28d4b18ce31326b8cc6b055d35be26886969adb056c34a4d6b8b6a1aa412f86a09ad3319417782109acf07ac34f4d6198ce35826b2c3d7012a1a5a6b1c699081a14326b0c26b043d357e1a786a89abb0cbc1a84d5b83d21a7a6acc3530d51355e349846f0e2211b26aac44501ba1a526a9c0ef05ae04726a8ca8b18d22a326a7c379084e115268cc4651a31353616382ae9a9716ac2d98c4e9a9319ec3554d4788f61a5c0c68cb29a8b11ec26d84989a870bbc1a74c238d5619dc611867c9a832efc6284d3f8a46150a69ec0bb08221a4269dcc17189d34e62db8c4e9a6f313c23f83ab096534d66898d338886314a698c1870d2934be0c3819f197134b622c846118a534ae32586470d2a0c243554d2984a6093c348839b0d41349e21c842918a53496216842318a5348e34980d90235348619886630d55347e34981211a3b039c0778c509a370d9c3554d1988ce03ac6298c6d18a1345e1148223189934561b286aa9a271a5421d847d0969344616f86150d25343e21784909a1b02e405e8d0b8a1a1a62684c1ed0d3d341e59d8b4a98bf317c51f4d0598be28f2681cc5f1475340662f8a3899ff317c51b4cfd98be28d2643cc8711d533ee64388e899f3321c4734cf7990e239267acc8711c533ce64388e09927324c43e4c95992a21a2678cc9510cd33be64a886499db32544314ceb992a2182647cc8f107d33a6647883c99cf323c41d4ce5991e20e2671cc8f106d3246648882c99c332444154c8d991a204266fcc8d101d322664487e899bb32243f34cdb8f921f3266cc7c90f952d565aa87bc99af2d543dd4c5998b21eb266acc590f553216642879c9937326c3c54cd399361e2262bcc570ef1334662b87769907320c3a64ccf99061d2a640cc810e753336640873899972cf43924cc98d4a) (ReplayFast.packedGroup 6 0x3bf26c0c9431df93bfe4a08efe9aa324fc77f4f01927a3c026bfc93b1e013c6e49c8f1a9e3b24dc78d4d7d9afa3c7278cc9331e39335666a8f189afb24d466accd5122d3c2648d8cd599aa23fa783ccd51205321e46c8c869d33236c6434cfb91ae33ea776c8d519f533e64698cf89dd7234467c4cf7919e33da67ac8cd19ed36366c68cf49e47232467a4cd599aa3c8a6c6c8cb19ab33544574d919166335666a88989d2b227466accd511053b9e4438cd599aa21c2749ccd510e933c64298cf09dcb21446784cef909e33ba676c84d19dd39be7378cec99d721246764cd599aa33aa737ccd5109533a64148ce89dbb209c6744ce7904a339a672c82319cd39c67388ce499c7207c6724cd599aa338a738c82119ab33544024c8f99aa2022644cc89191d337666e8c8e99ab1fd466a87e09c9733543f24c839906392a792cf251c95341e59c8d06999f1c846674edb8e46333a63ecc7d1db531fe63f8e7098fb31f476e4c7f98fe39ba774cee91dc93a5e74b8e929dd33ba47734e979d2e3a52774cee91b213a5e74b8d8c9dd32b2c7744e9795923a5a777ceef1dd53bc67788eec9d373a6c74c4f0b9e163c1a786cf0d1e113bbe7778d7c9de33bc46bf4e9b9d363542785cf0b1b013c367868d829ddf3bbc5444ef19de22a1a74dce9b15093c2e7858a829e1b3c345404eef9dde364a778cef11b293a6e74d8d8e9e173c2c6cb4f0d9e1a3662777ca5f1ddd3bc652e8ef09d37296c74d4f0b94b23c2a786cf0d148a295a67eca1b19f931ce4c88c729def3bdc7704ef99df23bca77dcefb1de93c5678a8f109e2f3c5c74e4f0f9e1e25647894f1992623c62643cc871dc533ee67d8f0299f333e47824cf799ee3c7a67accf51e413c8e79188c719e533ae4238cea99c720746714c85990a336a66accd519b132166428b5499ab335466b4c85990a316266accd50f36334c3af8cd0999f333c66587369f4b08bc765cecb0d3d3e8e6e486a89bd32cdc59c8d069cff39fc3494df3882e37ca707c4171c1d32ee65d8690994f03046534d4d98d635326e5cdcb0d5137360258dcc9af331946bc4d539aa61a4a742ce850d4d37b66f68de89bb337643534da59b4a1a6262acc5500713e860c186969f3f05f434b4f9d98c6032a7cdc1550d293e6626a86969f2f144434c4f9598ba11e27c9c4710d253e4623786929f1f145434c4f8d8a1e1a6262dcc5b08053e2e26686969f13133c34b4f87823a1a4a7c2c1e70d3d3e0e18f86a69f0319dc3554f7f8cea1aaa7bec3f70d213dee016868c9ef300ac3464f77895e1a527bac4d30d2d3dce25b86949ee312d434a4f6f89621a527b6c3f50d2132fe6958cbe9ed7152c3504f6998d216927b3c5450d413d9663786089ec731841d44f6198ce087a7afc3630d553d760bd86969eb715243504f598a9a1a82664cd2b19913d5e09086929eab048c3494f5382361a4a7a8c1bf0d313d3e19386a69e9b0c943534f4b83721a627a4c1bd0d313d1e1aa86a89e8b11cc3494f4387e61a427a0c3f90d213cfe05086909e7b0f043474f3b81461a4279ccc6504213cde04f86909e6b0f143474f33805e1a32798c0290d19346607a8d189a43150c3504def9bde348434b4f2f8d063ad431a4f2d98ca15ca795c6230c4a1aba73bc6a705f63b32695cd2b1ced3ca663682c29e4f11ec6f04c8399061d8a792cc830ec13c8e47688ee9e4323b44784f1f91da23ca78ec94712953c6e4a3894c9e33251c4a44f1792de25ca78ac96f12e93c4e4b789709d3b3a744c14f119d3a2612787ce9d13013a6e74d8a689e1b3a6c5324f0b9d36299a74cce9915413c2674c8a9c9e0f3a6454f4e979d2e2b4274ace9515bd3a4e7498ae69cdf39bc5874e719ce22c5a748ce91164d3c1647688f49e0723b447b4f01928e253a77fc94712a13bf64a389529df725bc4bb4ef992de25e277bc96f12f53bd674e89869de73a744c44ef19d3629aa777ce9b14d93bb674c8aa29dd73a645524ee99d2e2b4a773ce9515c13b967498ae89dc723b447c4ee19d3a262a76fce911651325664a887a9dbb39bc5884edb9ce22c62649cc9311293b66231845b18a534ae17e8d2b0d4d3b5e17182e918a12e765ce827d18993b5623586929da71a4c02a82dd02353b4670f817e9d9f10bc215868d0d26012c6914ecd86461a9a765c5950d1d3b261bf83770d5d3b1e32286aa9d8b325c02583f49d87047c3494ec197de314a75fc47f09353af6217842b08661a34349804b02393aee752868c9d7311f424d4eb788fa125275ac5ef1b693ace355832f0d2d37a66f4835d0cfd3ac61ad86ab1d3e3942757cbdd17be35ba756c69509120eac2594eab88f6126a754c3cd07aa313a753c0cf023a2dec0164ea58d4201446e34ea3886210946da4ea1992e0e441cd8dc70d193a7e0cb85010d29338634680290d7600b2648c46b0d253336349845708e1320609d814a98af02246264c9b9a6612d2647c7f30ff1324e6498c95992a323c6448cdb16aa31646428c9b18ae320c3b0875d0eb60e0c3474c8f991e32343f987f8991f323c42b8ce910aa32644134c839906320466587230e42333439986bd0e69323e6478c9119be200c4008ce110321b6440d4e9d9d3a1a5c74f869912fe063c4be4e9d9d3a1aac4bf84fb12f93a7e4bf8e1112f93a764bf8e0d12f93a6e5308c6514c5))) (q (ReplayFast.packedGroup 6 0x37ca76acfa71a22401c7fe9001082a10343488253082e0a645c88c971b9a1a348018ed49ff3088c7fc50078be21a9a7fec415082e103434882531f4e0d1c283850309be1a4c16f84d70d2e0cbc35585f11be71a9c2f9869f045a391c6fe85f50bde3d3c7428db51a56344a801c40d0d22094c20b822d0d3e0dec7d48e0f1e7e2ea45af8d169f4f3e9c800840d0d22094c8018db31abd400e20a8fa7081a1a44129841709be135c6af86930d2e0bb4199833520061a346f98ffd1f92009c01080cf0446314414f8b950be61a7c1628d5aa007400c2f9869ea007135c34b832f0d561054206869104a63e9c6af8dc92002105c17884951c8e37740ff90030d4130d6355860b0c1e314c6da8c351c9140161808dd4a0070de422a85ed0bde2fc47f98fdb8c16314a6c6caa71fda2aa26d8caf51b622bca7d4cc9700aa012c729851b0d413e9e2f886a69fdb170c7f64e6f95ea189c5794c839dce320c6728ced10ee39bc677889f1e2233d47d38ee510f222344528c951926224c4538c87117a3bb47d48f0711723bac487890b1b1a2494490891d1b1e3bfc7808f1b1de636546c98f171f5e3b846cc8c75138627044df89db13ae274c4fa89f113da3c7c5088a0d1fb5382e723869e9fa7313468b826f053d3ff6349840d1ffa1a42800c415081a1a441298417085e10ac21284310d1a1a4c72e804b1be62ea4034806f20022e4461e86ab1fa60b7c6ee8ff29fa7103420b84150d22094c2158693200210bc3468df300d239745d4806f187a1aac7e48d17053e09bc21884251bde3b3c75e8fd30d2e13ac70550018be21a9a7ffc29f06b23d3a7fece5d009605dc7c34ffb8102387c68b8ff9853e2e5c7a74ff7853e1bb414e4ff58aa61a8265dc1cb1ae13976206869104a6105c72e8cba9fe71a146da86349c171a146da8e0a991b32340d24b6996d22d8c7cd4ff188ba314a7f7c1c918993fb62e08c4e9fd72e8c6264fe984e609e43564fe793fe14e44fe4fdd93ba27647d98fdc9fcb34647aa4fe39c4a0a7a7f0ce1f1f413f3668c8fcc9fbf325c79f4fdd93ea27c45078a0b1fb73c147dbcf03149e29347db8cd7158233ca7ecc4e509de3aca7ebcc9708d23e1a7eac6ab09d61a5a7e9c10102ee3cfa7e8c4691ea53f3e27984e71d653f3623d8f749eb734847ad8c05183a313a7e5c32f0d5636d47244fc980d201bc6264fc786063b3261ece251a2e0a7a7b5cf6b187a3482642c2310b221a9a7dcc38f0d5d33f667e8a469d2727a45044e9593d2280a639c9bb139d335666a89d498ef26ec4ea4f0f9e1e31da6c1cd8318e536467878c729e37246478d4f1992323c62791cf23120136366c689069e13226c4584f11913622da771c873110933be439888a9ce339c46774ce399c633ba675ce7119d53c866718cea9e173c2c7908ee31d3b3a747888ef59dea335666a8d979b2e360e6c18d7d9afa3c24783cf071b1b36346c88e951dcf3b9c7498e6f9ce239ba65dc40d197539c66478e709907320c7dc4f259e4a321266ecf2519b932267928c889f8b3c947dc4f0b9e4a3c2a790cf251e413b8e7928ee29d3b3c9474e4f119e4a3c4277acf251de933567928cd49b2f3c946cb4d839e4a360a6becf251af93c267928f089e0f3c947834d8d9e4a36326c8cf251b213a567928e949dcf3c947734e939e4a3a4a737cf251cdd39c67928e709c973c947254c8f9e4a323a7e1c62d0a593f06316836e9f7f0bac0994fbd85d603f27ddc30f061932361a0833e991332246464fb99912202a66eccdd1f71392e7258806990b32144034fb9990a2032647cc85191d3b7e76f8b2e99b333645974c7d95f231f266dcafb19b5334e57c8cda9dd33ba45784cf399e62bc2777ceef19a53c367868cd29f6f3bbc55b4fb59e1a2ada62fca1518bd3c7e50a8f1e9f67284c78f4fb193c227e27d7c9df13f13eb64f089fa98e331c44e34ef798e22712779cef313893bf677e8ef69b03360477b4d8f9dfa363a7d5cd811b1d3ea648989289dbb24444944ce9922224aa643c8c1190d3a664608e989927324c4544cdf99be33a2646cc8d1db93e9e66f8edc9c97392c3fb4c85990a1fda665cb311669333e3998cce99a31cd46674edb8e663b6a789c7351db53a5e74b8aee9de33bc47894cd39de22ae266bcef115653a6e74d8cd698b33a6c5574f139d362ad2785cf0b1e25335e7858ab096ab3c2c5554c85990a1f8a644cc851911392e6428e4a9dbf2c8476f4cd9963e3b7a748cb1d1d2131f65818c7c99b72c0463e4c7f95fe31fa774cac71dd133ce5628ee89e273c4c5564eef94aa3bba786ca531ddd3c4e7898f0c9e433c4c5244c5f945e317a78fca2d18bd34165158d049e0b28a46824d03944e340a781ca251a0534065118d0099ff28846804ee39dc633fa67eca1d19fd3c4e7898cfc9dc73c4c50f4e9d9d3a2812789ce9d14013c4678889ea9d3b3c444f34ef59dea2742788cef51399335666a89bc9deb33544dc4c71934a31c2779c9a318e131ee4d08c7a9dc3267c63d4c79933a31e26ccc99b18f131de4cc8c7698eb265c63b4d979b2e31d2639c99318e9335666a8c729b2f33544ca4ef792da3bda6c7c96b1ded3be64b48ef89b2b259c77c4efb92ca3bea6c9c9631df53c564b08f149e2f257c78a4d839b063c5a787c95b1e2d335666a8f0e9b0733544ae4efd928a) (q (ReplayFast.packedGroup 6 0x43f634a847b1ee543ee5b4887e9f531a3c2078f3c9feb0b747fa50e79bba1a3c8738d3d082a103428486910d52094c8008b911c32325c6888fa91d0139ee1d68e7a9f531a441c08fa9172143e66958e22a1ef11147ce4fa980961a342178fa8a1d743ac6f250f5876a1a52879c6a704460be46ea50f18d0a1aaa877c24f05ba4302876c3cd07aa381a875c24d1c3d39ee1dc8e7b201943a627284eb0d2a0bec3554e6585aa3992873c68f070214c479e4ee59e86437c6fb4bcd96ee2f32643c2f51af1320e1a986a8a0e31aa47ec8d58a173098c14f50c79bba155414c50c9a192431c85c4fb7a18e43247db4fdda18e43247ee5011a18e432480850c5a18a432483890c719053c2e86490c520e23c2a778d0c91de13a6e8648e9a96ab43245aa4e9da0e2431474e4ef5a18a41c477a4d97a18a41c46cb4d7da18a41c46be4f07a18a41c47834ee7a18a41c47734c939926321a74ccc931d313c968388f2499bb41c466e4e4ba0e2392a647d071191d39c68388e7099df43146774ceba0e233aa644cc891dc93f168388fc49e1b43247864cd5a18a41c466a4eefa1923bba774d0c71dd13b8e8628ee299e7431c6794e97a18e3a5a7dad0c91f69335e8648cd698b3432462c4d83a0e243146c150e5a18a21da871d0c510f1325664a8892a1c3325444850df97ba307c627500388f6366a697ce0d0d5613bc27586951a5e1a5a5e4cbc9200532be34a8301177e32ba86ecdc91bde356286dc24b189935063488ea91ef9430686086a8991b2dcc5d18c8d03452f365e68d40a1b310ac69150d78d223d043878f42a1ab1a3c1bc8f3c9b0b38e462786491b09434e0e6851d0d3d43464ff853d13f92d5e1958c50997b3de465e8b570d59433e34783790781433628c8f2c99bf1a443548497092211ec7e886971e860cbc6b58e18991733fc6808e95a1963a5264ccdef1c312dd65ba8c5099e332246788ee519323392649cc95112e324a644d0711912206c40c8c8b19bd432e50b90771431432653e8fa514fd431e57690a715d5325664a90c590da10cc43750718d1e1d741c1875a99bf3f1466f502fa05e41c434f4c0b9816394a861c3811e7943061788d5ea0f740b483d8696a17f13ac28b50bd8dde3d3285dc6a91bde097470c50b99de23ba45608ac31576414462c50b78fba40343ef50b58d5237bc7a350b39a66353a858c9b5039a26da768ced10d2d42be354825d1abd42b670f8f9ea1573c2479150a98d52094c6af50a79a221aa2852c1ff04a20a625f1c80307ba20025f0cbe117c635ba74fce0d1d3d428e76c8f5ca143135c34b4e0984ba382284fc485092d42761c88437192140fe81f8694a137302460a8ea89daf3b5c68d509996363362753c68d1d4e1a4a84bc4c9092540161629004a12b0b1417b8dd4a06f1a5c09e9036a12719547b850919cd23422847c0ef1cd942364e586eb1391422e4da81cf136d42260ca8f48a10f061c7a45085884a126a841c80301162002840c80307ae200281acf17116a40d478e507f920a247283ec88120b221fa81ad035123941ee4568d191155354e7c38d5301ce314283ccaa7155209f413d8c4ca0ef27fc37889fca0eb30c479750738d1a01447a94edb9db60dac6675071936a147c4db506f9f0a1ba46ad506d893611f4835c5ed0bde314a650c881194221fa834c9cb03b62722833c70508a941965da8bcd18a1418e22a85ef1a65418670f8f5c98b716f462d505f88561a4a82ec431084a314a82dcc631dad41561ec9054a0b332846378b68a0af24744df8f1d1e2e31d27dbcc7713e628447828c7313de28347db50559c0a0f3c829cc67189d414655385bf1551413e7028dce9d3f3a7c35550478896411a826cd191f0d412e5ef8c15189d34ee6128d3aa0932a9c554826704de3132823c44918a52d465a886aca08b2e6c702504395ea3b5c579504193e2364c4eb8d99138140fe0c38696a07b0e4c7a0503b87b20f3c62750398d2e04dc81bc0e71cd940d667a8904a067334c66c50318d420e34690502f936a071c4db502d915a03c44554e5f887e397a701ccb11c061a5a815c46708ca314a684cd090d3d40a634883911e85409e1c18f3ca04b38343555023915a3b6445550218d2216ac6128f40a03f1a4426c8ea91bed407647d8e7911f940465278a0d1e0629348088eef19e62b0466b8aa70b8e2aa280dc9ff13fa397429a86aea0332bd46d18af29d6713a427a8eb2a02f09c40fe82a0a02b1a5c073813d1f4139a60e98e689ffb1a4c0768ffca027290c6ee8a40a02329445268eef19e62b0466b8ef1154e2aa452585c519fe1abc72e8a069a7316e469c500f9e6a403603b80731899402e6e48d5e96d335546fc4e899d122da46264df3803e008c6de5003977631426e2c6a100a237127f8cf93199a3fc2804c803010e200272ec9ff0a7e27f276ac9cb03be27226e2cdc50d4134ee5ee8d3a991b323466050078d2201540ff8b909ffb01247c34fa78bea113c7a78d2b1ee13f4664b8fd0a0031054206869104a6105c8008fa7068e3ff480385f11daa1a3472e8dcd1752383c7e485f51ff13b562f88ed51f4e34448038ffd068e40048048c9703e21a846ce90031be540262f88fa71a22401c1a3840d0d22094c20b8e0f1e7e2d7c5d48d171be71054206869104a6105c2fa8fff1d0a1aac34a86851fb2) (ReplayFast.packedGroup 6 0x364c6cc89c113ba27d478f869f18ca3b545e082ff13ae356c88f89f1003a3c945088cd119ce3c1473890e51112227c45a8cf5120a247478e8f1718ea26fc4e989ed202245a427e8d1299c7285c8af8957122a407473090e1114e22f466e8cf121c6223445188b919f624344928d511b2a3a6476e8fab1dc231c44db89c31f621a8431886331a420e6c4628eeb121224846bf8d931b3227044ee89f51e3e3d6424a849108fa0f9c1f7906b10062064637853d1e4a33946718c5113fa439476a8a0f1112275c782889f13e245a445a8cf513da241482b89d2a2db0d1c736516b835239b272ac69f053634245ca8b7103a6077472a8c4ca2d339bc50b86a11eb23ad484c901108a241ac27e8c4b1f292dbe34c868f07021a7c116838306f210cc0b1915b0d8a033c06b81610d2a457c34b8c65181e14842928495195a120423e8e13212a1aac6da8b6f1e66389a5b7c69f045a0b5462882c51b7a34442ac8b6e9e671a7c34b81a71f4239b42fa8ba90666356c62881d7189a2d9c5af8f3296df4254355869f045a1a5c16a8c510c6a0b143408dbd1ab607f41028bc103ba075c7a783471eba39b45b781890d5a02440468c4c9c271a7c116869901fe03b407180ef18a20b146de8d5b040a39a405b818b1cf9426657e863519a61a0484c50958d2e06341978e6c97cb2f946078c07092a39ac7bbc4a308a92f965f2845522ce30247358f3d09460fa424d5167892a124425183e91bc52f9634786a10b66115421d84431fb634842ab8be5092a128c6f184050bde459a5f2c6a108aa10ec2218fdb1a42155c604863b1cd63cf45f291678d42115421d844322cd456e346839322b52e7660384330d421a3c5ce868d17a70de45e94b9d8d1e162c34f86a91f4a302460386a10b6610cc06980d7019e125424884dd0d2e39e45ce803d077a0dfc1bb8f77212a1a527bbc6970d32061c7a880ff1cda0ccc8028c50a12b1a7c350847d08a217d42f68dd720d63f6c6958c6f18a242541808bc10d563ddc7c284ff09fa15647098f58973b302421980d3092a124426e86971cf2033c06b868f1f4a301c34c86a90d4216cc22a8bf11b86378c060840b080a0fa47a481870d2a17b42f79167a2023f6c7b34dc38866115434b86991b86128c34a81871ea2375c34b843301fe06b422a8e6d09460ccc34a830118a1370e34c8f49030e1a542518454a27f3c0c89f4bd38d1a0e4c72950ff804e356a8b1d1630b0e1a3a8b1d14f0d4210cc8b1868d0726148c72983790d1d458e2fa80d30d52458c34f822d0be210cc5f490ff0d2d2fa626e915f1b663a1434a50ff8d4210cc35491630be2034c87f8be90d062f4a87fc69f045a16cc6958f4f1b923cb424a852521fd2fa634f86990b66458c2f88fa9007a033c06b822d0d5606341978be91b923cb46e185251e920a5c6de4be99e9e3d1c17b82d518a12f4e35086a90d3216cc8b185f10d3e1a3c2078f351f520dfc5e980cf01ae08b42aa8c650bb22fa48b3863d181e3e0c7a78b9d22d23444690838d1e5618d28b4cd5f1e8e0a4c1998d09178231428b3c4330d3216cc8b1869f01a63ea401e822d1e5a12542928dbd052e459c0b08dc30d2a11f48ae51678d323d246d28e9f030e1aac689915ca1ff1a3c20790fea2cb314416a83331e8d43fe34f822d0d323ea479a803d094e36f434a829721fd458e2f886a6a2c32ee46284b9d8d5610cc0a381610d2a435434680d7019e457c34b818d065e3d1c64182d5020e314470d82f7173a34528afc4dd1d55370e34b86ab065e06342d98dc30866051c24a868f1cf232cc2c3840f1cda3cb486a8f3d020e03bc292868d07063d1c06b831906260c6c6288d1b177a356a698c6971b56125473c847d1a6239b26e1cbfb17fa370c8664fdb8c1e3f6a8aec5551e5e182c835515b8a4639128a4c9ed13de45244f2515989d638328abd11f218932fe3478e072185452e0ce914a9d1b422c74686a09f773eec65f5155881a3d0a8a9c691081e3d0a7cbc699082a1a642728f96a2a33164561514f8d1e0e047d4505ba0b6368a706c6ab1c1a34528a6c22d0d3d452e17d8d1aa293278c8468c72a28f389468a514584e21ab28a1c6951c723dba8a0d03918a144fe526910ca27b020c62b5041a082282a89dd0c519a544e6682910d149a2fbe7818d032196281a5f5cbeb17de3e4a89bcb951a1144d664886e108e944ce6998e391eed318613782671fda318462651318d121432897c691081a40a25dfc25504a6093c34886a107263daa5b1cb6318992f4e347840f1e6a2f4c79e4bc397862efc68d512d8d52091c6c5512b8d2237046f2825b1c3d44a66378c50a24f1a3403f8b6700f21ab401d8cb6a24b3ecc5078f05149e282c7818a4d1dde281c67f8a4b1de23ba45618d7b18b1448e7e28cdd1aca42da890ccd1001e3c4a864ca4d14963bbc864511f900620048408e050d2d42ae78b8f1512ae3c6481790aa9acb200c6b28800a23b31fc88dcabd22333a5c57b51178d1a334400b8f12a22b33b4872511392ae132c4aa51119112227a817c8ad08be22aa886ca4f1dde335c886508ba11640bc346510f80d63132886cac119e5411e440904710fd407647d88fd203a121c34b510b88be03e434b510989061262883c6951ee61c547b7510585ba357a881cabd1d2d440621f84411c2634ca87fc161210d)))) (q (q (ReplayFast.packedGroup 6 0x19647c14d739b763d0c0478d72a10f421c34c518989be145a81ac69712aa40bc81a5187892e1c4424a4d85832a361434a5185866a38628c1c697212a0cbc0818e18a3030b541998e189d8f061c0c68ec70d2945fe34b90551eb943366a590cca2fb03ac628517b865a090470c517998923e627bcc5b31d512dee3468b7b196f32dc35f8f78987f324461f8f44a2ef0bc42f886a6a2eb429c70c51739ad6094c8aa4b63974a2e645b1517183fe0a628b7c10b1eb932e6135829e9bb71a548078dda970b37742aa85531c152e465c88b85053d34be0d78d2f1971415e354832d048235628b5c1af204b342c7c787172049455e69e81b11f1d40ce3558ccb1cde40ca72ac22d0d3e0e043474fb9871a3ee2799c0b9054543be87786a89eff1aac6a4871f1efd2e766d986a89ad735ac5ce86909fd72e5c7f55011876e1a52738cd4b1e852f2664b8bc89b3b1a4c1cd8d9c97eb2fd43574bc99ad6026c7a151039a3a3d5274dcd6b1a52094c7a14c7da14e184c67886a0a2773e845e88dce9ddf279484689e2a1cb17cc34f4ced96d235b2688d0a7215d31c663886a899e333c43544c7185ba33c61278d5ea0271aa486e86f32169384e74f8f489f8f1a9c1118fc699c71a640b18f4a96df14a43464d318be23e8c3538d3116de17cc8a64b6f8bea3e0a887c071221d34f669e868e9a63058c34c8d310d1d3f5619683351fa934c6354840d0d22094c8008d58a2b705748444dc3a0aa061c7d04be985ba1a82871c2531ab1336e3488d6b1a813fee7fd86a69d870a3c761512796be449a74bce9719b5325664a88a6a1c343844534c899912438a5cec2610d5134f620b8d3d0d3132361af8c8c9aa7354c3494e89974a3a227f8cff10d253fe67fc86a6a297452c3555155a2aa1a42898d1310d31427684e86929faf10cc7eb4fd188663f425e9cbd30d19458e8b185f10d4d2f9673c8e6ca2c717cc34f822d0bea458a6e4c3031899394e1208e1917460a7a8b1c6a922c6394c6e486a108662f945ce8523180e1a3406b80cf17d2125434b8e791b8639aa5ced1631b921a842d98bfb17fa3cb45ce8e070d1d2e7635085b322c637245ce8f2c97cb1a84219870517ca456c3474dc98c7a18dc7c14be581ae033c5f24e5388661a8406a80d3019a1a341c985231ca60df45f2cbe518a23724069868d06f21a3a6e4c69f045a1aa416a8c6f0d3210cc5f48697066603bc7a38dc91a6241aa5f4cbe909ba18dc2484be58d3e08b434791630d521a842d98383173a17c47c18dd51b922f0479685251ab5458e35486990d4216cc2198a1702c6058444b8695125a1a3c3f991631cc2457c7318abb0d2e255c816915b01ae033c5f2838106f20e0c34f822d16de338c08380ff021203b407180ef1c262314628801d058a334480986370b163cb2809d01313ca263c48a901d21c2229c45e8cdd19e2438c44688a3117233ec48689251aa2365477089b713861a7c76a89db13ea3bac48489211afe364c6cc89c113ae27c45088f05149e3a6476e8fab18e23ec478f8c8f19ce2cac6838699163634446e48f2d077e211467690e51112227c45a8cf5120a247478e8f1718ea26fc4e989ed141a3c0c5268eef2276386412988191e423b8c7848f231e3236446398e9319fe292c7788ac119e63b0c73e8ca902d21aac66588011cde336474e8c7d19fa2bdc74d91029d871a7c05b80bf0522424289dc69f1daa404c4f28d07131e1a64197816b02ee1aac6658e7d100239bc66c80b7017202fc73488191f0a0a2457e8aa7227534467a38d5f1e9e05ac5e08e7d05223e12671c6a10d521a640b191630866058434a868f22b6035c06786c517ca2dbc4db83810d3e404c116838306f2457c34b902d12ae2aec5958e631cc21fcc44b891518ca263c50b8ce31cf2126c24a84e30c7a18dc58d8d111d863d1c0d98333108631441628bc91e9d344658d868f07021a7c1bb838306fe0de4350843322b6033c06b86951cc61fcc68382d51a22314457e82c51e9e2f0417b8bbb1f0a1aac6658af30ab233647388cd29793231434f9013045a27948168b2b1a0e263c8058f471c56372c199832f02ea2f2440c8afd18a2332c4008af31daa2f0417f8cd91f0a31346698281222e2a9c8624ce38d421aa434c816322c610cc0b086950d1e456c06b80cf0d8a2f945b789b707021a7c809822d13ca0ddc1c1837f06f2457c34b902d12ae2aec5958e631cc21fcc44b89151a0e16cc632898f142e42543558ccb1cde17c458d8cd90bea17b42f7845119c6404416f86131fb623147618afd08fa06cc0d38f331caa334c24a88431cda00740f1863d20160ccc66889c91e9e372c1408c5110322a9c17f9156a023058c0b0869522be4254355869f045a1a3c35090110ab2342472a916b1c4e138c1cd847522d341b46258f66a2d70b546288bc11e9e0d341a3916b218d395634f822d0d2e06cc096812f034e391c7d08e6d04820ccc72a8c50a0231a84690838d0c6a459634a8db51e5611f41d7910699c717d473789e50d3e033c06b84330d2a457c34b902d12ae2cac49689150d4216cc38f86310c664264671863d1e9e4594738cd2b142e2794496901d0d2a398487088a7117a337467890e3111a228c45c8cfb121a24946a88d951d323b747d58ee118e226dc4e18fb10d4216cc690839b118a3bac48489211afe) (q (ReplayFast.packedGroup 6 0x1a7c217868d1a9a10c421584250fe6398c66e8e61125a225c59589e51a0e2a9c7ad81ff03fa081457e8a172066448405c881921b144868cc85f30d3e07fc50b86a1154e279448a901d118a225c73090e120f622f4776890d124a324c76e8d511dfa42c44c78ef31d4e255c6ca8ee113863ec455d86a910863fdc6448253111a20644518ce51172445477588891212227c49088b51afe33d46c989051b3224744e08f1d1e2e31d44df8fdd21a241aa86cd19912ae1a5c218907b085e1a34858842b118a10cc48a8d3d036602dc42290d91c4e347c023817701c63b5440086ad224243127adc42f0d1a10ac219869f045a0a6c15081b321b2389c68f804701c60b147615091836602fc05b90d91c4e347c02380e3058a4242864d0c90d413a9e23d8ea6a24f3f4c2f886a702c21a5435485f30d3e0cbc196832b0d2e11ec8938ea789ba125a893c433085e1a346a6842b02c21a54347822d0d223b3c05c8dcb04a6012c096812f062637048938fc91fee0a8c2eb85d31e7a3cd401e83b71ec2075c0f18ea718a13f4e2f886a702c21a543548fd3065e1a5c23d84949fa746642f9869f1fa61a3485885f10d4e225c0b086951cc243843f9868f1cc63374496822d0d522c6c59589e5203a245468386ab0d0a263c7ad8d3d036602e405f80b7108a1a4440c8c89195a339444688c51c4e457c88a88a319262f4434b8957111222fc76e902d01da039c0bb80e31f56227c77688b91c82200477991af116a24347d78f25121233d44928f21124224146a88ee31afe24746ca8f091b263c747708f231b323c5c4e18f19138231d44ed8d9113ae26fc4fa8c7318ee27c44f68a11141a3a4c62f8d051a0629348de8aa715520a241418fe91abe0bb418c8c5103ba34228ded1990d561a0c55d910d15fa40ca7add1990d5217cc34f85f10d4e1aac3418abb0d0a263c7e9868d2162225c0b086951cc243843f9868f1cc633744968b1b1656279480e89151a0e210c644888d114622fc74c8edd1eb6093c1a4825304961a8450b8691103232b467288c5092a457c88a8eed08fa1a5c4ab8889121a40b419991bd1f56227c49288b9034e04b40978ef3235e22d46a88afd121233d46ca9033124224147708d7f123a270c6c98f1d1f62366478b89c118ea26fc7f58aa71fba43448354feb8d2e40b44ab8481118a1a84355869f0d1a42c473088970d4e08b44f282810bea3fac01e9063219343448644feb8d2e1a7c7a78dbd1a123fac0e58b871782314468e80cf002a3e847c38f9d16a62dc45a84f5b8d5217cc34f85f10d4e1aac341822d1ca6210c55d8685131e3f4c34690b10fe6058434a868f1cc63374730892d112e2c6c5958def13ca341c6af8ff71a860a647528db306322bf46ee81ff092a40cc50b871308fa11fc34b8957205a3d6c22a803d20d643446f881a72082231487f90c90c622f5c40c50c9a332285c48a901d21c2322444688a3117e22e467d890d124a35446ca8ee113863bac48489211afe364c6cc89c113ba27d45078f051d323b747d58ef31f623ecc66e8ce5222a222444f88b519ea241448e8f1d1e2e31d44df89d91fba432455490491b2209bc88b8f19223e3c1a5ebc69f00960fc41f78d21039a356c5ca8e1f17b73f248e250ff8d22012c6e08f3f1f9205dc5ca90ff1f0d41068cc89e50d3e42c480e891521c2210c644888d114622fc74c8edd12ae3eac7798697205a22e467d890d124a35446ca8ee113863ec47d98cad022a0414348881b1b8238fc672806920d2445482489db111227d444f8a0f235e3c14484910d124229346bf90411e0537c673e91bd02da32b46f88f3e9eb707fc6ee86ab0886129424f84a31fb63dfc2e18fed0b8a171c2288f771bc6301e6028c071eb63d645ed8bd71cbd3f4e2f886a702c21a5434785f30d3e08b43548def06f2343c22a84950876110c389847f094a127c2518f770d2e378c2e9832f066a34f43558f7f18223f4c348916707d6308460390630c6218cc7ad8bbf22e130867f68c4f1fee0a6c610824f1bba38b47ed86a09fa7304469e822d1b96094c85283ed05de3fdc14c8fd30d423fb46ee80811fb6148c79f8c971eb5449e135827104ea10cc2178ebd0d1a04047e48cbd238a07248938e24a39722e445d88ad113e119c65088889eef3ddc73551c98d3e07141628e691a12356c0fd803b0d59471e05c8e7ca38b094c053513f9e0a282c89f50c98d42285c86890c8a387434462951c19d3e139473e51bf9a7a378a75cc4251d7146f6713816b1cf946ee34b847b1d5213746b751b988fa441a8d0d1a11bd146de29b8e38a36b334400c8f12a3670f8434b51b185f23d3a8d7ceeb19f246b6461902d116942364ee89f513ee278c84689d6a35724846bf51a99a563d3a866ce07219a313a88dccd718b22b0488d51a7810a389462691a585f234528a3c313228d468e88c8de918fe46867488b2ca33f129424f8f7ea20b4414354519d85ba42ba8a7c68f0b1a453a8b9c4df1a5245ca8cdc3ab1c0d3b5e76b86aaa193466463b8a4f13e645245058a071e0633fc86451999486377452051978d3243a47c750e38d52136c27186970d220cbc87151959a5619146ea519389c238828c8c39317d21a4a7f2c691016601ec79f4f798d223d0c7bc8dba9d8b3b147f2518f93a63c0c4f98a0aa31b0cbc7a3518b8bea) (ReplayFast.packedGroup 6 0x481e4018f24a40b03dc62852039e42480a8f5c697033a47aa5b2cb65196d42e612190b8a22b44546c852039b2248067719115a22a3c628ffcf3119ca339c40d91fda1023c92781cf03235d47ee7908ee2a27b1a8402682511b8d414e1f09053227940d66c8903497cb2f9434b51f988aa2fc483551a58d560cbc8d251f78d321a2c68550bf882a42fa8facefb1b3139ee3ee8e7b0fbd47ce71282a0a3e322b407588aaa3df39ec6f051eb8d2e47ac76850bf8d0e42fa8f6c303044a37528f5c13f189947a65968de8a1231a7c11290911ba9479e7d2858f1ba947967cf8b791b9d31d663a904113b2477a856c2f705f2347485651d5a3aa3e4a67ad0ff19ea33dc461902d1e11475e34b8e1f23ad478e12990b0a3c331347128221054133463468f1319a2003c00986aca3bf31dc4f9914923bb28448ee51b5a36a1a328eecc5f2271476e38b8f8ea3b30bbc8d351d79da22de47cf51b390023ef48d99052a23b2b0488e51d58e163d12635cc6b18a1474e0af8694a1fb33fc6f84c399d0630e487e51d19b2636666cc8fe8a39f22b481588aa9f7b200c89e8800a28b09d48a24fb79f6e31dc77789f31f79473667a90fea2e3364c78b91679b3231d47f491669f9b1a5c2728fcc977f3c947905109884a4422610c7dd07721f7a79bcc75208137966f286db1e6d459e820910c9e0f245466e8ce51e6232244518b511112227c45d8cfb1fd6249474c8d511dfa3bcc34b8957201240b46ca8f251dc23c848de8ee31f6241fa5ebd1b310013b767888cf521fe247478e8efb1b323fa4886904118ea449678b8f1512aa3c6481691159e123c8a65bccb70d193fc6349842b0bde17b47f8503598ee27cc8a48a0b17de281c8d78cff19ae37c45608c59157a45f657e8e969ba7374c3494e8d9d1a45f283fce8d20fd407680e9034a2933a348a44f319e6244528ccd199224942ae80e90aa9f6f3a348cc8fb6a18b3cc4746919921893c2e746901d1e6246647854e9d9d1a40747988e9c9deb40747988e8d1de9365e80e8f311b2d35f680e8f311af93b9e7988ee699fb466467e4ceb9e6233aa790cf311e413bde7468ef698e73a346394f0da3323c3266ad01d1e62335263bce8d18ed3ed68cc8fb49b0740747988d829de73a347794f23a03a3c8a74cce99203a3b72674d01d1d3233a287fd01d1209410674689be9be346645254c95992a22f2644cc89111d2d4664a88be970f40744844feba03a24327f4ce8d138146f674689c2a35f466452650d9a332293a890cc89111944fe7d182f10931471657e90329bcf27c44e98fbd94223ef26a2cfa305e235127cbc69909ae3e5a6b4c22b1ad146c611291b0a17b42f476651b3900640248d9514385ee0b147a74d7185da0b1c0e582db01ae35c2663cfa3198d46a68d4914296cf1a345b38de69ad307246b451a78d5602048d350eba1d63702864c7dd1e4942465cd8d08a31f43a468e86969b5b137c6d64fdd9ab22ebc70c510da33227744ec89f7141e3c1462f910d1fba2934777918e9847308c62750e19c223e32700c6111c0131563ee86d70fbd43ee87d88809f7b27b489cd1992271322e7498c8a972340b481186929c873224798901d1d1a466444688a311723bac48489211afe337467291151112227c45a8cf5120a247478e8efb1b32270434b895720123c5c7928c751e4226fc77189d91e1227c47918a111e32317c6c88c7713da44e650691389927173c79e508b8d2e02046e74e3d84d638f262bce63216e1a5264dcc9b0d29333e6478f25199e200c400911f16ce315c348506fa0de1a7a74ccc951d32422c34b8c93205e2312845cc951d32324c81688c2992b322444b8c949d1b3a3434f908b1c861a8274cc8bd1d313d6e7128ff6a24f30c46168d3308a935360ff90e4a16335743544d238d2601446914c8999123cc64228d3d10853fbe7f78f30a2fb46644f289dd13ea1a7c80e89151f663f744df8a0f18ea3c1478b910d1e3a293448e8f03120a282c67a89f1116a275c45688ab1daa45f26a2c42b1a8941fe8cc901d122a22d467c8909124235fc6c98d9913823f744df8c751e2e3c2478e8cf720fd390e72190b10d193f4e3548def0be61a7c2f886a7045a3f4c219842f08621a346a691270d561a0c7ad86911d9e02e46e5825300963af4096812f1ca60bbc18c8ff71b823cfc5c88bd11f9205dc5b88b6316b21ab45ca8697198200ec6ad8d19068a006c7de8c5516ee03ea7adc5f10d4e058434a8ea70d2e1aa42f9869f224e1aac34186851fa610cc217868d1a9a10ac1168b1b1eb64384848868f02c21a5475389571576263c35584310d5210cc2f9869f085e1a346a6907b216210ac46284251cc2398c49687f3112e2cac4f28d071086391c127825304962bf440c9033219241aa870c9e5122a407421588c5112e058434a8e6121c210c4219869f085e1a346a6907b117a3bb4486892519263b744968d511dfa42c43558685131e3bcc4ab8d951dc2270c7d886970d1e1a0c55d84250fe6398c5958d0703fe0a241408afd0d42285c4218d432066322444688a311723bac48489211afe364c6cc89c113ba27d478f91c51032432483551c5a33210bc3468431084a279434f804b1d7a34740bb8c6d1daa471462989d700d243444f89049141e44fa7adc1610d2a1a3c75386971576263c35484330be6))) (q (q (ReplayFast.packedGroup 6 0x1254631847d17e62fc48fc8c51125e353c76483bb1daa3c743468f131cba1f7c4eb8f1721d6365c50789f11e6e2e2c65c8c77209244e48e2526f8d2e1aac0ce8d15234e389409f8dcea4db05844c6895702be245434b902d192a249444b87f32082484467788b91dd6248477f8d951dc23a646c78ef32012339444f88b5239a24747808d931b3227747d686a904a6460487d8abb0d1e2cac70c91e320020cd42f986ab238a315c34f89e50d0a3c944fa8f8d19f647ec90e8f1f09de3c2478b892f1e463cdc7218f1913b241246c889f1010231dc5089015141a3c146288cf323d73b546394b658d520bb41778fa30922125c925843308621094767868d214e0d1c0258f5524d6342c7c78685094238343558b6504c609ac24391ea96cb384434686ab0be61a7c7068d1b1c4a2f340348b651f3549ae35482531a7a383c0349236a40b493c7a74cab89be32aa885d10b2409396672c8f67039a1a7a722ce450d19430e347858d218549a60a18184a4a31a5c18092351a3a4942933ce1f1e773cec3619262a43b3c7478d892f1e46398490e5201893e3e3a823cc95124a35446ca8cef11723bac4908d7f1b2631ec74c8fab1dee36644ee8fad1e42227c45a91cd123a3c7478b8f3713b244344fb91df21a2364482392009987330c7895265a1a23b72931cf3f1bca090c7e4525fa4ba34f492f50eb809643aa930caa7155217042e18d36a4bf012c3478fa51caa088c79e840d21d542162419084a4bb3e9472a8f3ca4b7033c06b8c509edf11347b75103a2061a4a87acd2b05f63a0c87a8d36a4b3377c6318ed6a4af37c492aca0b15823c0c66b4e359c6a48da929cc9702323242928c6e31f3d493e11685f30d3d43ae875924d8486021479f50eb809643aa6e6cdcd21d73f248754e1d9c3a1a5269bcd370d29492e2178b9ca49317cc34f5159a1d24562718ce790d2d3fbe8158fee988f311c718524788f6125a859d0b320d549162728f8ea487347434952419fb23e3291fcf83176e3b3291ec6a7044637545cb829ea47717cc8a68b74a4731a3c1d58de2a46f0a6414f8ddd1c4a3fcc35552358d2e0c0418190619a3a41828d1cabd234540ae5b380a69a0f336473951c5a38a341a819d0331a0d39ce7398d069997332c68350d9941e3c12681ce931a06335c56090d922f931ae635902a99ab3bd466a89ef141a33ca919d1fb236a323a798c8b916a12e1e4448c889fd7113c7b84c9b9a56326a7f4c247065a35627ddcfbb068533ce7498cf2a37b0b5419983569a23344430986a09f2b3e54764515ba2b61a62907d12111722d444928d511b2a3b8467c89211afe364c6cc89dd13ea283c7828e991b1e3bcc7d88fb3221a37c479b8ac11e2e335c78e8f03123a282c67b89f11e12483c4eb51af87b60f7c7644bbb9a2a2eec7af50d9957a3a5462c4d77848e35da8a4d19918ef31dc8a450419f8a33744018801011242da776ceb50d553b2e34f89e520d231cc74951b1a3621a9a5bac5f50be23e0a870c18721c137a66f48454a15b42b434b4b938d2a1a9c1818b931ba9340627f84fd1d9133ce6818cf315823bc474ad0fd1d2a34025aac6a1142e406c5aa513b8d2e0c0c1808e1f22762dd47d04c85990a3b2a67dce1103563e32774cfa30bea19647a64b559e06281c7daccd721fa45468a88fb499fb33f45aa4f0d9e1a3ba27dacfb51dd133ce7868cf29be33ed46794d019a0237c25a8cb5119f5325664a8eec9dc72d447764c8999122292677cc891145448689088a29e433c846774ceb99d63b8a787cf0f2081341668290d89a07340c8d74c7b98f646f263ccc791fd133ee67d8fea9ddb3bb47f54cf999f22e1a775ceeb170d339e6738f309ff702147fd4e6d9cda1a5a6b9cd730d21426657a9098a12342443534e539ca61aa2912c687244948c62f886a6a197432c34751eda3da1a9a6d6cdad0d31450e8a186a6a2f745ec3545181a3021aa2844d0890d31409e69e9026a44f489c34751e3a3c61aa26f2cde50d2142f685e86a696cf2d7c5b3518b9f46462a809cfa3202538267048690971f35ac5c74de78d3e27948348de6a437247444f921aa45f1604916c587189d48ae5538c611551447621e8d4e9bd317bc82c4c8b8d1e489c79e85871c7143fe9108c56a41322d478888ad1dc612f4904508d93ea42344f24cf799ee43fa5f7cbef191633648d78df11bd2335c62c911d165933fe67f8c7f1d21484e6d88c532426334a782cf0521b13b8677091bca45327644e989db13ee27c48eec9ed23b93b6e76d868ca44f39ac3868de2a44b105490f5223941a446e5f78c8b223542ae6ee8dbca03b230c349901d215640245df522198ca30863ee87df18420eb4627521f89de145a90ed1fb1e11392e3f98e4aa19710241d78f34a19343248de4c5f8856124278fcf1f18be432c5074ba1a21a2e844fe521b916a473267fcc77229227cc5068a0717de33fc88dd1af1be2446a851d0a31f21486634c84151b59485e2d385ad189d48568218c63203143266ca8ee099cb3f146728f31111233bc43f8f21029a4322906d20d1e2d484e868910ca4073c9490151b3a2ba1a82736cd1d18a20ce473652019e4248025f1cbe32365483e7719069241e3c82908cce51e61483e7de8f24a23b44747484bbf977e3b8a906cf1d241722d48e6891ca11f0ccc84752099e42) (ReplayFast.packedGroup 6 0x2d7474551cb992a249474c8897084a10c434787f30d520cbc195832d1fb20d1c34b895518ae1a544978ebd1b1e33748ff90fb1aa23bcc5c388892396365444f8eeb1dc222d449091cd1afe24746c98f1d1b323c5c4ee8f371f5a4434868906aa46b2d940da868f08621094217868d24963e3c92e91030d121aa412990710d2a17d47424fb780de35a2925c04b0d52094c8008e0f190645d4037831b24d5440e0da842f0d1a012c21284310d52094c6868d0b1ac63cfc6e0900116be01bc6419175063648da655cfa322ee32aa8ead1d50d252d965b285f10d4d2d962fa86a116ca440c2f8924b09ae1a5c26f86930d52094c7db8fa305de0bc417684951cf249246ea92350d0a1aac879832f05ee418291ac6a90d1e094c92584e109be1a4c26b86971f6e0bbc9248dd505e23e8c24a8e79246a1a5423e913b068e3bb469e80b91f1a38442778ce49ddb429c1298b8521b23bb431a513b89ae1a5c35482531c3232648f18fd90d563ad472852358d520bb41778693246a40041a3913aa49308b49244fb78d521a3c6418fb71f0544ee34b830121c244ec68f51038d422d9492584df118a1a4c26b8697205a325467484e1103640247e2921112ae1aa43f9868f086612342188425085e3b3c48a90190d1a0b6c492804b24be363c8818c6d20ba43447ff8695125a398c7308d511e4a2e1c4448d9523f622e477b88a11dd622d449091cd1afe24746c98f1d18f63c5c63c8a17165617cc34f89e51daa3ebc7d989db13ea275c5078f050be22c6c6ea91a305fe3cdc87580b913193ffe18085f11ba9492e354924b0d2610ac6d9923aa49717d49254fb7a0024972925c6a90d1e48ec7d182ef05e2492c6d984970d1a10c42128ecf1f6e012c85383470d2a11ec34b925f24d6487c3558ce5186b38440c68f8ea43f1a1490f4fb78862109476785f11c2f385c34286ab05f6375411685f30d3d385e35490a704a634342f98b850d3e3fcc1168e170d552d962fa8b650be21a9a5b2c5f116c9436634b832f04a632e470f916fa2de3cfa672d1a71ba12d9658d8b650d2a339486c86a909ae1a5c35082531f6e02e40b181ab0a1614145c28bf1190645d47d183130c6a17bc24a847d1bbd2fc634a86a91bde0cbc3558bf11f46125423e8c351d6a18d25f8c6ab240a34ac72885ef1a2636d27dbcb650d2a1a3c2f989e509ae255c49684df118a1a4c34b902d192a39843f98e6319ba138440d9211170e22e477589271aa2365444490091e4a47ec45088b5239a248c6bf8d9318f6225c7848f23123e3c7478b8c7913ba27d46748fab1dee3ec457e86a904a62aec595898d1f6e1a143558e731af60cbc66c8c83029224547218cd30c5e2bd27dbc68f0be6279426b895709be23143498697205a325473087f31cc63374270881b24222e1c45c8eeb124e35446ca888920123c948fd88a1116a47344918d7f1b2631ec44b8f091e46247c78e8f1718f227744fa898d1e6e27646748fab1dee3ec478f869f249e1aa43508253165649046418fdd22ea3e8c0a482ef092a245423e8f191b223edc2778bf11f193ede57e8a1715761aac7398d7b19b23edc66985ef203149068009240a1b3339426b895716ca24b426f88c50d261a5c8168c950d2a39843f9868f1cc63374270881b24222e1c45c8eeb124e35446ca888920123c948fd88a1116a47344918d7f1b2631ec6748fab1dee2cac3548433091a10c4212842f1d9e245434682db123a012c78e91031e2e31e44ee8fad0be22c6c44b86a118da314c8688d93116a473448e8f1d1e2e31e44ee8a171e123c8c78c8f0f13b227dc86c8a170d4231b462990d11f6640642f991a395fa2aec34f89e51daa27c44e98a0b13da3c0c50390fd1de22b0478691c519a635ec66c8c59234533965b2869519ca1a4c347842b0d52094c7ff86a70d12317c9368d589fff1a3c35482531b6635648008fd924da49747c786891ffd339667285f10d4d49b68008fd90a2d33963548b650d2a094c3478ce5063a1a2464190712002145a672c6a9112e2d9434a82530d1e2c6c672924f1b66320c83890011f1e145c7ffc0b90d0a3ffc3554ce58d522d9434a8e61125a1a841298433085610c4212842f1d9e231480c868d214e0b6c0258afd1eaa33943428ff31a1a2e12672d1211dc641ec45c8eeb124e33a46a88efd0d521fcc3478e6319ba285c350825315762cac3558e731af633646698fcd19063e8c0a482ef0636125c48a847b0902248434b89571afe402468e8d951b263c946368ef718f6339c629888921a2227c45a91cd123a3c7478b8c7913ba3eb48868f37131a02e40c68cb91da13f366f7832f1f992d962fa8b650be21a9a62fcfa30292317a5b2c5f102be1b9c58d92051f4632ac34986a90fe60bbc82082ed06363e8c0af89151d3205844c688970dce285c350825315761a3c59588c516ca135c270869712ae206c8049181205a484467290fb192a33bc44f8925117222d46c78eeb239a3bcc490891d1dfe3c046ca8d931dc236644ee8fad24da429c1a3926f0d0a17cc34f89e513ea3c7c5f88f8d19f613bc81b892f18a23c7476a8f1713ae3cdc4f889d3142227b48459049227247143398e251bfa0a82845c697027e422a5f8c685205a1aa412991812012206c44b891515761a3c3f98b2b1a7a101c86386351d463ad430b86250c46)) (q (ReplayFast.packedGroup 6 0x1a2c87083491f462cac19786ab20a2225c7848f231e32364463b8a0d1a0a471492e8bc5092a39e45be837906ee0dfc346803d16aa17d464f4bc5884a10bc8ae8eba9f37440c347841523ed308e355847d08fe36d46114b9981da39027e6cd31093937968fd907e96c33e8c8bb84909b671aac17d86a905de36cc26b8697065e49ba8edd1db1a15469e82191a2a15b1aa412986ab0d2e0cbc64182ef22ee3e8c8f18ce5215a469c24b8d151f3e373c2708e2502162d846f250019f4645dc923c4d7248d2f460768f549da71aa41768d5e9a5f45dc24b5255a092379a5dfc7f30d1e3c7478d892f1e46398c5df8f089be3275c6f889f124a948860ff8e46a0831fcc3478fc5208233745eb9220a207440c2f886a6a207440c35482530d1e34bc34486850d563b4c5e8869309be32ac63e8d591f264004197925d0d2e3f3405c90a50be61a7a7e6cf8f248a465c26086951d9a057c24d4bd18d5231c416e8db323c64282769cd2f0d0a1aac354910304a61a3c219842b086210bc76986930d1a31c4877805505ba3e8c17782ed1f0e38648f18d7717a2400434b925d09ae125c7e6916b090e1a545cc83191a9a378c8068f9b16ee31442f98bc50d3e07fc6844d2f8d52440c129868f1a5e343426f84d709c21a4c34b8c7121de0b747d184951c32492473c83351bc22d9405c90070be61a7a5b2c68f20020bb417792411f1a38445be4de18bea35325bec6951bc640346f48f9b9ada0c4c7cd4d4d86f20e04346869f007a327a686cd2f0d52440c129868f1a1a36cc6ac90011a9a497414c4d2f8d52440c129868f086610ac21786931da61a3463890ef00aa0b747d182ef05da3e1c70c900124ba34bc26b84e10d2e2df489e85f30d3d34be6858d2f092e06d46f051038d42440c34984df0d52094c3478cab1abe429c74083970d1a0e6c5b2842b1ab240048ea8697065e0cd43558685243e342c6868695036a37342f88fc6a3ab1a84881869309be1aa41298cab1abe429c21591d5199a11748355103a20617c43534e0f916a47ec4505103a206135c34b902d09c2206c26f88c50d522d9450b86a11656383c92e924d1f460bbc17882ed122a44dc344850b0d0a2c6c4c686ab1ce633648f1832f15fa040c7f084951cf2399c5f290d91eba2e045ae8e1f05f2375c0b281311f7e059a7f0c6ab1af61a5c8048fc52422255c55d87f30d1e10c490a8cd31fc20bec34a892d19f53f863558d7b0d2e40247e2921112ae2aec3f9868f24de1a544968cfb912e398c7929046a26f1aa492682f11f46383c88184d716ca094c89b849519f638640818be51c2206bc7c64cfb8be22d9488184d709be2314270881b1c1e493489b868f0d42497434b86a905de33ec7d182f1092a39e417682531fc202e40d78505170a17d46eb923d17e20c0468e8e3e9fc3135c34b86a91f1a490470886950bea375c5c9918f1fc133ee4ab8697205a325467486a905e224544928d8f20123f1490887f30d1e0bbc19a8c571e4a3c8464488b91dd6248477f8d951dee0cbc7d184951cf20bb4129918115762cac0da831d19f6225c2f9898d24822c6c44f869f13ca3b8434a892f238a22d47d890fb1afe47348fd8d93123a3c246cc8f1d1e46277478b8f1913ea3cdc6c88f1f1c86276463b904913e228340408a111a0a3e8467991eb1a3944de354924d05da0bbc707925d2206135c34b82532302138426f8b650d42122c2188425085e1a345be8e1922ea040c2f991371eca1aac7518ff30bea37f45c28dd71a1206dc5e08f8d18a238442f8909123ad3d962278dd71a560bec8568e111ee144de35482ef0d2e094c18c831319f63e7c6ef8e1f1bfa44dc1504b7d885e1a34025842508661aa417682ef0d1e49741298def065e0cd41a386ab1ffa3af47518b7d1a3a03c40bb817302d631b46f28f3f20ba3f6c7e481b7016a2d747b282ff1f1a4904299853b1f9e3acc34a8ec91bc640347cd80df178a1ab41348f60a49b383c354910309ae1a5c1298b6519060cbc2f886ab0d52094c347925d19061a1491d81b524821a542fa8e849c1f1aa488184d70d2e40b480484e11036255c26f88c516ca285c1298abb0d1e1fcc5958d3d0a1240044c68e19190645d408985f31f460bbc17885f10bde383c79f924d0d3e279462b891516362d7c70f8e35209230f48348c31084a47146508495112e47e48628bf306f23c4a881d1030be21a9a881c6a916ca094c8818cab022e357a881c6a916ca094c34791031b66320c800925d247606d46858f8f0d123f6434a85f51d09440e3548b650d42094c3478431084a10bc346910324d645ac92e923b1f460bc424b8b991c32040c5f2847b0d2a2d8c34485f51c2d2d8e28b90e91bad2e6635482f11f46125c17682ef085e1a3421883471d7a2f446f086890d0a1aac7e6869505f645826f0c04b0d52094c686926d0a2e0a7c7298695231e37845cc8b6317b5463e180918ea2c337547018dfb22c149ae02586a90d42094c3478d3d081a40047078e371c32320c8ba806f1f4617c49358497062e497c70b8d9ea20710bc346804b084a10c480c8433118a1aa45b28a170d42094c55d868f165606d44c691030d121a1458d86ab1ce635ec66c8afd19a6492c8b58f8f246a052417782ed0626245483d91cb1a3638345c185f304ea098c13582711c4a1a7c7e4902b196e) (ReplayFast.packedGroup 6 0x3b346958f830d1e42a4348840d1b760f541e6924f1bc63cf46028e391c0e4944632869f0d1a0b1c8618c6f1901493e2268e1c9ac72fac34790a90d22358c0b1923aa32f1aa4355832f1d3636ba711c69509ca388a82ad055100145063549141232e057c34a868f249e0de434683810d3e39548548691081a2fac8ed8d0b1f1e49143558e111fb21a5c89886931ae240e474d91bd0d12450c6284e9b8d2e1a446b5824b19222e2c09c904f1ef9324612582410d5638948d28c4ca2631a3c8548691081a465c0af86952282491434b8f8f1fb238448ed86ab249e0de434683810d3e39545f59131228632446b8903918a23a6c8de4c91992234a46ac51318d1e42a4348840d2261465e8a0868f249e0de43468e55225e42a4348840d17d6476c68586ab0d12415c766919705f21a5c887832f0296356409c90daa2832fac0b1923a99032fac34286890d563b3417c82f7221e31346408c50a49f2fac92781632475302e92e8ecca49f42a43478691081a493c3508c0b17d636748ed8d0b1f1e1aa435586891c2217cc91d869f02be08b46b891430d2a13948318fd918de4502927c5f50d1e42a4348840d17d6493c2f88c151d0a3e3c34a86a91fb2093c6ac512f8d1e42a4348840d086644bc34980d30d1a0de460590ef0d41302e348868d072649446058dbaa25f17d4897868d01a642a434884331b3a1a8492780db01a21a3c2068beb1a9a17cc2f8869f182a476c68586ab0c62450c8948d24982b058c7c14c059bc6301479e512f8d1e42a4348840d225e0e441bc90d51bee378c602cc051829302e6f18f3d1816305660a90de9d273c0c7498cf321fa2aec778905122a132463498c7d1921462678b912512ae47f48fd4beb85e21aa27cec0151f39413e82786969a4b1a4c2f6906b1a4a2fac22a4fb594163c0c6828a0720923ed2928c69107263d0a6e4c3911bed42364ee908ca11735ec89c52419a3a01447c350c3a0c64286212906a990b42a434c4e039fda34e414f4cb588f61a540ca8cb49837313c60d8d40982f304460b8f349ec712147b14b6996d2380a912cd2b1efd4966689906a9b670de401e868ca2073e8c8bb9186a15317c485491031b661a3c35492590d2a48943498c851f4645dc75b90a123670b748d950a18d52094c70c4c858d52094c6ac5259a2064964642868f1b66428434b841521861a7c85492410d4e1aa40b081872116372417682ef19561a4c9288dd69b931a9c0b086a91ab242f4896825b1b91496634791031b66428434b841521861a7c85492410d4e1aa479e82531ab238646d78fa305de32ac34982dd0d4217d4229915d092a3adc73c869502c247b40c38ed0a1531a3c85492591f461aa48bb8eb720021a5c1978349068e1a9c17691031b6648942778415218637bc34392410a2e13848c48c850b0e3adc349915d0d4201547f29205092a11fc69c8e2f0c2e41aa902c69300aa10cc2178ecf1ffa354c346812f025a47228c4d1030d1e105486192250d261a7c867868d22ba3a9275bc4251d6d489626f9224a4b336cc85484ef22061a1c920868f082a1aa492c851723121a5c27086930666372c85382dd05b617d42f786a10aaa457483a8c6308fa31449028c851d0a326c7a75205a20617d4347841524b21a5c35390cf0d1a02e490282ff21d542a6354868f215232ac34986a705de0bb4920869502c2440c20a90c30d3e36cc850869706660cd40c385f50d2e1a5435391ed1c3e313480a813f18a20c048f38ddaa1531a5435391030d1e1054861869f2482058485e8db30d52428434b8333066a42a45ba90a70d2a1a5c0c3830102c2440c347841521861a7c3548c851a2e08ac79e90cf010204fc807868d1f4235b401e8b7718a20b6c5d881cb0d26338426f842b24a5428626b90be9b67440c3458db30d564904353868f082a1aa492c8697031a42841768cab215a1a4a850c6ab0d1e440c6d9868b0d5242841298d58a4b3135c936c4e50a2d428619790a124d936ce881868b0d521a3c92086a70d2a058435582fb22061054861869f217a32ac34982ed032a36cc853834705ba1a842f7855524b218d26d9c6a90d1e4904353869502c21aac17d9103082a430c34f90bd19561a4c17691771f460654129925d23c636cc70c86971d7a0cac26b9161092d49063479103082a49047cb868709de3e327cbd24122061a3c3458f9724321a4c7cd86a7082a1aa47c68e1123ee0bb485651f78d52094c6ac52518d2e0c0c70f9250a4831aa43478695248232ac3499103082a430c34f86a705de0bb48bb8fa31f361a2c8fb84d71f1a1a5c708903724de36b485382dd05aa1a84628915d0bea155418084250c6a12543138e791da22e4c11281d71e5244740a6868d1ec20a2c6844dad8d52094c70c526f8d560bec93752419f361aa41298d589f37440c34786a91f361a2c9204f9b8d1e440c20a8f9b1b5a1a4a7cdc69522061aa47cd83470d4e1a3c20a85f524ba3a127cdcf9b09ae1384881868b0d1e48644c684151f1a1aa47e78eb30d2e1a9c8548957163624bc462902d192a1aa48bb8915124a35446ca8ee10d2a410440d92110fe6402419a82ef216e3c947908c8911723bac4908d7f1b2636644ee91030d1e105486189e513ea0ccc17690fb23f6228445a91cd123a3c7478b8f3713b227c45088ce91f563bcc7d68f1f0d3e))))) (q (q (q (ReplayFast.packedGroup 6 0x222444f88bb1dd6249c6a88d951dc210c4217868d1ae241ec45a91cd124635fc6c98d99211a27946748fab1de63ec4212901916362cac57e90a705ba46cc31a86a1142e113c3558e730c36311462186191882485c8688cd91c5a3d646698fb9103633247098163122a247478e8f171e6e27644f8919918ee27b46c889d31e323b547918e6524663c22664c68f0d2a0ecc1d783b51ee23e2c6648bd50ca61abc7e18413198a2fec6454fefa44e378c69e8f5a9c2713947094f73889e3dca643cc850d5217c43538b1b13ca1a7c3498b2b118a1a5c34a8afd12aa24b4219868f0fe642a4731898f23fe43ac7718ce91f563bcc44b842f1cc210c43468889009635c444f907b117622d477591cd124e248c6a88d7f1b2a364c7708d991f62423478f8c871f460bbc8bb91d31d4e247478e8f171e6e27647f78abb0172094c6e08f3f1eb63fdc0349033174a41246f38fc89fdf114c2eb85d31e79321e64280b9089e2794854898f125a255446286950d2e1fcc3478e6323fe43ac7718ce91f563bcc23d86930d52321434f85f10d4e225c7308889113e22ec77589271aa236547708fb1086210bc3468d7120f622d48e689231afe364c6cc842516362cac57e8dbf02c6245448e8f1d1e2e3cdc64386ab199613dc3418cd91ee22aec326866718e22aa43508a172425321e34b86950d261aa434f85f10d4e10bc3468453009610cc6438f5b8d1a3d6c11686bf1fdd321e2e985d71e7935e6034806f1c4936fe7a48dbf217936ae35486a702c645dc6d58f4906b642f27adc68d04a63fdc131826b1f9237048158f5b044e35e46438fa31d4d3fbe34690b904a632e47e48feea0c746646694e7981ae39e28c1d1830d512f5e5fd8bd6998b1a3434f81cd1989459e8fe91669cf3034c73c4e699cd21a7a5f0cbfd17c144ae8958690a14342848315263a4c61a4279dcf3b0d21324e2e58c92982b30543534db79b6e1aa27f4cfe90d5135de6bb86a8a17f135c85f505387ba414a708ce1122ad476e8ed86989bb73e8c85a518da31a1aa2692d0a90d3147fe66e91fe97af2ffc5eb4ca3a1521a6405c86950d2e11ec65186a91a4a125c7d18ddb0d420974882842b0d25376e35491e70be21a9a692c6a909b61a4c38d869f1bba10bc2f8868d0d4e479c69286a0a3cf094c5c24ca3a1521c6c34f869901721a5c34c8e4d1946113c8f38dbf9a5636fa8f3c5f1217a45dc35450eb9cc22e1a635c0f518d5326e2488bed092d481673088971e0e43448354fe58d42285c7f3916697af2f5c66a86909ab73dec3564b4d885e436a7dcc3b3075e3ee27bdc68d0d3e00ec7bd8b4d1ab545461448d08a0a3450c73250df8946489a692c25d1b89383e6bf8f01125e24747308e0f239939e634b8433019e125473c8e6ca25345dc24a512ba25601bc7e48e1f048e3cfa877c1ff1e65436e1bc8454a4373c8490d921ca16717bc8594c55925e24b462a8c8ea48b3d8c4f2902d192a33a44928d8f1de63ec434f924523ba47ec7208f251006024c4004e6985ce39a45da8d089b8b1a8416e8dc497a71a342918bd2a37b282c64a8925224222e477589211dfe36547708d7f1b2636648468a111e0a33a46c78ef313ba3eb478f8fb51d262e2c88f8ef4a00b401435350398d1a10d42938bd297a31a4c0238bd0a26313748424c6b81d631aa922cf6323be47746c88f191e463c2445688ab01e603947204c819a7a43528bcd1791add430e6c88d832102255a613d1fb1e2139c6348839b1ce138a634790a91c5130966128c271a91415682a8802980b1aa48bb9104a3230e448c851979cc2225c90151d3a2ee245266ac803207620028feccdd2422222444f88b51e2240b48fd91fd0d2d482e6c98efb12aa3c74816920aa3bb276c4e989f523b9459e8908cdd2422222444f88bb16a224946a88cf9124235fc77c8ee1239a247478e8efb2312459a76dd12119ba4844444889f11762d444928d51116a33e44908d7f1df23b848e6891d1e3a3bec6cc908d13b23d8c5088f051d323bf47798fb11e3e3b6c66a88011b063bd474dcc77141a3a4a887c6a1049207fc0e18dfe9ec727cc4f88eef13a52fa65f48e18a45735ec91586aa973f2e7c7cf4eaf9ad637bc6ac4dc39b861a5a5f0c69717c23abc7548f6298eb1a4462785a91a81445634b8957205a445278acd911e2a31d282bc6a103fe415a66accdd242233bc45c8eeb124235fc6c98d991112227c45a91cd123a3c7478b8f3713b227c464a89251aa236547708e991f563bcc4ee8fad211a3c7c76d83cf10063352928ca111e0944be5e08d08981748ac9014db7849e36da936c68f21521a4420684d924d9423e8478696a0af1a841278dc4a49f2bf466982db2085480e66e921119de22e477589211afe364c6cc8889113e22d48e6891d1e3a3c5c79b89d9192a24946a88d951dc23a646c78ef313ba3eb48468f1f1bce477c88f92029ac72fec7f3922b22192fae8a090a909c21a428a0d14117d610ac3494beb8d1e42a4348840d17d631c43508d630d0a1a249278f8f20ae1a5c87484e50d2a057c60550579c222fac35590570d5244bc34790a90d2210341978d591ad632449288b8b02721a348878e9b029613948e9524f97d6358c34286ab20ae1a2463886a1228244bc34790a90d2210340b1925d1cee493c34b8c35232d493e34a868917d6) (q (ReplayFast.packedGroup 6 0x334a692c04b225544a67d19128980b301405c8d24980b1a5c60286930d2a328c35485f10d4e11ec26d913f1a221a4c26d8ff0980b17c43538ca30d2a1a5c23d8c051f4642a434c85f30d3e48247558fcd02c636fc2288f3d1f4a2dd2904c5f32152263c4aa892d180a123c48a86950d2e1a3c73187f323fe43ac35485f10d4e225c7308889113e22ec26d88c51dd624846bf8d931b32137440d9209239a247478e8f171e6e27645a889251aa236547708ce91f563bcc4ee8fad211a3c7c7d18b1b1656338c1bc868d00963edc8ce8abb04a639546e08d8900d23f247f18eaca33b30147d18dcb0d5224b434b89550be230143f986950d1e398c854898f112e398426e84db118a123c48a91ff21d6222444f88bb16a224946a88d951dc233a47d58ef31dd624846bf8d931b3227747d6908d1e3e206c90491cd123a3c7478b8f371ee63e8c8ce8a1714223c146718379175227f45e78c5b04a61aa457e90a71f463fa4353868d1f6e35c402589e51036467435091e7142e2c6c5958dc100d23f2483c9069044a274c8a189ed18a2283463191f1236a3c0c6478cd723f63c247918f191b2231cc7658e9518b22b0c7868f2f1ce633646698e97242a2afc31d8cfd17c63a7262dcc051f464674350868f0fe642a46718ba91cba1aa42f886a706f21a347db804b06fe0ddc34a869709ba479c35584f70d06372c85386351e560ebc20490cb18b6094c2c390531e7d2f3e35482d5179e3d1a5d4c6a91f462ea416a8dca9753263c4aa892d0d2a1a5c73191ff21d61aa42f888971cc2222444f88bb16a2123c48a89251aa2365477084db118a3bac4908d7f1b2636646748fab1de627747d68253175148268ff8889113e48225d4c3790d1a012c4f2848f122a137440d84db118a47fc444889f0d4e1aa47d1919d0d42479c8058f3f214e2ea43558e6f0d063ef431a8f370c46189478b91af1e3a200c48e8f25184e47325d4cfa3233a285c4f286a91ab21a340258f3f17521a9c7db8dc100d2313483489d713e2282c781822515fa42345078f051ae2206c46291ff16362cac83c914319ae31448f891b5191e47ec90d8f091e2e3c8c79b8f191f7a274c6c88e6f242a27b47658e730c76466487e8f0b19b13ede12d8fb69e17206c1298d7b1b8231640378fc915862f8c8348e971e162afa7ded19d142e3dcc5058f03211a283c78286a90d4e1a346b8804b1e3e2c6c59582531caa372c6ac8dc11e7e2bf4037806917523134824906919ae274c4f68a0721fa31645618f0d2066334c8a18cd918a239cc63191b29d5b49548e24ce38be21a9c6028fa319c617d4756822d1e9d3ab6854898f12aa24b4602848f122a1a5434b868f1cc61fcc8ff90eb0d3217c435388971cc2222444f88bb09b6231477589211afe364c6cc8ca308aa110c2f791cf116a473448e8f1d1e2e3cdc4ec8f731f46467450b8b51124a35446ca8ee1211a1a84893906b21a2283c782901919d23eac77989dd1f5a3c7c58d847b062a3ab48e08fbd1a5631bc2fa85f116362cac35486970d56197c30b8e490d06468c6c482531ab23fe47dd8cc09d5b34ac854898f12aa24b4602848f122a1a5434b868f1cc61fcc8ff90eb0d5217c435388971cc2222444f88bb09b6231477589211afe364c6cc8ca308aa110c2f791cf116a473448e8f1d1e2e3cdc7b98fa3233a1a84893906b21a240647ed8b51124a35446ca8ee119d23eac77989dd1f5a423426e91e7142e2c6c595847b15fa3ef4355903309ee197c7978ead1efe2aec6e582531c0644340898dc11e7e31945af90489f7b2bf426d88c523fe222444f88b5239a247478e8f171e6e137440d8b2b0d523ef479291fb1e123c8c78c8d9118ee46646698cd91ce60d741298d589f7b0be44018bd71f7a12e463290f499c717c43538c051f4648ea602cca30d2a1a5c23d84950d5245dc2f886a70d2a1a5c6518c050d42479c23d868f2152127434c8ce309ba058c0968f490be61a7c85e8dbf088610ec7ed82530d2a1a5c0b18e130d5236bc8608e371bde2f1c1ad8c8d0d1a1aac7fb907521653016354825d08f6127424a84db180a1a4a8ced19d0d513f367e6849a994710ac651514da29a375a7b7cf6f1bc530be43f8d55110130a66148c2f19413dce4ec8f62994717cc34986a90d2e1a5423d84330d3e17c4353842f0d1a012c6518f7309ee1aac2298fee9947321405c86930d2e1a54354869f0be21a9c6518c87085e1a340258433188a114c7ad825321421aac9108ea30d42182c31a4c4588a6279434b86930d52321434f85f10d4e42a44c7892d12aa231434a868f1cc61fcc8ff90eb1dc633a47d58ef308f6225c7308889113e22ec77589271aa236547708fb1086210bc3468d7120f622d48e689231afe364c6cc908d0096109480c8433214231147678ebd025a04bc68c8d7704ba071485790bb180a38646a18fa31d4e382479f806916b22ea462682251af213dc8ae8f8b1b8a01f42fa81fb1ab535e6217868d0d3e1aac6bc90ee9aef31bc35386a90d1a35c4025898f16362cac57e86a1142e457486886ab1ce635dc6d58cd9122a334c48e8f1d1e2e3cdc4ec89f1233227b44e98ed520d231447e48b7a988b1a5434b847b0d261aa4642869f0be21a9c6518c870d1e428461783ab076a42a44c78955125a231473187f323fe43ac77188971cc2) (ReplayFast.packedGroup 6 0x37266e48690a0c71a640c68f5099cb3bac67c88c5205e22d2825cbf52096378a652c6a90d563b9c7328bac9c433c5c71091249beb0a0c68a4e21918a136c4ab503da07a1a425d6c6a9065e3d1a81ec5b1207935be34b847b09ee35ba5dac8a11cc247ea738c69109c639c2657c4ab09523dfa5ded1050d412f0e77386a917862ef4657847b1a5d2ef65e186ab05ee1aa41978d1b177a2ed47738caf175a058c7104bad8d561aa41978d591a2a400c346827f050217cc6844bc38d560bdc354832f1a362ef44e48bc310fe2bf45d58bad1dce2cac8218e7312ae32bc6fa8ec102c605842f9868f0fe6245444b892d13ca398c66e8e9922423eac75c8ca50d22206c80490a924223c944c7888923f63bcc44f8f1119ea3ebc45d8cf9124624745a889271dfe35fc78e8d951b263c5c7708d991e6e42344e98f7313da33946d486a1142e17c48358b1b21a2418c66c4ce58d560cbc1778ce51a5d329635586a91bea3b040b18caf065e3b9c65290a91cfa417c7d18d2f195a38c46e886930132460a82fcf471ab202647cf8dd10206417c24d4ca59dce1aac3548df51d82058c657868f1d72245474c895702c224b47d5832f178621fc44b91211cc61fcc66e85f313ca1a7c17b8d1b177a27241738bb515fa2eac5d68ed71a2a2cac8218e7318da20649088889113e22ec5a889251aa2365477b8faf194a3e8c18d831d1a5e2d846878cad16362f946e8843320ba10c43468693118a33645b88b591a1247f47758cd31bba4734490891d1afe3c746c98f1718f631e484691c90d42285c7ed90d1233218d28e4c69f040247228ccc9d713e23c7c71886a9233227b44e98f37131e3444714868b19be2aec6bd8df0994b1aac354832f1ab21aac1978d150be209fc7a74df58d560bdc354832f1a362ef45da8ee71bea1aac354832f02c617cc68a8ca51f460c6c687868d051234226fac6a90d560bdc1978d15050e37d2710c5f11e9937d669e86ab05ee1aa41978d1b177a2ed468a8ee7065237547d182f11bea38848a8868c995f1a5435582f70d520cbc68d8161195e3b047738d3d1fe63852773c6a9175a2eac355904305ee3b9c34b818d065e346c68a8bc3176a2ef443f8f151d8217c41438dd49e2b17c478a4ff19c36324278ac1610d2a2bf43558697031a1aa41978d15165639cc58d8cd919a63c543498ccf89c61a44355832f21c60bbc67291029e2b1fcc34781610d2a398c66e85f30d3e24b444b8163122a1aa434b832f031a255c8168d7b1b6e08b413586a1142e3d3c1778e251c363c5470c91e305020a1434888191a122aec27184e1242240e466788c5131e411a78ac7f3021a040c46291c70d222064270898f1cfa480c1468abaa38f42a48e34ee78d56135c7738f151fe205848f18c049fe302e47f84f1589ba1a42773c4db0d261aa45d68bab0d56410c17b8e7318da3b9c0c684bf065e12ec81688031a362f0c5da8bbd10fe272478a84dd0d213c567e284db118a325434986a905ba285c35084d7131e137444b881b2242484445c88891dd6227c49388b5239a248c77f8f1502c605842f9868f0fe6245434a892d0d3e279448e8e631afe3c747928ef9241647ec7708d99224a42344eb8f3713e217c44e989ed192a448445c8eeb124e33a47e292111112227c45a91cd12463bfc77e8ef31f5e2bf459586a916363364669919921a24174894822d1e9d3c5605c8ff09dcf135c3558ee7180a058405c90889dcf13743484c89992a3f149088f251e42322445c8eeb124e3b9c45088b5239a248c77f8d951dc233a46c78ef31e123c8c48f8f011b2636644ee8fad211a486c78a8ee71e123c8c78c8d7d1c4739844974d039af62aec68151ef8d1e125c8f78f34a187323c8fd8f091e463c64861519b9e7a466c6f1526d833202dc760cec1038136fe70d8e249a5f3e8c6974c1998323cd27f8cca31e912fd669e8f3c993b17c491d86a69d8334447a44e31890e38c27e5cdef1f95344668881b50d5217c435390a90d2213845b0923aa483496c9204c3f9e8a30fc7604b6996d21a52833d0670d3e17d401e8c9c9b4f369c3544d119a2210ac3494bf797ee2fd2688cd11036a3fc46df85f10d4d36fe3548697215238a434885f30d3e36fc34a926d0d122fac923900108f642f46388d2b0d42388c7b78dbb089a426e84d8f3c9b7f1a5c7148dbf1fe7114c6eb8fa51e7936fe87482fb21e343c428b5059a0b235b27e6cd1d1f0d3fc60da8ff1247606d40db8ff11f9a1aac6df86a91a2210cc176842f08561a347f98ddd21ce1a7c91b8b850bea35ac11692091bae34247c38bc11a3948de82b868c9fe710bc346842508623fcc2f985ed0d3e3f6c82b4dbf8d52429c16e86a124760d345c28431084a3fca7e6c42f0d523f3416e86a10226040c853832f1fe210cc0d781b7036a36fc6ac8b8505de10c42128ff3246e1a2c2f98635089e1a7c6ef8da31a560be417b82fb1ebe399470e92691d1e3e7a91bd2370be6453291bc2ef214e0cbc18882fb246e1a548008e1a9b7f1aa41a6923aa4d32d9c9344fcd8d520cbc7f88d11086606d48c68e1905da35ac217842b0d1a3f342f9869e9f9b48247c38d1d05ee08b46eb5209992e012c8aa868e9fe317c43534d1189c242a43484ca3832a06346024df185b632cc7368c6d18a643445078f0505b639948218ed51be2))) (q (q (ReplayFast.packedGroup 6 0x354434891fd19f224846bf8ef91dc2255c6c98d99211a23148e6891d1e3a462479b8f7314220b7450b8f0513b21a7c3468d7113ca3a6477e8ef31f623c7c34b902d045a468c7328d1d236a3d548618c971be631dc7a08d691c0a46f48f2832f2389437e217868d085617cc34f909b21be347c50b824f1a4606cc91050df884a41aa68fcd1f0be22c6a68fc5f30d3e426c0b1842f0d1a415c8688c6f2426263c0b0892d122a1a54730889722421fcc3478e6319ba20649088889113e22ec5a889251aa21a448fe8cf9124235fc77c8ee123fe450c4ab8d931b32423421588c5239a247478e91891e6e3dcc5088f0513b235c42198afd13ca3a6477e8ef31f623c7c34b902d165639bc11691a31a3e31440d991b518f60a6486190330496485e63b91bc992734f422a9129186f128c6f15213a3fe058434a90a916e21a42855c9151b26482c4ab8bc9118939667168e59215536c67b98db12426334c61b89cb23b92f2626d8eaaa3731a5421d91b8a13747fc0b1868f02c21a5484d8bc90d1a2d3421783790876424c91384a3092a44a425584a90d0636a48098c931a912f262f9869f045a426c8ff816302c21a545e481ff242e415c349842b21be10ec8339126a1bf1a7c82b81c503fe093c86f8691017244f40268f33214e44ac5ca8f2f1ace17442ea803d1e79437e349842b195a138c7d190131cfe126c63e90df1e5e333c8335217979247fc0b181610d2a485c8ae8eb91d6e138c7d18c710d252f262f9869f045a426c8ff868302c61a3c0b086950d42155490b840f0b622f246168c630876109475c91271d6e11f4271837706fe36cc7d191070d260eac1de8d710bb234e42f88c0f2062429c6af8f4705260ccc62882c51e9e2f047c250318c6a40c48b24bc9a2ba1a82849d15d0d41485e2aa85f30d3e08b48ff868302c61a3c0b086950d22094c8ec915d0876449c75b847d20163e8c88385f50be2429c1dd83b507560ef47a78635242e176469586711ee14766212915c999f128c8cf85cd0b923cd284dc16302c21a5434b8c050d22457c26e8ea708a61a3c348840f2136322c2d48f7ca28f351c89451ff8d56058c8ff8697228e06348e38691199e3e8c656869317864762667cccf23fe1a5c3558e7f0d5647fc34b832f031a2f0c6ac918d19220b6c652cd1d1c35333e35591ff0d2e0cbc0c681610d2a333c773869323b2320c6528c9101ce386a8ecc6ab0d2e0cbc17682ef062634746dfcdbf1a2947fe355816123fe136c26e86930d22094c05c8ca3180a42c48e3832f022635648ec8f3ea3ff058434a816308f61aac34785f30d3e34bc24d8e75086610bc349868d1ae247fc849818d065e2f0c8e38d591a3a1a446b58f55192e2f248aa8e86a12747fc2f981610d2a058c355847b1a5e39d4349849b08621a7c217868d20ae35c42198c050d22424c6dd8d3d1c523a1c8e08da11f323abc76251ff82c2058c48a868f0d561a5423d8d2f1cea231444b8e630fe647fc349849b086217cc34f842f0d1a35c483d8c71142e2cac75c901920ae417c6bd8e731a2249a44c78955180a1a4440c90811e4a411c55d8c32a08f0584602869102c61a3c34a847b1a5e39d434985f30d3e126c217868d20ae103c8238dbaa4d3069c0d985f30d3e10bc3468d7108661aac63d82d50206044c9344e75a1c639d28a3c1a70d56058434a8697228e490c3498ccf1cff1a4c197918d1ab2429c6948e7ea487451c3558697065e069c0d985f30d3e31ec0818ff11ab1451e8a386ab0d2e0cbc0d381610d2a0bb45b09129199e3b9c9218be4a28f1aac34b832f034e06cc2f9869f086610ac21786930d1a31ec6b882d50206044c70d926905de451a934c6ab17860cbc6288d5924d2324282bc6a105ba415a849c161045a137482f90471a7a4704227847b21263e9a823c4dd20be114c84d4c3395fa30cc496904719a6336432c8b1aa28713dc26e8eab08f634bc82f8161045a19647d34d9b9d82058434a816316e239f4116832f18f6044408181131c36137482f847b1b363e8c9348e650cb2450a63dc18d1d82058c48a902d112e058434a8e6122423cc44928e99125a354477e88b90fe61a3c7318cdd065e36dc50b86a1165617cc4f28d7b231a478c8bd8fa305da0bbc18e8691103232b475b8ea7163648448fe88c512ae222467c91cd1b2a227c490891d1dee35fc78e920b1e2e31ec63c8fb1211a3c7c71e911f189a3c9470d91fb01ce3474784904317863b547918b7113ae3c644c789f11b223c3c57e915d142231dc6398abb1e0a283489c8d0317dd38f60c68ec102c61a3c8f18691231a3e8c65688c5063a2c6c0b086951d4e3adc40c82ef21620cbc6db8a170d422cac48a87f3125a17cc6bd8b8b20d232447378b71131e39f40978afd22ba2aec71e81fd1d2340b444b8e6122423cc44928d5112ae36547318cdd2422222444f88b923fa33e44908d7f241631ec8e6891d1e3a3c5c63c908d13ca275c4f88a111e0a3cdc90189d319a627b466c8a0d23d23c0c7488cd718fe2b0488d911918e62af488a90c318b247ec87e8f25140e200c40089ff13fa434472e808b079614d485990a119a231747644b599d82058434a8d1d02062f0c73e8b7189c238a490f509ba136378a82fc47b092d382e05c8ddd0be6382a86fd0df08a93b461978fb71da146b677591ad19f1) (ReplayFast.packedGroup 6 0x225c87b4c7b82c21a542518451213617cc34f9213131e1a440b0869523fe058c8a18957125a24543f98e61112e1a3c731881923fa3e8c65688c5239a247478e8f171e6e0c7458d8f7116c235cc12786a10876110c7ed8a17049635ac8908cdd2422222444f88bb19f224846bf8d931b321a5c8168b51124a354477c8ee116562aec4f290a11bc630ac8688d3d080a102c1f48c7b220247147b38c0b0a46485a6b9cf710be61a7c84d81610d2a08b43478d730d420b746789221237e324a61bcc3708a935ce7b885f30d3e1a4484d81610d2a47fc0b191430d2e2794909898f122a398444b91210fe61a3c7318cdd10324844444889f11762d444928e99125a354477e8ef323fa33e44908d7f1df23b847d88b2b045a2aec6b9861721420ddc1bf91bf142e3ae46ac832f0bea17c42f7906b08a23d3c58d906d08fa459469591c509c634d472e88c50ce22aa48b34eb98c2e3e8c75b906aa37f0b746a6831919e135ce7b885f30d3e426c0b08695045a1a3c2fa8d73142e0b746a68cf1192648826b9c5f523fe426c2f9869f0be22c6c7b8869102c21a540b191430d2e40b44ab89e52426263c48a8e61112e44843f9868f1cc6337440c92111112227c45d8b51124a3a644968d511dfa3bcc8fe8cf9124235fc77c8ee11f622cac1168abb1ae631941778d4318e23d3c6ac90a71a560d748e29107237e231465684e30736045c75c8ebf093611d42f685ef20d634b466390d10c8241fc7e091fb1e4a323c4008bd702da39f4743904b06ee0de466151bf98ca279434a8e61112e44847318cdd10324844444889f11762d444928e99125a354477e8ef30d2247f467c89211afe3be47708fb11fca459c71c90d1237241aa883d0a70d1e1a545548d8d24c211fc1d5866b220e18d422891bf170935ce8ff909b0be61a7c2f88b1b0d22058434a816322861a5c8c08f7115fa2064909898f165639bc1168abb0d1e24543f9892d1ae640cc0c6832f216235ec80b8d591fba3e8c8948cad1a8e2f944628c5116b23b5405f8e909ae7426c2f9869f0d22058434a91ff02c6450c34b91811ee240b44ab9213131e24b448a8e61112e44843f9868f1cc6337440c92111112227c45d8b51124a35448fe8cf9124235fc77c8ee1157627946b98de5118a43de90190f7154d37960ff8ddd122a39848908cdd2422222444f88bb16a2249474c8d511dfa3bcc7d8861309c60e6c75c847520d643446258e2d0b6641549158f251bc935ce84d85f30d3e1a440b0869523fe058c8a1869723023dc4909898f045a2aec34789150fe624b472382a11a7a06a487b88c50c26138c1cd9135093635cc7188fa0a1ef279473088972242398c66e88192422222444f88bb16a2249474c8d511dfa3bcc34891fd19f224846bf8ef91dc23ec44ab8d931b32423478f8697205a1a7c8e6920318162474554904917a63c741378d711e2e447c79b8f251ee647ec50891151e0a31dc5068cf318e63bd476a91171a3a314492d8b4d002a050c87b4f719ee217d486f4f71a3fe426c2f9869f02c610bc34690570be22c6c909898f02c224b448a86951cc2225c89087f30d1e398c66e88192422222444f88bb16a224946a8869123fa33e44908d7f1df23b848a189571b263664846842b118a473448e8f1d23123cdc7b98a1113b210944f28e991dfa3bcc7d88f1f0d2e40b45958abb03fe285c7828f711a12366c8e2921721a241aa6cdc5f30d3e31ec14890b0a42f3dcc8908cdd2422222444f88bb16a2249474c8d511dfa3bcc7d8910d2092445c86192169a13092c6a14f718d3e07fc50b86951cc210ac4628691125a20648fe91cd123a3c748c48f37085e1a3482b8ea3084a39bc55d90a71bfa17c458d844f20d6434450591a31e0639948da90c318ee281c87e8ef115823c348e28d470cda19a47b850df8be61a7c217868d20ae109486f90d120d5437e8ff909b0be61a7c0b190df0be22c6c909898f02c224b448a86951cc2225c89087f30d1e398c66e88192422222444f88bb16a224946a8869123fa33e44908d7f1df23b848a189571b263664846842b118a473448e8f1d23123cdc7b98a1105ba285c78289d9085e279474c8efd1de63ec478f8697205a2cac737822d1576282c78191a31cca46d48618c77140e43f47788ac11a123c3414d8299238a092c0c68d9b1c4934262f9869f0d22426c0b0869523fe058c8a18697085e1a346b89213131e1fcc73089150856231444b868f1cc624b440c91fd239a247478e91891e6e448466e92111112227c45d8b51124a354467c89211afe3be477089571b2636648468f731422437c16e8a171e0a39bc59589d913ca3a6477e8ef31f623c7c2f88b1b234634741168d09086634f40d481b31eaa37cc64b8d6b069a092c1a58f411e9e41147cf4df38be61a7c84d822d02c610bc3468433085606cc34881610d2a47fc8a186971ae2484c4c787f31cc2245446288970d1e398c496881923fa473448e8f1d23123cdc8908cdd2422222444f88bb16a224946a88cf9124235fc77c8ee112ae364c6cc908d1ee6284486f82dd142e3c147378b2b13b2279474c8efd1de63ec478f85f11636468c68e8f551be606a469e902d1cca46d48618c771a12415c1508b951a3e16ac2d98e391bc635a422691bd220e351c8e24d1fa242337440c92111112227c45d8b51124a)) (q (ReplayFast.packedGroup 6 0x30148168f31124a3a644968d511dfa3bcc45c87f30d1e398c66e90091e4a339c444889f235a24846bf8ef91dc23ec411680b904a60a640fe8205214a285c350829f23fe17b4931826b238e332a931c0b9053e012c7bb900916562aec7318e1f24c6483c75390b91ca609945d1918716b23e7a8e3c1610d2a058c8ff909b0be61a7c5a88c0504a602e47058fdf0bda1a3c8968eb7045a0a7c7db804b1eee2aa47b889e52426263c48a8e61112e44848168f31124a3a644968d511dfa3bcc45c87f31cc633748048f2519ce222444f91ad124235fc77c8ee11f620a640fe8205214a285c3508b2b157609ac1369187238e04b475a8cd10be241ac84c8ceb21a217d47fc907f1dba255c6a2cd451189461e55489151cc244848168f31124a354445c8cdd1e4a339c444889f235a24846bf8ef91dc23a7c0c48f7f19a219142538ceb163612548c391c520ba2314932512da1362d440b08c050172094c2f9869f045a0a7c7ef8fb700963ddc5548f711c16484c4c78b2b23fe058c44b89e50fe61a3c49686951f4644b46e58d59065e332c9078b970bda33d46318e65058a17c47a74cf5922a3984890902d1e62249474c8d511dfa3bcc45c8e6319ba40247928ce71112227c8d689211afe3be47708fb120d2276c4fa8f1f214e3e8c7db822d214a285c350825319ea495c8558d98a4af08b48528a170d422aec83489d713e22844782906b0c2e434492b909899eb429c66e8f2519ce222444f822d05322aec2158ea320ba23146fe909921a23b743408ceb222e46d46268e65058a3fe27bbc26704de483e70f8fc9014d3dc65a88fdf009617cc34f8fb7213608b405c90a5142e1a841298e0b053e05846029213131e2cac55d91ff02c61a3c48a889713ca24b434a8b4d085e0de421f8f71241e35646f7832f1eee125467a83ab195e380c13785c5181a18ec6078e1f24c63ee47b58d3299eb058c217868f02c21a548ff85f30d3e426c1168b510172094c852829f1c162d341bc892d13ca225c48a8abb1656484c4c78c050d42285c7b8920f1ab237bc1978f770936378c1f68cf49fbf17cc34f909b045a2d4405c90a5142e1a841298e0b053e05846029213131e2cac55d91ff02c61a3c48a889713ca24b434a868d169a10bc1bc843b08863f6c7b8920f1ab237bc1978f7709363f7c81c8bd307260fc41f68d331c5a46dc6f14fdf82c61a3c346842f02c21a548ff85f30d3e426c1168b510172094c852829f1c162d341bc892d13ca225c48a8abb1656484c4c78c050d42285c7b8920f1ab237bc1978f77092a33d41d584a909563dfc701826f18ca303c70f8fdf1c8933d684d85f30d3e484c4c78163085e1a3c0b0869523fe08b45a880b904a6429414f8e0b169a0de449689e5112e245455d8b2b180a1a8450b8f71241e35646f7832f1eee126c7308e630fe64024792881b23f640b466e8ce71112227c45a8cf5123a3c747108f37092a332c89088b9235a24846bf90ab1b323cc44928e991aa23bf47798ef91dc23ec4735865b18122c6c66c86950d1e2d3421d8afd0bde3ad42fa8db11e9e34ac8834f778d4210ec2218fdb08fe3ddc251919f1bc6304470185c70b8a301a907c68f06f210bc8168e610fe6398c66e90091e4a339c444889f116a094c177831d16c244a41a385ef163611ec71884a31a66255c6f190d107da206c8b780812092389490791c49ee310ec21782531b9638647d191291fa617bc24f84a51f9548861279220a28703bc7134b518be6279484d869f2426263c0b1891502c21a54730889722421fcc3478e6319ba20649088889113e22ec5a889251d3224b46a88efd1de61a448fe8cf9124235fc77c8ee11f622cac8ff822d1576450c4ab8d931b32423478f8afd1ee235cc6b5824f049609043508a1718f60b5416d834d069645fc46291cd21ee247478e8f171e6e3dcc4ec8a111e0a46c42f8906b1636318c8289032a3632bf434b8e6f0d3e43442f88b1b2066468c0c68d1d1c3631342fa91b0a2ff429c3508691195a138c1cd810d08ea126c7b68e3122fe303c8b44c7b9ae6093c3508d6b1ee21a442f9869f045a058c34781610d2a31ec5a684550d1a36cc2fa9147118a184c271839b08ea41b46258e58a28f426c2f9869f1ee21a3c2f88b1b1ae6093c50b86a104961a440b0869523fe058c8a186972426263c5958abb122a1fcc496914720d63adc7d1918d1e8e471419990f6a28f426c6b9824f142e17cc34f9213131e05844968163122a1a54730889722421fcc3478e6319ba20649088889113e22ec5a889251aa21a448fe8cf9124235fc77c8ee123fe450c4ab8d931b3242348e6891d1e3a3c5c79b8f7314223c144ec8f7118f617c458d8b4d0d1a35c4350824b15fa279474c8efd1de63ec478f8697165639bc55d8c6f21a243dc8d1903318a2451c8c64c7ba13635cc1278a170d42092c7b885f30d3e1a440b0869523fe058c8a186972426263c5958abb0d1e24543f9892d18f6126c894849509c646347a38659118a0ccc58d90f7238931ee84d85f30d3e35cc12786a102c21a5421d84431fb6285c1258d6b1ee21a448ff816322861a5c909898f16562aec34789150fe624b4251849f094a31ec8c68f47066611448508de3185617c4202840b1f962c6c8808633238a38b487b839b118943de34b902d12ae20643488e611cc6) (ReplayFast.packedGroup 6 0x382e3478d5f2182382c2f9869ea1cb08b48724daf8d1e35646d78e0b9fbe3b04705903f044a30140c3869505da3e8c75b91d922523f7c7608ca30d561a0c8ae86a1044a319c74f85f50be617bc8358dd7232a36d46118b9b1ca23e042c3906f187636cc79785cd1e7947667ef8ec10312062c65186ab086610ac21786930d1a47648d98dc500961a842f98ffd2392354a602cfdf180a0c0c6eb503f9c163f7c7608ca30d5640fc3508e1f0d2e301485f8fdb24ce06440c98f4b0d1a10cc212842b009a071434991b3025e371470c8ebd1bd607ec65e8ba71f91387e70582ef1f463f7c7608ca30d56061c34a8eb71c3e10ac21786930d1a46cc8c2920e9c3f3e8c7ef8ec1030e1a5475b82ef1c3e40fc3508ca30d56382c3418e9f2252499c7188db91e7e325c02680550d1a0de49138693094e17b42f78e011f96428a6dcd12916c23f7c76081870d2a0bbc7d1840f195a36e4349920f0d1a0de461b503f9fbe3b047058fa319461aac8ec915d24ce3adc81f4e0b85de3e8c7ef8ec119461aac74f92211fee382c1168f3b195a1a4c7238697030e1a547228e1f1a1e483c8548e5317463d2c0818f5d0bea38c48ca8feb0929343e7d186a1045a0bbc7ef8ec119461aac74f868d085e343c5e985f507e231848ca90b31efe182c623520f8096483a723cfa31e7632b446286931c8e07f41028fdf1d823fdc5b99221142e1a8455d82ef05da328c3558b2b122a3a64753908109ba3f6c9338695125e3f1484f868d086610c40c3819120fa012c83d85f112aa33448548c9516363eac725898f124a47147798ce7112e354467788891b2a22e444f8ee11dd622d449091cd1afe24746c98f1d1b323c5c4ee908d1e6e3eb478f8d6313b249545d0806920552e868248ba1189949566338b8b219a495279dcfdf1d823fdc1778f3b1fb61a34933843308561a4c2f8804b1e7e2d9c5d2816f189a30142fa91eca4cf499c5b04fdb9f4610bc68792678e2644a279dc22d1fee0bbc7ef8ec119463a7c34b81871e761a349338e45972e375a79dcfa30d2a3adc1168ff705de10bc8948e311e762e5c6eb4f3b885e1a5c91086a1045a3fdc3558e1f1e7e3cec64b8e450a46318479f8c970d5617d42f6906b232a3f6c7bf8def193231248b78d569fbf05842f981630d2a24b434787f30d3e279444b89151cc639848908e9919ba426c55d822d1fbe1a4c461842b17923b8c34b8957124a3eac6a88d951dee3ddc63e90dd2152402405c8b2b131e3c948528f7115fa3b8467386a1142e206c7d88889176a47ec2f885ed0bde22ec8d68b1b2046248490d8f091afe40747918d931e6e31e478c8f73211a36445088f1f18ee3c145068f0323fe2d341cb90b3187e3e448688ed9140e43f47788ac11e1a40cc0c68cb921c60bbc71f51ff82c6058434a868f1fbe1a4c2158bc912ae24b448a86971cc2225c8908e630fe643748048f2519ba339c44485f30d3e426c7bb8c7d01723dc440d8bb5117646b44908d7f1b26230c11691ff0bde17b4811921b203a31e4854898f1e6e3dcc8fd8f091e463c646c88c77141a429450b8ee3124a35446ca8ee1211a284478289e51d323eac77b8fb11e3e27642f88b1b0bea39bc3508afd16561a347db8ffb1f460bb48818eb71c6241ac63790d1234631448da8ef51d2640cc0c68cb91da13fee7fc8ffb1e7543762f9816321363f7c0b086950d2610ac5e486971eee31f434f822d23fe1a4465684e31f46437475f849b1ee234f46c386a103fe0a8473f909d0d1a30dc83384a3233e3cd46048fec9b0f1a4c34884e30736374a7b8c69309c64884350839b1ba531f634982531a521a442718dd29eef058c7ef86931eee1a446568fa318f93dde7ef86930be61a7c84d822d0172429430986a09fbf17cc34f909b045a47fc0b181610d2a2d4460280b904a6429414f86a11fbe3edc0258f771ee246e46c3912d2132429c30791751b6a37bc7e950998be242640b0869502c647fc84d85f30d3e2d4460280b91fbe17b47b891b9045a42943509213131e1fcc347892d0bde314c8689204a133426c2f9869f045a2d440b08c0501723f7c7db804b1b0e332c8ff8f712372094c7058b2b213217bc6da4d8784a6361c65c920ea40b094c8c0869f1ae217b4116829f1f6e012c7bb8aa913ca24547308897224240b479889251d32354477e8ef31172398c66e90091e4a339c444889f235a24846bf8ef91dc23ec48528a170d422aec2fa9205103634948fd8f071ff2351476e5205922a398444b91211e6224946a88ef91dc2398c65688c51d4e482c6cc92049ee3426c5a88161180a02e412985f30d3e08b414f8fdf1f6e012c7bb8aa91ae2484c4c7892d02c6245434a8e61112e44848168f31124a354445c87f30d1e398c66e90091e4a339c444889f235a24846bf8ef91dc2429450b86a1053246045958abb23fe3dc46f790dd22ea356475b85ed063a2c6c2f78db518a637f432f89571b26366433291c5240b255c75b89e5122a398444b91211e62249474c8d511dfa3bcc7d88c53240a434440d8e8d195a23127b8d09b16a2058460280b904a617cc34f822d053e3f7c7db804b1eee429435091ff02c61a548968eb71ee2429c307917523c636d47e9cfd31c5d3dc68968f710be61a7c5a88fdf1f6e35c44f2909b2426263c0b1891502c21a5473088972242)))) (q (q (ReplayFast.packedGroup 6 0x3f567ea86a8971b38a492e4fd58d3246547ea8e2923b53f5612086991faa2e345c491950d5638947a68d1122d63e3c5dd8c8322b21a2435351599d0246546978e3122b20bb46518dae9e9b38a434c4fd58d3246547ea8e291f1d37e6440887f185e37e2833d0670d5144fe5cd8c8aa0cf17c435384510bea419c6c5913f0d2a3a1417d8fa51e9a3f7c34c8e291e7944fe22785f10d1e3d5c3538d8b227e3f7c91d513f8d32308c5f58f8f093e126a833c6ab0d1e419c34c91951846476a833c5f10d4e362c7ef923a9b173e8c1788cac973f1a5c19a8b9f1b1533de7308cf6a07f33749088889113e22d48e6891d1e3a3c5c79b912111723bac4908d7f1b26366464a89251aa2365477089e5207e148c605508397361a3a647cc8f1e4a420c66851ab88f634c424e4cf999ba484444491fd113e22ec9058cf9235535b67188d6ca02301d48084f558d521a5c35591e918ce3fc40738e649b0b0bbc6c28d2ea28345040738f54a4032aa41338aa69b1b35ec6c686aaa0cb41943544bc397d61a9c3448db50d1d427634491951a1541967d18e811caa46546858f8f0d121394353869524ba17d47424b7996f2419267bd07d0d293c467888cf6a3d30cbc6414ef198ee3bc26d9d1fb1e113a06740863122153a067408db31f461a3c6da869323921a8434486850d561a9c8ca8e2923d2427434685f3085639d492e869f1f2607fc5e186950bea3a125e1c42b0d1e36d434486a70d521a1471491951d5630dc5e1920120cd36ce8f48db30d252f0e34b91950d560cbc61a8bc3227e36a28f4cbeb0be21a9a679cf2523f63c247918f191e3e364463b91df141a33cc82491171de939c6137911e9d7b46541a4824f1a5e1a8488582ef1d7a1a147384ef1940e43f47788ac11e1a334c66c8ccb23d235ec67f4e719c621a847148e709d7b3f7c8ca8e291b76130c7c74e718d2e1aac8ca8dbb186a4694827510b9b6a1a3a89fc69705da44fc8858be4a42f09646a14b5b9a963db28a0d25b1cca3d4a8d2c6ab04d646926c2ce31209d34468ca8d111a15452e355832f229537be6f786a898ab225c78e8c552439367690f8d9d1d52361432186aa9a6334c47268fa31939462e92e8ecc9a6334c42478d0b091e195c8c5869922821a9a8c5c6570d4e058c8c586570d4e34c492e4c05980a2d6a81fd03f180a485a861cc05218640fa8c9d193207d32266028c88a32f40fc6029196976b30145da50e5a1ca39c26e4d0e51b9140f6872903ca437301490d5191a32240fa5e9cbd3207d415682a903ea26344c481f5039a07240fa707cc051c1d491660292449fcb40fc6028fe4a07740ec81f4c0ba07e30146054edb980a3b6c81f4be197c240fa8b3d03f180a459a827d04f207d462681f8c05231147f681f8c0523f9306e8728c1a98eb439463a5203a07e30149014dc39b8640fa66accd5207d4876602921c977f30145df51fb980a47ea790cc051e4148466029210a29f453c81f4ea79d4e40fa8ddd1bb207d4336866903e9ef343947bc5153a1ca454a8aad0e522a9458e8b1903e99b7439466d515fa2be40fa6b2cd65207d448e891903e9dcb43947724fa99f5240fa88fd11f207d35068728d40a1af439486b5081a10240fa84ed09d207d40868729020a03f439480f5029a1ca40a277acc051de9360e6028d82995b32b481f4ea19d4240fa754cea9207d3816702903e9b7743946dd50bf871640fa70fc5b3207d3df68728f7c9a97352c81f4f6da1ca3db28e4c39b207d3ff62d7903e9b8b16a481f4f2f8b6240fa6d9ccad207d30ee1c9903ea0df0e4481f4ca9995240fa7c0c707207d394626e903e9737103c81f4c23881a40fa7abc4e3207d45b61e5903ea31f0f4481f4b71879240fa66fc3d9207d43c61e9903e96c30f9481f521f87aa40fa6cec3cd207d37de8728df69e8743947a14f41a1ca3d028cdc68f0702466a5ded03f1ad616c45de50eda1da40fa774d03f192e0e6c7aa4be9a07e2fe45fe8d6b1a962fa2817ce551ea133de8e68cf7118a40bc7844df5869237d26dacdb50d51416671890589b6b36d42f886a69b6b40fc270840d1a1639547ef8693085636d42488ee9207e10342708d0b1caa1a4c2158db50922145c6ce86a1195643a434b8da9243e1aaa6dad03f09c2450290fc5f11f4640fc270840d243e1a54353925d0bea3a1272ac5f51ca92d468728f431fa21242705c6ab031a382a72ad0e5207e39547148d11232a17c43538beb16a236d47c18fa305da2d846978cab086638c4878868f19be1aac3428b710a2e1a54874918f22da3d5a66fcd11232a0bec17b869519be351c73250f1a07e3a7c65490f09cab39542f886a69b6b43945a88e550be2375272acfa51caa38a479e4cdfa07e43942068cdea32b138481f4c678d520cbc7a34ff18d2e1aac1978ff09b7f36fc3554ca3a07e1384714916b196634ba8ecc6850d561aa41978db6980b439440c503fa1ca1a426d7d08f18a1488e6399222a45340348084c8586261a9a872c6a90be21a9c8728c849d031a4c26f8e8096b732546748fc5242233bc45c8eeb124e363c7798f251e42227c45a91cd12463bfc6ca8ee11f62322490d8e0f19a23c5c6c98b5b1e6e36647209228a45b061c76050e581724392913c68f244e3cf45ef922c9c172f0c68e50e584a643947ef8e0b0be61a7c6d7834716e9) (q (ReplayFast.packedGroup 6 0x36345eb8c691ba6093c3f9918124623b0444b8fb10be21a9c7e38da71da6350c55d8d1d18a242dc09e8c891b8646d461d8f40a46305849184dd3a32a1a6469e908702c217c43534fcd9f9a1a4c8e486131ba53f3634b8c390d562ffc6018d4b245a1a647e68f431a7a421c0b085f10d4d3f367d88c97239217d42f88e850d4e2e740b086a908663f1c16e82ed1f9948b63428db498731a5c61c8e8123b236d261cc6a918721a5c5ff8c031a962fec197922d0d2647248728f6d1a7a40ec8ad8dcf0282440c73a522d8d2e0b7412790b098731a5c3548f57065e36dc3494bc997fe300c6a58bc90d261aa47268c390d5617c4353868f1b2a482c34b832f206e462c8ca869902c248b47738d3d1cca2eb47d182ed1c162f947cf849519be3f5c7a0518b8d561a9c6ca920b0d2e0cbc5fd8bff23163c6481d8dcf028204fc6488d2f23d1462e3538d9524161a5c19782fb17fe2fec34c8161245a34f46dd903b1b9e0504697918aa4172ffc6018d4b243e39448098f191a7a1a640b08ec09b2b06540ce86990d2e465490f8f18a48f3a645eb8fc52422225c6778ee3124a363c7798f251e42491c45d8ce512423bfc6ca8ee11f5a300c5fd8d8d1afe482c6cc9167221a220443f8c291e6e038478b921b115a31ac4554c3998721a6481a81610be21a9a711cf1d1c462efa81ac5f10fe62f2434986a91872263c72689151d3240d450b8fe717ae3f149088c0317f6363463486a7112e33bc771892524ba421c7a4869712aa487c3308e512262363c6b7915d1de624bc55d8d511f6236547708fad202a3b346ec82ef24ce42dc2188cf722cd40560a8815310fe1f748b3525d97fe300c6a58d3d20261a5c69e86a717921a4c92e86a91b4e2aec7e3901505da32727e3c6a70602375a80acc390d32061c5e48693205a2ffc6018d4b20261aa46348d1d202a0b548478333028204fc7cf918119be092c7a08c4d1fae44a47e350159872263c5e48e4d122a40d45eb8fc52422225c6778ee3124a3a6445c8eeb12423bfc77e8ef317fe300c6a5868f2026255c6ca8ee11f5a1fcc3498a171fce2fec6c68df918a2222480a889f19be22d47a091cd187624748da8f011c9632248fd8e63125e3b726d3c6a71a7a49748a7829522ba1a7c63190051cca357c176918118a1404e5fd8bff1ca2350261cc6851b6a1a3a726cbc317d61a6278ccc231b752f265e48f190d312f265e4921f17fe300c6a58e4d0be21a9a726c1610d2e47249168d3d1eae3d0a90dc8972435491e44b889e979347245ff8c031a963d5c7b6503597fe300c6a588c523923d5c81a91550d1d44d689a8fa09e3347245ff8c031a963d5c8aa868ea06b23147ab91c911862ffc6018d4b17f61a6481a8697030e10ac8728f6d1c2a3c6281acf5723922ffc6018d4b243e3db278cd03b1f420414743512585e21a9a784cf091dd624846bf8ef924163b846cc908d141e3c1490d91251e463cdc78c89d92069441669e8c231e95457e26d842b1a6311ec698915ea2d745ac88286a71792491c34c4bc98dca058c34a842b179144163479105184645ac34c86e51c9a2fac34a8e9f1d4e30e47d1863720260ed46d3817123753936347910518461a648b586e50d4239348e4869509b63a9c31b8c39076a0eac5ad4c398d2a3a9c31b847b17923a7c26d8c391d06349c7638d9d22f144168b584db220a409434c5105a2d61b948828694a2d745ac6858699220a1a540b085f10d4d441626d842b23562f22685d16b1a161a24923cbc31d02136c3538e29248e1a540b08f8f08562e7424d84c31b763df43508d6b2209491e5e18e2920ca491a685cdb50d1d45ae354916b1ea23a0426d902f178610ac6858fa30921342e26d8f8f1a161a2435390e9171a3b328b5ce291ea1320e72a8e80a0cf419c22a4beb982a1aa26fbc89f117530562fa8fb10be245dc60a4c1f983e37da5adcea916b539f673e86e51e9545ce3098dd29ddf3dcc88691dd1fce43444e589c9189e14bc6294fb19f6217c43534d319a6212727d8c22d0be61a7a911c9ed24453eb67d68fb11dde276a75dcebb0d3d45267b99148984330843474b6fa0ae1a7a869d0d316dd32ae69784c31b753f5634c8fd50d4e1a246da868e9fab3f5435486991d02045c6558d5f22e61a3a655c6991faa32ac3544fd58d32442c7ea86850d553f5646286990d523f542fa8beb05f20bdc17d869519060bbc1768c4d1c521a64740919522d63e3c8748fd9194a1a5a641c2f70d3238a434c8e81232a45ac8ed8f8f21d23d525f5c69922161a2434c8beb232a320c8ed8e731f1e45ac68886a9122a3a645958fd51d02263458d8cd91d7a1a5449788970fe641c417782ed173a34bc85b9123086238c49088cf720f633bc8fe8c95117233e48e689251dd6366448e8d5112423c0478e8efd1df246247798ee11e6e42344ee8f731f5a284478f8c9b0d2e0cbc8a58be51b9e34545e68e889937263434c8e810fe62fac48a91fd239a247478e91891e6e1aa4176907b232a3e8c64d8d2f1f1e442c84084c51e4a25548fd8f091e462bf478c868b2032364455d8cd318ee422a838cb8d1e9d3af634c86a91fb2345475e8f4f04fe41c275ec6990d5213947ec91951a5e3a043548be502063af470c4c839c521a62688c69922161a245c68dd49e9b35ac7be4b899006200484080930d2d) (ReplayFast.packedGroup 6 0x35c68ed8f6f0d561a7c7ab86930d5235c472886971e8e0ccc84d85f1045a415c91f8c5118c64572867cdb523b61aa484d90cf1ca2357c34b8295210d433e2f890cf1f4a17d474250cfa3b617c434f8f6f0d52426c85e86ab0d1e2e6c79a8f3d06ee0dfc8678ffd22a63df45ea8be717ba3cac758845309213ac68ed86ab0d06426c6ed8f471abe3ac414a8ec097bb2fac8ed50cfa3b62fac8674bdf9efa2ef434950cf8d1e2e6c79a8dd90d52433c6278bdf17ba125c5c78f7ca19f1a3c86791531ad6357a867c68f1736433c346869f192e37b46b58f2f1b8d37b68ed85f11ede1a7c34786ab0d522e6c60b8f3507623cf41bf8377213642f47be8bd50d0634ac35585d91e8e37bc6f68bf71a913dbe354869f1ede17c43534f6f9ede2eb434b4f6fa3b617c484d90bd05f61a543478d2b1736394423d8d311ede0ed41d58c750b0e114c79e50019b6a263a8edc6991b6b1aa46da91db200236d435491db0d2a37643478c23190646547c78fa31786464c3468e81213e32ac5b74db59b6a3ec43448e290d2a17d47424b6f997e2dba714d1db0d52320c8ca84e51c523e3a8edce290d2e36d48ca91db0d5630d474086a9065e36dc35086891b761a9c8d28d851ab2319c7aa824b1fe20b6c5dd82f7209e09fc7a78b791a35476e740919523b639543544db59b6a1a3a906c69712ae40b49064d93a3fa473448e8d931df6255c4aa8f1b210240b47914cd58b86335281dc4971efa40ec6e850fd93b23dcc5088f051af631dc50390fd1ec628347818c59157a2bf466b8ef1158239bc786917d1a0d3aa67288ea91b753f968fe8fe4980330045f04e4d9df23b826fbccef1dc624946a88eff125e24847308eeb111237da796cffd1e59460e7d1849524ce38c48c14db39bb21a52791cf231e4a36ca8f0c22723c135d66ba86989dcb3ff47724ccb9906332c72685f10d4d332e69e8ccb03663f5417d8ff2a217160455d4fd58be21a9a665cc83032a3d440b085f10d4d37666ec85f30d3d490692086929bb3376466586931faa1aa488586990d1e420c7e686a105ba31a412790570d1a0de42178d5f1bc6115417682ef24ce44a425686971c62061c5be50839bb21aa47e686a11a7a420c9104dd98be21a9a7eacfd50e3a1a9a7eacfd50d32332c3498fcd0d421aa416e8dd90d0219743558e4d049e329c6408eba9bb33f5434c8ccb0d261aa47e686a11bb206540c38e9f0d561a5c330921f1ca23e245f58c711eda2e742198e510d260b747ed8b9d0d1a10c4028904c9bb33f5434c8ccb0d261aa47e686a105ba376434b902f049e305490b8ed30d52332c3498fcd0d420b748058d52a42f3f5434c81611f620c046eb500b9faa1a6466586930d1e1aa40b08f491a7a3f3435082dd18d20144346900b085e0de490b84951bc611546f4900ca05f332c3498fd50d320584354902f021e10cc7a48d3d1f9a1a8416e8c69049e1a3c2f9869f03fe371c8878dff0d1a2ecc1bc8d5f1bc611546f49129201b40342568d6c9bb31aa466586931faa1a640b08f491a7a3f3435082dd17f62ffc7288dd9183e3e1c2198d4121822e3c2484c1f992e307a6ecce51243e1aa466586931faa1a640b08f491636263c57e8fcd0d420b744628a1918d2376435586610d062cac90b8abb206642dc60a8db7241624540bc87f3183a25546b789ff125e491a6eccfcd0d42332c34986a91faa1a640b08fb11ca20bec73b8dd51bb23e8c8bb8497196a37ec6db8bb916ad3f5666586931f9a1a8435482dd17f62ffc8ca8c8317863f548ec86971c524194248901f0866325c7a94dc5a3e246d46444e4d8d3205840ca8e4c99973d5c6658dc51b161a647ea8e111a15362e2f886a70d52362c6e28ccb0be21a9c6e482fb22d642f42f9869e9b93332c35586610be21a9c6e2916b1a7a487c7ab8fcd17f62ffc6018dc90d52306c60f8cdb0d1a2fac2f9869f1d42415c853842b1b163e4c24d90bd098248928b5c1b322d537167e686a11b8a17cc34f81ff0d52093c7d882989b8b332c90f8dc51f021a3a665cccb0be21a9a60fcc1f1e853e065cd8f8099971a5c6658e1502c245543544e159f9a1a8434c910b23b23a027b6c6a9049e0b647694ccb9faa1aa40b08d8b193943065fd8bff19b643027c0cf7d1f023d026e4c4db1b91455664181871ea13f367e6842b22aa1a645ff8c031a963f348e48ccb0d2e061c5fd8f571eda40ec70a86132269332e90f84db1ed945565ff8c031a9646547e691c922aa1a3a7e6c6a91f9a1a64665909d1f9a1a648ca910b0d0a462c3474ccb9f9a38a434c4fcd8d521a4c7e68697030e332c81781610be21a9a5d5cbab234d450e34982d52285332e66585f10d4d332e3548fcd1f62332c0d985f117922c6c6ca8b2b2389365617d8dd69997320c34b908702c217c4353520b9ca22fec5ff8d3d1a813f365e48afd1f9a1a3c90581950d56332c73785f119a62c6c5958cd89f9b17c43534bc997fe300c6a58bfb17923f343548d95032a061c35586970cc2487c127922d20263db469e85411ed23ec4701522d9f9a36540c38e510d2d365634c868f1f9a365491686aa9f9b1a3c5ff8c031a963f3490f8e5120263c6469e86991c9a05842f886a69c9b3b0434c4fcd97923f343548f571c9a245434982dd0d2e40b461c86ab232a1a64462898f12ae2ffc6018d4b17f6))) (q (q (ReplayFast.packedGroup 6 0x44948828b6d1fb610bc1bc8697225230dc8aa869496db474c8928fa3195a23145d7869305ba17bc83d8c95124a3a6467b869f22c6225c89088b91dd6248477f8efd17f61fcc6b28889113e22d48e6891d1e0239347d68b2b1ea232a48e286ab204239245b68a1713ca31943468f790d2e255c5e89155247247447208695125a42344eb8e631e3e27c49018a11154e2aa49008f0504de3a6a7bcd1d3224a3e8c65688c5175e1a4c16e86a10bde41ec64a89251d3233dc8b18897224222e477589211dfe3bf45fd87f31aca222444f88b5239a24747808e4d1f5a2cac7a88ca9238a1aac8108e4916da441450b8c6517f242047538e511ef2388c34a892f092e36ec77491f5200a454c889908d1cca3c5c78f80e91e6e39047b991dd14222a9c55492011e0a09bc87f8e9aa223484480251dfa45617c47794c2f97be40da75ace6518c60b743508d59065e1aac8ae8e651ab20cbc3558b2b238a3ad419a90fd118a30bc4ab8897219e3ec42fa85f10be63a143f98695125a477c7318f3719ba44428efc2dd142e40b444b8e65185e448479886a121fa231445c8eeb124e433c4908eff219235fc8e8908d1ee628447828ce91b1e3eb478f8e6315760b6c68e89e523be302c9019163154e2aa4824826f02863a6c21790db17a635547ce51df93ca1a7c87e88c5112e30bc89088b91dd6433c4908d7f23a23cc467489271b1e3bfc8648fad1576318c63291df236a450481c8edb1ddd45068a081c9004a3ce28efd1211e6222e47758927219e248477f90c91afe47448468f7314223c144ec8ce91b1e3eb478f8abb218631dc8ef8a0d1d262a9c5548cd51de93ad61978b2b238a1aac19a90fd118a30bc631902d193a34044ab889722423cc467488b91dd6249c6c791b3219e248477f90c91f5a2aec16e86a1142e429c7d890c71d6a17d42f885f320d618d47a78e851ff227943f990d11a561a544968fb31cc635fc66e916723a22224554908d113e19ac507920d24c23c1479b8c651c3e3dcc81f8e9b232234825dbcbb7225d450e346832f1aea38cc72490d50fe61a3c0769143051e0a0c148918d1d8639a45db8368a31b039c7328d1d231a17c48d0514381da0cbc87e868d228635d465790d51fba34747d790111732398487d8694a02338cc72487dd0fbe398c80886950d5a451418382e506d13ebe49685f124212e661978db7142e2794719869f1c922e644ab90cf205a43f44628c95124a225c89088b91dd6248477f90c913b627d48fe91cd123a3c048e889d713e228447828cdd1112227c74c8d8f1f5e3c7c7ee8d1d01ce410c8588afd165635ec55d920d1e6e274c9228bab13da493c4ff89fd141a3b7c63f911b18e6430c6689117202e07bc0fe91e0a1fb2fac7ef8cac9d373374444889f116a473448e8f1d1e2e3cdc88f8c4d222e3bd48618e9a9d833b0487e5001a0023f928c1d18323b536d68ed8db51cf937168008dc497573b045d54ef19d823bc2784d0011e1135d66da8d74a0c736d48315155a2aa476a843cdb5210d332e66591da97d72fac8ed4cf3a00233ca81fd001207d30168008c04a18740048614caf9b6a418a936d26d23b532268008c88a32f40048cb4f4b9b6a3d2a922d0012489302e8008c0a9db7400476d5167a002459a88ad0012229480e8009202a3473b048d14f37a0023cda8e2cec123893a368008e8c9a7336d48435095a12a476a8b1cdb522c542266da90889d873b0c8ed4e9f9d3e476a77ad0011de933667608cd89b0740046c14e879b6a3a1a6d2cdb51b4948e60c491daa1ab06348ed4d37825e476a612c12d23b534060d991da9c9302fc8ed4e33816e476a653cca723b532a665491daa2a706448ed4bdf830e476a5eac1ad23b542fe0d491da9dcb069c8ed4f2b832a476a7a8cdb51ea140866da8f4a9e9336d47a44e719ce22aa260bcc172042313a6b2cfc519ba359487f4d5d9aba1aa2865c3010d4d39b618186a697970bdc3534d9985f21a9a6c9c2fb0d4d3b8616386a6a2e70b143535211a3b605843534e5b9cb6476a779c2ef0d4d468617686a69ddf363477751efa3de1a52655ce51195545068a086929a63394469851aba3563aaa76fcedf1d82468277ed0011dfa3bca6c7d0011b1e3bca6c0d0011b023bca7d5d0011f563bca66eccdd24213f167e292109c9b400472650c9a00243228fad00123e9474680091d09eaf1a4c7ab91c922e53be676090010d2e32544928e99224222e477589211dfe3bf477991fd239a24747808ef91dc23eb46c98d99211a3c7c66e92111112227c34a892f027a48346288f3717960b844fe8cd1218643f26a3d1db2252499c7188d471cd93f7e8ed85f10d4e1aa47ef8fa31939419e2159066a2e340048b84dc78d42093c6e34ec18be22c6a84dcd6b049e34826b8c24f03fe0a82867d1db17d624528a0d14324b64502888d111241941ce219842f085641ca7b7d14f1edd2e660718b989edf3dbc2f886a69edf3dbc34f90cf1ae2476c35485f1213642f46958ec10d2a1a3c5cd8f351e7a432c1d983b51e563b9485f8bd517bd3b965cd8ee522a53cae1bf86ab0d061a5479590b50d5638cc72485bb1a013b0635586830d1e2e6c2c385811abe35ac7be8ec1184a34da760d1db1d3e0a547604d71a19e1a547b786ab0d1e2e6c85a8d710d1a43541bc85871bc648e469c8caf1699) (ReplayFast.packedGroup 6 0x37748408ea71fb639449338695092e427c2188dd92422364c73d908919623634627907b1ea240047938d3d16fe17cc5ae889712aa2dac3f991ef0d3e27948858c049bbb3ec48538b2b1a2639cc66c8afd15ea334c6ee90550c6948f634a892d1cc248f282ad1d3219a23143498697205a2fec2f88ef320aa3f1444b8cef11723bac4908c95124a3a646fb8efd12ae43247d691251f4637e465482dd142e1a841a387f324562aec5cd8f2f229e174c34f8f35200a1a544968e611cc638e41da8d7f1e4a3f9c81d91d1243647ec710908d222a3cdc8a4522b8be244947d18df919521fcc7798bfb2456474c86688c50d261a5c81690551f8a225c67788b91dd6248464a89251d3237dc77e895721923eb45958d131ce6336416e8a170d420d1c6348c211e4a3224790921b1c1e45c48688e871c4a34545dd8d931cca1a548598dc49d0f17c48928fa31bf232a434b90cd0d262fec1a38e1b222e040c21783791aea3a1c82591289bbb43343498697205a255c2f891251f4637e46548ef305ba1a844628bfb069a474c6ee8ff50aaa1a7c55d922b1f620a8480287f304c61a544968c57232d344e2f891251f4637e46548ef3219a1a4c16e86a105aa2fec1a38baf069a3ec46898be5085e3a8c7e38ddd1fea154486382a123e60d8465586971c36038c0819142995734f48928fa31d4e39446558ea90d2a125c6dd8bff24222dc48c784c720962da47ca4fc78be244945f28ea3214e37e47d88fa30c6a3f1c75386952422364c6eb4fc79bf219a433691d3219a23145d786930be22f94218907b192a249467b8d1315760b7435087f31de6285c5fd8b2b1d321a5c4ab8fc720aa363c34a892d112e3f147318d51224247f44448f25219222e48e6889f23f63eb47758923241a44546bf8f3723a2423478f8ec11fce43448994be59a2617c48928fa31bf232a48668693068e0d34933912923061a5c7e38be51d0e1a540718c3707020de48a14d139bf2429c866869305ba1a842aa86830c6a3a8c337867324ce3f1c68990929bf317c489290cd0d260b7450b86a1118a2fec5958fa30d5647146fc8ea71f8e24b48928fa31d4e255c779869720aa3f148e988971bee43248168e61224222e477589211afe222444f8e991f563eb445a91cd123a3c7475b922b22ba2aec8b890d120d537e686686931656471435585f1224a0b7450b86a105aa23145fd91d31d322ebc7d18695125e48446fc8fc7210244c472892671f8a125c84f8431170e22246c6907b1dc622e44928eeb1aa224846c08d7f1c9a3eb4800895523a2225c8d985f320d6227c55d90d11d19400684384cb1a7a36ea7e3c5f12422433434983470d2e30bc7328fb11f8d31a67e290cd118a1a4c8e98c6918ae3c946778f21113e22ec6fb8e991dc6249477e90c91f5a0b7450b86a11bb23f9c34a892d1cc240048fd8f0923e2493a866cfa3195a17c48924bf98d563cac8448d93051a3452658cf2b1b2632c25fdcfa317f61a8416e8693195a17c48924bfb97fa3e8c5fd8bf9219a279434f8c6523da17c48928ea71fb6394434a910924223d4465486ab22ba2aec7278f7898cb47b42fa8c6517f62cac8e98e99068e2ebc1a68fa3214e1a5c4ab889715fa17c42f985ed0bde449434f8b9119ee393c65691210d26231479888b905ba2fa48b18eeb124a1a8450b89211b1e3bfc8648fad1e5a2aec5b692110fe61a544968d651cc63adc6bf888920d640648e8889f21a242349068fb3141e3cdc7828f7313b2468c5058d1d1cca3c0c7748ef10a46434e8da90c29e5b161c79690d3204e36d46ba8dbd8d2a1aac75b915ca04f0a5c8138dbca3db17c48928fa3195a1a4c16e86a10bda47b41a38103118a2ff45fd8bf9219a2ebc2f78cf717aa2f9424a905d21a2114c2178e1b0d3e22ac44b8a17184a34dc6328b2b069a474c7d890490fe63594444889f200a1a5489f8f5ca00b0d1c81b9211200a39927aecabb192a249444b912111723bac4908eff12ae432445a91cd123a3c048e8908d1d323bf47d68fb30d2e1a7c34a892d1cc6465c90691c51e6e405c7608c8f247b47ec88a4bd5a3a6040c4558c95124a3a6444b912111723bac4908eff1dfa255c8648fad0d2e1a7c16e8a170d42044c8b1834717d20b542f891250bea31945958baf069a3e8c8538bd51dca43545ef86ab238a1a544968e6f1d6e35fc835915d23a2434455d923d211a3ecc7d8911f141e431c7e28f051112227c9068e8d1e6e41244ec91a31cca050c7ae8b67232234fa8f6d1d30be244947d18cad118a1a4c08188ab192a249474c8897175e0b7435085ef19ee448445c8eeb12423bfc77e8bfd17f62fe486689e50d3e285c8b185f518ca2cac1a690811d4e39448848fdb24ce3f1434a892f092e41ac80c868d08a6222490891ed1afe38c4868889f1c9a22d47d691cd1f66247478e91f5211a283c7828f4917aa3cac5ef86ab238a25548ae8f1715763fdc79b8fb1174227648d18dd51cca05447ce4f49a42231945fd8bf91e9234f46dd9113224222e477589211afe3f14444889f116a473448e8f1d23ea3c5c79b89d91ee648447a48d3d192a249477f8e4d211a283c7828e991dfa3eb47d88dd50fe6489c6c98abb238a45c4679920118ad31b663691c323453ba64ab86a115763ba46908ddd218e0a8485f8e1b2092389490191c496db)) (q (ReplayFast.packedGroup 6 0x2ebc8d09211199641ec6e38bf51c0e1a7c82b900112aa3d2c69e8e491b76131c5ba8c25112e2fb470c4f4b9f463a9c34a92111e9634dc61288971bb239442488ccb1b8e125c7ed868d213e2fd4703869f20ae40044aa8431234241ec6568baf17da38625facbaf1f4617c48e98e51092210c48d0907b1d4e1a5490884971fb61a3465685f308a61a7c5fa889720ae3d2c8438c251a6e25545f68e18a3a73e8c72884910862468483d8fa31d4e1a549088cad049e1a8472884972002255449791d3118a42047e284910862468483e8b8711723bac4908d7f23a23a647d58c95124a35448648fad11122cac8e28a1704961aac8988fdb112e227c45a91cd123a3c7478b8f371cde2bf488690d120d5371e7d18cad0d263f6c34686ab1b8e44c48ae4dc78d4201446e385f30d3d371e5d78dc6999739446658d6a97db4684892843120fa3ec45f684331fb61a34698892f1de61a4c4628baf16563bf46c98f2b065632c493685f31baa3c9c34f9173169e405c62886ad1bf6011c7c34efda19e42047e28889113e22d48e6891d1e3a3c5c79b8df719de22e477589211afe39348e8908d192a249c6748efd1f5a10c480c8fb115fa47142f9869f13ca41dc50b910d21a241aa886d08d1ee6284478289d91e3e433c55d8a0b221a3c0c90090491de2315c88b87f3218541de7e28cef11723bac86789211afe4744444889f116a473448e8f1d1e2e3cdc7b98a1113b22aec83b8d7114162e8c68287f318ae33ca6b5cfa3224a12425bacb751ad6457c34a4d6b96ea136c6b5906f0d1a2ebc7a28c9723923d446e3869e9ea32dd426d8f451ea245546ec8e9f220a2ebc6948def180232fa7a2cb7509b635ac2158f44a0df41bc21b8f449ad72dd46b58fa3224a32b26b5cb7509b644145d78d6b2052435c34691c920ce0e0482b869e9ad735ac6af4b759ea23a7c8828baf0d262dd479590630d2a34c4728847b23563dd47e88eaf21ad2dd65ba8baf204235ac6af502196ea40848828693194e1a7c7d290bd1a5639445d78ddb21ae3df464b8f531abe3d4474f824f1e6a3dfc8b18d3a9f4b3e942fa8f82994f394465390ed1e9a43325bad1251ca23d4474f8baf0d2644146ed8b751f4612447e8907316a21a846a58e1f182e3dfc6098c189bb7376c85a8def224a35ac86b8e511fa2425c7be4d319f4644947534b759f46449475386951ca2455460050cd975e357a6f7cdef1c312ebe5d78fb1219a1a542f8921116e943367d88baf0be243342fa8e84a19b433469885f1175e39dc35584f708f63ec42fa844f21f23d3a73bcfb1219a2ebc73b86951a6211ec2f88ee317fa300c2fa844f23513b8e8668e770d2a34c42158693175e3b8c55d8b9b177a404c91784531f513b8e5f58915219a42047e28e770d2a43ac698842b118a3b8c4928e99125a354477e84310d260b6c83d88b91dd624846bf8e4d1f5a0b7450b86a10be239844448e512006398c7d89085175e1fcc7928bb5116a473448e8f1d23ea423478f85f520d63d3c44b90d1179646245958e651e6e3b048da8d829cef3ec45d785f1242239da866cbeb219a1a4c7ef8caca19b245474c85f10d2e4334355889712ae2ebc85382dd205a1a8450b90fd118a32544928d8f1d9a1a544968e611cc6354489090c911723eb477589211afe47448468f1f1ac63ad48a78b2b0fe6471466e8889113e483479b8f7313b228447829259157639bc2f9869f13ca468c76a89ff13fa397486891dd0a6a42845538aa90b8e3b2292ccfb116561a5473784fd0be61a7c8d1917321a23d3c6959258a29f1aac2aa86830c6a188c3128b9b12ae245474c8697205a32544928d8f125a35448648fad0d2a398489088b91dd624846bf91d1211a3c7c73186ab16561fcc8a791c519ba1a7c4f288891daa227c4eb920d13e23cdc50889d31e0a27b45068e9318e648f4792880310022f5c878916d1d92322a6b1cecd0d2a398c730892d0d2e0b7435090fd118a40b448a90cd0d56225c4ab90a7165647143f98cdd04960904444889f241a3cdc6b185550d0618d47518fb5224e424a7dac6a10aaa1a0c31a8625229e279434f8a17122a3254492892d1aa2432434a8e61224222e477589211afe47448468f7314223c143f98e991b1e3eb478f8e6306ee0dfc1bc8e9b171641a44e989ed1f6a406c1d791b92125358e16e8a1712ae245434b902d0d4243f44628c95124a3b344968d512192225c34a8e61224222e477589211afe47448468e630fe63374444889f241a3cdc7b98a111e0a4334355824104962cac8e28d6b1d32363c7d68f1f214e2aec6b1919b0be61a7c4f28c0b24062a9c55482811cae171c2e28e9b232210bc1bc8b4d0a46426c1b98f670aae2f6472f519b9cc234f48cd82830fe62a9c9014ecd8be21a5c5d792111d9a432c7328eb5069630ba866c5f10d2e43541978baf219a36645e58d591b521a847ab82db1a3a386c5cf824b189943365d78fb10bea3d3a766cfb11d992ebe7d1834d175e0d1c86686930be23bcc8928df91952344c5fd92670d2e346c6428d9917963d447328d1d2306479470d8431189a416c5d28f5e9a3732a468d8ed720b632cc2188494a4cf44947d18ca91d4e44c493386950862364c6ef4bfb9656344c7398cd90be244947d18df919523bcc866869315fa0b7435088c517f62ebc8e98af519a6) (ReplayFast.packedGroup 6 0x68f0d5232b487e8692995b43f42f78cad1e9e10bc1bc845517362aec6a68a170d4223142f987f3112e2ebc90886951cc6449c699901921a235ac6af824b12ae433c34b902d0d2a398489088b91dd624848fe91cd123a3c048e8892d19ba222444f920d1e6e3dcc5058f03192a24946a890c9211a284478289d919d2363c7d68fb315fa2cac6338ef1238a48f49018f251ce22a9a6b5cd4d142e1a8465686971e9e10bc1bc845524221a5469990d112ae2e6c86788c5205a225c730912111723bac49087f31cc647f48e6891d1e0247444968cdd1112227c9068f371ee6282c7818c95124a3544864908d14223c144ec8ce91b1e3eb47d9912720322bf455d85f11ad644a45958c371de22d84903923ca42332b434b8f4f085e0de422a85f1175e48445ef8d391a7a378c64e9185095a3bcc8d09129245241627a7cafd1736433c55d88c5195a1a5c81685f30fe617c444b8957175e3d3c77991a11656461462b8cef0d5639cc86a8d7b1aba33642f78cf7242a334c901892d242234e46c98df499df2e6c86788c5195a1a5c81688970fe617c47a78ef3175e461462b8cdd19de22e4775892112ae325467489251b1e37dc8648fad16563e8c5f585f30d3e393c6a68a170d4227947378d1d1daa44444ed8695125a27d47308eb71afe3c7c44491d1113e275c90689f11e6e284478285ef18d934762f7868d195a1a5c5d785f11e9e468468e8e27184a34dc779918518ae255c81688c5192a33a486789251b1e353450b85f30d3e1fcc44b8cf7224222e477589211dfe43247d691fd239a247478091d1211a3c7c78b8f371dca3dcc9284f17a19e1fcc34b889723fa473448e8cdd1112227c727902d12ae3c5c906921d1c463154497892d191e447c8da8bdf03a239b41348c511ec2053c8474ee5995a255c5cd90cf118a1a5c81688970be23d3c8d08cf7224222e477589210fe63bcc5d7918518ae47f48e6891d1e0247447b98d1d157635342f98ee51b4a38cc69c518584824612719ce331a7a1a5c5ef868d234234747138c251a6e2cac7798fa30d3e393c8678a17118a40b43f9889723ba471419790951aba45ec73c8d931f3e386c81b82831f0e0da45a98c4d18a23be4170814f0d5a07646b051dd8d2e2f7c4ab902d118a32548678925112e448445c8eeb12423bfc864868d1c4e309469b86a113ca1a7c8ee91df2092387c8b1813f1f0e3e8464b808f1e81477664a8ce9124a363c7d691dd180a2e247204da5995a1a5c2f88f4f2342347467b8ee516563bcc5cd90cf1576353450b88c5205a17cc3f9889712ae2ebc34a892d1cc636948e2919724022e2a6d2c6950d2e468468e8ef321aa0cbc6d2917b1a8e386c69e8c4d1b323fca772c68d195a1a5c5d78e27184a34dc7378f4f165617c47798afd0be61a7c5cd8e4f219e2aec6a68a17118a40b44f287f3112e255c9088ee51a021a544968e531cc62e2c8e28cd3065e35ec76f8e1b18fe38ec62681fd20d2323c4e9923d24453d3e2fa8cad12ae1a5c81688c5192a33a45cd90cf124a363c2f885f30d3e393c55d8d4d142e27943f98897175e3d3c7428695125a398c7308d511656319c7158d5f19ba448486486ab238a092c44488b91f5a465c44f8eeb154e41249068921172e445c79b8d7f2186474463b908d1ee6283478f8a111a0a3a6a5cdc5f30d3e17c45cd8f6f1f6244427b7cbaf195a1a5c2f88d4d1ede2e6c8928fa317f2455435086951d6e45743558ca9065e460c1428bbaa2ab44947d186a122aa1a5475b915d0d5632a41978d751aba0a0c5dd5155a42245525fccb9b1a9a1a846568697084a17c45d78f6f224a3e8c8ae86ab19520cbc5dd82851ab92e6e2f88cad0d2e2ebc7b791a11a9a1a845cd8bdf17f24574631842518a242048944bf98be2484465686970d560cbc5fc4b9b975e32b46a686a117361a5c7b785f1224a468468e8f2f1de63e8c34a8eb722ba1aac654832f1f3e38146cc8dbe9e5f3e8c7978697207a3d043468c971fae3e1c894925b1c62423c84a8bdf1b7935362f885f30d3e393c0ff824f195a1a5c5d78d4d1e7a357c8d08fc5086610bc839868d1a0201446a99173176e37527e2c5f10be61a7c5d78cad0d2e093c72781ff1f8a357c8d08ef3225238c46db9181066a33b26a6c24f0be217cc34f8e4f195a1a5c5d783791a9a1a348b98ee12302490279ec5f30d3e07fc12785f11c9e0a8c14c8fc5195a1a5c5d78f3d0b02357c6d98433085e1094839868d1a6e30947528051038a45747c385f50d5603b47bd91449b6744a461b8db3244d3f1669e8b9b053133b6656869708aa17c46f18c3724521a549088bdf19d94206718908e9717279486792031d362e2c8244cad8be232b444b90811f8a433c72d8e5124221a54755842b118a37dc8758e611112227c45d8ce51242398c3f98f2523f63c4448e8f011c9a24b478e91f5211a1a4c8c48f371ee628444ec8e991b023eb478f8baf1bb23dbc801868d086210cc89885f30d3e415c80c8b2b19e2285c7828cbb0bda2bf455d90cf239e314c63790d114163c0c8d18ef121a6314265dcee1197532b664e8dd99f4637643498cad0be244926eccdd90be244926eccdd91f463a9c34a85f11996371c8e94dd98be23e8c728849108623a9c34a8dd9213e125c7ed868d195a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x1002020000000000012102000010000100010002000000001000010001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1002020000000000012102000010000100010002000000001000010001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x1002020000000000012102000010000100010002000000001000010001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 40, 60, 97, 112, 128, 148, 169, 176, 181, 184, 233, 241, 252] 0x1002020000000000012102000010000100010002000000001000010001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 20 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 74 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 9) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 9 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 88 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 23) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 23 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 116 ≠ false
    have hv : Q7.OrbitH7.ext p d 116 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 51) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 120 ≠ false
    have hv : Q7.OrbitH7.ext p d 120 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 61 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)
