import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x19231444885)) (.fork (leaf 0x13623c45883) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xfddf425e)) (leaf 0x1da3346588d))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0xd65a5348)) (leaf 0x1722a444829)) (.fork (.fork (leaf 0x10aa13) (leaf 0x12a64d498)) (leaf 0x1131ed)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x11d88a)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x11361f43c)) (leaf 0x1c23746a89d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xeadce252)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x146685286)) (leaf 0x4e01c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109109) (leaf 0x11a884)) (.fork (leaf 0x1aa2744a885) (leaf 0x15687c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x10960b264)) (leaf 0x1ba35469895))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0xdf5b736c)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x134e6227c)) (leaf 0x1161f7)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0xcbd90240)) (leaf 0x15229451885)) (.fork (.fork (leaf 0xc216424819) (leaf 0x11f63746c)) (leaf 0x400708de1b8360680a0))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xf55e3258)) (leaf 0x1822fc5c841)) (.fork (.fork (leaf 0x1021fc3c841) (leaf 0x1576a754c)) (leaf 0x12223c0880f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 22 2 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(prev h 10 7 (by decide))⟩,(up h 84 [92, 68, 20] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(prev h 34 7 (by decide))⟩,(bitC h 53 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 28 3 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 16 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(inc h 42 7 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 4 (by decide)),(pinD h 1 1 (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 25 4 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(prev h 13 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 37 7 (by decide))⟩,(bitC h 58 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(inc h 7 7 (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(prev h 31 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(inc h 19 6 (by decide))⟩,(up h 96 [95, 92, 32] (by decide))⟩,⟨⟨(up h 64 [63, 60, 32] (by decide)),(prev h 47 6 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x1a625449883) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x10210418821) (leaf 0x104e02262)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0xdb5af24a)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0xd219424829) (leaf 0x12fe584ae)) (leaf 0x400788ee1d834058070)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0xc458123c)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xea15429815) (leaf 0x13783e)) (leaf 0x1c237c6c8d1))) (.fork (.fork (.fork (leaf 0x820c414811) (leaf 0xf05d93b0)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14fe9828c)) (leaf 0x3905a0ac15021012))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0xb956b2d4)) (.fork (leaf 0x1762744d88b) (leaf 0x2bd))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x10d613424)) (leaf 0x1c236464859))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1288a0)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x13be704de)) (leaf 0x1fe3ec778df)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xd259d244)) (leaf 0x15229c51887)) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x125e44274)) (leaf 0x1ee39c718c7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xf95eb3d4)) (leaf 0x1131c5)) (.fork (.fork (leaf 0x3105209411822042804) (leaf 0x14c8e8)) (leaf 0x15229c14827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 24 2 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(inc h 12 3 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(prev h 36 4 (by decide))⟩,(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(inc h 5 6 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 112 [111, 108, 104] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 8] (by decide)),(prev h 18 3 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 45 5 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(prev h 2 5 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(prev h 39 7 (by decide))⟩,(up h 127 [125, 119, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 9 6 (by decide))⟩,(up h 83 [84, 81, 67] (by decide))⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(inc h 33 5 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 20 7 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩,⟨⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(pinD h 51 1 (by decide))⟩,(cycle h [19, 20, 83, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x1622b4548a5)) (.fork (leaf 0x19a27446885) (leaf 0x173ee05be))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1015fb260)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0xd8daa352)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x12d653278)) (leaf 0x1fe3c47786f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x11e80c)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x115623444)) (leaf 0x1fe3846f8cf))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xeddd4254)) (leaf 0x1f23045c899)) (.fork (.fork (leaf 0x10a17b) (leaf 0x1458da)) (leaf 0x64048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0xb6d662ca)) (.fork (leaf 0x1722644a819) (leaf 0x18c711620))) (.fork (.fork (leaf 0x18e15c23807) (leaf 0x133836)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x12789e)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x13866927e)) (leaf 0x1f23645c879)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0xcf597242)) (leaf 0x16a2a452825)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x122e3e272)) (leaf 0x1da394718c5))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xf75e73cc)) (leaf 0x19231442845)) (.fork (.fork (leaf 0x10e21441803) (leaf 0x15deb4294)) (leaf 0x13225c0c817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(prev h 55 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 23 2 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(prev h 11 5 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 35 6 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 28 7 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(inc h 17 5 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨⟨(bitC h 60 0 4 (by decide)),(pinD h 44 1 (by decide))⟩,(filled h 35 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 1 7 (by decide))⟩,⟨(up h 76 [74, 92, 12] (by decide)),(prev h 62 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 3, 99] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(inc h 38 7 (by decide))⟩,(up h 124 [108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(inc h 8 7 (by decide))⟩,(up h 82 [84, 90, 18] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 32 6 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(prev h 20 3 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(up h 65 [66, 67, 1] (by decide)),(inc h 49 5 (by decide))⟩,(cycle h [11, 12, 75, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0xb0559232)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x180efa2a8))) (.fork (.fork (leaf 0xca13424845) (leaf 0x106e0640a)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xdd5b324a)) (leaf 0x1622b44682d)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x13e8cc)) (leaf 0x1fe3e47b8e7)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c815) (leaf 0xc8589310)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1388c0)) (leaf 0x1c236468861))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x12c828)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0x1fe1fc3d83f) (leaf 0x153ea028e)) (leaf 0x9a11406805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0xbbd70238)) (leaf 0x1422744d81d)) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x110619268)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0xe7dc8250)) (leaf 0x10d1b3)) (.fork (.fork (leaf 0x106a0b) (leaf 0x141e7c284)) (leaf 0x1fe3bc6f87f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xd45a1340)) (leaf 0x1722c4548a7)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x128649490)) (leaf 0x1d638c658ab))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xfbdf025c)) (leaf 0x1b633c668cb)) (.fork (.fork (leaf 0x15222443885) (leaf 0x1696cb29a)) (leaf 0x1ae34c2b853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(inc h 0 1 (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 59 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 24 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 12 7 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 44] (by decide)),(prev h 6 7 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 112 [108, 104, 48] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 63 [61, 31, 127] (by decide)),(inc h 46 6 (by decide))⟩,(cycle h [2, 6, 34, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(inc h 3 3 (by decide))⟩,(up h 78 [77, 80, 14] (by decide))⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 27 4 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(inc h 15 7 (by decide))⟩,(bitC h 24 1 0 (by decide))⟩,⟨⟨(conC h 2 (by decide)),(inc h 41 5 (by decide))⟩,(up h 127 [119, 111, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(prev h 10 3 (by decide))⟩,(up h 84 [83, 88, 92] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(prev h 34 3 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 21 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨⟨(up h 68 [67, 66, 84] (by decide)),(inc h 52 7 (by decide))⟩,(cycle h [41, 43, 105, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1ba3344e88d)) (.fork (leaf 0x15a2744688b) (leaf 0x150870))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xffdf825e)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xd7da834e)) (leaf 0x15a2ac5188b)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x12c651278)) (leaf 0x1fe3c4778e7)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0xbfd7823a)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0xc214426849) (leaf 0x114621440)) (leaf 0x1fe3846f8db))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xec5d1254)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x148e8a288)) (leaf 0x5d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0xb4d622c2)) (.fork (leaf 0x10e195) (leaf 0x188f0a612))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x10a60d264)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0x1520a412809) (leaf 0xe05b9370)) (leaf 0x1622bc5588f)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x13666527e)) (leaf 0x1f23dc6c879)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xcd593242)) (leaf 0x15a2a452885)) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x120e3a272)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x12d82a)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0x1021f430841) (leaf 0x15aeae55a)) (leaf 0x3205c0a813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 22 6 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(prev h 11 3 (by decide))⟩,(up h 85 [86, 81, 69] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 35 4 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(inc h 4 4 (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 28 5 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 17 2 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(inc h 43 5 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(prev h 1 3 (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 61 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 25 6 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 84] (by decide)),(prev h 13 6 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(inc h 38 3 (by decide))⟩,(up h 124 [123, 108, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 8 3 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 32 2 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(up h 64 [62, 48, 32] (by decide)),(prev h 48 6 (by decide))⟩,(cycle h [9, 10, 11, 12] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1e23b4688cd)) (.fork (leaf 0x1a62cc4b893) (leaf 0x17d6f32a6))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x105e04406)) (leaf 0x1e2384688c9))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xdc5b124a)) (leaf 0x15a2ac5282d)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x130e5a4b2)) (leaf 0x1f23d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0xc6585308)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xee15c29847) (leaf 0x11ae2e26e)) (leaf 0x1c23746c8d1))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xf15db3b4)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x1478de)) (leaf 0x10a20c02803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x11c888)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x10e615428)) (leaf 0x1f63746d8d3))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xe65c5250)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x13f6774ec)) (leaf 0x1fe3dc7787f)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x123816)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x126e4648a)) (leaf 0x1da3ac718cb))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xfadee25c)) (leaf 0x3a06c0d019231044048)) (.fork (.fork (leaf 0x2904a08c11021441004) (leaf 0x14d86a)) (leaf 0x19a32c2684b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 58 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 12 5 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(prev h 36 6 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(prev h 6 3 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 30 4 (by decide))⟩,(up h 112 [110, 108, 104] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(prev h 18 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(pinD h 46 1 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 26 7 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(inc h 15 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(prev h 40 7 (by decide))⟩,(up h 127 [123, 119, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 33 7 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 21 3 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(pinD h 52 0 (by decide))⟩,(cycle h [37, 38, 101, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a03404805) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x820fc18821) (leaf 0x1035ff260)) (leaf 0x1be33c6388f))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xd9dac356)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x13d84a)) (leaf 0x1e23bc768b1)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0xc2d7e23c)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x11762726c)) (leaf 0x1151df))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x12b826)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0x1021f43a86d) (leaf 0x14d69328a)) (leaf 0x7e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0xb7d68236)) (.fork (leaf 0x13e2744d81b) (leaf 0x2b5))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x10c611420)) (leaf 0x1c23646a8c9))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xe35bf24e)) (leaf 0x1822c454831)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x13a66d280)) (leaf 0x1fe3ec5d87b)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xd0d9a244)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x124641274)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0xf85e93d0)) (leaf 0x1ca35462885)) (.fork (.fork (leaf 0x14624c42883) (leaf 0x14b8e6)) (leaf 0x17626c1d81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 18] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(inc h 23 6 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(prev h 11 7 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 120 [119, 118, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(inc h 5 3 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 29 4 (by decide))⟩,(bitC h 46 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 62 [64, 58, 54] (by decide)),(inc h 44 7 (by decide))⟩,(filled h 61 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 2 2 (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(prev h 26 3 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 14 5 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 39 4 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 9 3 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(inc h 33 2 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(prev h 20 5 (by decide))⟩,(up h 98 [106, 114, 66] (by decide))⟩,⟨⟨(up h 65 [66, 73, 81] (by decide)),(pinD h 50 1 (by decide))⟩,(cycle h [13, 29, 77, 93] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0xb255d2b8)) (.fork (leaf 0x16a25449885) (leaf 0x1558fa))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x1328b4)) (leaf 0x1ae34c49853))) (.fork (.fork (.fork (leaf 0xce0dc13807) (leaf 0xde5b524c)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x133e6027c)) (leaf 0x1f23dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xc9d8c240)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x11e635270)) (leaf 0x400708de1b034050060))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xf45e1258)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x148860)) (leaf 0x1322240c809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0xbcd722e2)) (leaf 0x1422744a88d)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x13583a)) (leaf 0x1c23746d8cd))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0xe8dca252)) (leaf 0x1722d44a835)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x1438d6)) (leaf 0x4007f8fa1ec3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0xd55a3344)) (leaf 0x1722a452829)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x12964b494)) (leaf 0x1e23b4728ad))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xfcdf225c)) (leaf 0x1d636c6584b)) (.fork (.fork (leaf 0x15222442809) (leaf 0x16c6d129c)) (leaf 0x1d638c35863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 3, 51] (by decide)),(inc h 13 2 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 37 5 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 7 3 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 31 4 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(inc h 19 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(pinD h 47 0 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(prev h 3 5 (by decide))⟩,(up h 78 [80, 74, 70] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(inc h 16 2 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(prev h 10 5 (by decide))⟩,(up h 84 [82, 92, 20] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 34 5 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 21 7 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩,⟨⟨(up h 68 [66, 84, 4] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [49, 53, 113, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x15a29446885)) (.fork (leaf 0x13a23445885) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xfedf625e)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xd75a7248)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x13c8c8)) (leaf 0x1fe3c4778eb)))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0xbed7623a)) (leaf 0x13a2544681d)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x113e2043e)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x12a824)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x1448d8)) (leaf 0x5a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0xb4561234)) (.fork (leaf 0x1aa2d44e895) (leaf 0x188709610))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x109e0c264)) (leaf 0x1ea35469895))) (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0xdfdb836e)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x13f84e)) (leaf 0x1f23dc7a8b9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x121892)) (leaf 0x15a29451885)) (.fork (.fork (leaf 0xf216424819) (leaf 0x11fe3846e)) (leaf 0x1d639471863))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xf5de4258)) (leaf 0x1822e450841)) (.fork (.fork (leaf 0x1021f43c861) (leaf 0x157ea854e)) (leaf 0x15e23c1780f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(inc h 11 2 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(inc h 4 2 (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 28 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 43 1 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(inc h 1 2 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 61 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 25 5 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(prev h 13 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 124 [123, 122, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(prev h 31 7 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 19 7 (by decide))⟩,(up h 96 [92, 80, 32] (by decide))⟩,⟨⟨(up h 64 [62, 60, 48] (by decide)),(prev h 47 7 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x1c2364688c9)) (.fork (leaf 0x1a626c4b893) (leaf 0x153876))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x105603404)) (leaf 0x1e2384688cd))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0xdbdb024a)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0x2d03a0380690cc19024028) (leaf 0x1306594b0)) (leaf 0x400788ee1d83a068070)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0xc4d82302)) (leaf 0x1c23045089d)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x119e2c26e)) (leaf 0x1c237c68861))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0xf0dda3b2)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x150e9a28c)) (leaf 0x3906a0cc19021022))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xba56d2d8)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x63e))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x10de14426)) (leaf 0x1f23846c859))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xe5dc4250)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x13e6754e8)) (leaf 0x1fe3dc778df)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xd2d9e244)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x126645488)) (leaf 0x1de3b4758e3))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x12e8ac)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x3105209411021441004) (leaf 0x1656c3298)) (leaf 0xa213424845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(prev h 24 3 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(inc h 12 4 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(low h 52 [51, 50, 56, 36, 20, 116] (by decide)),(prev h 36 5 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(prev h 5 7 (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 30 2 (by decide))⟩,(up h 112 [111, 104, 48] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(prev h 18 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(inc h 45 7 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 2 7 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(finish h)⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(inc h 15 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(prev h 40 5 (by decide))⟩,(up h 127 [123, 119, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 9 7 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(prev h 33 6 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 51 6 (by decide))⟩,(cycle h [34, 36, 38, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a03402803) (leaf 0x1722dc548a7)) (.fork (leaf 0x19a2b446885) (leaf 0x1766e52a2))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x1025fd260)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0xd95ab354)) (leaf 0x15a2ac4582b)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x12de54278)) (leaf 0x114a27)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0xc1d7c23c)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x11662526c)) (leaf 0x1fe3846f85f))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xee5d53a8)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0xfa1ec3a86d) (leaf 0x14c69128a)) (leaf 0x73))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x11b886)) (.fork (leaf 0x13e2744d893) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0xd212423809) (leaf 0x10be10266)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xe25bd24e)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x1408d0)) (leaf 0x1fe3ec758bb)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x122894)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x13a844)) (leaf 0x1ea394718c5))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xf7de83ce)) (leaf 0x1ca33462885)) (.fork (.fork (leaf 0x14622c42883) (leaf 0x15eeb6294)) (leaf 0x14226410819))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 18] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 56 5 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(inc h 23 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(prev h 11 6 (by decide))⟩,(up h 85 [86, 69, 21] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 35 7 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(inc h 5 1 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 29 2 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(prev h 17 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(up h 62 [61, 58, 54] (by decide)),(inc h 44 5 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 2 1 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 26 2 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 14 3 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(prev h 20 4 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨⟨(up h 65 [66, 69, 81] (by decide)),(inc h 49 7 (by decide))⟩,(cycle h [12, 16, 76, 80] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0xb155b2b4)) (.fork (leaf 0x13a25449885) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x10760740c)) (leaf 0x1aa34c49853))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x12681c)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x13365f27c)) (leaf 0x1fe3e47b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x120890)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xb215c24819) (leaf 0x11de34270)) (leaf 0x1c234450861))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xf3de0258)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x1546a128e)) (leaf 0x11e21c07807))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0xbc571238)) (leaf 0x1ba2744d88d)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x11161b268)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x129822)) (leaf 0x1722d459835)) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0x142e7e284)) (leaf 0x4007f8f61dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0xd4da2342)) (leaf 0x1722a453829)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x128e4a492)) (leaf 0x1e23b4758ad))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xfc5f125c)) (leaf 0x1b63346584b)) (.fork (.fork (leaf 0x15226444885) (leaf 0x14e8ec)) (leaf 0x1ca38c32863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(prev h 24 7 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 37 4 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(inc h 31 3 (by decide))⟩,(up h 112 [104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 19 3 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 46 7 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(inc h 3 4 (by decide))⟩,(up h 78 [77, 70, 110] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 27 6 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(inc h 41 7 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(prev h 10 4 (by decide))⟩,(up h 84 [83, 92, 20] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(prev h 34 4 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 21 6 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩,⟨⟨(up h 68 [66, 76, 84] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [49, 50, 113, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1722d44c895)) (.fork (leaf 0x19a24446885) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x130830)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0xd85a9350)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12ce52278)) (leaf 0x1fe3c4778cf)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0xc0d7a2f2)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x114e22442)) (leaf 0x1fe3846f8d7))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xecdd23a2)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x102a03) (leaf 0x149e8c288)) (leaf 0x43))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0xb5d642c6)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1578fe))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x10ae0e264)) (leaf 0x1be35c698c7))) (.fork (.fork (.fork (leaf 0x1521a418829) (leaf 0xe0dba372)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x13766727e)) (leaf 0x1f23d46c8b9)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xce595242)) (leaf 0x15a2a452825)) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x121e3c272)) (leaf 0x1d638c51863))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xf6de625a)) (leaf 0x1aa32462885)) (.fork (.fork (leaf 0x12621c42883) (leaf 0x14a864)) (leaf 0x1322540c815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩,⟨(up h 70 [72, 66, 102] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(prev h 11 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 35 5 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(prev h 4 6 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 28 6 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(prev h 17 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(inc h 43 7 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(prev h 1 5 (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(inc h 25 7 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 52, 84] (by decide)),(prev h 13 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(inc h 38 5 (by decide))⟩,(up h 124 [122, 108, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 8 5 (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 32 4 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(inc h 20 2 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩,⟨⟨(up h 65 [66, 67, 73] (by decide)),(pinD h 49 0 (by decide))⟩,(cycle h [10, 12, 74, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x119802)) (.fork (leaf 0x1a62cc4d893) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x106605408)) (leaf 0x1e238468891))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0xdcdb224a)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x13165b4b4)) (leaf 0x3e83f07a8f21c83505a074)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xc758730c)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x11be3026e)) (leaf 0x1c237468861))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xf1ddc3b6)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1fe1fc3d877) (leaf 0x15369f28e)) (leaf 0x11221404805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0xbb56f238)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x10f617268)) (leaf 0x1be36c698cb))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0xe75c7250)) (leaf 0x1762cc51893)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x1428d4)) (leaf 0x1fe3dc5f87f)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xd3da0246)) (leaf 0x15229c43827)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x13b8c6)) (leaf 0x1de3ac718ab))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xfb5ef25c)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0x12e23c44887) (leaf 0x1686c929a)) (leaf 0xfa1b42e84d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(prev h 24 5 (by decide))⟩,(up h 104 [112, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(inc h 12 6 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(prev h 36 7 (by decide))⟩,(low h 122 [121, 126, 114, 106, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(prev h 6 5 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 30 6 (by decide))⟩,(up h 112 [110, 104, 48] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 18 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 63 [61, 59, 127] (by decide)),(inc h 46 5 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 3 2 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 27 2 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(inc h 15 6 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 127 [123, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 10 2 (by decide))⟩,(up h 83 [84, 67, 19] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 21 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(up h 67 [68, 71, 75] (by decide)),(inc h 52 5 (by decide))⟩,(cycle h [38, 46, 54, 62] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1f23d45c8b5)) (.fork (leaf 0x340580a012223044010) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x131832)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x12589a)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x12f65727a)) (leaf 0x400788ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0xc3d8023c)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xea1742a853) (leaf 0x11862926c)) (leaf 0x1c237c6e8d9))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xefdd8256)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0x1021f43685d) (leaf 0x1468dc)) (leaf 0x2702e03c04005006))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0xb85692d0)) (.fork (leaf 0x1762744d893) (leaf 0x2b9))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x10ce12422)) (leaf 0x1f23646a8c9))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xe45c124e)) (leaf 0x1e22c454831)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x13b66f280)) (leaf 0x1fe3ec7b8ef)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0xd1d9c244)) (leaf 0x15a29442825)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x124e42482)) (leaf 0x1de39c718c7))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xf8dea3d2)) (leaf 0x3883906a0cc18a30842044)) (.fork (.fork (leaf 0x14621441803) (leaf 0x161ebc296)) (leaf 0x10218420821))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(cycle h [90, 92, 122, 124] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(inc h 36 3 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(inc h 5 5 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 29 6 (by decide))⟩,(up h 112 [111, 110, 108] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 18 2 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 45 1 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(prev h 2 3 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 14 7 (by decide))⟩,(up h 88 [84, 120, 24] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(inc h 39 6 (by decide))⟩,(up h 127 [125, 123, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(inc h 9 5 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 33 3 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 20 6 (by decide))⟩,(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨⟨(up h 65 [66, 81, 1] (by decide)),(inc h 50 6 (by decide))⟩,(cycle h [16, 32, 48, 64] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xb355f2bc)) (.fork (leaf 0x1aa2744c895) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x108e0a264)) (leaf 0x1b235469895))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0xdedb636a)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x13466127c)) (leaf 0x1fe3dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0xcad8e240)) (leaf 0x2c8550a614828c41022)) (.fork (.fork (leaf 0xb215424819) (leaf 0x11ee3646a)) (leaf 0x400708de1b836050060))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0xf4de2258)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0x1021fc3e879) (leaf 0x156ea6290)) (leaf 0xba1340e80d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0xbdd742e6)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x112e1e26a)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xe9dcc252)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x145683286)) (leaf 0x4007f8fa1ec3b86f07e)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0xd5da4346)) (leaf 0x1722c454829)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x129e4c496)) (leaf 0x1e23b45686d))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x12f82e)) (leaf 0x1151cb)) (.fork (.fork (leaf 0x13623c4688b) (leaf 0x14f86e)) (leaf 0x12a24c42883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 25 3 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(prev h 13 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 37 6 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(inc h 7 5 (by decide))⟩,(low h 81 [82, 83, 85, 89, 65, 17] (by decide))⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(prev h 31 5 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(inc h 19 5 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(up h 64 [63, 62, 60] (by decide)),(inc h 47 5 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(prev h 3 7 (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 28 2 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(inc h 16 4 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(inc h 42 5 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(prev h 10 6 (by decide))⟩,(up h 84 [88, 92, 20] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(prev h 34 6 (by decide))⟩,(up h 118 [120, 86, 54] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 22 0 (by decide))⟩,(bitC h 36 1 4 (by decide))⟩,⟨⟨(up h 69 [70, 71, 77] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [65, 66, 73, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x13a25446885)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xfe5f525e)) (leaf 0x1da3346584d))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x124898)) (leaf 0x3a0580a914c29044028)) (.fork (.fork (leaf 0x1c21842c851) (leaf 0x13c848)) (leaf 0x1161ed)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xbe57523a)) (leaf 0x1ba2744a88d)) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x113e2026a)) (leaf 0x1c23746689d))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xeb5cf252)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x144858)) (leaf 0x5602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0xb3d60234)) (.fork (leaf 0x13a25442815) (leaf 0x1568fc))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x10960b414)) (leaf 0x1ea354698c5))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xdfdb824c)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x134e624c2)) (leaf 0x1f23dc7a8d9)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x121812)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xf21842c819) (leaf 0x11fe38270)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xf55e33c4)) (leaf 0x1822fc50841)) (.fork (.fork (leaf 0x1021fc30841) (leaf 0x157ea8290)) (leaf 0x13e23c0f80f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨⟨(up h 48 [44, 40, 112] (by decide)),(pinD h 35 0 (by decide))⟩,(bitC h 53 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 4 1 (by decide))⟩,(up h 78 [74, 70, 110] (by decide))⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(inc h 28 4 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 16 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 43 0 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(inc h 1 1 (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(prev h 25 4 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 13 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(prev h 37 7 (by decide))⟩,(up h 124 [123, 122, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(inc h 31 7 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 19 6 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨⟨(up h 64 [63, 48, 32] (by decide)),(inc h 47 7 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x1fe3ec5f8bb)) (.fork (leaf 0x1a62cc4a893) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x18220420831) (leaf 0x105603262)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0xdb5af35c)) (leaf 0x1da2c4568ab)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x13065927a)) (leaf 0x400788ee1d83a058070)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0xc4581300)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1378be)) (leaf 0x1c237c688a1))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0xf0dda256)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x15069928c)) (leaf 0x790da1ac35061092))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0xb9d6c2d6)) (.fork (leaf 0x13a26c4581b) (leaf 0x2bf))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x10de14266)) (leaf 0x1f23846c899))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0xe55c3250)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x13de744e6)) (leaf 0x1fe3ec778bf)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xd259d338)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x126645274)) (leaf 0x1ce38c638a7))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x12e82c)) (leaf 0x19e32463847)) (.fork (.fork (leaf 0x3105209411821441004) (leaf 0x164ec2298)) (leaf 0x1021fc2083f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 64, 96] (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(prev h 12 3 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 36 5 (by decide))⟩,(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(prev h 5 6 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 112 [111, 104, 80] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(inc h 18 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(inc h 45 6 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(prev h 2 6 (by decide))⟩,⟨(up h 77 [78, 69, 13] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(inc h 15 2 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(prev h 40 4 (by decide))⟩,(up h 127 [125, 119, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 9 6 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 33 6 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 51 5 (by decide))⟩,(cycle h [31, 32, 63, 64] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a02402803) (leaf 0x1722d4548a5)) (.fork (leaf 0x13a2344280d) (leaf 0x151872))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x101dfc260)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xd95ab248)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x12d6534a4)) (leaf 0x1fe3bc738cf)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x11e88c)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x13683c)) (leaf 0x1fe3846f89f))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xee5d5254)) (leaf 0x1f22e454899)) (.fork (.fork (leaf 0x1021f43d875) (leaf 0x14be9028a)) (leaf 0x6604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a04406805) (leaf 0x11b806)) (.fork (leaf 0x1b22844c819) (leaf 0x158900))) (.fork (.fork (leaf 0xd212423845) (leaf 0x1338b6)) (leaf 0x1f23846c8d7))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xe1dbc24e)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x140850)) (leaf 0x4007c8f61e83a06c078)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x122814)) (leaf 0x1ca2a452885)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x12363f272)) (leaf 0x1da394718a5))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0xf7de825a)) (leaf 0x1aa33462885)) (.fork (.fork (leaf 0x12622c42883) (leaf 0x15e6b5294)) (leaf 0xc216410819))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 18] (by decide)),(cycle h [82, 84, 90, 92] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 23 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 11 6 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(prev h 35 6 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(inc h 17 6 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩,⟨⟨(up h 62 [61, 64, 58] (by decide)),(inc h 44 4 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 38] (by decide)),(pinD h 2 0 (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(pinD h 63 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 52] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 14 2 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(pinD h 9 0 (by decide))⟩,(up h 82 [84, 66, 114] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 32 7 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(inc h 20 4 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨⟨(up h 65 [66, 69, 73] (by decide)),(inc h 49 6 (by decide))⟩,(cycle h [12, 16, 44, 48] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0xb0d5a2b2)) (.fork (leaf 0x13a2644a893) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x107607262)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xdd5b3364)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x132e5e27c)) (leaf 0x1fe3e47b8d7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x120810)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x11d633270)) (leaf 0x1c236450861))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xf35df258)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x153ea053e)) (leaf 0x6a0940a805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0xbbd702de)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x110e1a268)) (leaf 0x1b634c6589b))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xe7dc838e)) (leaf 0x1722d459895)) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0x14267d284)) (leaf 0x1fe3bc5f87f)))) (.fork (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0xd4da2246)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x128e4a276)) (leaf 0x1e23b4758cd))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xfbdf03de)) (leaf 0x19e3346584b)) (.fork (.fork (leaf 0x15224444885) (leaf 0x14e86c)) (leaf 0x1b634c2d853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(prev h 12 7 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 37 3 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 31 2 (by decide))⟩,(up h 112 [108, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 19 2 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(prev h 46 6 (by decide))⟩,(cycle h [2, 10, 18, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(prev h 3 3 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 27 5 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(prev h 15 7 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(inc h 41 6 (by decide))⟩,(up h 127 [119, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(inc h 10 4 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 34 4 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(prev h 21 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨⟨(up h 68 [66, 72, 84] (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [41, 45, 105, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1422744c895)) (.fork (leaf 0x13a24446885) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x1005f925e)) (leaf 0x1da374668c5))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xd85a9248)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x12c6514a0)) (leaf 0x1e23bc7386f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0xc057923a)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xa213424811) (leaf 0x114e2226a)) (leaf 0x1c237c6d85f))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xecdd2254)) (leaf 0x1f23045c8b5)) (.fork (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x14968b288)) (leaf 0x60040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0xb55632c4)) (.fork (leaf 0x16e25c49817) (leaf 0x15787e))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x10a60d418)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0xe0dba24c)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x136e6627e)) (leaf 0x1f23dc5c879)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xcdd94242)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x12163b272)) (leaf 0x1ce38c51863))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x12d8aa)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0x1021e430841) (leaf 0x15b6af55c)) (leaf 0x1a624c29813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(up h 70 [72, 66, 78] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 22 7 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 11 4 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(prev h 35 4 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(inc h 4 5 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(inc h 28 6 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 17 3 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 43 6 (by decide))⟩,(filled h 31 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(prev h 1 4 (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(prev h 25 6 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(inc h 13 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(inc h 38 4 (by decide))⟩,(up h 124 [123, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(inc h 8 4 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 32 3 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 64 [60, 48, 32] (by decide)),(prev h 48 7 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x1c237c6e8db)) (.fork (leaf 0x1a626c49883) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x106605262)) (leaf 0x1e234464851))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xdc5b1360)) (leaf 0x1da2b45588d)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x13165b27a)) (leaf 0x1f23d45a875)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xc6d8630a)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x11b62f26e)) (leaf 0x1c23746c861))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xf1ddc256)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0xfe1ec3b83f) (leaf 0x152e9e28e)) (leaf 0x3205404805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0xbad6e238)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xd61342580b) (leaf 0x134838)) (leaf 0x1ba36c6989b))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0xe6dc6250)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x142854)) (leaf 0x1fe3dc6f8bf)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x123896)) (leaf 0x1ce2a453887)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x13b846)) (leaf 0x1da3ac718ab))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xfadee3da)) (leaf 0x3a06c0d019231844048)) (.fork (.fork (leaf 0x11e22443883) (leaf 0x14d8ea)) (leaf 0xc21742884d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(prev h 12 5 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 36 7 (by decide))⟩,(up h 122 [124, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(prev h 6 4 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 30 5 (by decide))⟩,(up h 112 [110, 108, 48] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 18 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 63 [61, 59, 31] (by decide)),(inc h 46 4 (by decide))⟩,(cycle h [2, 4, 10, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(inc h 3 1 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(inc h 15 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 127 [123, 111, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 83 [84, 67, 115] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(prev h 21 3 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 67 [68, 65, 71] (by decide)),(pinD h 52 1 (by decide))⟩,(cycle h [38, 40, 46, 48] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09404805) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x15a2744680d) (leaf 0x152874))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x103e00260)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x12581a)) (leaf 0x1762ac5188b)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x13d8ca)) (leaf 0x1e23bc688b1)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xc357f2fc)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xea1642a853) (leaf 0x117e2826c)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x12b8a6)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0x1021f43a85d) (leaf 0x14685c)) (leaf 0x7f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0xb8569236)) (.fork (leaf 0x13a26c4988b) (leaf 0x2b7))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x10ce12266)) (leaf 0x1f23846c8d5))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0xe3dc024e)) (leaf 0x1e22c454891)) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0x13ae6e280)) (leaf 0x10ea1b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0xd159b244)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x124e42274)) (leaf 0x1ee3bc738e3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xf8dea25a)) (leaf 0x1aa31442845)) (.fork (.fork (leaf 0x12621441803) (leaf 0x1616bb296)) (leaf 0x1422741081d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 18, 34] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 23 7 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 85 [81, 93, 69] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 120 [119, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(prev h 5 4 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 29 5 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(up h 62 [64, 58, 46] (by decide)),(pinD h 45 0 (by decide))⟩,(filled h 62 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(inc h 2 3 (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(inc h 14 6 (by decide))⟩,(up h 88 [84, 72, 120] (by decide))⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(inc h 39 5 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(inc h 9 4 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 33 3 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 20 6 (by decide))⟩,(up h 98 [106, 66, 34] (by decide))⟩,⟨⟨(up h 65 [66, 73, 1] (by decide)),(inc h 50 5 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xb2d5e2ba)) (.fork (leaf 0x13a2644a885) (leaf 0x1847012aa))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x108609264)) (leaf 0x1b634c49853))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xdedb624c)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x133e604be)) (leaf 0x1f23dc5b877)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0xca58d240)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x11ee36270)) (leaf 0x400708de1b834050060))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0xf45e13c0)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x1566a5290)) (leaf 0x11e22c0780b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0xbd5732e4)) (leaf 0x1422744a81d)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1358ba)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0xe95cb252)) (leaf 0x1ea2e45a835)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x144e82286)) (leaf 0x4007f8fa1ec3b85f07e)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0xd5da4246)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x129e4c276)) (leaf 0x1e23b4668ad))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xfcdf23e2)) (leaf 0x3943a86d0ce19832c6108a)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x16ced229c)) (leaf 0x1021f43c875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 60 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 25 2 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 13 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 37 5 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(inc h 7 4 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 31 5 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(prev h 19 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 47 4 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(prev h 3 6 (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(inc h 16 3 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(inc h 42 4 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(inc h 10 6 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 34 6 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 21 7 (by decide))⟩,(low h 101 [102, 103, 97, 109, 117, 69] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [58, 60, 62, 64] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x19a31446885)) (.fork (leaf 0x15a23445885) (leaf 0x1706d95b0))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xff5f725e)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xd7da8248)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x12be50278)) (leaf 0x1e23bc7586f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xbf57723a)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x11462126a)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x12a8a4)) (leaf 0x1f23045c8b7)) (.fork (.fork (leaf 0x1f61f43d83b) (leaf 0x148689288)) (leaf 0x5b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0xb45612c0)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xae12423807) (leaf 0x109e0c416)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0xe05b924c)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1da1f43682d) (leaf 0x13f8ce)) (leaf 0x1f23dc6c8b9)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xccd92242)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x1b216424819) (leaf 0x139842)) (leaf 0x1ca38c51863))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xf5de43c6)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0x1021f43c841) (leaf 0x15a6ad558)) (leaf 0x19e23c2780f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(prev h 54 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 11 3 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 35 3 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 4 3 (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 28 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨⟨(up h 61 [62, 29, 125] (by decide)),(inc h 43 4 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(prev h 1 2 (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(prev h 25 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(inc h 13 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 54 [62, 22, 118] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 124 [123, 108, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 8 2 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 19 7 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(up h 64 [62, 60, 32] (by decide)),(prev h 48 5 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x1c2374688cd)) (.fork (leaf 0x1a625c49883) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x105e04262)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0xdbdb035e)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0x10a169) (leaf 0x130e5a27a)) (leaf 0x1f23d4728d5)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xc5d84306)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x11a62d26e)) (leaf 0x1c237c50861))) (.fork (.fork (.fork (leaf 0x106131) (leaf 0xf15db256)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x14785e)) (leaf 0x790ea1cc390610a2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x11c808)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xb61342580b) (leaf 0x10e615266)) (leaf 0x1f236464859))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xe5dc4386)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x13ee764ea)) (leaf 0x1fe3dc778bf)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0xd2d9e33a)) (leaf 0x15e2a453827)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x126e46274)) (leaf 0x1f63b4758e3))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xfa5ed25c)) (leaf 0x19231c43847)) (.fork (.fork (leaf 0x3105208c11021441004) (leaf 0x165ec4298)) (leaf 0x19231c24847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(prev h 12 4 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(bitC h 51 0 4 (by decide)),(inc h 36 6 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(prev h 6 2 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 30 3 (by decide))⟩,(up h 112 [111, 80, 48] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 2 (by decide)),(inc h 18 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(pinD h 46 0 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(prev h 15 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(prev h 40 6 (by decide))⟩,(up h 127 [123, 119, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(prev h 9 7 (by decide))⟩,(up h 83 [84, 87, 19] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 33 7 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(inc h 21 2 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 51 7 (by decide))⟩,(cycle h [35, 36, 99, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1e23b4588ad)) (.fork (leaf 0x15a2344280d) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x10413f) (leaf 0x102dfe260)) (leaf 0x1a233c6588f))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0xd9dac248)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x12de544a6)) (leaf 0x1e23bc768d1)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xc257d23c)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x116e2626c)) (leaf 0x3bc3f86f8da1ac3384f05e))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xeedd63aa)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0xfa1ec3a85d) (leaf 0x14ce9228a)) (leaf 0xf3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0xb7567236)) (.fork (leaf 0x17627c4e89b) (leaf 0x2b3))) (.fork (.fork (leaf 0x19216428849) (leaf 0x10c611266)) (leaf 0x1f23646b8c9))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xe2dbe24e)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x139e6c280)) (leaf 0x1fe3ec6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xd0599244)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x13a8c4)) (leaf 0x1ea394718a5))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xf85e925a)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0x11621441803) (leaf 0x14b866)) (leaf 0x13a26c0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(inc h 23 5 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(inc h 11 7 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(prev h 35 7 (by decide))⟩,(up h 120 [119, 118, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 5 2 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 29 3 (by decide))⟩,(low h 111 [109, 107, 103, 127, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 17 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(up h 62 [61, 58, 46] (by decide)),(inc h 44 6 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 2 1 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 100] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 14 4 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(inc h 39 3 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 9 2 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 20 5 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(up h 65 [66, 69, 1] (by decide)),(pinD h 50 0 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0xb1d5c2b6)) (.fork (leaf 0x16a2744a893) (leaf 0x15587a))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x132834)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x12689c)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x13365f4bc)) (leaf 0x1fe3e47b877)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0xc958b240)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x11de34466)) (leaf 0x400708dc1b034050060))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xf3de03be)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x1546a1540)) (leaf 0xb21240c809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0xbc5712e0)) (leaf 0x1ba2744d81d)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x111e1c268)) (leaf 0x3e86f0dc1b63284d05a))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1298a2)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x143856)) (leaf 0x4007f8fa1dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0xd55a3246)) (leaf 0x1722c4548a5)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x12964b276)) (leaf 0x1e23b4728cd))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xfc5f13e0)) (leaf 0x19a32c4584b)) (.fork (.fork (leaf 0x1922a444885) (leaf 0x16bed029c)) (leaf 0x1ce38c33863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 37 4 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(inc h 7 2 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 31 3 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 19 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(prev h 46 7 (by decide))⟩,(cycle h [4, 12, 36, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(prev h 3 4 (by decide))⟩,(up h 78 [77, 110, 14] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 27 7 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(inc h 10 5 (by decide))⟩,(up h 84 [82, 88, 92] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 34 5 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩,⟨⟨(up h 68 [66, 84, 100] (by decide)),(inc h 53 5 (by decide))⟩,(cycle h [49, 51, 113, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x1c23745089d)) (.fork (leaf 0x15a27446885) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x1308b0)) (leaf 0x1da3746688d))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xd8daa248)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x12ce524a2)) (leaf 0x1fe3c4778af)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0xc157b2f4)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xc214426811) (leaf 0x11562326a)) (leaf 0x1c237c6b85f))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xed5d3254)) (leaf 0x1f23045c8a9)) (.fork (.fork (leaf 0x104a07) (leaf 0x14585a)) (leaf 0xc3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xb65652c8)) (.fork (leaf 0x13225444819) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x10ae0e41a)) (leaf 0x1ee37c6b8d3))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x12781e)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x137e6827e)) (leaf 0x1f23d45c879)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0xced96242)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x12263d272)) (leaf 0x1ea3b4728e3))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xf75e725a)) (leaf 0x1ca32462885)) (.fork (.fork (leaf 0x14621c42883) (leaf 0x14a8e4)) (leaf 0x13a2540e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(cycle h [78, 80, 110, 112] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(inc h 11 5 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(prev h 35 5 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(prev h 4 7 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 28 7 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(inc h 17 4 (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(pinD h 44 0 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 1 6 (by decide))⟩,⟨(up h 76 [74, 68, 12] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 25 7 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(inc h 38 6 (by decide))⟩,(up h 124 [122, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(inc h 8 6 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 32 5 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 20 3 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩,⟨⟨(up h 65 [66, 67, 81] (by decide)),(pinD h 49 1 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x119882)) (.fork (leaf 0x1a62cc49883) (leaf 0x154878))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x106e06262)) (leaf 0x1e238468851))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xdcdb2362)) (leaf 0x1da2b45582d)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x13e84c)) (leaf 0x1141f5)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xc7d8830e)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x11c63126e)) (leaf 0x1c2364688a1))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xf25dd3b8)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x1fe1fc3d85f) (leaf 0x15369f53c)) (leaf 0x5a09406805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0xbb56f2dc)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0x1961342580b) (leaf 0x10fe18268)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0xe75c738c)) (leaf 0x3643c85b0b416628849032)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x14167b284)) (leaf 0x1fe3bc6f8bf)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xd45a1246)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x128649276)) (leaf 0x1f63ac718ab))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xfb5ef3dc)) (leaf 0x3a06c0d019231862088)) (.fork (.fork (leaf 0x14e23c43883) (leaf 0x168eca29a)) (leaf 0x1aa34c2a853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(pinD h 0 1 (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(prev h 12 6 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 37 0 (by decide))⟩,(bitC h 57 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(prev h 6 6 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 30 7 (by decide))⟩,(up h 112 [108, 104, 80] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(prev h 18 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 63 [61, 47, 127] (by decide)),(prev h 46 5 (by decide))⟩,(cycle h [2, 6, 18, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(prev h 3 2 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 27 3 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(prev h 15 6 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(inc h 41 4 (by decide))⟩,(up h 127 [119, 111, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 10 3 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 34 3 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(prev h 21 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 68] (by decide))⟩,⟨⟨(up h 67 [65, 71, 83] (by decide)),(inc h 52 6 (by decide))⟩,(cycle h [41, 42, 105, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x1f23dc5c8b7)) (.fork (leaf 0x1a626c4a893) (leaf 0x179eec2a4))) (.fork (.fork (leaf 0x1822042083f) (leaf 0x1318b2)) (leaf 0x1e2384688cf))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xdadae24a)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x12fe5827a)) (leaf 0x400788ee1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xc3d802fe)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xea15429845) (leaf 0x118e2a26c)) (leaf 0x1c237c6e8d1))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xf05d9256)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x14f69728c)) (leaf 0x670ae13c24045086))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0xb8d6a2d2)) (.fork (leaf 0x13a26c4981b) (leaf 0x2bb))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x10d613266)) (leaf 0x1f23846c8c9))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x128820)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x13be70280)) (leaf 0x1fe3ec7b8df)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xd1d9c336)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x125643274)) (leaf 0x1de39c718a7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xf95eb25a)) (leaf 0x3883906a0cc19031461044)) (.fork (.fork (leaf 0x18a22442883) (leaf 0x1626bd296)) (leaf 0x1c628c31823))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 57 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 12 2 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 36 4 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(prev h 5 5 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 29 7 (by decide))⟩,(up h 112 [111, 110, 104] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 18 3 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(inc h 45 4 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(prev h 2 4 (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 39 7 (by decide))⟩,(up h 127 [125, 123, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(prev h 9 5 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 33 4 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 20 7 (by decide))⟩,(low h 98 [97, 100, 102, 106, 114, 34] (by decide))⟩,⟨⟨(up h 66 [65, 68, 98] (by decide)),(inc h 50 7 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002403004) (leaf 0x11a804)) (.fork (leaf 0x16a2744a885) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x108e0a412)) (leaf 0x1ba354698c5))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0xdf5b724c)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x1346614c0)) (leaf 0x3ec3f87b8f21cc3585b076)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xcb58f240)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x11f637270)) (leaf 0x400708de1b836068060))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0xf4de23c2)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0x1021fc3e841) (leaf 0x1576a7290)) (leaf 0xda1341680d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x11d80a)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x11361f26a)) (leaf 0x1c23746a8cd))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xea5cd252)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x145e84286)) (leaf 0x42004)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xd65a5246)) (leaf 0x1622a444829)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x12a64d276)) (leaf 0x3d83f0768ea1c83305606c))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x12f8ae)) (leaf 0x1da334658c5)) (.fork (.fork (leaf 0x15623c4688b) (leaf 0x14f8ee)) (leaf 0x15229444885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 20, 36, 68] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(prev h 25 3 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(inc h 13 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(prev h 37 6 (by decide))⟩,(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 7 6 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 31 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(prev h 19 5 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(up h 64 [63, 62, 32] (by decide)),(inc h 47 6 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 28 3 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(inc h 16 5 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(inc h 42 6 (by decide))⟩,(filled h 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(inc h 10 7 (by decide))⟩,(up h 84 [88, 68, 20] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 34 7 (by decide))⟩,(low h 118 [117, 114, 126, 102, 86, 54] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩,⟨⟨(up h 69 [70, 71, 85] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [66, 68, 82, 84] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x375c48988fb11fa23a446e80a911a5375e6e98dd11b86371c6378dcb1b8225c46ee897312b6376c4a3892d1bae22644558dd91176232c46f4ddd92c2257c3ea89029bb725844af89350fb624da6eccdc31b8e31bc6e0896112be24b4497891b123a243c47c8dd7113222ac45d88cb11b6234c46a80d508da1e026ebc91d123625844af88911126035c23787809ba3374c6e8895c9ba7253c6cb89509ba337446e58dcf1296253449a89371ba6237447e8c6d125a375648d87d7123931b663689129ba724dc49a88d30f9e23526e7cdcb1b9e238a6e5cdcb1b8223326e5cdcb18de22f26e5cdc71b9622b26e8cdc31ba1371e6e18dc71135370e6e18dc5110d370e6e18dcd1b7e21c4439886710d22164422883f0f5a21026e8cdd11b8e372c6e78dc118de24cc63689131262247448d889b115a22f446688e311fa237446f88d311aa232c45d88ab1132224444980d908e61e02636cdcf1b8637146e38dcb18de370467b8c6d1b92238443888fb110e245444d88f7115a237445e88cc9b9f373c6e088ce9b9f373c63788be9b9f372c6e788ae9b97371c6e5889e9b8f371c6e288889b8f370c6e388769b8737346e1885a9b9b214c6c888549b9337244814dd19ba237046378dcf1b9637146e389171232240c67b88fb18da238446788bf115e227c44488751b93219c3dc886898db240c46987cd11a933de48188e90fa223aa6e8cdd11b96373c6e08c6f1b8a370c47f890111d223ac67b8889113e22bc45f88cf11c2238c46988cd117a22b444d888718da216c43880ab10cd31b64298c6d10a933de6e38dc310ea21dc434885b19ee21526e8cdd11b8231bc6e78dcb1b8a371c6e18dbf11ca239c46988cf117e22bc44e889f1122222443a887710ce217400b883f1089372e6e28dcb1115371643f8d93110137466e08dd111a137064618d9d118937466378dd1118131be4598d95116937466e78dd11161373e6e78dcb1142228c448888b10fe31bc4404dd19ba2373c4524dd19ba237044474dd19ba2371443e4dd19ba237244324dd19ba237344284dd198c6318441e4dcf9b82372c4464dc19b8a370443d4dc59b9237144314dc99b9a37244274dcd98c2317c41d4dcb9b82371c43c4dc19b8a37044304dc59b9237144264dc998be317441c4dc79b82370c42f4dc19b8a37044254dc598ba316c41b4dc39b8236fc4244dc198b6316441a4dbf98b2315c4194db99b7230626decdb9182d36ee60a8db98f2a304a6d6cdad15a536de6d68ad09b6b36b45674db39b5a2b326d8cdad159536be5648dad8f1a2b1a6d5c0090ff2002a6d4c0090fee002a6d3c0090fea002a6d2c0050fe6001a6d1c0050fe2001a6d0c0050fde001a6cfc0090fbe002a6cec0050f96001a6cdc0010f8e000a6ccc0010f8a000a6cbc0010f86000a6cac0010f82000a6c9c0010f76000a6c8c0010f6a000a6c7c7970f1e1e9a6c6c7950f1a1e926c5c78f0f2e1e8a6c4c78d0f2a1e826c3c6f100153616377800a9b071bb40054d818dd6002a6bfc6e9001535f6373800a9af71b940054d798dc6002a6bbc6e1001535d636f800a9ae71b740054d718db6002a6b7c6d7001535b636a800a9ad71b4c0054d698da2002a6b3c6cf0015359600586cd0011358e00586cb0011358600586c90011357e00586c70011357600586c50011356e00586c30011356633a80069aaf19cc0034d558ce2001a6a9c66f000d354633680069a9f19ac0034d4d8cd2001a6a5c64f000d352632680069a8f192c0034d458c92001a6a1c645000d350632180069a7f19040034d3d8c7e001a69dc63d000d34e6003863b000934de0038639000934d60038637000934ce0038635000934c60038633000934be0038631000934b630d80029a5718640014d298c2e000a693c5490005349625d800a9a4712e40054d21896e002a68fc4b500153476259800a9a3712c40054d19895e002a68bc4ad00153456255800a9a2712640014d11885e001a687c42d000d343621580069a1710a40034d09884e001a683c425000d341621180069a0710840034d01883e001a67fc401000533f61ff800299f70ff40014cf987de000a67bc3ed000533d61f5800299e70cd40044cf186660022677c331001133b6197800899d70cb40044ce986560022673c3290011339618b800899c70c540044ce18626002266fc31100113376187800899b70c2c0044cd980120c240054cd780120c1c0054cd585ae0012669c2d5000933461698004999f0b440024ccd859e0012665c2cd000933261658004998f0b240024cc5855a0012661c2ab000933061548004997f0a9c0024cbd854a001265dc2a1000932e614f8004996f0a740024cb585360012659c0050532001a658c005052e001a657c005052a001a656c0050526001a655c0050522001a654c2830001329e1408000994b09fc0004ca3832a0002650c1930001327e0c88000993b063c0004c9b831a000264cc1050011325e0818008992b04040044c9381fe0022648c0fd0011323e07d8008991b03e40044c8b81d20002644c0e70001321e03d8004990b01e40024c8380ee0012640c075000931fe039800498fb01c40024c7b80da000263cc00100d6000a63bc00100d2000a63ac049000131ce023800098e301140004c6f80860002636c029000131ae013800098d300940004c678046) (ReplayFast.packedGroup 6 0x1e1c7d0c7351f353e7e123879c9f3b37146ef4f8d8f02016c7c64f9b8ef61e6a7a8c78503523d427ccc785021e3dd27cbcad50bae2b5a7cacaeb15da090c126879c9f270d640e24f91835238027c7c05d1f1b024c7894f8b8efa1e6a7c4c19f0ab21e2a7c3c51f02be1e227c2c79b0eee20843be4f838c2a1e4a7c0c7770f353dfe78980930efd3d763c08083018203827b1cf631eb93df631486b69ef71e4c13b87b104f93de63c187af03093dde28e85070f06066c0c34f75838e1e127acc0f51eb23a7c79ccf39013e02d27b9c6910d753dc63c280811ca53dbe05f80c51b113db637d86250e413dae098812b1b193da637e8f6787461e6279ccf2b01661f2479c4f658f0a06a40e34f63842216cc3c44f618cf21a2c35d4f5f841e084c3c58f5d8b6a1e1a7adc06501bd3d6604b807f01753d5e39987529eab032c7548d889ea71aec6a286b69ea3043c7004f4f887215942c04f4d8efe0fa440083e29e971c9440b871e9e93393c1a287830a9e1c727a3cf050e3d3d1637a8d8e9e8718943178f4184e61e4a79fc13b1b193cf624a87809e43393c1a28f210e393cee03f8f39811a362279bcf3507121e6a79ac7590f320e1c3c44f3384ea1e4a798c0e30f013cbe315828d0f213cb617b8e509e5702d43d580b89e53077c3c34f27898e14ea792c1f90f113a0e74187989bcf1e0c0888de69e470bc417282ed0d6e3c8631287929e3f08cc1394f1d9926363278dc79304ea1fac13c4f198cb219446c54f178f021244401848e9e2b1e0c0c08189192633ac6c64f1381be1e02788c3c70f313c3e146871e9e1b09643c84f0b8f02124440484949e130f1c1124f07868a0e8a782c7090e0a363a781c6b70d721a043468d8a9e0307743c34eff8f320d147614efd88ae11843cf4efb8f023ae46c5845d09213be63cc835107493bde25484a5044d3bd63cc8351074d3bce3bf84110b8e0f82778c799077e0df4777c3a70fda0e92776c3bf0406089a775c70b0e0e363a761c79905b63b0a774c6671dcf0b1c3c84ee583b61e1a771c7910b8e0fdc31085e89dab3b545be4ee19daa2dea769ced317b53b7e7698bdc9dbb3b545bf4edb9daa2e0276cced317bd3b5e3c0867b08ca123a76acb771b462de2769cbd71b522f62768c7870416076a767c799070a0e92742c50f1d093a4e7498b949d9b3a4c5c94ecb9d262e5a764ce9317313b1e0e187849d8b1e04245848f1a8634046c54ec386f60e8a760cda31b113afe6d3830c9d7b1e04234867d091d3aee2d487889d7310dc2228d8a9d6f078c3c34eb58d0e1e6417787929d6736841a782a29d631e0c29d85451b023a12757c78506a2070a756c62f0c523aae12f87909d53119c06687889d4f0e7c3cc4ea586fa0e8a751c25d0f213a8615e82b51b113a7e15c82b11b113a761d287989d371cac74cc3a10f313a5e27481370f0d3a560ae833d03053a4e5c78da51721396628e8e589d230c7c1864e8f8f1603d41124ce78f06339c678818699db0ecc67683b69d1b1dfc045811b00393a2e3478d8a9d1319f43428d8a9d0f1de43cd4e858a0e363a741c34f073d39f66d386f71cf93a063cd87751aa61dea66fccdf1b1939fe01983f90efd39f62ea86d89cf7101424a4e798d12362a73bc0870f0139d62c585850f1608043c34e738a12144c6c74e718d1219ec35e4e6f8e761cdc3c3836d0f3539b61be83a49cd70bc417686b70c421e4a734c2ef073d399e17282e30f0210643c94e6589ae130c6c74e63899612fc6c74e6186fe1d643cd4e5f82b205746c64e5d8cca198c32f80b300721e4272dc3b90f35396628f815b1b1e395e6d48d8c9cab1c243914e53838a1e12728c3b70f35393e1a386fd0f05393613087909c971cac1ad87849c9331546324d9b9b362d42723cd9b169d39166cd8b4c9c87366c5a54e419b362d22636cc6d141538fe6368a089c7b31b45034e3b98da281271ccc6d140538de6368a009ba337444cb4dd79bae260271acdd712fd38ce6eb897c9c63375c4bd4e2f9bae25e26e9cdd312b538b66e989589c57374c4ab4e299ba62552713cdd312a5373e6e789489c4b373c4a34dcb9b9624aa711cdcb1251371e6e388f49c43371c4794de59bca236270fcde511ad37066e088c89c3b37044634c6f98de22e270dcc6f116d370e6e188a89bbf377c44b4e199bbe22526e2cdc51109385e6e288829b9b373442c4e159b9a215a6dfcdbf108d384e6df88449c23315c4184e0f8f2e1cfa706c7970e59382e3c785fa9c131e3c2ef4e078f2e15ba702c7950715380e35b86b91a7e20ac6c54e0183921e126ffc0210efd37f60f087869bf708040f04df98c521c7a6fbc4df09ca363a6fac2270f1537ce3c7877f0f2608fc2ee4df18a0637be27184ef1b1d37b63c886250c5e1e4c11982589bd7189437d871c9bd3043c6f3c19b030137863c280870389366e5a28d9b168d31b64fe8d9913fd373e6e5892f1b9e31b26e5cdc71b9637826e7cdcb1b9e23f26e3cde51b8e236a6e5cdc71b96237a6f2c8d311aa378e04487810886023c3bf4de191f2243c4888cf711e5371e6e38dc11195371e6e38c6f1175371e6e18dc71155370e6ef8dc31131377e44888931bb337643c0841308361dfc03187829bb3017c033877f082e1e0a6e8cdd71ba2260a6ebc9751b3e25da6e8cdd11b9e372c4b8895f1bba)) (q (ReplayFast.packedGroup 6 0x2da4821504596ce41127eecb651fb941ae5b1906a9b5f2acc6d7504ba09640d2826d04d208d413e8279048a0e741cc8375075a0ea3f7a836d06d14fa41c283bca5520ed31b663690369c7f38fc82b4e3d9c7a416271dce3b20f938e671c907e9ec73d8c4f38e369c5f258c7174e279272389a6e1cdc31bc9386e70d8e1e9b87370c6e04e1b9c3638726e1cdc318dd386e70d88a71c3221ac70b4e159c2a384442150ff9c961e6287ecc5118a63922811c6792045409e26d90269e0739c47814e6b85ca39aa846d08d0f053eae6d08faa9eff10647bf50fb9fa21e127ffc2031ffd3d3e7a787849e133c243c54e919b4e3a4274ace950f0537b63148dec9ff7378c2234f359e6a3fea776ceed0f1533b6676879aa1f3367403e50f79b560cda87ac1fd0f1143ce0fb8788a1e30ecc3cd50ef8b5a1e226cccd990a9543b62a18782a1d715043c150e98a7a1e0a873c53f0f05365e6cb849aa1cb168c3c450e38b4a1e22870c5a70f11437e13c8792a1bb060c3c150db84b61e4286cc7750f35435e2488780a1ab16ac3c450d3891a1e026c9cd93080543466d28676a19f367c25e50cd9b3a10c2865cda3055d43261da879aa18f17b43c850c59b4e1b62861c3e30efd383e7378e0e9b2b365403750c1830e1e0a85fc1890f0542f60c08782a17708ac3c550b984521e2a85bc2250f1542d6113878aa1670e9c3cc50b18a8a1e0a857c48f0f0142b62458780a157124c3c050a987d21dfa853c3e70efd42962c08784a14703843c050a184ee1e4a84fcda10545427613e8792a13709ec3c95099803e1dfa84bc01d0efd42566ca841ca12717ac3c84d758bd21e426c1cd831ae939660b08e58a12306bc2b58786a11f1e2468d8d1d0b55423608d8180a117184c3c94e61811600c40594f379e6e39843c44cf999ea33e428150898a9e1c747a586f91e09421e04b809f1b1142166d08646a1071c34387879e9ffb18a438e4d759aea3ff26e6cdcd10dd42066e6886c9ec73d8c508507f9ec6284a83ecf63142941ee5358a6ea0f329ac538507794d629b283aca93152d41ce5498a98a0e32a4c54a4fdf9fbe2a9a837cfdf155141b67ef8aa49fbb3f745b8506b9fba2dba7edcfdb174141a67ed8b9e9fb33f645e850679fb22f4a832cbe117c5418e5f08be49faf3f5c5f650619fae2fba7decfbd183d417e7de8c209fa73f4c614505d9fa630aa7eacfd51875416e7ea8c3ca0b33d8c50b50579ec6286282aca6b14e5414e5358a74a0a329ac53b504f95262a6a826ca931539412e5498a9ea0933f7c55550479fbe2ab2822cfdd16e5410e7ee8b74a0833f6c5d1503f9fb62e9281ecfd917a940ee5f08be6a0733f5c5f850379ec6286a81acfdf155d40ce7ea8c3e9baf375c4c950319f7a308a817cfd3185940b66eb89949ba337444d7502b8a2e142c6c74cbd998a32f405c502986920d2c6c650278b9e1be436c502587aa0f3c3cf50238efe19fc2e3860f1b160f843fe83e6a04300e401d85e8a03f1e0c0328345030140767b781f89a8f1e0416e80c501c135163cd8d451a8e1de280dc7851bc2021c0e680b8a0333e2438e5017839a1e1a7bfc7811bb210547bf50159e0a1c8a806cde32019404e39a879aa02316343c2500f8a9e1c72806c57d0246070a805cf17091e1dfc6ec8feca01337642078fed0efd401e0488d889bf737ec3c35005830a1e0a801c36306ed400610082289fff0804102879b0f0e1cd43bc4ffd9a36363a7fdce6f075a1df2685cd051d75341e6838d0b1d753fe66778d8c9fef1e0c264840f1b7d3fd67578c911ca53fce312879300ba3fb27f8ccd11b113fbe1d5879b1cde3f8c3bc4fed8c4a3d0c11987929fd711742328d8a9cfb134c73e4fe982361dfa7f3c55d0aae08a27f2c3e50efd3f8e10685bf0f0d3f8626684c71d8d389613182670f39373e1bd83b69c271e1440e85809b7f14ec3c14ddd8f06141c2a14dd3894a12a41124f5d8f023d740708dc5819236226efc3f507f20fdc3c8808701de0b040594ddb835216243c34dc99b92242a6e8cdd11baf375c6ed8dc71bca37046378dc31bbe37146e6886d10ce374c4b6895f1c4202b44744ddb9bb6372c6e9896d1bba242a6edcdd312de38b44b68ddb128537266e48cf71c4224326e4cdc91b9a21b46e28ddf1b8631bc6e08de519ee23ba6e6cdcd1b7e3844417882d1c2620fc3d488409ba7374c6e78e23123a246c71289350fae24da7b1cf630f06283c2a88a0c9ec728347c48a0e9fbf3f7c3c48f630f162a8c1028aa09fbf3f7c3cd8aa30b7a2a827b1caa31ec62a827efcaa31ebe2a827eecb6b1b422db27edc7991fb61e045cd82f117393f6e5ce8eb517353f665e68da7179d3f5e5f48dab17d53f567ea87890f3230e47308c369fab30e479b8c369f7b3ef43cc4fd3984a39bc6134fd1835207127e7c1c30f093ede0328fb69f9b392c1cf4fcb826a04bc3ce4fc995aa172456b4fc795d62bb42f385e30f3d3f1604d809d0f393f0e6d28d8a9f8315840db87869f7f31346274fbd9836392c60e4fbb83f61e227dcc12d02521e727dbc34503093ed61a08d8c9f671e140e18e0106b206b46c44fb182e606fc7894fa19f421e6a7d7c985023e261a7d6c1890f7e061a7d5c09505453ea6069830107213e9e4cc84e913353de63c18f79030d3e961f0877e9f47080c10082050f36) (ReplayFast.packedGroup 6 0x3ada8a9c6bd104e1ae278fcf1f0f25346668c8d1721a9454626284db1e09405626584bf20293f2e7e58722a29f3dac780514d9ed63b928a5c77f1fca201c85451498f12424486a4cdf992a337a898cdd92261451e2e38d74a28b06ac700514383563dd28a0c7350f0d44fe7828724a26b1e6c37b8f050e3d370e3798d8e9db3363c78287311f3538666628eb69bcb0c8418e8d8ca0bf2ffc3888bfc9b9b3ef46e68e291c66263c82f8e2f137238c471c8de51c6a26444d389bf1bae38b44d689c11c3e276c8318e191db2275c81d8a31145a370c5248a4514823a4c8299055224e3b747658ec920ea440476d8db11b662b8c5708adf15f62bdc5798b11161a2c248248b29164a44d289ecd1f07aa348c1e79025210636627e5c8290e3d3ee67dc8fcb1b1944ee2878d8ea2732c6c2fa8b18a26f2bf457c910516222c345938b23226b411c81a8b5d16b644248358bbf1fbd44ce0a88d8ca26314d485e512f806a1dfa896cd111b1539067208b56a2572c1c5905129960e2c7283ccadb15dd386e70d8af49b5f2b6c57a5069a0d236ba836d06d1b5d3b7e76f9078a24f28f483c50779dbe41da892ca3d20ed3f5e7eb8a229ec73d8c5114dc39fae28a281cd039139d443e4da89ce9fa740e44ea4e31936a2752766c98b133d38be4c589a49c4f389c7174ed59daa386e70d8ecd20d341a4769ced31dbf3b7c76cced91faf3f5c830d061207340e47decfbd1c62417e82f8dc91fa54006800878a9b9b37348875081a102370a886d0812219371e8408dc6a06342048185123a102443a76ad0811da9386e8408e1a9d9b42047665069a10241a2769d0811da53b7e8408ede9db3420476c4fd7a1023f5a830d08120c140e684090389f7b42047de4e31a10238c282fd08120bd3f4e8408fd29f3b42047ce505da10241726e4d0811b91444684091109c43420471051218d361a6288fc69b0bf9447638a85e0a2371c5438051198602010288bc371024d44561c780d0a2271d6c2b84dcb871a04fa6e3cdc71b9540c66e39030a21f371c49251119b8e4442710ce21221d4436710910c9f3b3e74490505da0ba24826e1cdc3124144467ce8926a21f4174493510d9b86249a6e4cdc31b9140ce8198c48a21740cc6234db9980a36e2838cc0720e141f66029070a07b40f45fd4fdf9fbe2fea821d04320f941be837907ca213410c5da5107a0de2ed26cdcb2d1b3541265969048a20b2cac824510396022c52880caff162938465808b169b5b36b4574504b9b5a2b9a76ecedd15cd4146828904a9fb73f6c8254e93a0a23a4a70bcfdb1d25386651a8a4c98df28cc5264e1d946a293a6e0ca33149d31b64ef8c6c9c3f2784636506593c241926e8cdd1138d38b66e889c49b97372c7164e239c4638b2818cdcb2061379671190309f3b3e744834dc39b86241a82ecdc320b938de6258c4e9c2b20fc70a507f90823852817c83f205d415e420902ea0cf419c5fc4fd99fb22fda822d04520ad41f68228bb6a0d741145d84fdd9fba41aa82ccfdd1759415e7ee8bb2a0d741ac5d75037a0d62eaa6e1cdc311dd371e6e18dc69f3b370c7ce5033986a40ca82dcc3320b53f566188fd49b7330446dc5071981e36e26decc0d1b7936ee6058dbaa07b2f1481e4fdf978640f2821cb61208541be5af90429b372d0c6cd50499682366a723cb3f1c8d411e59e8e469c8b2cec722503596723912721cb371c853b8659a8e429c832ccc7204ed59daa2bc270dce1b15b93b5670d8ad89b5b2b146d64edd958636b26dbcac11b6d3b6e55f8db69b6b2af46da4db1957636d26d9cab91b653b367668db09b5f2ad46d84e1b9c3636ba766ce1b156d412e548904a9d272a3c825504d951a4132765ca8b2099413e544904e9d932a1c8275073950a41ca83aca8320e541a68349074a0db29fc83a4e1b9c3641b2834ce1b1501414653490509fb7299c828505394ca414a820ca6320a541565309054a07f297c82a507994ba41e283dca5b20f13b4e769907aa0ef295c83d4e1b9c3641da769ca591c37386c51d4edf947e386e70d8a209db3386c5124c6d93f231b2832c9fb18d938fe4fb8e3ea0c727d471f4e3d93e638f281dc9f11c7938ee4f78e3a9c7327b471d4fd79fae38e27b1c9e91c71386e70d8f629faf27ac70dce1b139941864e88e1b9c3626ca81cc9b71c37386c4ce4fbd9342386e70d89889c63386c4c64e3592d638d2719c9691c65417e82f8e309c5f25947184e1b9c3638ba82fce1b12cd38b64a28e2ca063250c7164e2b928238aa714c93f1c553f4e7e98e289c4f24ec7144e1b9c36389a7e9c93d1c37386c48f4dc99c36248a6e3cdc71b9138867108dc89c37386c482505d9212386e70d88ec9f3b386c4784dcd9b9a3e72840d0811f3939266298e489c2b20b470a502f905e38526dccdb9205d36f66de905c9b7736ec7e94db99b7240c26decdbd20bd36ee6dd8fbca07b40f481c5067a0ce41827eccfd91fad40f681e903aa0cf419c8314fd99fb2419281ed03d1db1419e8338ede9fb33f64769503d979640f2833cbc920cd3f665e38fd8a087410c81f5045a08a41027eecfdd1fb541ae8359068a087410c7645045a08a3b2a7eecfdd1d2541ae8358ecca087410c5c65045a08a2e2a7eecfdd171141ae8358b86a087410c76d5045a08a3b727eecfdd1da941ae8358ee0a087))) (q (q (ReplayFast.packedGroup 6 0x49763c2811524b937369208dcca5771e0c0ac810b217d4ae635d88250d794ade8568d01215d4ad63c0840f1e2e42b46aa91d8a567204c85252b189823c12957c78300c24232956c781081e10fc8564cfb99f61e7a72dd0291cb54aae7468792a553167485251bb8f0e0bfc17e91baa287042c8a1510995fa2c4482491f317722be493f8b0d16362c64594826d208e36345ae915522114a9e35d87610e4949fe5dc927ea54b05747dd52a382d62792950c23521894a0e1a19282a53f2bb43f38aeaa35b128c8d6529d95aa08fc56b529b9fd6434a94cc08b02363b1a94bc78b07824a5610590b4a503080485a5175943a424450f510995e644245848fdf164a45d28efc9b1238640c471a8991134e26f44eb903b1456291481f8ec91b622b848168e2d1356270470f8c6f1c2e3b744ed9063145e29248208ecb1db62b8c88189030142027404d88eb24c644348ef92809af32bb48aa8d8d1b3e363c6bc8502a5271f640ff5291923a119c48d5189a0ea274c8c4907aa51f266c6d58998a51b28740d78a1ea3bf477c56f5189a3122902945c9cb1cb2272274ad0dd1d2a05646c65289974e2ea4943c2ff05fa3622942d1f324be2ee457e8b1120924a048e7927d963649f458c5283863e0d4c08e8ebea5032ee492f927fa3e644da93ec26d1b1949ee47480a111d549e6520907a9b2b00dc6ca527796361fa458c51dfa3be36ca93ac693093a1aea939c31f1b1947f6387870d093a47f2938c7050e4949be73c86baa4db3e0438b86bea4d740bc1ed8e14a4d31e1408b8ec6a4cf2b542e88ad69d47436c3f28ea2a4cb39e478c86bea4c72c6c58c826f04ca1e72930c785021e3b1a92fcb550c5e2d4a92ec8192149496e7c08d711d0d496634f8f8aa4af0d9c79452558bb24312929c99b1bde2662928c7890e123c148b7856321a9493e8b591d6a49b082c3c3524b95da09245754df19cfe37c2924c62f0c5246fc3c852479cc21e42922c76f0d7d490e83a8b5b1b6640d456f8b2515e62c22920d02f07ba385291fc1af21a948f68b684cd0f0548ee2448f12a4731d8435f5237902a140a91acf130fae0392798cf310f7a428a919c3191b1948c626084d3245f3c14391522d94824852915cd890366394a914c6931b2d489e1628790a44b0fdc73f8791058a02ca911c1cd017548866618d889b2b0a2c6ca518f806e463a6f2cde50f21487e58d826d1631487684380b8a43723a422588eaa3bf41d4714907b1c6629044c78a271346477a90cd08719c53b468438ed0a42f08c46c652079482481a90ad07b20e9484e6cf9028a4231e1c8438f2906d63622900c4692401483e7868cdd1b1948360d68f70a41716243c352098f06016c8464dab9bde36ac8af5207a0f641d46d95205a10e1e1a8e1d1c310cd480e774865b0172362c6d29086a36b476422091b4a343421c8d052019eaa117c6d18d8aa3ff436438d86bea3fb128c3cf50279b4e409a8fdc81f0ea547e62e69084a3ef00e475080b2a3eb014402b879ca3e72e9c34a8ba8a2f313248bc8fe0a3e340ac3c481a91f7533a6674909aa3df37640bc8dbea3db028c6c451e9a3d242ba8f5c7811bc6022c856840f0efd47a629590e2a3cf3a148ea8d8ea3cb3a1487051e38e621d4a8f0cfe30f353f0e2268fc31b11477e4dc89d31c71477658d82691631476e38b86a31f15476621a84411b1546062608d1b0a3614648c08502a3ab1e247f591d51b15475e3c991a9237e1f9479951d58ada43ba797cf2f21413d361fb8f4d1a3e140a8e9c79b1d7643846908ed8a3931e6c22e91c91fd547468e48d8aa39f2be45868b29208e2d748848fdf177e41ac5ad903516462c9458d8b19161209a45798d8915da093c57551cd974e2ea417a82fb1b11472e3128e5d0d6d40863c08785021e021c7c68f131c021dfc03281cd0f26466c05c80bb0f223ba431185c72041472673c87331d0d471e310865f0d6d47164818b83016637348e1ce7f10d1470632b8f56a37f1e4c8508f41045e46a2652cf331e8231cc652879ca37b030c84351bb9b12421c0d68f28a373176c7a151b78ca6196c7f551b58ca6459a8d9c1af0352438a8d3cf050982469a8d8c1af03523aea8d3cd830a36469a8d7cd830a0546b62059094a357138428151a9813a026c7129086a34f140c8d2c3f307e2420a8d1cbff20522ff28d0cce31b19467e3c08d8b1fd610d479e519d8cbe3df28cdc0b90f6e02ea8ccc09f056a02e28c1c7890352460c7b251978116046c7005195882242aa8c9cfeb0f12362c0d4845f1e494646234845f1b15463e016879ca31b3e546e64e8d8efe00c411980611d19462e3bf8781086a42ac68690a8a31338e45135187a1761f8c85b5185a0fa442a8c1c1671f7546061f8879ea2ff2b5411a8ad6a2fb272c0af89c8a2f7156c316871ca2f3022c3bf51779aaa362a8bad035177e2d6c83551739f121e0a8b8c7811ede428a75fc2311d7d45be28f851d1b1d45b6268811f0f0945ae117909ea2d339e48a951679cf21af2662c9cb2056272263ecc7d198a36227e0ca1d1f82287a8abcb1b1632455c2f9879ea2cb2ffc7758bfca2c7266c09989989cf31a3473c5161814e02946c4515f9d2e3cfa8aec4c109a63c128adc79300c23c7a89dd0ed1bba44ea8acc91d018e246a8abcb1b0bee2c628aacaed04962baa671cf2919c6) (ReplayFast.packedGroup 6 0x39420792d319a608d479951f58f261dfc3c184c913c6421c6d280a111d6027c8e1808712be376474d823523ea326c65090f721e63cc48c991d9092e39d43578f4aa1ef27243c9917f0efe13244c39253166226c492f91f317e6036c0648f6f19a624dc48e8a79213a43dc3178d791b9a42228fac793013646a48fa828521393a6e8538d031f494b262c48787210e369405088eb013e026c2c68a39238615741e4925f25960efc3cd91f31772021c7f982231562065c7d792c90f26463603291d6a5931dfc4d88ff317e6257c37d86f30dee3f2c7cb89e524a63c1438484c124824b242818d0123b2360c48e89371eb63c4c8b889cb165e013c53c918ca35f3a0475087910c520fdc8d7871e9d031e4c05c80b3210e492473f916b213e08f46ba4ff39c9e1e628dec7530eca3d2a76cced90f35472e2c991ca99f748f4260901f1b1e1bcc3c94d1b9a36347c68e84e1215233ec8724d11a1c2343c86a4d0d9a1a344475d51b98f123a1486a51758a5e019491a90e09e23021c7a88f10a59f1e0c087901ea58706bc2bb8e52a397163c8e54fe385da1e4a968cf5f1af636046be86f31f464b428e2d08725a947868598f6706b20b7484352d1a1c21e4c17692d09ebf3d7c8f051cba176472c10085890f0d472e3cc91cb0df61be437a8817238a42dc72790bb0fc61e6c7f18f11258548e66ec9234a5871e243c982ed010e0f2472e87e30f363f8c961877f005e017408b9235212e474c11987910c5248e46fc52c3a5861e4c17680871cba0f1c3f1879b1fc6103c96752c38f260bb40438e5d078e1f8c3cd8fe31e26376402e92cf0efd39d638491511d614b3e3cd84c91d621c2439887531f36392c9674f118f121bec3c982ed010e14bc0878065246a43bc84885751c01472e8e28087216e1e641e48e5d1c9e0f1c85d87e30f363f8c3c1810f203e1e4c8e588290dee1afc7888e7525853c463c1810f21821e6c3c48f11103a15d43a987310ebe45bc86a4f118f12043c04392611c0240841ab909108e2396487751c5a16e42ec55891c50f323c4410085890f0d3c4660487e30f36417c7248e371e2230bc621910b20fa1bec3c982ed16621be437a8e4f0a9e3f8c043878914f245d48ef91b90efe017491a80e523a63cdc74c8e4b06b216243c38207237a1d4c3ae8f4b1bf23fcc3c851b98f121be42a7879b1fc6103c26485890f0e081c8dc90b11d62141c3848731211243647408f9b0d1a1a8c2cf91d9092d46e637c86f50b121e1c3c486fb0f260bb4727879b010e14bc032923501ca438479b87571d32392c1ac858d237a1d4c7ab92db0e621d746c78f4b237247528dec7931dd232248de80b8a3bf0bb49298bf30792153c96587e30f363f8c49b8f5b1e26278c6ec805700ba1dfc2648589130e42c4758878714a6144428387090e62081c4e4908921b237e47cd86a123be3cdc3a98e9b1471471685d91c5040216243c351c5a17642dc3f187990f060d1c904877f07920f1c3cd8fe3010e47141768065203e3d6c802923501ca047408f8ca318e24b5c64491151ad216342c492db0f0d44563c483471cb244546be90e0a5b74b6c66992dd039a3e4c84352dda33602ec3c88e7f0c5235d296dcf33214218bc3f2879125b30fdc6ba51158f121e6c72c91d31e6e1d5c74c8e4b1eae1d4c8ec87310ebe363c35f91d50c523d0c8428e25846a1e42644cc891dd2197c05c80b30f2232046338037231e0a148df90a1042a389410b9115019d4b5e3c4879b0de620a437b86110c1a474c79b87571d32392c96986bf0ebe1d4a969c77f1dd2194c05991d9203739fc7d251c5a17642dc3f1879918121e6c82f8e491c6e0f1c6178fe30f06310c885907d068e48241e48ab10f262cbc8e289e513621e0c7d78dd70dee1bcc92989ab1382257c8e187892522448c6e38e351322269c4de89dd20c638b470f9175145e3874043877f25aa20a47cb8a7924be1e6c8f98bb9068e2fcc481858d0b1228e43c38a53149202840e68e17208223ac7008e531dba3b2c840811d023e392c1ac8edb1c564a2c8438ae31c66275c6d2898f2076268c51589b9148a274c81f8e391d92289c6d88a4115c241ec57e90751c2236cc56f901b0d6e1afc3a9847125a5406e3bf841125963ba432f865301662c148ec8e7f226e3e942ff8b1aa38b42dc85d87e30f321e0c1a392090f261bdc41486f3165e30243cd905f1c9238dc1e38c2f1886442c83e8bf31562471296ad19b25aa02e28e2c77f07920f1c3f1879b1fc6021c2c685890f0e082410391c505ba0bac1cd90872036466c96ac6651dc54716929877f1f2e29e43c4925f0f3647cc5dc8087238a3b8c35f919b233207347298e4b06b21d4c7ae92d38ebe474a8e2c783010e3c4c0278055147224dc3bf8faf13ca26c44af8ee90cbe194c05c901b0f222c1404f80a106ae0d647ca88eb2516480c7ae891d24d64712968c06524694b3e79b8e98a59b18a49628df8a3bf257c3c88b05233645fc8ef52cb970a3ba45c15021a4c2392c1cd875320424502964c77f0de61bdc8a583d91b1d3d6e1768f5aa4ff3c4c851806519a61e4c5978b191f2e2b7c93f52c790523f2c962c7650d7d4b0e70081e521814b063c190ed21ce13346ec9096a57f187434886bea57b1e6c2938e85257a1cc434887131f154af62918e850a1a141428184eb0f3d)) (q (ReplayFast.packedGroup 6 0x1e1c904877f1c960704644858f217532260438c670f320bc43c1879300ca03946388f5b0cf61a0491a83c7077e1e6c7f98f5f03da081c968878919121d4c7ab92db0e6235a46c7916f23a938763c38ff32412319c6048799077e1e6c82f83c7185e310c7248e37221641f41e48e1d1b6a163c85d4db5810e1dfc96a81cd0b1a394a70ec787251a27944d887831f5e375c37b86f324a626ac4e0895f23861a0c49b90311c6a26444d389bd13ba418c5178903010e1dfc96a80a111d644347148e33131e268c4dc89d9207628ac5258e2d1c3e3874529904120a2027c17890a31f2e4b2c92f879b1fe62fcc725835706b2421c7b78f5d0f1229e448e928b1d9642044e9904b1c4e38e47668a27221e291c7b1903f14863b2483d8db720ea2b8c6da8ae115fa38446bb8b0524fe36cc2c78ab09aef1bdc303860b0efe0fdc32f91c10bde1d4c8118d7719f532e604e809b210e32e46524c6798ce16243c34c679fe6319c89a91cb0df647843c951cba26a3fcc63392c923960d443cc4dc7835a371a8e5c7830b2644d47f98c6723961e4c8f0c7991e6e0bb47b351cb810e472c0cd8f89226a3fcc63387991e6e3d9c8f0858f05ca02e46fa8ee904164b1c3cd5135a26a1e6463386fb0f260bb437c86f5102e163c6fa80871ebe082c1008ed922ea48e289ac5932269476e8ed8502a2c323a48b088eaa26b472c3c18f891fe6319c04391350f323a9c81682dd05d61e4c84386f7233602e43c886611cd64b747e585c50b8e37d43bf8f5f0416080402d811b0f363b1c92890dca26b021c8e58783033606740cb8ff318ce1e641a88e4b06ae0d642c785890b1a37d47af820b04021e2489a879300ca0bb40728f671b5a48d466a9087017202ec7748e7f0ea639bc677923d1ad6380486e81af1cb24392677cee9010e1e4c1768065246a08041058f5f2396066c7c48ff30a064b448d891d31e0235a48af8d7519de3cba89ac79b1f1220a489a8d190f320d442c78df51bbe3e2484785029bbf16340438f891cfe02cc05d8ee9039a4b1c8cb8ddf0efd4b263cc8f372165493e56a823915ad407680e8788a3e31e0c75891f12161476e68f914aa05b1e641768ea69b8f025c794509d82c61e2291cc783097e358c6af80870f06163c2c48df50f0e3d7c10087891d0a3ac491c90e0a42f44743978e0ca57b40bc1eb8e149d7f04641908ebe9e1f443c7b1524599a23cca966c62924c944460498ec698cf164c6334e219c4233dc88852c58e2e4b1265ac77f1e6308cc84b514582164512633cc6723961e641df879b078e021c7f9855d0b1216347988787033606840cc814b028e13e43c180b31f9e380437d86f9196a392c1cd81a90ea61e2439892cd1d0a1e446d68dd921613cc64d88799078e472c2ae8c6707920efc3cd80871fe616242c6878714a628e4963879305da3cc47e78e53241a3a6491e8c91035206bc79b8789248a1e0c37c8f0f246a3aec87185bb0b723a14283850d0e123d1c6fc861f0c5e18b43c88f1f0f3e4af41f8877e9e1f1e0c3c48793077e1e6c6ec805d0efe3c3c3c88e751bf13c3e3c982ed23363c3c750916b210d3c3e3c9805d0efe37643c182ed0702334473a8eb11e1e36a490b909ca48b3cdc3c982ed0aba0f241df879b010e065c0ce806501ca48d466a8e811d421e443148df9248a3aea798c7990f260bb4598928d078e472c8e1855d18ce30241df879b20be392471b8c43185e442c83e83c924be4b2c04389031fe62fcc1118ab11c960d5c1ac87530e624b343c88b052336028484388eb1e621e0c37a86f91cc6494c6c78dc701ca334c799cf330fca42826e3d17f13c61e0c662895f221a371c71a902d135627044ed9063145e29247168c6d18de41048288edd130e26444d389bd13ae40ec5158a45207e413476d8ae32206367c6ec805d0efe49046e48e2b1c66263c4d189b913a638e45138a4120f6413c6d88ae122122b7c6d990751d6229ea798c793032e46360ce918ca59b0f241df92cd0f3536b68eb919aa58f16243c3858d010e1bec41486f71f964b1c3c186bf0ea61a4c3b0876f21fe4b0c7e78e53241a046c0b981a90efe1e2477191a72332439491a82dd05d63622633d1cb0f320f1c774865f0f2239843bf80871cba470c2ae80b318f639fc58289b10172194c60483bf0f36417c7248e37188630bc885907d12063fcc4af87470b1216343c38a5314724a346338fcf1ca648f40d481d10a061e2453c89991b5a1e0c37d86f90f260bb474c916b1e6e421c6d28cd501ca3cc46ec91b723b2125c73a91db1e9536b605088eb0792497c96583bf0f3647cc5dc8ff304462ac40cb817702e6059c4f289c91b5a1e4c176924e9b5b44346e38e35205a26ac4e089871322269c4de89dd20c628bc52490411d9638b48328c6f1c2e3b6c6d689d7207628ac522903f1d9236c457291030efe3fcc5f986f71f963e5c7828ae12482347c6e48e2b1c66263c4d189b913a638e45138a4120f641d46d98adf25922c6c89b8b2f0c22183485352c98c0217fc8534c678f320f1c1e491cb010e39742c68a390b121e1c774865f0f2239843bf855d016631ec73f80b918ce2c14329865b18120efc3cd905f1c9238dc6218c2f221641f49658bb912063fcc1118ab104360e4c1cd835706b2421c9018da525921e0c37d86f50df213243c991f51e26) (ReplayFast.packedGroup 6 0x395a7c7cf8f0f01374687f8dd0a5af32046c44ca3937226ec4d891631d993736781879a9af335bc68a8d8ea1e7066c85b50f7a10e3a8405a4ca19bb2019402e8dbf09b61dfa8face7f01693eae11d8faa9eab247448d92911eaa1e2272bccc51c6a395a787d07520e629ec8928d771e1d429e48e8ea91235377e5de8f2fa0ce300a677c77f20fe004482b525191d202644754e6b9c664b6a91cc0ed01ee42ba963d0871e51472e11f877e9aef272c28889c8a0872d74821906b1aed44d621e8d8a994b06cc700517f8ca6196c6c54e098f221e4c11a8e08a5371e048ec929a9b6b1e1440c8db4a53b4a748bf877e99f702146c44d77977e3f7a6dac78509aa10fc8524fc1943a287c7e085670f1138d64e589c91c0b14440b287889f53033c7d48e0498db0d147534f7fa2be2662733ce671efd3b5617183451f1148f66f1923d0afa3b1a7dac33b1f69499e2be8e00a2133a248574d199dae1e048ec919f0d0242b28bbd0af256e45da79cc0311e71407e85f901f217944463c2811b222145d68ba8d19221144de68c9175226d4a1668c91752509473e8ba8d19239d41168ba90449fbb45d47ee5037a2ea40da8f0d1e124ce3b52769d1e124ce3b4a830d26723c241827ded1e124ce3ef2716ce2d18d9387e7168e1ea0cb38b48325081a4ce4202886d26722193e769338f9ca0bb499c82e4dc9a4ce37227e9d26723c23f4a717d1e11c5d40c68188e34a247499c891506fa2ea41ba70dd1e124ce386a76fd1e124ce3b7a821d175208540f668c903c9d9b47847664fdf9a323f7a833cd1920cd3f6668c8fd8a20f45d4883506ba2ea41aa82cd17520b140e693391e1207141de8f0926720ed41a693391e120d13f5e93391e11fad4b6e8f0898e991347844c84dd79bae26b2888d1110f09407e6758c971b193b8e32f8ee2a043378c21f8ec6a2ef1adc7a986bb0cb645da727ce4f068a4b3e3c1855521d9392e7258f371d39408e73c8d8b0eae3a1a8e0ce6f0e6a3b9296cc7910b8e4b6293fc7811fd6435a6f3c78300c2379a7c4cf890f31388628685050f3d3ec602e82ed1e253f8e6ec84151fc63c4a645cc8b231d46be84380b6a5a71e6c39a90d8a4bf1e141a88f74a5971e24870881b21c5406e68690cca5a3376420c90bc9f5f172c8624d3d847217243c8513382aa44ca8efc3791b193c4612390caa51b041c0898d8c9c473b847218dd5a4ee44a26e8cde30afe4982848c1b521221e22716cdd71c5a26c46e889990fc2266a818d267206224dc49a8dd51c4549de5979277166145d65c18665170934665fa8ff317e5375e6eb91e1930a48f44c3526790d2499c3c883fb10cd499e434803d10cd37464d58dd09c47448c711517fa2fe499c3c8523fa47e16243c3523f98ce38743cc82f1010e48ec37d87931fe648fc8f08f5f0df21bd440b820b04023b643c48d1922ea358c74290b0a47f164c91f4ebf86ae3afa91fce1d18ce205c37c8f5f0f320efc91f86f51cc60bc4043923b0b1a1624946878704021e247888eb0a51b319c70e88170df23d7c3cc83bf247e16243c382010f123a1453c928d010e1bd46c78c090f36417c6178c431c9238dc885907d043e2ac437d8b310f263fcc8ef84770cf61a048ea90ef1a7a43fc961523f8f36358c38487311e8e1a7c86c51e7a3ce1e2269ec6531ead34fe69f8d3d1f4948ee6ec923a9f130d447534e1d8b263872945d17d25161e2270ecff30f06319c0438e1d1f12066c08790b7045a42f486087991ebe019417887931d4e3d9c37b83571e6e07bc3c48e590b16161c700923f0f0d3e262c487831f1206740cb879918ce3fcc70e82f11d4e3d9c79b808713ca1e1c2c7858d1bea3d7c10582011f5e1e4c0328f5b246a0394244848719aa4b448d88cb923a6465c05d8d6b1ad2406a7d7cc090f36417c7f982f11d4e0d446178c431c9238dc885907d0b1e2ac43c38f6706b2021c3058faf0d561a0c96e90a319aa421a7c4ce1d0b1e42da70ec5890f321e0c70e819b033a3e240cb83bf0f36319c17880871fe61e1c9658e991e6e497c3c980651eb6039466a858d25a53a068e1871ea5a7121c24480870f26019491a8ff31d8e3784906916d023606a48d891b30efe1e242dd92d31d0246bc7508d690f220fdc7d252d38efe19ec35492d30e3e35a48d3525f98ce1e6417892cb0f06387404386831e2605cc2c68ec6a5971e1c3cc83c70f0638740cd8223156206747c4819718ce021c60483bf0f36417c6178c431c9238dc885907d07920bc47f989e51c960d647d7879300ca3d6c6d684810f22197c3148df90ea6470e3b286b89f5f0d647258787251a294c7d78dd7136238b48e18f892596497c17880871fe62fcc4af860b0de61bdc3418fcb15ae494c49b8f131f1a3ec4782858d135640c40b4877f2482130451c8e01138238d44e492d51c4206a470f899113b6421c7148a7918de269c8318e331c2e26f4517898f1dba275c52489a3207641044dc8a2b1d96274c5228edb1c7240fc5718a271d9229046d8907b15c241d457e8db31c2249fc58283f72382408a70ec799078e0efc3cd8c670f06387496787930d06021c72e87990b1a163c81090ba9c3b16243cc8c6705e2021c7f987830f0e38743c98065246a407c74c8f371912163c85d4c899ebe46c42c68e52a03f3fcc3c18e1d0f2601948028799203e)))) (q (q (q (ReplayFast.packedGroup 6 0x3e4a973c78b033642ea711d12b1c453e4e5928f929d473a8c3c850659bae419497387891c3e35dc4f252e79bae419470f917d13c5375e8188dd7134e4b9c3c38c89253b458c4d852e7a062375c7d389a69f833f0497387849f933f243c8929d1f2e1e4a832c9db20c9380e3468e02a6cb0a1c147879ca06340c4927c96125de257a7cbcf97249e1dfa9b1cda31fd54d863c4855f1fd63aea9afcba71d162ea29aec46b0f114d6e4f1917d13a54d6657e8b1116262c0c94f8af69bbf41ac82c8bbf1bbd31b663687989cb7396c3cd51cb8ba2472a9abc78503523e629aac4db1b7d4d4e5aa862f16a5399e0ce8daca5db4bb48e44ca9995216343c24ccd86464d2a986c5890f0d32a665480f50f32163c94a85890f0d332e2c68e00a6270ce46c653519fe64b22654cca926a21e649898f371df20b8c3128792a6274d4435293130e963a1a989c0f519523d7c2e090b4a6a34d443cc51e58f0e2c6c58c921f04ca09bc6c68fc519c5496e3c4925b239247929a8c5890f0e32a407a93510b1e4a029a8c5890f0e1e6c65493510d4a03d43c4858f1d1e42d48b98f5f193e4c4c66587830b26067431486251e4216343c8879325fa4c341718dad039a05cc7004ccb99523a3c07a90b5193e45cc9a88ccb02f2164c0bd819d1bd618a43c9879105c64bf46d64ccb999618943c94ccb8d621d4c6548e8f22e637ac65480f5216a3a3c9a882e30e6245cc314862f0f220b0497e8305261a421c0e68ccb199a3da42c68e0122da47bc89d92a121354c362c9919aa62745cc87f87450af63f3c743916d26264b2498681751cce1e4a654c3c90f314d469a883c90f314d463cc808126a23a7c0488d89010e1e04045877f1bc61ad435680f523d642b43c18dd908221e4c1a282e3262218a431790a1060a06fc3c88ca905f242f486e819718ea16248c7859326061e1a9a8d3510d6a1ab407a879905b218bc31293530f263d9c1a291eb0f054d4e16c8ccd060a0b043148790a6a30f243cc534f9f0a1e1a9a6c41123be1e0a9a5c6290f2145363c39087229933a66748f40a2d70af4174916aa5e7439c6df8d6f1d0945b68b692f30f053c4e8b98553216d4bf61ac92fc9cef37642078e771e2549a63c2808b24d14d265799035161e2c8a940d2810f153b9e3308ee698fb02cc63e80b4a3131e2453c8d7723114cae3c08683265547c61c991f0a68f3d2c38e875d0df246e28ded1bd0d7d4d163ae8722a6871d548704cb58cf63ae2897cdd9081e44bc65a534185b63d9a99fd1bd0d714cf631286b6a6773c147e55339840242ea6cbc7670eca365c84153378c46406299ac65f0f21404e100820320261e1a640cc811e494cce1608e60a66336fc6c090b09dd3114c774532f8df63872645d19b191602ca996d2f3098e3802774cee901714cae20c90aca6531c246e1871c9e6700e405b51858f3638dc82f918499d71e4c6758cf31e654c9e1bd879a9dab3b543cc52f18f061be48764eb59d6a4bc43c053259d1242b2991cdd91d6a037485653219fe61bec9878792a63f43d46788f24a63b3eec66a90f4a6372c1494f8b02a6333dac75b502d9fe640b298bd2e11e254c5616d8ecea6234c443cc530fa61e1e62989cff325914c461a2930f85c63a9a986c7991c961fb4964530ba5de170c7af90b4a613175c3bf4cfb812a33ea733c7831cce36fa983d1730aae42da879c78b01ee43ca981d303012202048438e9f01694c1664a8d8ca60702cc05d80971d3d45ce2aa9172a603334485052ff8f0e421c87b919b18fe3ca297ec2bd01220b9c8b552fb8f123a147f590ef1046438a97cd201040243d27f1c40f1fc54bde841873321b14bd63cd90830f3e1a4486c507189c2420a94ac3bf2529346e3129018a3bf0d143c952d7817632fc96b50c9a1e243241b491de9fb33f646004d159a2a346a924c6252491402e8058780a0cf419c8384dd79bae270a644cdd7138140c68188c88a5e713743bf812309b21e12978c2f10f314bbe0788781094e03dc3c551b5886a46d2901c653240539d673a8782a047408c3cd4e959d2a1e0a80ac81120293f8e7f18780a4bb043c92e513ba2761e0a779c02f1de54bae9758780a58743fc9614fb19f621e028a2d1450f09450e8a18784a3d7021c8f5522587ea48928cbd1970f094b9604892e49d7f0cfc75f51ef8aaa47ba898d16d22614906920877ea5db11143949084a4870e041d44ca38f12080c1be8fba9b871bdc6e152db8c4a1c7437b8f051f954b8e5848b0b25c62c12779ce7f00723bcc3c84e33a24638a471992db0f0e294c93d903f21023b247138db11c5e328c57089d315ee38e45868a2716522904823907b2486410a716ce2d18de40c46448dd71382276c8318a2f14923a4c76e91231c5238cc96d89a9137a275c81d8a2b148a414c7658edb15c6440c7ce8e271c5e26e44e98e39144e290482a8ec91b622b8489b8adf1b6641d483d912714a629447b18fa724f640e2745c68b1d154bae21f841121594ba6088877e9f934a747e4879299b735ac6b48fa49e2b3c5466d90bc9dd741645e05213a4263baa973ca1d2122287a65fc0b3197e02ea963c78703524b1a972c2bf06aa427a8a6d14d0f0d4b8e581929f20f14b866ec80651b7d4b7e1b78f009a1734046854dc5818237127c9ce4720862d6c88ad0351c8a49dc58f4e5782c6) (ReplayFast.packedGroup 6 0x29e49c4907527313dbe07690ba9f633b2c76d53c7a78e41d26a3d3c320f54ed684093b49a771e6469d83c90b1a351c243847b233a1e447d885890f0d3ec63c280ed1f62378c1008f97035246641cd835907264d9c7b7901d03fe03940b693e29a8f351c2c487869a8f3ec469d80ed1bc6351c2c6878504023e5c0d4839b06b245c48438cbd0b123ca269dc58f0f154e867b19075224a36cc83693a0a7cf4df452053b78f0a04747d4c3571d8d335666a8fa89f1b1e14888839b1f194f866a28d8a9f633ec43c493e10f32163c3c580ed077e0f249db93e7090e11ec8ce87910b1a1e146338d3b0c4a1e4c74693cd1a6a46d269dc6b70d764a9c69d8d0b1cf14f366f192fd1d1a4f3422084352046480c8a053e7a7c21e247d887990b1e1e2c1e383c9276e47cc61783bf188630247249185177203b45588a791206378c49b8f5b0f262cbc31293e722e6153c4f2858d0f0a28e499790bb241249c4392877f0e124b5427e858913621e1c0e6809f1bc243fc1cd83591cfa428c9c591c51b8a3c149c48cd323a6490458c875d26a61d4c32f8b04a4131e14904839922214f9e6f180ed1eb61e4c312871d265e16343c253b78f1603b46f18f5f0b6e1e1c85d9173033a065c79093b727ce1e4c1768f5b00ca121c072919d0f22466c65c8daca7cf03b468d932f0b1a1e129dbcde308f63d6c3c98d1b265e16343c24ecd9c4e36cc766937b221e2be49db4e75a5fa1e427d8c78927c61e629f2d2db0f254f8e9f093e30f06153c6f1858d0f0a163c3c580ed1bd61e4c17693e50df2319c243923b1f621dfc2648e751d621c7c398869f1f16208c86c53e58f06153c6f190151b7e121498b53e38f320efc2c7878aa79f0fdc91b4cc7965e331c9e74f3180623cc29f0c79b0f320efc2c7878a9b8f371c3c353df9d0a151a9eeca4522ea40fc9c753db8c524cfa9ecc0390f224f5e31491bca7ab47ec3c350938caa459a735c7931662498c8214fb996362c6490f826f04ca3ee28e7cb312092468c83e87932512473a714ce291cd5431e863880121254f4e8ee9042a79b11ec9e653d1a2da36fa9e4c33d279134066808d0521dd3a8e773865f1d454f3e58c9042a76f4edc9ca53cd890e39c48da53cb856a02da8e7ccd9239e36328a3d1470efd4f2667590dca28f00e473f91470f214e0e9c18ecca78f41ec9e2c9d327874e1c52053b7a76e41b27e1c8e911d6028c7e15189a3121e4a8b5c7351d0d4a961c192a49f6f3edc3c14cb9995a32e48b553c1a21a38a473589a31372274c71889cb1d9a167c713891d210147de8cd809723ed4efe59492bca77b058c6c653bb9cf24ae298bc2ed262d380e70186b89f8723a4475921b24a23f0a9dcd2891b3a4d7a9dace2727694ece9d9906ca76f3d8c89253b5a0da3b349d9d24f224938ae7358e291c5624dc9d8d29121014b6696c877ea06b40d49b653af9c4e3b329d6d06d20cd3ace11d8eb2a7571c441dd539b9d321fec7b34cd996621e4c66c921f23464e6a9d4d04f27194e9e4e5815b13914e668878db31ec64dec8928af920da4e629d2cda722bd481e903937aa74736cc9d0d37b273f2be49ca539da6fa38e471d89e322fa443a9cdd04320f94e665899394a72f1dfc82b907f001a003c3ce53959b5e2c3c9718f939652366c7c953939b4e363264acc93192a3eea9c8cee126f14e3e764938d9b624dc29c4c9cb22de27227e3c79116063f1c9c4538b923a371448d5389961a32229c3ce3926f94e16764907526ff36c46d9937126fd4e0e8408e269caf272c72b89c8a70336cc9bd537fa6f6410a8acd159123531be7188e3926fa290483d904f1b624dc4821937b1b6638b683a907314f244948be924fa21e3d8a7e4cb1b2085419e6d78b0f25c62c8c88a8b1f26da3b848359379177e41645de8c0920cd462633c86bf1aa335447c14f278f06153c7934fc19f8246229a9d3531f92493c7e08e2ca5c73f249714e6ba49e39aa719cfc1249e3f249a98e329e1f3f047875175a6a645d28e7d353239d47867e0924f1f924782769cfc1249e3b4a830d24f20c13ef69278fbc9fa7493c7e94e41a6a63902713d24f1c4d41e67e49078a0df4d4c8374e1b9f82493c70d4daf9f9236ba76fcfc1249e3b7a883d353220d40e69279038a0ef493c7e09076a0d33f0492790689dbb3f2476e4fd7a49e3f047eb4f639f823d8a832d0651f8231ba6e0cfc120ca37029becfc1144d4dee7e48adea6f34d4c5ac4dd79bae276a818d03113514dde6eb89dca6eb3f0451553739f8228ba9b8cfc915c14dbe7e48ae2a6db4d4c5ad536ba6a62d729b4d031134d4d7660491849c3f2c345798b291c3d324615d8c90a2b324748ac935c992308dc7594c8f991e32447dd53498f3616dc39e8e86a00f0204803513789b613146c75043a6a62bf457c8b13164e411c6cd9043226e2d6c98d93489dd34bbc77453678f0a021c7004f97835237827a2c6f91e8937f632f87529c3338646fe52bd977247cc7c9504ba0ca40c46eb8fc9249e3f044ed9063145e29248918e291cd626a44de89d7207628ac52290531d963b6c57189a31372274c71c8a27148241547648db115c24d646378e932096440c3bf90811c4e3b348878f63224e41d46d98adf15f22c345948d9b1f262c245798daf1f8e41b495e8ed29eff3dfc4cd4c8995e6387e5848f93a6a6)) (q (ReplayFast.packedGroup 6 0x482c2c7878b216e37d49859173265e1e4c17692e3231a3b1c7298f3722da42440f4902d1fc6019491a8ebaa05b482c816532f8c4a4cbc38e518d8f32482c1768e9d25c71e6417692ef24161e143c590b71bea327c8b9808721fe0d441ac923f1ffa1c743c886af0c4a466c8fd8787039a38048b692e302ea4632692cff31d4d426e668909aa5c71e2c3c2920b1bea48fc7f1c7831fc63c4e7898dbea7b7197c9ed514d86f20dec8a65147805e451a6d7cdaf25c54f269e48792a58326c44e98e31237e3dfc9d74ceb8f2633ac19e9004a6eb1e6c8ba935ca6e72c0c9424fdda50e1af284ac3f32129390e3c88b05249641e48954dd59cb61c8a7efcd8d06320d741bb4e459c8a3f7c5df90452722375472151578f262cbc8ab8fdca6df18bc18186b69c7f4a1c6ce8e8a9e633cc43bf503da10e466a7eed035163e441e83593911dd73bac8834e419c823f7281bce41206d41be837903ca20f441c81e4fdfa0de3f7a9bcd1071fbd390e72193789baf375c71f5377a6ee38fa831cdd720c54db69bb9062a06340c44df5369a6d226fa9b5d031137938be9b489bc9c4f389c7174e479c8e4daa722ce4526d936de6db936e9c7f38fc9b95063a0c64dca71ece3d26e940ee81d93749a2b137c68a50c9a1921e6a65eccbd2581480e3319202a5e74bcc3c14ee78cc63b9a7c8cf910f093dbe94a878a9a7745cc0d14d9ba2da04927cbcff30dfd485e6b69216a7374e6c3cc520da41a1e127e6ceb51f99383687f8e0c9d3f3a7c90e4f8d8dee1c72905c58f241542562069094a37f272c0b089c89c3b1e641ab83411d31387e3c88b052496387a938ca41137249c28a5d13d2295482e3c58799078e482c3c58e1d237e086c8bd83bf0f360f242c980ed0f0a021c7c68f971b3634ec1038f6f1a4a1e448cd81cd26ce37848cb916d07320d641cd877f1a46189473e87250e3a49d4782870d0e1e409427d914a9a471e4c0328d229a4b0efc3cd83c90cbe18a497086be9edf1e2c70e91bf040e086c1df879b0792164c0768785010e3e347cb8d9b1d6a1a0c240879300ca0d149be879125fa3dba9bec65f26f9348e3c98f6f9b2a36b28dfc78b0b2603b43c280871b3642ec8b9819d032e406468d8ddf1e4218bc3c9879100ca0bb48cd91bf0b121e1a70ec78b077e1e6c0768785010e3e346cd8e1d18ce48fc2978477217616240bb87871c0206a48d990910f1243be41190ee9f1b1e2c7c6879b077e1e6296ac3d921513e367c687989eb713f438e4f8d8f163e5c6cd87851a760f1c2c985890f0e021c0768f8d1eb61dfc3c98e7d25aa4cbc312809f1a361c9438e8f6f1e0a13dc27d8f5f040207348a58de11a460f6469283590736480c7ae87530eba43929accb1126b22c12970d2e10ea54df631487250d721d943a94e3b9c764df2958cd6f25613ede12a90ca9f2f163c7cb5171a04a430a9f3d07b1c764f9a888ceb51d313e5e3c58f97077e1e627cbcf970b121e1a7cbc5931b361e1487f920d1f2e44443bf80871ca63b1c3a780870f1603b46cd91711ede48fc10481cd23364b543c887931ffa153c7db51718f32021c0768d9b22e605dc70e8d1b22e21e4c3c892fd233249146c44fb78f32019417683451f6e48d40728e9918e233c479b8cd4a08f411c9b54edb9db64dba6d8cec91b624dc47188e3926fa290483d90751b664dec57c90651c2e3b7457e8e1118de419c83e906d17fe2ff4892870b1ec64e24887524585ba1e4c0328345248a3a62970c7650e49407e85e8341203d322657c8af315f62c4c5868f9396123e4a935d26b0efd377e314871c9c47487c8215115a22a388c6ef4e739ce61e0a66ccafd162241248d1907d15f233645868d8d16524554644505d9b4e33129a2d3450ea539ce739905c9a8f274c6a39398a0bb101c8755259a4b23d2a67bd3af221d3e767ce8cf720b94a869508f42a4771dbc6885217a1fe485a7d0c79b0b6e3e826cdc5931b3545c6314871c9f633ec49b75257813e495a6cdc7990f06366c704808722e203b41e383bf0f36153c6f5879305da4e2c3c4923b202a3ff46df92e10f2239dc07292fd0efe031401892d6a47745c46cd87831c120f1c1df879b27161e242a7858d1bd61e4c176808701da319c37a86f9247e48ec2c492770f0e398c8f88f96a7171e0c2a78deb0f260bb404380ed271640547fe8dbf0e3a48bc97087911cee18bc86280e525fa1dfc11c80312136334c96b538b8f06153c63386f50df248ec93b8e631d6149de6b187311e8e1aa43a94e098b1a1e126cdcd9b0a9e1e0a6cdcd9b0f31485e6a092171c11366e6cd85890f0d366e6cd808722e243fc93b8ec722da3e5c3c492c307920efc3cd80ed0f0634ec6f5879305da1d143a6938b1ab61be465087271ada4bcc3919317246a4b7491d847f01421af48b3876f0ec2406a9c5c7831bd61e4c176879b245e3fcc6338e9924763cdc8588eb10a0e1c2492c8f46a4ef15ec6cdc81d0f0941268248d9b24ee2c9a9e9c79316624f4a90dd21b1b1623a422688eaa14718a438e522f9bba48ba938c9d3270d3b866d792e3161e2c9458f91151dc2377e9b693791bbd48263148f4aa28318a438f53cda1ee1e4265ec78321ce201487651718b1e1e2a923c6790cfe362a8b2d1a31b3e4592773cee70cbe491a69dc5931a754f8e8818c6ea03b45a43c953998f12) (ReplayFast.packedGroup 6 0x362c10d86830f2647cc5dc934324d61d4c6ce90651c2e3b748818d5d0c521ae43498765209637e26a3d3af1a8d412e49a859309fa13c42a6855b120626c493d899b20954d0e957858d0f0935763c493892256448c7148a791f3a389c81889d72076291481f8ec9271a496c9d7899903ae23a42c989031f79496e53c912b0f124e248318a4920823b2c76d9359209226ec4e99387148241ec83a938115f2387c9e9858d1b120d643c2537d8f36194c7ab51f18f02203c87f879b23e24df43c887890cf61a047f5925b23c635748f38e852685357687f91e30f0219ec3408d8b1fd61a0c3c9880f1aba4cfc3178e6506b2402468c8f3d0efe378c2198fed1ef6014c8d4919a9ccb1e1475c8e650aca384a92dc7810f361aa492d8d5f2111496e34e86a90f1219ec340879b24b61d548b78d6323cd47c633d86810f361bd437c881723e2479c6b191e30d523d1a8f8c79b0ca63d5a895c58d14714dfe48e9191123532963c28081194947e632e91f8a6cf47649b353b1a21a38a44d189b913a638c48be93af27621e229e2cec9209e29e483d917d27893e4e57d8af316223e4a73dc78108b639ea717ce2f221a38a44d189b913b24ddc52490411c7a291481f904d1db64e1c520907b209e441c9bf51e183b2050c05b4e1b9c5e443471489a3137227649bb8a492082274c71e8a45207e413476d9387148241ec827938d26b22be496b8b29208e41948288edd220641249358e1b123641a48f08daf164a44aa93bc79305be0a241178f40a5af2c3c586931b15e539de16d8d88a5533d4c93f4db38d0236ca898c7850f0210fc78b90ad22624aa2833c7571d754dee621935ca76729ec4f287830f1245f449a910d1c524dac4eb903b148a40fc764938d134626e44e99387148241ec83a938115f247cc8318a4920823b2c76d8dc11c2e3b7457e8e1126b22ee43c093b5272a4ae47be93b30d123c649d7926b1b9136ce32c8f7c998f0b6c6634e3985b60ea29b8cdd9200933560408fb29d3b3ad479b8e9ca5f34be43c452358f320efc91a5313867e4c4a686c6b90d1a1e247818eb91a1943362cd90b0a5d34ba4968514d84164532686cd0d1a0e11748664c71805e04440a74ecd8f124a446bb8ecca48b0b8416c8e9ea5d3106420892e90f05373e1798dcea3330b9c6c44f5d8f02362c33d927e9a4742447ba5383a24638a49b589d72076268c4dc89d3270e291c81f905514a2290c7b1927b27053b3653c91231c524dac81689d72076292c4d189b913a64e1c52390531d963b6c6e08e931dba290482a8ec9271a2bf470893590f0e294c93d8fc121023b329d9c78914f645f49d953a3a0da41cc9d14eeb9b4e494a70dd10d1c524dac4eb903b148a40fc764938d134626e44e99387148241ec83a938115f22c348318a4920823b2c76d90651c2e3b7457e8e1126b24124935845f123a386a89ac433226939b673687989e0f0b8c7835109a2121e02952d2a50f114ed68868e2926d6275c81d8a45207e3b249c689a31372274c9c38a4120f641d49c08af920c629248208ecb1db641947498edd15fa38449ac90491c3e4e547aa93b4a2133fac884504599f63b1a900d201123544ae81a912b272241148f98eea9bc31ecc72950fd8df643f29b3d1f91fd5441e83a8e2d14f64ec49d74fad9cbe3eb28e6c091210d499e8b68de324cd4cb63bf808b26594af659190351c8e4af458f91cd220d46369c093d29f5b3eb43c15355a6aa1e0a951d2a313c54f460b08782a13b144484e535995fa4d62801c3192005319e7468790a18f1e4431490c6a7c73b749f14f8f8bb24212866c5652199399e37c90a2993f0d149f25383a706443a87ec6230e394ef64e993af1375381670293bc9fab3f5487e4cf7a0f6449c5298f631f4e33da8a0c70922814e2e31286ba9c970a147e2512d9cfe4c0a69fd0a91a7e44b292bd2570f0d39860188deca18f431c3c850fd988a43f2770cee11b72442a724ca7b20e94f8e76d93e2a6eb4dd4724535da6ba39228c2d1851c913efe7df8e489c6f38dc724516f9e0a1c929c9d39322dd391664390989c37478470d8b0b164a3912816c9d726ed48fe4d19030a46b0dec74e4e45a2563912997c9cb139238d49de536f8cca4dba921c33924853c8e75a8ea69beb400c0d683651b120aec1bb50038566400a905c1cf1ca53f467e88784a52b4a543c551ed9e621e4a928c8e911d649448f65033a0b640ca7f1c5931fc54b8e3c892fd1d4236241228eaa9fc73f8c076858f0f153f8e7f1877f0f0a021c97187992416163c3c590b71bea3b9c8b98f5f1e464cbc3c9805d246a039491f8e53205a42440f38ffd0f223aec8cd8e61058a392c0e693d4a47f1e142c7878b0f32482c85b9173265e1e4c7f1877f1dce37d487f835123f648fc3c38ffd25023dbc3c887890f363a349c54fe39fc603b42c7878a9fc7482c3c28fe30f26163c3c5932f22e642da7f1c7850f32482c2c7878b216e45cc9978fe3205a3ff43c892fd193e16243c34fe38f0a163c3c58799241642dc8b9932f1bea0d441ac923f1ffa1e4464f85890f0d327e3c2878b010e466c90590b71bea327c17681cd1c0245b47f18065068a399a971c59325de1e143cc920b010e4b8c3bf858f0f1642dc8b9932f0f260bb47c7805d08fe12046338ffd0f223a349e88f30a5c71e1404392ef0f32))) (q (q (ReplayFast.packedGroup 6 0x49048ec92db23f24f4c3c8925b010247da911c785022e022c01792231c014b868f990ff25c231fc3c993d91bce1dfa8a7c79b1b4a1d5c344908724da3ff43c880392336020487b4c7f98fe362a918c3c70f3643fc8f18a7914a644ac49a87810f124a448918e2912061e1c93d90811c4e40c49b68a4920823b2c76d90651c2e3b746218c2f181246141e48bb907360e648f989b913b240ec522903f1d924e3457e8e1124623d5c6c5858d1b421e141ab8d471abe4b843c98c7f0efe022c9a190890f2618bc31487911fda3dec8cd8053235131fe8ec8f8e9a8f1e2494793891a8d4b8631292e10d7d48c689589350f021e2494891231c52240c3c3927b2102389c81889b913b240ec52283c70f3643fc8f18c43185e30248c283c9177247cc53c8a531a6a34c46d287570d12408c9368f810d7e39bc31486250e361e445828b312462458c01c91f71d9a32ec3c19087276a43dc8df938918fe369c8a7523194a644ac8918e2912061e1c93d90811c4e40c49b68a4920823b2c76d90651c2e3b7481f8ec9271a2bf47089359209216343c2835706b2421c8cd80810116401c0de90f70efe492c7808e7f246238cc28189cb139235dc9e8915ea3e31e24329865b0e8e408a7bfc21f15621e1c1008a7914a61e043cc912b126a1e2494891231c52240c93d90811c4e40c49b68a4920823b2c76d937d20ca385c76e87e318860f1c6178c09230a0f245dc83990f3647cc1038209043608746ce8f7f275e26ec4ec903b148a40fc764938d15fa38448f886650cbe1e445828d970f262cc4645904327023f043c1918d13624f8a6cbc6250cbe44ac8f98a7921fe24d43c08d972316358c84492db0b1a13f43c1878513620d5c1ac928b2769365e73e877f1dce16343c2518b94f224d43c087892522448c71490811c4e40c49b68a4920823b2c76d90651c2e3b749d789bb13b240ec522903f1d924e3457e8e1126b24e244e99387148241ec83a938115f24e5483691251ec640e49358ee70b1a1e128f8ca7914a644ac49a87810f124a448918e2912061e1c93d90811c4e40c49b68a4920823b2c76d90651c2e3b749d789bb13b240ec522903f1d924e3457e8e1107922ee41e391f321fe478c8f886250d7e4b849c489d30ea64e1c3b28a411f9641ec27e89b127314b8637b92e0a3e324d43c087892522240c3c3927b21024ebc1e48bb9073247cc8f883c721fe478c53c8a53225624d43c087892522448c71489030f0e49ec8408e27206226ec4ec903b148a40fc764938d26da29248208ecb1db60f248f987531cde163427e84f90a021e141ab835927b21e0c087918aa7b32cc43c98a7914a6419470b8edd15fa38445dc878721fe3f049ec938120864f4c90f90871ed63c040de80baa3171e4c53c912b126a1e043c49291224638a4818936d149241047658edb20ca385c76e89bb13b240ec522903f1d924e3457e8e111b3a34e469b83c917720e648f99343217a1dfc6ec91d92152462c1e983cd094612748418df90e46336c92d51f196621e4c3c3927b120644ac3c08789252229e4529893513623b343c193430b1a49ac3c2835727413dfe89591f30402266c4cc916309c61634278878525b60d5c5988f7f0f2629e48918e29120649ec8408e2720624db452490411d963b6c8328e171dba26c44dc89d92076291481f8ec9271a2bf4708921f20864e047e08783268649ac9d0537d843e2ac43c3820114f2294c3c090ff0f3244ac8328e171dba1f8c62183c7185e30248c283c917720e6c1cc879b23e624d43c49291224638a41038209043a3d7c340867b0d061e4c598937d1b1647c46ce878313ca365c332865f0cc61e44582890324f64204713903126da29248208ecb1db6440c8c689b11372276481d8a45207e322c63793af1f7a266493581d71e55322e58d8b1923ba09941378c8b231e32ec87b518d8cbe2c148328e171dba27948918e290cc6240c93d90811c4e40c49b68a4920823b2c76d91030f2236743c991631cba379c01c93af197649ac87b89bb13b23f4c81d9387148a290481f907b1d9241d49c6918c9b2f1f8c7af821d043e2ac43c38a530402081c3c090ff0f320f1c1e483990736310c6178c09230a203c9be91f10cf61a046c587891fd61a0c598879314f244ac5dc879b2522086c3a993430efe47646cb8d5ca0c3240c93d90609b2f369c935877f13ca1e0c8f989350b26163426989030f0a49ec9d084fd0a02043c85e8dd92152336c1e983cd1a121c8c8bd8d96a743448c7148f9d1c4e40c49b68a4920823b2c76d90651c2e3b747de89bb13b240ec522903f1d924e3457e8e1126b226c49608c6f270e487c5208f7f20f641849d04d5d926a1e043c382010f124a448918e290cf61a043f18f5f21fe1e641e383c9101e4df46c5821b07321a0c3c9821d043e2ac452982070736310c6178c09230a47c43cd91f322562ee48f1934324d63e7471390310ea627943c18a7920ca385c76e938920c629248208ecb1db6275c81d8a45207e3b249c68afd1aba384458286290d721d946fc859309fa13c448189b124f6266c9d88fbd1fae4e1c9cc8a4320f5357610f8ab10f0e080453c8a530f0243fc3cc912b0fc63d7c10e8207078e0f241cc839b188630bc6049185101e4df48f889e50f121e6c8f1938920c629248208ecb1db624d4948867b0d02) (ReplayFast.packedGroup 6 0x34367388d0ca29b45343c34df5863237d29b3c46526cd3dfe34f8f7e9f5b3eb43c153c9a7921e0a675cceb0f05407e80f87829b9f373c3cd4f079e0e1e62921c2db2485453e87f92c8a2b334d48ac53dd9ebe16c485c52319cde371a9c9c1612725402e24f90f29e873fac8e951378f06103c89b8dbea37f00b404e80b49c3749ec48189350f021e445828f391c3545668ac937f0f013e4e82693e2a77b40fc82a8a5314823e9c9de938698ef418c6e08e272062275c81d8a4b1d263b744dc89d3270e291c8298ecb1db6440c9388a4120ea41549c08ec9271a2be473592d718ee3e547c952f78cbe3df267bc78b216e4df485d5339a6721e2a938ce2724e233da7b9c61f1ee53f3e3c88b0526e937ce3c381a9242149f6159900d863e0dda8ffc7710e3d4bce3c5820120021f7485d53a18f16082c85c539382b64e4a927c78714a649ec8928fbd249d32063c281a9232d32166428c80a633421c98c5069a0da41a49488a7a9a0f1e043419176a64b1e0420c9324a403480448e511d8ca6196c94d50bda69a42f28fec77f24d640bc70a8f0307ae0f448fe4e2b843e2ac43f1879b26fa240c3cc83c707922ee46178c4326ba38ac3bf821b1ebe1e0488e8eb50cf61a0c40787931a0e4e843c4919f1a6e1a3439986531e06474486c87170e363cdc38492f3068a3a629d0c2010b121e1a715ce2b040216243c34d078f021a0c59887930cf63ad47af84751a0e08042c487869a0f247451c87850f3647cc49a87810f1229e4715877f269a103c74c90bd0f06279479b810f023a3aec8e8926b0ad2341c3c38a5311d64e828e8d1d10f3538ae51c878523e624d43c09269011626c47638e53023616243c189e30f0e3b340e58998a23b28e43c28799078e30bc3f18c4326ba1e6c1e491f31772240c9be821f15623d7c49a8781223a16243c382011c564d343bf9269011626c47638e530236072c3c189e313323b32715c7891fe61e143cd87811c5647fc7f5929b21a61dfc6f1900d1d8e046c3c1854f1b7d47fe7f9879b0d1a1ccc32990d923fe1c2479092f29c571e243c0875708ca3aec8698de325853dfe34686a325694d36207934ca23b162488e50bd9bb2103c85e4cf59f4a33d4861511d8f0a1e641e38c2f0fc6310c9ae83c91772240c9be879b043e2ac410d821d1ebe1e043c38a53040249ec3c48a79252244746d38d671ade35b47bf8e2b1bc649f46f98fcf21a64bdc8564fcf93ca1e0c3bf8a390f0a47cc5dc89350f023764208840b080a42f43c98b31021e4e84935902f1c2a39e48b383d10d7e1274841861f0e4615343cf4df393ca1e0c3bf8781252249ec51c87850f3647cc48189350ca61d0c8db902321a649ac6ec8411217a1e4c598810f274138ae7298e2b039a199405c527d8f021dfc207879b1bc647ac86992f7a1863e94251849d19fe3fac67a868d25ed38ae72981cd25b93dfe3c28ee70116394c0e692dca23b1e1c10087890f0a1e649be87e30f36086c10e8f5f0f023834397911d1efe3cdc3aa87571d3238ac93e8419081e1e4c6f9877f05b60b9c773808b210e4b7293ec79b0f0249f4398870921b23d2c34686a31d8949f63c483c90f363a148f3868d0e66194c86c86bf23fe18a4312871725e61e443c98547226e3a32715c21f15621e1c1008a7914a628e4481927b221a1e2471589350f024a448408e2720621f8c3cd8f5f04361e641e383c90f0a3dfc3aa9253275e26ec4ec9377149241047658edb26fa3cdc74c875720ca385c76e8c2f18864d748f98bb90f0627948a1903b148a40fc764938d15fa384493e8fcf2712274c9c38a4120f641d49cc93811362331c9348f99021e49843bf91bf1b46401a7e7c7850f361e04398870921b21a347f5929b21a61dfc6f1811b1f9d49f651c906514f2385c76e8ec9271a2bf470889e50f061e1449a87811bb2423485e877f021e047420889b10f262cc46a38c6f1b5249f27bfc7890f02472475d90e123a64b0c28f850f1bc640146ec90d2a37f430485e81e51bb24a6c3c4537d8b124df271ace35237e1e0a9bec787040229e43c48a530fc61e6c10f8ab11ebe1e043cc839907364df42c989031efe278c4f2854f1e86194c8db865f0cb61e4480590891abe359428391d50eae474a805c6af20153d0e1e38deb16621e4c8958d77126a1e0494891231c5249ec8408e27206240b452490411d963b6c4eb90651c2e3b746218c2f181246141cd8399079243fc3cd91e30b1a1e141ab91bd0c5e18a43c88b051d1a40248ad84c91e86440c9478e8524624ebc2a38a4113763d1483d89d31b3e41d471e938127b93d0e3c090090f0a1e6c37c90c5268a08d42ec91c923623d0c869817d1bc63802918d1231c5242047138d77251e3a149d7854713763d144e99241207238ea8f8d35920922c143c8878516621e4c5dc8af927a645d470f90072289388e3c98b311c453dfe9be821f15621e1c1008a7914a61e0487f87992256419470b8edd0fc6310c1e38c2f181246141e48bb907321e6c8f989350f124a448918e29040e086c10e8f5f120649ec8408e2720624db452490411d963b6c7bf91f123c648c44d891630ea64ebc7ab8e6f1376163427e89d90f0a40ec1ab8359148a40fc764938d15fa4d64708914f1b164b849c489d3270e290483d907527022be49ca906d224a3d8c81c92230efe)) (q (ReplayFast.packedGroup 6 0x4942946c46f24a1451e22d9250a29b11a49284f4f88c649427f7c47524a14c8e2369250a0231194928539b88ba494279ecfe31e7942be7f190aea5ef3f8c85650ab9fc642aa670c45524a146368c68798a127494421e8433212644d2691cd230f094636928858f078e46347af8ce121fe0d3c1a8834d0f0a4bdc75a86810d0619ec3c9834527363cdc808869f26463fbc3bf84cf1ffe1e247a791d10b0a4532808d25125ee3ad42c783c703363a3c3418793068a4e6c79b867b0d0233841a88785069a43fc808918d1ebe451c977928d214a1e6c80d820b06f21e243c38d8d2182157c0ad90d4a14b49447f1819b202233841a683510f0a163c1e38e8f25ee1a0c3c98345228e4bbc8c68f5f21fe1a0433d8eb527364a3479b83b1214a0184a02818b1cbe1e2468685111a8a344465a8f5ca14b49442c783c7231a4bdc75a819b1d1e1a0c3c9834527360ec48088ce106a21e148a392ef1ebe43fc340867b251a3cdc3bf90bd099e49447f187850efe10fc33d90ff214a3cf42808d0f1a7e35149ff528da4a23cdc8b68111251a1dfc1bc83830f361e247a793e11e054bde2c792f7078e4634100878719c20d442c18784a5ef4bdc0178cf1199a37b2678d25119c20d443c287890b1e0f1c0cd8e8f231a451c9778cf1086e1114937879b04161e1c1a885830f0933c67f18ce106a21e1497b811119e200bc87f858f033640448a392ef215a3764898879325d24cac85f8fb5203e3c5464c92b318e237fc2af837301523c02898cfe30b1e451c97790ad25ee501429885390e394bde9288fe319c20d443c290ff0b1e0f1c0cd8e8f228e40448c68f5f25de1dfc21f92ad19e2041c9468fb525ee1e2489890ad25d63c5c92e8dd90f0e40141058cf325da4aa432d86b6a5db49443c983510f0a18bc31490df0f2208d43a892eca5ef49443bf858f228e4bbc67083510f0a10fc87f83c703364634100925d0f0d33c69288fe30b1e451c9778ce106a21e1421f819b217a42b2670d2511fc6163c1e3819b228e4bbc8c58ce10f0a4984934810f1bc61dfc85e90ac99c349446708345078e163c0cd8e8f231640448c68f5f228e4bbc77792c919e21dfc0888061280a062c0f787890a22438499191b70d6d4c8e0178ccd1bd933c69288fe31dde31b41a2843f255a33c494690bd215933c69288cf126464012670c7510b1e0f1c0cd8e8f0f2618948c5914725de1ada8c5d18b24a1404692883c72022462c2c783c703363a3c808831b228e4bbc670837725ee489a670c58f078e066c747831b228e4bbc67087510d6e3df431792230f2200e486d518b9d6a1a0c8c5525d9fc64944856925d21794ab67f192aca0230d448084deda44637b285fd2511bb2106485f50c1a4a2062c86080611b69501e7f190aca80b0d146f35403868a45a43c954018b1e42e29ffcf0324a14ff692887830df610646df53fb8b12163c9d08786a3db49446ec841923d94fe69c38e3b13ca35dc88753f7a4a210142048e8d0f054fd619f8d8c9d2308cc19f81211d214ba69749250a7e71e147ba90b3259242440f490d4a7e30b841ac8ea69a0f3f8c68353ef9d6a3cdc7b34ee58f0e421c77253ed879203d49e85199875238e48cc4d078c4a341a9f5c0f527a14d8e7f192511bc6401c9b190d29dab0f1476a5147a28e1e2a88ccfe3126949467f18780a12b189c84a4caf960a41944d891231c524dac8168a491d263b744eb903b148a414c7658edb220632ac657924b24a22bec8408b111c4e49c49de9049209e41d49c6938115ee387a6e1cdc3227d4f8e9b5936d1b8229247498edd1c4e26e44ec8ca1148a414c7658edb220640fc76493e3271a4ebc8218d5b27024e249389074991300c405b4c79858a02f2771cee30f213f8e2c68fe2a72f418c6e091231c524dac4eb903b14963a4c76e90811c4e26e44e99387148e414c7658edb22064e8c93893bd272e41d47648c7927024e347ca8c88a5c308049e84c6b98d60c949709119064d4a867fe87911cfa1c749508792a6b740ec9ad8e3ca7d339fc2814cb98b121e1a9a9c7331f1537163c28f650f663f4280dc78b04060efc85c531787923a3a650d03b1c7a27946bb89d29e873d0c3c44cd3816e1f4c05d4db59b6a1dfa917ce1f1b1146568ca8780a2df409485451958d064652915d007245539967dd816f1d314cfe0d98f709b9b18a41df8dcca09726ec7d393ae9abb188434186b6a31f36fc6b38eb0a31731b43c94ed19da21e1a959d2b30f09365e3328d9699bf3ad47b44ed38cc64cf26eec783097e37729d1d063224638a48408e272062275c81d8a4b1f7a26ec4e99387148e414c7658edb1b823a4c76e910f1ec6290c82a8ec9271a2bf4708935924e24e8c7de910f1ec644947698fa714a541a66e493af221e3d8c89290689dcb3b9466f8f28a31b1e2c0cd90b8991706ac6fa8d8c9b2f365c91186b69b2f0f2c07a93d18b1e42d29ecc2b706be0dda972c23b05ce4b929a0c38126813bbe7778798a4470b149114c7f9d42488a939d00324e5491e69c8d35248d3546617935ca48f1e4c9238d8b1aa21aea770d1f31dc147de8b98ffc9d2f266474b899aa4b7357c6b292529ab7356c6b09252a5af2be496b514783363c2299ac039266a451a911c6290f2145666989158a5c339fc01f4e078f0a42447034e2fa76238ba8e7d359239d) (q (ReplayFast.packedGroup 6 0x33dc90590baa40f27947638cf722e637aa979c9e5267245cc6f54ebd8f0a278c4f292ed1a6a34e47448d31280e4c246f187890352080475e8e0102e243d2712c9e51772389435a86fb0a9e1c72712cbb913ca4bb469a8d391d1234c4a0393091bc61e242c7878513c606a44f28e2525e532ee65d8a390f0a279497689e31a6a34e474492070352402ca038d112855402e3c289e313ca28e465d920703524bb469a8d391d1234c4977942b0b224f843c5933921a60804951940fa022503a65dc9e525da34d469c8e891a6226c465d878920224c2486992ef1bc6278c930858f28171e2c0cd8cf69977278c3c289b1021e27946d28d351a724d5c7a88de31976502c977900b190232943bf84c91de643dc771500ba5de1644805878b26fa4b9aa15ca3922b2448c714923f134626e44ec93771492419482090511dba481c9ad8a45207e413476d8e1122fa274c3c281a925da44e469a8d391d1234c49af8da5120649ec84093af273a50ac520938d20f6410c9c0907514f64c249b192ef1c02394c0bb858f19ed481e8ac91231c5248fc4d189b913b24ddc52490652082414476e92ed227234d469c8e891a624d7c3c48a7920224c246508ecb21a6291476d93e1207e38444818ec924f642049c693af2086506c90353ada21e40ec522903f209a4f1476d938d26b22c9c82392711c5a3d8c9c0912515f24eb289ac5910f1644d41009066a8871944a20c62927fd50fe2c790b8a87b28e42bd8a36a87726e44ec531b87923c847534f2b8236022c79581cd1995440e52993e2a1d3205c8744fe9a07e41545288a4124f64ec49c34d119a223fa46f1880d1c013846708910326362beaa1cc5890f0e50de10593eaa86b46dc88e92391dce1dfaa19cde3011650c69288f3ca85f494c9d7521ba43649ec3c34e2582ee38028e5d1cb1c4948861a292aea6134bb48844d3d9a7a4c22642c0b7190a4882a16c58f0f1550ae764904f14f641eca0d8a40a39b02cc8e680b49e7f266c4cc8e971e7d50a69768c71215d509ea038de31d8d509651c8f0ea51f3e9c9475423a1ae4c2c8705121a5de4b82707caed04a22baa7c9d0651c6238f4522905320a24e1c52090551f2534b65d48ba705fa47cc3cd4d138f3646746d9865f0c5237f46ff871f0d7235c46898e3f1a9634b4707869722421d02a10d0bd1e7935ae6b58d692185507e1e193eaa83b43fc2bd8f98a51f4a3c3c352eba5d61e4aa0dce3127f150669d7910ea5bf1e143cc81a921f63d9474c8091023204241c183851b1a3dac915908725bd4c3e3cc83c9261d4cb6264932ca82f0b6c74c4eb38116045c2c68e00a6331e1c1c18385263133561bc8f6699631e146588cb319a9467e78a919ea56f1aa495b4f3b813e421c79d82bf05ce3aca741c2e71d0532261628c889e6f3cdc3cc54158e123f2a926cd371a6a1ce492691d0a25f3c543bf808b022e44ba833c7892022419aa09d3a10f35426e3c982db213550461e48ed398e23b4a7d6c7831b1a042c7d6540fa32243d2a06d3dd0b2e4b3a992c3bf04164f42928cf150efd32be87f85771a4642446f04cffa262434a97ac79b0d221a4c3bf8cf521864bd48128cff227e1a8c8555119a23232ba9f1d11927c54e5e88c9396a0d344648349250a74744649d14f439e8649426aecd5d24a137366e69250a09744648254fe39fc64c928cacfe3232949c688c9270a17b42f4928534da69a494289bd13724a148069009250a0134024928500ba0164942715cfe31c554df67f1937c99ef3f8c67b4f7f9fc63dfa9ded119277947f68fe92509a8f44646a34c77a23231da70dcfe31c35502e7f19324a23b3f8c88e524fa232493a830d11920c146468c892509cf73f8c73d5135a26a49429d9cfe3276536ce6d99250a2133f8c8844e2fa4a2446471752a99fc64aa2883d2512232441a9c1d11927054ec6928911927613d767f18f5c9d9b44647669250a76b494488c93b4a5f34be4928537fa6fe49429b3d36724a14b0688c92c0a75f44649d74e27a232389a714d1191c514f0688c93c0a6c34d84928512fa25e4942995cfe326553bce77992509c67446471952fba5f64942975cfe325d5429e8539250a2ef3f8c8bb4f559eaa494294dcfe3253534667f18d18a5a34b449284dd39ba64942810d02124a149fe7f1927ea3cf479c92850ad9fc642b28dad1b524a149d693a9250a35b46b49285291a52249428f4cfe323d14ad67f192b4a56f3f8c95b519f9fc6467a8c9d19324a147268e49250a3ab475492851d9a3b249428dbd1b724a13ef688c8fbc9fa744647e94edfa2323b7a81cd119207141de88c90769faf44647eb4ff79fee49427f5cfeb24a150266e992509e2f3f8c78b4f039e06494277bcef724a13c2e7f18f0a9df73f8c77d4efd9dfa494276bcfe31dad3aa675492509d8b3f8c7624eb99d72494275ecfe31d7936d62029250a1b7102c92850d79fc6435a744ce8924a1434e7f190d2a44f128c92852ed88324942738ce7124a1497634092509bff19ec9284c718d064942959c41124a1326640192509e2b103c928501f8906494285fc44524a14ba624e9250a263203c9284ded89424942666c47d24a133c623c9250a7c3202c9284d3f886e4942687c44124a132d621a92509a2310ec9284d45887e4942686c45924a1397e2339250a183118492850a588ae) (ReplayFast.packedGroup 6 0x163c3c58d511a4234c469a8d3920224c249778e8f1ede4c2c8b9879b0eae34443c291b11c02499c0bb93fc9a2334842c78d351a7234c498492ef0f323dbc3cd94110f163544940930b0ae6419a690cd210b1e1e2a690d4111aa21e642c78d2125de4c2c94a92810f36344465d877e9a2316343c287990b1e1e0c69092ef252a44241a892989a431e642c687850f06504469a8d391d1236946988d21040234440d492f724fe3c2c95991910efe3c94903837d185e4dea690c7831a4245cc2c687991a6a34e4744878920224c9461785930f0a0d4407a9299241a1dfc959931b2156378c92253258f32163ca0880f51ede310c9ae4d218f32163c98b5109a82230bc621935c9aa30f241e583c31882354265dc78919761e1480887570b1e4acc69a8d391d1234c4833910921c2348499292ef216e45cc73e933aa823504471282010b1e1e2a712ce250b1e1e2a712c789202250447128d351a723a24105879b0eae4b0c301868921a14b0e3c4941104161e6c3ab90111c4a34d469c8e892586434c302868921a14b0e3c492c328223d7c808820b0f361d5c2b98ebaa5875044105879b0eae3d7c3cc858f2022389469a8d391d123694698878523624b0c88490d325de378c9f092671ca60d6467b908722e6466c6df93370f214b0e3c292ed256618243c1877f20324882992ccaf264a4b0aa08d4110b1e1e2aa08d41127d63894a088ef7229634d469c8e89215e35549c5514ba5da18443c18d1b28015046a088e251a6a34e47448da51a621e648a5858f077e0f243cd8e792016189435f92ef0cca197c85d879122e63ce42c68785239a4bf473f93352406378c89a514b8b1e1e2aa08c5910f1650449e892ef0f324fb476954118b221e2ca088798a72741948ac91231c5226c49b5936d14923a4c76e90811c4e355c4ec8ca1148a414c7658edb1c2234e4698935f207e4f149c68e2f2086266c4cc8d5b270204ec83a8ebd13964e4c4e454119bda5042712c58d1c4932ee69a8d391d12404465d542b8f16402c747920a99774acc6a290d29c4b1e642c7878b1c4a32ec3cd80f5252932ee3cc87850b1e1e2c7128cbb0f06369407a942b0236022c94c8cb106b2164c74f542b8f0a1e64a158e250b1e1e2c07a83c91d1e45cc9f68f5f25c21e2480887571a6a34e4744877f2566452ca0351398efe4acc2ea84d31f49452e3bf8d351a723a246d28d311cf24b6c6f6922725d24344260912d0be2452a712d42b19761e142c7878b15621e0c51c8e25165e44e469a8d391d1245648918e291a624d7c6d28bb90c4a40a43cd920b1cf24bbc6f686bf1206199493d9081239a39fc32f8b051dce4cd43bf89b1226a45cc99c90bb0f1229e47af90230e861cd473e9102a26b1dfc96d84c123b540a6a158cbb0f321e142c7878b0f0634d469c8e89252a0efc9d092ef22e6501c959877f01164edc8a29028a8571e643c2858f0f1632ec3c18da51a6a34e47448d110f1250ac89a900b1bc645147da8ff320223c5c3bf811b1d8e332c7d9839521220dbca098f2d20ce3d7c9f64f2d8f36082c7965413a416346ca0951359fe6369469a8d391d1234443c490111bc61e142c7878b25de33c49f08f6f0f361d5c89a86252116462469e8665243a0d6484f8e53073a4c2c8d851358b1e1e2c1e48e8f261605d48d88cca9a23378c3c2858f0f1608040d48fd1199634441ac811b0efe4fb49598625238a4bbc8bb542b8f321e142c7878b28564bbc7b7879b0eae4f8493d9159120642048088de31b4a44d472e83c91d1e4fc498592e122e6487483390e11f960b0469087910c464ca272ec79919761e0c3c2858f25de3dbc3cd8ab11472389459791391a6a34e47449159224638a4698935f1772189473c86bf1dce3ba472e865f24061dfc4d88b0506b239f47e88e5314f2075488151358f3232ec3c187850b1e1e2c9778f6f0f364f8493d89031bc62ac451c8e251a7234c49af915921fe4b0c6e88fd11d8e4a6483389b114f23d7c85d93ed22e6059c5dc8fcb13921d3431291fd274550ae3cc87850b1e1e2c65d87831bc64edc8a2942b1bb24acc3bf908d22e640a489a92d8a053402c90586250f363f2c7b0820b20524322a15cd391a6234d488452d98b1e1e2c3cd80f5252944d63cc87850b1e1e2c65d900b0f06378c6d28d3524164fc49f680f5210e3d7c89a8e9f243a466c65886650f22046c31192d8a26b34448489134a0170f241df879b241734d469c8e891a62189493753258efe378c95990d2a40f1e141a88dc49d7b26c49384d57937226ec4d89163275d32ee37d86250a9e1c727b6c58f0f1634c469a8d39212206a43c4930925de4a543cd875720ce46cc7af8507217645cc31293291ed94bce3ab91b09c4b38942c589e51c4a4bcc3c48d351a723a2465d8d5725da1bec3128f8299771e2c10092ed1a6a34e47449239217645cc6f552f38f164bcc100878b1a6a34e474492ed2022434c9798f5f04161e6c2b99066a5e734d469c8d3126124bbc85d91731bd538965978e250b1e2ac49798a53197626642c7878b1d7a4bbc4f292ed1a6a34e4744920719ee45cc92d92ef0f324c9496d879aa40f278c4f292071bc6434c80887891eca05dc99c520793c627947298ec7039605dc85d52f38f0a279497689e31a6a34e47448da51a621e2c75e92ef25e61e249b1920702ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4740858fe316621e4c6db878914f240447658f171db637b4708890324f642047138ebd277a413c83a938d270250443cc8c43078e0efc617879b1f9e197c6fc91f7258a37f2a08cfe30f262cc451c93030f0a042c08d811d021e26c4a00878b02ee27946db878914f22ac48ac91231c524dac0b389c9205a29244eb903b148a414c7658edb20ca414476e8e111bfe1dfc8088f171bda240c93d90811c4e4ef475e904f271a41d49c08d311a721d3c6178799077e1e6c73c8c431f9e34a632f86290d7d36de3c281a9156228e48ac91231c52043c4d8936b02ce27248168a4920ca275c0bb89e52076291482990511dba1e2c9818197033a086c8b994011bfe2ee408d877f023a042c7f18b310f2634e4698935f0b26240c93d90811c4e355c75e93bd209e41346db8e110f32310c1e383bf185e1e6c9ae8e790b12294c8f28e2f18de266c4cc8f3f1f7a13b427392a51c2a40bc808875707ae3c5c868922725d21e7c8418d290e3d46ae78291a52356420aa00d3030b1e1e2c1e48798a6073f8c3c99303262237fc98187851fc61e4c3cc858f28024a549d092ef233a1e44a088e889a43363466c82452216432c1d78fbe9d131e142c7878b0f123d940d48167194550066ff87852606163c3c58d3128024a643bf8e890f1244847b281a91fa2059c0488d209d131e14981858f0f164a643bf8dff20223a2477b8f169d131e6c3c28fe30f263a249818799068a4b242c7878b2802066c2c992990efe483493d858914a6240c0cb819d22e634c469c8e79177237fc6048ab1185e28e45988da51a6a08047af8209043229e4811874724da1afc6ef8c7f188631b43c8918505ce46fc90e92631bc64e4c4f28f1527f950066988d390f36163c3c58d35280234446e98f5f0f1239c43a39022a6071e143cc83591bfe164c9818f011b4a421c3c2858f0f163f8c3c9810f21e6066c658919d1b121e4415a8e8d1e663a2e85e8de3280d3c0698187850b1e1e2c6ff8fe30f263c046e98d11233a1e243c890111e2e3a32780d30317723a243cc858f0f16164c6988d351a723c04745929525024f443c48f5f0e8e408a745c7851fc61e4c32f87911d1a19943cc858f0f16065c0ce8da506b2421c481916115620d5c1a28dff185e28e459892ef043216245298e8b20b2338c75b915f016e378c0df9007280e0dac6ec8f1521ba3a544f28c930f1229e48f2939326f5457e3c2858f0f1608649778fe30f26197c3c88e8d1bfe02bc8a28d8d254a404478b50598f0a3f8c3c9865f0f223a346ff81a90f12404478b4e8b8f0a1e646d283591fc61e4c32f87911d1a37fc963878920223c5a780d3031d121e1487f87990b1e1e2c1ab83591bfe36946988d390ea647ec7378f0125de086435e8e711d1633b477290f09e033a2487f87850f32163c3c5859323f6294c0cb819d22e64c0c5dc8da506b2421c4819161156237fc6178a391fc62cc43c98d311a724a5494093d10f361e2453c8f5f041239e43ab926d1bbe310c3c8935d1d1a466c0de80811e02442487b8c6913ca498c9c95303947245648918e291b4a1e14744879906b245841ab85931206420471390311aae27649bb8a490b1e1e2c8438ab11bfe30bc8328fe316621e4c69c8d3126be34d41718e8f01ea32a4a1b93ed22e606740cd8197260644b49408ed50e3a3d7c10489b125821e2453c91970b12408c71e8e930efe294c6218e6f148a3b748849041207e4d7478089e51d963b2463493871db64e349318a411c224d648828b2720f6411c83a938125ae2c8c81a906b20de2f0482c9391163e36bc83691251ec61d1c8af928b251e50628afc77f09a635a428192dd1aea457c6f181bf2792376466d51098f0a36946988f1502ee4d8c7004ed586b206b40de8e9e9d131e1474483510f313a26744879b0b1e1e2c7f187931a6234e47778f371cf23b547af874b1d0d3b567f187930f0a163c3c58799068a3a0c76a8c6d1d6a42e477b8d311a723a243cd8e7925721e4488494110f1144263c2858f0f163f8c3c98d311b8a3d940d4877f02ce5044690d2f91e2d504680894109d133a248a18d209d131e141a88798a8233c5c7464d218f0a163c94b92ef06c23f8c3c987991daa3bbc63683791d6a34846c6919d0f220c6416283769a433f8c3c98c6d1d6a3db63c2858f0f164a5c97792830f2203d48ce4fe38f323f8c7b687831a42504469a8d391d121894884900b24163d8435d8d550f36082ca00917318124cf43328fbf0c4a471c7c6879118863f2c984907d221630bc1b090f124260d348065309a2ca16346a8c785276e378c04591950efd44267f187990b1e50449778f6f22120f1c6178c4326b9442669086251a6a34e47448d311fc61e642c792ef1ede1e6c73c86bf25c24c2c3c490230e9244227f1c58f0f153db67b6858f0f153db67b68d351a7234c42c78fe31aa21e2498492ef216d35467f1858f1eda080485c4fe39fc64bb437d91731a3636fa688c58f040242e27b6d4111ed93f8ea088fe31edb1e641e383bf185e310c9ae4fe39fc6131c3c24fe3a5da34d469c8e891fc644843c4901127fa1e647b692669fc734d469c8d3126121e240d492671fc534862c7878b1a6a34e47448d2125da34449fe8789282235447f192ef25c14ff680890d29a2350442c7878b1aa234443c4820127d534466f187992822) (ReplayFast.packedGroup 6 0x31cc9b24ffb8f0a4c0c2c7878b1bc6380408b9267079235343cd87831b4a34c469c8f150b263fec7ac93eb089239fc7af91130a0648dc8338d1d1c0d4f2e2c7878b04024fb28b5c5b722d535362c7878b286e03d43c2858f1a9a1e2c6d2820b286e4bbc6ff8d351a6234e47ae8de320223c5c3bf8e5b1fa1425e2c99087212d396e87f879906b246742c987910062421c05b86651d421d4c8fd9230a86f4a543cc4d4d8f32163c3c583bf14f23534a1b87852606163c3c18d77252a4bbc9659011286234e46988d351eba11443c293030b1e4a5493d8bb9156228e44f191590efe045c4d88121021a468c62192ef185e3f8c3c98d391a624d7c6d289031cb60b9c84393cb006202dc3328ea11ce233bc7df93a32216302483e53cb9bfe4bbc3c8865f1ef9396e6ff87850b1e4a549778fe30f26396c97e87910cbe3df272dc785021a04847f187930b1e1e2c1df8cd51b1a37fc94a820b1b4a421c72d81ad0b12338a66ac33919a9396e6c48e5b00624f2a72dd2ef0f22197c7be52cba02237fc78b54319bc61ecca184d4d8f0a4c0c2c7929525de1e0c80894331a9a1e14981858f0f16082c1df943f252a4bbc8088da51c023b1c7d99091035646c487f835906ae4b2c3b9876d1cb6337a84bc031016d337e8b987830e46337c8f44e5b86d60ebc1bc8d8d0ea6199432f8791048a421c86552cb9b4a1e14981858f0f163b1c7d9836b06ae43fc70081ab21224a5410583bf0f0650fc8b992ef25963f8c72d839706f20e546c68da91d0a50dc977878320221e4c6ff8ed71e2e47a46ec85250efe43148e590971e8200c431787910cbe1ada72dc7832022396c6ff91e90e4535363c293030b1e1e2c10583bf0f0650fc8b9929525de4b2c8088fe30f2636946988d351e6e35343ab8eef24fe42bc1ab8de30a5638047d981ab06d63752965ca790f0a4c0c2c7878b0416404451c8fe30f2645646d28d311a6a34e49658f371a9a354c3ab879918860efc94a943f1dde4bbc1ac835724fe3c5c85791611bc637647278f2d0f222c14798877f22e61e0c6bb8c2f0b1e2ac44f191231c5245b40dd8117021a413c7ce908119de240c908844f246d413e8318a4920ca3a4c76e89b126d6275c81d8a4520a63b2c76d8e1117723efc885935f1c4e3af49de904f20ea4e349c08c0919b13cb63cc858f252a4bbc95c4e4f8b1e1e2c3cc83bf1fc61e4c6d282e31ece393c8b68fb306d63cb2965c7852606163c3c1878b202243848d98799077e4c2c96594331c014b2e3c293030b1e1e2c1058799077e1e0ca1f91732022438498590e323664b2c6d2916d21623c543bf87b3195e394c1ac8db71bfe46742c987910062421c9088dc7016e39bc33287529b6f163c3c583bf04164faa981d3030b1e1e2c6db879907920efc3cd8ded0cc639c26dbc58f0f1636dc98187851fc61e4c69c8d311b4a1e641e483bf0f3637fc73c8d290f223a3497e908725e6378c64c8e01233606a49778ed70f114bce6d28fe30f264c0c3cc87850b1e1e2c1e48dff1a6234e41df879b1cf234a43c892fd210e36dc6588ea11d1a4bcc9bb92ef0442434685e9406a6ef36dc9818799196236947f187930f0a163c3c583c91bfe34c469c83bf0f3639e4694879125fa36241e38c2f18864d745dc8903156228e49af915926ee1e2453d933922fa3d940d4820122320e4c9518fbaa6ef4c0c2c7878b0f320f246ff8d311a720efc3cd8e791a521e446db8cb11b4a3f8c3c9878525fa36249258b05156228e48ac91231c5249ec48190811c4e40c46ab89d926ee292483283c70b12294c82090511dba44046178c4326ba2ee4598935f202232843ab90d1148a40fc8268edb15f62c448249109271a2bdc5868b29208e4de45df906b206a387c59193811632487c81185f91dd63cfa884ca3922b2448c714927b120642047138d57206227646508a45207e1e147f187932606163c3c583c91bfe34c469c83bf0f3639e469487911d1a3b249e2910914f1408e2c7878b26061e641df879b0b12294c4d887851fc61e4c1e48dff1a6234e473c8d290f223a348ac91231c5249ec48190811c4e355c51c93af2836290483d9023220e442699c81a922122792a00cd6d1fc94bce0cd8039217a02d497794069b6f163c6db540f9fc61e4c6d290111ab21e243cc8f8b1f0a080497e8dfd9cde4b1a6dbc593156245648918e290f0a043c4d8936b023a28e4832890324f642047138d572582276471e93771496291482990511dba36dc4f29387148241548268edb1c2237f26dbcdb70f1637fc3c2811b0efe369469881711e2a503c3c4901126c648e48c390bb19ee1e6c7af92f31ca5503e3c58d311a6a06a4100940f282137f68ac91231c521e1408789b126d649ec48190811c4e355c4ec9377023a4b0471e8a4b147229148298db715621e2c08d877f26064e1c5209055209a3b6c3cc83bf1bfa4e04a00938d1d92413c53c917d1d7937f66ff8a3922b2448c714902322fa504475e90111c91408e3cd8d311a6a34e43c48a7920ea41ec52987350b6e408aa08d33925de3c5aa00c78b280237fc3c2811d02164c0c7f18b310f2634c469c83c7077e30bc3cd8e791a52310c7e74db7956228e48ac91231c521e1408789b126d6059c4e4902d149241944eb817713ca40ec522905320a23b743c5930322e650046ff811b0efe)) (q (ReplayFast.packedGroup 6 0x36cc8ce91f71cce48243148eb523164b2c3cc8f891ece1bd46b886b921fe0d6440f8d4b199607d48f387651a253696045811b1e623f8c78a8d191a964b2ca03902127fb3f743cc52cba3163f743cc519fa5de197c329865b0f22467c79852979bc6332c0bb8e8e9da737b4769520798e24cf2897d2ed225e1e4a7eed0ff06a21d4a6e7c37b1b9e3f747284e4b9fde3a7487153f586f6490c9fa83a8a56f4adc8bf50a3a2823d148514f7b8f2646a48eb8f7b009a392a7f1c6bd0d723ad47f65233a4660dda9ddc09b01d602d26a6c58d1a9934e63c583c104164f42698cd311a7237fc9dd51d3a3a61e6a907ceab0c5e1aea755ceab19d2483a981c58d1a9b1e646a687852606163c3c587831fc61e4c1e38351240e1e2480892970eae333484891b11ebe4c2c2a792cb27fa1dfc6d2809521460b9c6488790999b1e0c9e58eb51a4a33326d2cd4d0f0a481c3c4858f0f160f1c9e892ef25961dfc04587852606481c3c4858f0f1635341e393d125de4b2c3bf87830a9e42e494b875706a23f8c3c98eaf1ca645b484893fd0e3a47bc3178da5283e1e4478f82e3235d507e3c293030f06163c3c58d4d078e481c3c492970eae4f4497783511ca642449fe854f214536963c293030f06163c3c58d4d078e153c1a892070f124f4497792cb0efe4a5c3ab8e5321224ff475781211fea3f8c3c98da5067236346fa90a30f214ff63c490111fe64ff48f452978f361e1490387891a9a163c3c5929725de082c965877f1fc61e4c6d28d311a6a34e4045941f1e7637fc7ae919d0f22114464453fd9d6a3e22791cf2327f9481e6a6878506a24c0c2c7878b078e1e0c90392e11fa21dfc9778de31e2a50c46a792f6a8631e1498187830b1e1e2c6a683c706a23d947e892e125de50c2815ceb505c63df26a6c7852606163c6a6878920561e6ca1b92ef0f1608040d48fe30f2603cc6ff8ef10f32406c1be8ca306ae3c9464d914d21ae378c7008c8f1cb6051c6cd8d3b222e069a72dc7850b1e1e2c6a68789035240ac3cd943725de0804a0f8dff0f320df4792914d21ae378c7f187931de2369472d502b8b1e1e2c6a68789040240ac9f68798a0571e646988d391cf237fc76487911bfe34c469c8e791d92162481590f50f0a4c0c2c7878b1a9a1e2410081a90f063f8c3c98da525fa421c75b8ce322b23f44700903d06ae45b464692ef1b1a39c41c186651f7602dc70280310a9e1dfc78a90ea9d93197c31486bea2b336942c4902b0f0a35343c493030b1e1e2c1008fe30f264bf4963900706d6492c6f181a9210e338c75b8ab114f628e483289e322b2448c714927b12064204713903126da355c4ec935b14963a4c76e8a4520a63b2c76d8e1114a640fc764938d26b241246988d391cf237fc5dc8c2f0f062cc49af8d35160a31f486b8c4323224be4a07935d263e324c3848e3320ba363263ecda50b1240ac3c28d4d0f124c0c2c7878b04023f8c3c992fd258e0dac15a81a9210e338c4818bb921ea29ec6178ab113c61e0c51c8d391a624d7c8ac92ef0a9e31f46218e5500724d7488c8dfd998a369c99750f58b121e14981858f0f1635343c4820121ea43fc3cc93ed1b4a0d646ff8d311a7239e46fe865f160a1e445588a7b1472278c8ac91231c521e0c37c86f524a648fc1ab8e5713ae40ec52289a322c240ac48190811aae274c9c38a4120aa3b249c6906520c629247498edd20a63b2c76d8e111886205c6178fe316621e4c529907b20ea4e0479a86bb1e8e4bbc6cf929526e93cd63c293030b1e2ac46a68a7b1472278c3c490f521fe1e641ab87830df2395c8ac91231c521bd492989a31b4a0d648b0878b04024fb481589032102355c4e993871482294c83d9075270206a48438eb7258e37fc6988d391cf237f432f8b050f22199491f89d72076291482a8ec9271a41948318a491d263b748298ecb1db638446218817185e3f8c59887930d5e1c5c79a8f25192a45349ba90d72036378c93391e11be202da6fec75323f637f2815c6631bda39c287ac7852606163c3c58d4d0f1208040d487831fc61e4c7b28dc51fa245b43bf8de31e2a163c3c587890f0634c469a8d391de237fc73c93cb25ee35648c892ef21ea42ec8b986f9216240ac8e9c7310e123e2a6a6cd4d0f314f2e3c28e531eea378c3d9925121a535366a6879b2796474a666c7830f0a394c7ba916d28624bbc6668f12a2d745ac3cd51d39a6234e473c8dff0f0a4c0c2c7878b0eae1e0c80891d31ca646c47af93ed25724bbc6f6903ca57334c469c8e791bfe3f8c3c992b91cea46ba81ec7850b1e1e2c9f68fe30f263694694879125fa40f29e5c785260635343cd87831b4a34c469c8359279637fc73c91af25de37b48438ee90d7e474c8cd86290f21474e6d28d310116474a774d2ef1bfe36946988ee91dce474e9289362a35f34c469c8e791bfe40446d28d351ce23d7478b92b90cca198c6f1877f0f2200c48d753cba606163c3c58d4d0f361d5c3c1901107924f2c977930b25c242dc87091730a1e474c37c86b50e394f2e69c8d311a6a3d749e58f591ff64b2c3bf4f598f0a163c3c58d4d0f361d5c80891b11ebe4fb27fdd3030f06153c3c293030b1e1e2c6f18e0124ce3f8c3c982e307920d646d28ffb1b7e3fcc2c98f5927d603d4843802b0036004c00c820704123a7c7a08f1b21f2) (ReplayFast.packedGroup 6 0x49ec7e187869bd7153c6f553038d421aa485792b7260635649a74e858b1e1e2c1e383511ddd3ac675884c51d0a3d148734d358ca634d46978d370f3647443998fdd2591461ea16858f0f16461ca0493d71e6234bc69b92ab287e32c474792ed0f2649348b393fb0f3549366978f5f25961e64926834527dd4f5e955858f0f1650b48c3943f1ebe5024658877f02364f5c3148e8f01164bb47be8db30d721e4c3cc92cb00c20d146658d4b03164fbc8488feb0a2216ba9ebc58f0f1632c4a16918728121e447478e8d25da1e4a955c58f285a1e2c8c394091962197c32991b70f223cc4a1492aaa7b74f6c89893d6a30f16343cc918725de163c3c587dd25da1e4c8a88cb11fe2197c6334ff1a85a461c977858f0f161f749768793068a3fc48a8877f00c2062c2888ed7077e1e6c41187571962510c6e685310a72377c39187910ec23f8a6e6cdcd27363cf46f18d0103e6332a6e6c3bf0f3637349ff8d8b0f223fb492e839b284d4bb69768d06a8870efc3cd8d371a5e510c80e51519dae163c3c591870fba4bbc6588f151e62341c32987930f32510e6978d371e6e0efc1a294429fe33b5c79b858f0f16461c3ee92ef196205fc08d877f1e6234dc69786530f320efca21c79b0e66459c7ee91109daf163c3c591870fba4bbc6588799077e1e6c76b817d02fe046c3bf8f310a9e37ac69b8d2f1b46194c39994430f264ffc8b385891fba1e443178eb525fa1e1c8508e99241a3fc276bc58f0f161e641df879b230e4bbc3ee83c71dae1dfc658915121fe4f6c3c8854f1bd63a343c95151a53232c276bc79b0f3232c478a8f311a0e3b5c69b8d2f0ca61ccc8e8944326a64ffca0191670b761e4438691510c5e1c6c31687171d6a3d5c7ee915b0a8e485c8108cf51c41461e658858f0f1650b485d918719ee3d7c9e692990efe49546918f7503d6478c29490d4a4ab163c3c5942d19ee32c42a790bb230e4f342c992990efe3c543cc8f2107923d7c8b6810f23c6394c6f192551c56472467f8f5ca4ab1e6c697865b24ba3cc49e592e9244e430492a8fef0df249b48d586a31e954956283850f0a5e49528f1c58f0f163d7c658909103d6435475d85070a1e14bc8e492559db21c9c92a53cda85a163c3c591870f361d5c79b879907920f1c85d8f5f19ee153c6588deb1e421e4c74c8eb505b60b9c2c9929922f21dfc78a93cd223a478c9a285891eae46f47a2878723b23cc430f862d241a421c974913d18fe40429e6c77f1c56350c6a085890f0e3e949068e7f07ee4f329a9c79b1b1639e49a94cb18b1a1e127f7cf150992151a8cfc58f262e1e2aa16d42d233e05dc2c78fef22621e6465885390a5e43142c685890f0e4a543cd90fd21a6378c7009091035243bc8d950fda33e163c3cc819b0b121e1c94a879b19621be437a8fef22e637ac3c990fd244e4ba486093df0a0637dc8388f4b0c3e3bf427084eb1e8941c68388f04a7bf467c2c793df0f3243142c48787252a1e6c65885391fde44c46a6943522e61634297922725d213cc90491a5258a1dfc7ee9298a41337ac3c992091e961e4430f8e8d07e21e7c2dc8d98a18b16343c24cb1996216343c24cb1a032187c8fb8791033645cc3918fef1bda37ac3c990fd233e1e6491392e9226205dc0bd81791d1a4bf478a85471c420fc491b85030b1a1e1c6c18cb1218a43fc90b929920423e92862d0c52542176416d936318fe487287ec5370992131c8fb8c670f094f7e9ef8fef0b1e467c0bd85890e8a1e1c3cc83c9252a453c98586a71d0d4f7e2c685930f320f249ef94390f354f7e3cc83c91fde1e1498593ed0336065c0ce858f233e05ec0bc917327be1e4487e877f2532465c1a8909103d616243c38f2b0d6a19943a991e3268d43f63cc90fd0f260b8c264902707ee4f3c281878725021ad48078f471ed23cdc84753df8f320f24985917326660b043bf8f1509924f7c3c9927705c632a47a5908925d2489c359870d1b4a44f49ea8dad23ae378c808d1f521514f7e2648f150df6505473e93de9fdf3fbc65490110f323fbc8b98deb0f260b8c8cf858f079216343c290b51ebe05ec80785391ed214bc7ae8f3703e2452494b4fefa0221e642c68785032e06742c7919f02ee05ec0bc91731bd61e4c7f78ed71eba378c2c98ec71d5e0d642c48787252a1e6c9ed87911d1a36b475a91b49ebb1e6479e9407273646dc75a925d1eba36948fd8f570f0e4a543cd4da5878e3e227f7d1731bd61e4c2c687851e2a14e48fb8e8d0f2140462c6858f233e05dc0bd90ff2022462c85a8ec71ebe378c9f9852d280d40463cc81770b1a43fc7638de30f0a05ec8b983c9077e1e6c6f590110e8a50cc94c91eb273642948608eb524ba3fbc9ff8dcd1d3239e431692171e6e3e2c841917919e93cc678a8d18a02346dca19519fa33e16343c2519fa33e40442c7878aa33f38246f192ef26561e4c0bd808b286647ac3bf91b71fde3ad468c87991b46163c803878b04423e247e68eff1eae1e6a808c0f522e637ac3c9822125de05dc0bd81792022467c7988eb525961e647b3858d103e1e1c6d2877f1e2a34646d18733264e3eca798d19d0d7a1e447988f151a324ab46a593fd1d8d3696977811b01ea022c6d290119bfe404476b919d1e2e47b43c84da5a2e603d46f5879301160884977817b02f2046c8cf8da50f22))) (q (q (ReplayFast.packedGroup 6 0x1d2c72a8e731bb63782739c7230ede3c1438786930f221e0c3bf8f151ce646ac81292f5064642a48e5803b058a3c32760cf37263549f693e8d8ca2771e0c3c4854f1caa44ea64ccff3201d4c863cc858f0f160f1c990918b06a216343c253218f324c5c635858f0f160f1c72892ef0b121e1c6a69321236a03ac079858d0f0a32641a894070f26450c9068dd91e2a4d347608791058a4bf494187510d7a1adc34a862f1c7236241b3900306ee363484390cb0482091c12990df04d633cc3ce8197200938e63c98e3905b64c02726c4ed09ce1e7a990c77f0f321634990527d8f220c7c118927d1982393264cc799262e31ac72892ef0c4a1aec34493210efe46d4959940698d71e6472892ef262e1e6c1de8c6b0f06163c3c58c991fe60d143c9862518e24cf468d86bb1ea6196c85c901b1ebe082c3c48787236e4d84990877f269a465492391d8a6c31e249b08d531df532663cc8c6b0f061e6c1de8e5125de16343c2835123163264a0393a10f264acc990877ea7434c5c72892ef18d61e0c3cc879b077a16343c283512316163c3c585890f0e082c8ce879127423a241b08c99280e376464b8f6d21ae46dc35e920d25fa46ec6e790c919da3b92760d2ef2339325e3c2878302163dd464b90dc993331ac3c193170f321e6c1de858d0f0a0d448c58e5125de378c763811b0efe32646878cb522ee18943c9919d0f224bf476085890f0d3b0663587830f321e6c1de878506a2462c2c7878b1ca24bbc6a6820b06c248348bf8d8b1b9e3b02635c79b18d631c43c9925d1bfe3ad42c68e6c99ab3ad46ff925d18e21e4c2c68e6d8f32163c3c583bd0f0a0d447c48e6d19aa48d47f9833f0f124b946c58da324e60b148038ff51fbd49ce7f987910c52403a972ce5125de34dc6ce939b1e621dfc2a78ddf0f221e643c28351077a3944977943325ca3fd46c4927327b131ae635858d0f0931ae3cd8c6b0f22463698b8e5125de1e641a883bd231a3b4c976879306f20dec2c7878b0432365c97e85890f0e0d8484383771da23ca418f8319260947a63c4900f0d6e46dc8f4518d8f320ef49fd4c6b9ca24bbc98b919ca7a337ac3c94e519ca21e642c7878b078e4f42728ce510b1e1e2c635918d0f0637ac3c9858d24be48943c4525f8b1e1e2c3cc8e85078e07a4112814724bd4896728858f0f163d7c635918d0f0637ac3c9858d244a1e641e38e8503e20d443c18799216e051c2a78d2321aa143c28392690efe4d5469c52259ca2163c3c58c6b231a1e0c6f587931e6e4c6e7428798a2a74ba4349915298d731ac2c4878698d731ac3c18e510b1e1e2c3cc83c706a23b4c79b931b216a163472981e90f123d7c84890d50a1e141c912877f1d763f8494a81cd23923b6439386f91f5e1e440188c78a44b39442c7878b18d61e0c3cc83511fc20f1c85a8f5f0a9e48949aa92371e114c6e63587831ca2163c3c58799078e0d4476990b50a9e163498d925f1bc245b43bf8f151dea43343c492810b121e1a866d0cd19993bd663587831ca2163c3c587990b1a0f1c1a890b51da64c6c6f0877f1e2a497c8b68f371ebe153c77a878921aa4d5499885071a733b6494a8cb89deb163c3c58799078e4a042c48786a637424498d4ed39dde37ac3c9531b8f163d7c3c187990a9e3cdc0f4878921aa143c283808b0efe4d542c48f099db24a543c34c6b8b1a39442c7878b18d6461c6f587890f261e6474283c71e124f440bb81e924bd31ae3cc874f262e39442c7878b078e4c1c79093d11ebe1634635932126361e4c7698ee31dea3e241628cc90b121e1c6a68d39239a1e6c69a8e7f23b244d298dd31b0f1231ac6368e510b1e1e2c1e393d11ebe4c5c1a8918b260e396491392e91f6e1e4432f8ddf0c520fdc76490c726a21c7c6b98d491a5635ec6c79367230213048728d1d0a053ede728858f0f160f1c9838f211f6e0b6c7c44fb78b26394497e82c51ca2163c3c583c7260e3c849e88f5f06a216343a585890f0e34e4906908721ee1e6c6c492c906ce3a1c1bb86951f6d39663a88e51262e31ac2c7878b078e0d448c5919d0f224bf416293070b263c84784819d032e1adc72c922523ea378c04090ad1bb216243c3809f210e492466491989cb34c5c728858f0f160f1c1a8918b0d6e18b435e919d0f22164c98393d10b1a3964a038de3247a394c8cd9237202d39667289283263631ac636858f0f160f1c9838f2127a23d7c1a8858d1bb24fdc72c916d246e1d2c3c38d390f364b2434991ab1f3539663c48f5f21ba39649f94c6b8b1a4c843bf4c6d9ca2163c2c6878b078e4c1c79083511cfa1e4c63692c91d060b6c6358d89241a16243c34c6b9ca2163c3c5858d078e164c9908da727a23d7c784819d06a20adc3a585890f0e34e48e68367210e1e6c74383770d2a432c66e825518d54c6e2c7878b078e4a042c487869ca316343c253178f320f142c7878b262e50e43cd53178b1a1e143a78799262e1e0c2c7878b0b2603d48c683c5260e0b0c728931b05b20b8498887931f96163494c877f1cfa3c142c484c10f0e44b490e934f9bc6476a728c79906a216343c253218f0a0d4494c53178f3216343c2858f0f164c5c8b98351078a4c84654871c9bc31e141a88de124bd4eae9d58e509ab345cc37c871c9d1f0f242c7819b1d1d4d5678a86f926a93ac678a8eb09f87) (ReplayFast.packedGroup 6 0x16343c281a91d661dfc78a91d925a9331e7a5900f262e331c89892c4998f470c7a5533fa67e1e12752d32b0f320efc75252659a5e34dc3149264a62f4c5c3a952dfa5be1e1a981c6af260534b66968cc6a32735348c94eb19d621e0a7facff50f054ade35792b6a5334a643c253f1a7e21e627d5c2e71f554d569aa8782a12b489c84a51ed9e2a47b28fccd0f23f148a697492289f1f343c7c74e7b996a39ea69dc1a51a75416e80f905b1b7540ce80f9032a0a342fc8288edc9d2742fc7498edc9fb742fc7ed8edc9c2f42fc70b8edc9b77407c6dd8fd4a21b44347145123a24638a2826d0bf20993ec685f8fb0a75342fc9d4538fa17e4e3a870d0ff103a3b1a78cc629211134c66988f18a3ff47fc35d5385a17e4e12858d32b21621e648708f5f21c644c497793170f0a022c77390911bda4fb4748919719e232bca118e530ed61e0c9ed839b07321afc8048790a1631e248db9323251a42c42ca8e130f3237b62c7932b203e42fc4e587892522448c7148ded120616dc3c3927b2102389c818902d1b8229e469f89d91942292c7498edd14a641047658edb1c22022c7af91f325de4fb47b790bb22e643a4a16819b023616344f289b11d8e28e49db92711fba291483a876718864ef49c08df91f964d749e2938d23e142c694690d50b1a1e1484891970f06153c8584e91995e1d4a8bbd2990f094946995913125de3b9c9289434a12f199432f90970f21383e70790789f5304847d452ed821a06ac6655321933639344cc501fa62e30ba9e9cd2d27a54fd67ee93f49f570d647d5531da6561e240d482012639386e85f890324f6443471489a31372274c9c38a4120f61e446a693b520ea368465682bd2702386c6c553dba62e4f6a915c785072648aa728c58f281649827fad3551d614af62c68a3899672cc43c98cad1966477495e529ba53644c468c4dc38c4a370a69fce271aad365699580f300b206746ca50bf8b1e2ac2995c58f0f154d2e81c929d274549be3cd8d4d0d121d5c8b587869e073c0c8bf865b1bfe49baa20cf310efd3b863cd8ee11c6d3c6678c9440a87744c435f4d0b9a1649fa826d04d1db53e9e9b5936d149241048298a53148a3e9c81d89a328753986730934aa1d31e0c87490b0a4570e149154c6ba4ba421298bc799262e31ac2c7878b2656378c85f83511a7e3fd47298e5125de407c8ce879126421e0c1e392ed0f2645dc78a877f1d2239c48498c89058a16243c38f3b03a6490c9194e719a9a16243c35177a03e4cac98b8c6b1ca24bbc8bb877f236a1d447385177a62e407c72892ef18d645dc990878325da1e4c3cc858f0f164cac6f190bf06a234fc763916d233a1e441e3854f1b7e3bbc8c68ff31a4a1c5c7418cc9260639c48498c890b12481269fd0bf0af24caa85fd01f26564c5c6358e5125de1e1485f8d3f0ea2459a80fd32b262e31ac72892ef1d6a37fc80f8f890f0a351475c8d3f0efe194c70193210f324c5c635858f0f160f1c72892ef2882488c3c88e6106ea34947934f89a656407c75a8de326421e642c7878b078e0d447c48ff30af21e0c763916d0a9e36fa995c7990b1a1e141a8932b22da3b1c9e88e5125de4c848f58782a7a31e64635858f0f1616343c2835126564c843c183c71d6a349480a532b8f3216343c283510b1e1e2c1e3932b27a2394c6f08eb518e23a747c48ecf0f263d2434f809124563ffc2c492569bc31e642c693d11bc21dfc99087831e2a394497792f69f1f196c92e87271f1d4f46990878327a2163499587850f324cf41c1931aa67b4c5c72892ef0b1a4cf49958e85233a1e443c28da70f320d442c7878b078e4c543c281b120053a163c281b126421e0c37c8da70f320d442c7878b078e3ad46388f891d9e1e4c19c854f1bbe400c3c8532ba6421e0c99e86f90f3216343c2835118d6163c3c583c71ca24bbc3c4932b0f263a1475a925d19aa3a747348ef9067250346668f3d21223aec72587910a42399aa06d40d23913aee3c993210f061e2437c8da70f320d44635858f0f160f1c8488ebb27ba16dc2a78d5923de1e1c9aa862f19161dfc119909a9d771e248e48eba9d0b4c843c18e5125de4c5c3c4932b0f261e642c6878518d6435c8ce90ad273646dc3c88dd91e2a3c0c8b3877f0c5e36846f082331d0a426c0188cfb05663ab466185930116322267dc77f1b1233ec722533d8f3216343c2835126421e0c98b8c6b0b1e1e2c1e38e5125de1d2c3a8933d0f124cac3c98e730f2244ec86b86bd0d6e42b434692b51d8218bc6ec877f1bc208cc748918d1d0a424484d91b9281a16dc7f9878721be06ac6fa8ff8a3733e6c38491b8a2771e641a8932118d6163c3c583c71d6a44ea739c79906a24c84635858f0f160f1c72892ef205644ee692913aa67b1d2c3cc858d0f0a0d44990878318d6163c3c583c7267a3ad46388cd51d3a34947c48ecf0f26496419c833f1e0a367c80187910a9e377a801cd8d0f321e141a8858f0f160f1c8018e7303664bf46c44e738f321e141a890071ca54cf63a887990b1a1e141a893170b1e1e2c1e38e5125de467499e86b70f2618bc7608e8507060e147398ff30e2e3a0c7d1927d2456162492b527d8f2206c40d98d890566400c93e4e73a62e39449778c6b233a1e4499087830b1a1e143a886bd267a1e4c8c687990d6e153c316862f1ee6)) (q (ReplayFast.packedGroup 6 0x342a9a1c7910cbe3f743988c431c6f38dc885879b0b12294c95e8f031b3a461c4f2929120be164c48191f317721e44581865f1aba1e4c59893430efe49ac1fb8d750b9e4e2494789d320724e1c7b18a41224e449483a906d270236bc96b8af9164a2ca49df8e471b72407c88a91dd1c1e498a65bd0732701327e8cb8031039a02da685c78923a234dc68552bda57a327c3cc52bda57a32dc6548ebf260e3a9c9f852bda57a41943cd858914a63afc3cc8c9f0f0e4a0453c8e171d1e26c42c9890324f644343c4918713ca3e9c7d88e1126d64a448408d3f13b23284522903f271e4d6482493ed1ebe32a4983919f1d4e34d438f8d4d2032310c9ae8ee30f264c4478383571e6e4b049c38a4120f641d49c092d716523cac3bf915d23b232cc89691ad0a0647247828d831a3a43528e4c77f0f363e3c6b48cdb23a247247f28db519f23424914908299671dfc3c98d4d0f3632cc9a08daf1e7e41b49d791251ec64184887926b25163e3c8e84f2b8f260b8c9f68ebf0b1a465c79580611daa0c0c9804ee3a57a41942c48a531d7e1e6464f8787250229e470b8e8f1362164c481927b221a1e248c389e51f4e3ec4708936b2522420469f89d91942291481f938f26b2412465493070e3e1c246a693ed1ebe467c80c858d25b63e3492d9389275e3af48878e2d1ec64e0489292d720da2ca46d78b251c8e3b8c3bf8ee70116465c98b9091039a1d7486a8cd31b06345c9f44ee398e21c3c38691f322ba4764771909525663c8c99992e923b6469c8d5913d07e243046c9860322ad32de654879b1d7e163487f92990efe1e642c98c9f1d1e4c1c65b93111d4e1c7c6b3879319924ac478285890f0e4714896934e9e5f1e244d8938924a63af49d793989d4f3fcc38e4cc9a16633247534e41977239045de8f2f1b7a40cc82d8fbf1fb247cc81b8bba9c534a4489190531f4e29244f28d771bad4a6e6b48fe4a15b4bbc8564f23a5664764a0351cf8e3246aa74bca7914a61e246bb929122464dac4eb903b0f0e49ec8408d3f13a64e1c523903f271e418c6e08a4b1d2641047d88e111d9a3f0474b9381239d431e53d93a29d633af49c250d1a0424342745c10f24d23b1c745877ea6ab1e4431487831fee0fdc9aa8eb120423c548638ff31aea3c8c2f285cd25353f5678a929a9c1f383c6c45369a7523c3c9c093d2a53b4dac94e93689973415c9d15295a52a32e29a5cc0926ba41f41d8934a9a4f1e6c8418f810d221a7c3cf8d270e3d3fde2a78ff69dbb4e8c9ae504582364112652d06d273f4e049cf53c7a78e4e029d6d06522463e9c7ed936b134626e44ec903b148a40fc8268e11210238bc9d793ad20fa4e9c8d14ea3936231ba65bd3070e393b4e520907b27094b7e314871ea6570b9c6924ee198864d7290aca41242a4e02821d0732702410a9a5d10b1f7d42fe85f934aa03f407c7705435a86a4caaa15c58f285550462c794109d1f3a3c995540b8b1e502a6f4cde9265550e6a1c932aa75b42fc9d653bba7764caa690d01f1a414a062c792809f2742fc7c95013a0264caa987d30f26554486890932aa173163c85c53e3a17e4f8a9cbd0bf272d5016a02932aa7db4fb49955069a17e41a280dc58f20354e8e85f93a29da33b4499553398b1e4ce2715ce2b26554df69be932a9a8f42fc6a34c77a17e31da7e7d01f1f9d4ece85f93b29c5f42fc7174ecda17e3b329dad0bf27694a562c79294a70342fc9c04db1a17e36c29ccd0bf27314d7680f935c98df42fc6374ca999524caa973c58f25cd328e651932a9c6742fc719530ba6164caa91cd2392655374e6e9932a9bcf379c9954f5f9ebe4caa885d01f221541b685f906ca003163c8004fe79fce4caa7bbcf7726553bde77b932a9bf737ec9954dbb84064caa8b7c19d26553bb60cb932aa1af03cc995531981d64caa759c22126553afe07a932a9933081c99550fb84024caaa10c21b26553d4610e932a9a2308249954f9184164caa85dc58f21754b561df932aa16f163c85b513983364caa85ac58f2169327e1e4932a9f6b3ed464f83451b5213fc3c991391b854d5e995935707924cac2c780f5250216243c35357a6ae16343c253578b1e4d5c96a878328164bbc87f8f910cb6194c68885890f0d3446995810f0b1a066c1008d111ea232041c98de30efe464ca105357a6ae16243c35357a5aa1e0c2c69356a5ab4b547c885892656163c40e90ff0f0e08047b290fb028e4ce27c8d32b0b1e16242c693170f0e1e147379013035237ec794814502824ce40548f90a5ab4b5441287911bd61e4c35486530d5e196c64c85891c121e1c6a68ebf25fa06a475993190efe464c8ec90d6a1f71e1c87f881d1eca43ec3c28141037202a475b4c99a65608042c4878699c34ba46708f3ca5ab163c96a8c9925de44c497492271dda1afc3cd8f4b0d12331c346869121121c3c87f881d097e49a4280877f1e2a47648b74c998b1e4cac96a86b70b1216343c38785040206a464c8dbb262e42e473781451bf5326675a90ff19324b7a96ac58f2656197c3c880390cb64b543cd820320360df41df8ef7028e05346f58f4b201e3b4c3c98ff31ed232dc7518ec31d6a1aec71f93ab198236242c68ca4a5ab4b542c48786a5ab42243298d4d25aa45fa6ddd32b077e1e6c84485890f0e3534663865322fe4b566a684bf0a02) (q (ReplayFast.packedGroup 6 0x4134708919d0f224acc3c992fd24ea2cc46ec916f1dda47cc5dc8d6921fe15ec6b39177192e4a2c9478c4321664d7471793b5276629e40fa90fb23c935a689c89b11e2a27943cd92bd0b26240c93d910d1f4e4dac4ec903b148a294c81f904d0d424db45248dc120a21e44959879325fa37648b78eed262e39bc398858d249248b4621935ca49343ec0d492c71e520b6c924522da4f644e44d8878914f24a449c790811c6e4b049c08e3b245949d689c89b10f364af42c9890324f644349b58d4d236a501c78a89e526da29246e08fa720a24acc598879321b636d47b9917323e62ee480c8f0324ea1adc38f90830b1245748d283cd14a6473c281903f1ad239348268c431fca2664708935d011638bc8ee9096a7df400489c89b10f364af42c9890324f644349b58d4d23164fbc92e8c710b1a0d5c89585891886294c9ae91c327f2194c34e86a922fe4dfc8e99019210234fc96089d91c7a291481f8e291bae413471d8a4120f64ea471b938120ea41cc53d8a79230e45f464089e524d6493a71dd3871c7627949518f451392496ca0c53f98f22294c8c5912b06ae0d642c68eb51ece31c492e91391362164c481927b221a4dac6a6917325961ccc9bf8d8b210234fc96089d91c7a291481f8e810c5e456c9358fbd1c52375c82690130f1229e48c393f9271e27945208e371e2241ec65b50139cde404c1c292c69baf414c7d38a49254627246eb4e37a3e638448f84e29a0ca385c7ed8e2914f5470e8b991c2a72f45cc3cd92bd0efe022c08d8ccb03521e2453c93bb18e21e4c74687912387197c31492df23864b2a9ddd18713ca4a443bf879b257a164c93d8d4d227226c48b78eed22e6240c8f98bb9233a1e445828e8d00621e4c9038625282a310c33286530cb63e349c4935d27763bec51c9396a003374c2c4878720020d5c08e918b21a21dfc2c69176a0034af42c990b91ebe374c6a690010f1234d471b8d0b0f2631c490390b70cca196c3bf8efb193d342e71b90b91ebe34d46a68dd31d1a42dc5988c43257a374c6a6879b0b2642e47af90010f1234d471b8e8d230e48846858a7913ca240c93d910d25224204713929d26da370469f89d91942292c7498c9923164b24868916d021e042c4d892c1270e291c8298fb11c223a1c398873514a640fc9c78d751b163e3c9c4928f275e443c7b18a4320f641d49c08fce9aeb374c6a68e8d216e40046ba87889d0f1e6c95e8e8d1ba635348ec940721b636d485b90010f1242e47af8e871f361a4c2c48f7d1aeb34cc77d8a391ae93df68bf8f031b164c5c38d8727235532666e98d4d21723d7c80087891a6a38dc74690b7230e488468590ff0b1a44ac2c48d75193245fc98b50b798e23c8a64cc79b0e621624895858d1a9a4af42c990b91ebe40043c48d351c6e3a348ec91872442342c58289e5120649ec948908114f2443464c90b721ae4c646e991f3177235d46c5925d1f1e501c9c48dd91bd226c463b935c9aeb400453c8789230e27943cd92bd0b26240c93d910d25224204713929d26da370469f89d91942292c7498a4520a63ec47088a53207e4e3c8f9926b1f7a4d748f88d7527013c4652989031e21342e71b8d0b20021e248c389e50f364af42c9890324f6443494890811c4e4a749b68d3f13b232845258a792172326485b90d726323d7c6e98bb90cbe34c47be86291aba4a7c96586b918863ad49f7879316621cc439a87650d26456c8958e8d14a649ac65a83f720823ec457d8cda9e2344949278f631c6a3cfc83051a9a1ae4c6458c91dd24c646a47508f111b11336e53c910d0f124a448408e27253a4db46e08d3f13b232845258e9320823ec47088a45207e4e3c7de879b23e64d743928cdb0e3d38de8008a790f12461c4f2879b257a164c481927b221a4a448408e27253a4db46e08d3f13b232845258e932172326485b90d72632374c3c8865f1efa18a49658c4323161cc439a83592256294c5229041207e3ec49c78e1126b2412471b4d0ba00229e43c4918713ca1e6c2c9890324f6443494890811c4e4a749b68dc11a7e27646508a4b1d2642e464c90b721ae4c646e9862f1a160d648958589148a294c829903f1f624e3c708935920924d0c8008a790f12461c4f2879b257a164c481927b221a4a448408e27253a4db469f89d91942292c685912b148a414c7d8858914a640fc9c78afd1b823a4c708858d1ba618bc78190b9193242dc86b93191ebe47cc5dc905f0cbe3df46ae82571fba1ae462193ef0f262cc464f87310eca1a4c9ae8e8d24d61c9438f8cb507ee3ef466dc4fd0ab626c49d18c6f1a8e272c9318cdb19fa3644693505fa00229e43c4918713ca1e6c95e8593120649ec88692912102389c94e936d1b8234fc4ec8ca114963a4c8958a4520a63ec4708858914a640fc9c7858d1ba618bc78190b91ebe34d482f91f326de3ad46388f6718861e4c9a5922123e249ac9c08fbd1aeb41d483d8a4128364e1c4d891631fa54dbe95e879b0c5e3c0c6a6859326de327c3bf8f23188635d49ae4c9f8116327a6bad18713ca164c481927b221a4a448408e27253a4db46e08d3f13b232845258e93148a414c7d88e11207e4e3c6a691f30f2647c49108e8d270249ac8da90751f7a501c83d8dd9148237a44d8941a9a174af43cd8dd30c5e3c0c699900121723d7c6a6918b2592) (ReplayFast.packedGroup 6 0x4a148c38e49270142a63cd81a90f323e146a68f7f24d642a4621935c9eff45fc6c5858d0e663f747ba50a9a2fa1e6c95e8593120649ec886943b0f324d5c4d8936b205a275c0d48ccb012248048408d3f26b6292c6e089d31f7a4e74523905320a202046f18f850efe47cc5dc8d37215218a43128f7f0e0a494c2c48fd714a6290c81f907b209a4ea4708922f1c464e044f290c720e942a63bf90190e4a44fc85d90bd22ba0f649778ce1215239ec8d2543b835250ec7c2c08b0236332aa1dd2bd1a9a50ec69b937f22fa1e6c2c9890324f644343cc935713624dac8168dc113ae310c9ae8ff317721dfc65a926b1b923ef469f8e31273a4d6c5258a4720a641448a38f7f0e3e156c7c24f7fa2fa1e6c95e8593120649ec886935713624dac81689d71b9234fc9ad8a4b1b824dfc7de8e31273a291c829905123e62ee431486250f221e4c59892fd0b12294c81f8f7f1f1639bc96391dd27de290483d904d1f8f384463789e5270a431e8c38a7a9eff4dfc8f9869f0d463dfc93f93ef13ca431a711cd9d20f64ea491793811c5a163451c522fa6b2412457c93d3245d3e168be8593120649ec886935713624dac81689d71b9234fc9ad8a4b1b823ef4718939d148e414c828910f1a6e06a46a6871f1e9645cc2a689e521763d8c9778a43216e41543c98b31209a38447c292bd1a9a34dc3cd859321764bbc85b8e7b035245f448191f31772162483b8357023a16347ba5077a4f644349ab89b126d640b44eb8dc91a7e4d6c5258dc11f7a38c49ce8a4720a6414488789e51ec6290c82a904d1c22294c83d93a926b241243c981a9251e41dc839938125ae2be49e98e2316523f1c7d692fd2431479652991e520ee410a7c2c79b257a42ec86b8cb523e62ee467086931bb242f47c28f812576401408e8a530b76054c8f2907b14f64e128a3ccb51a6e1e649ab89b122fa47cc382870d22ba1c5c38c92530b123f5c5298a43207e41ec82693a91c22451c73d90b7166246b48e78ce11e2a27947cb90770e0641cc88f93811c163f228d6c3f32359451e65a913125d2489c8e78db5228e434aa1dc79b22fe39e49a9871728763c0a800d0010f313d0e6a68f5f21f6474469b8f42a0031e6c95e859320023c841a291731fce1e4c6e98c71238e481ca1587910cca194c791877f0116046c0188ccb016e162480b5001a00216243c35001a00244e44d891730f364af42c989031a9a49ec886936b272e4bbc8988ef722424c2c97492270f1229e469a9291230e42044f28d3f26da27646508dc114963a4c7f590e10efe476495f92c50e3e1c8c7e586a31f024b4c86c93ef0b1a4b2452987311f4e29146218357207e3ec4916935ca58b1e446a6879b257a4bbc89890e10efe476491392e9227245cc8ae92c50d5e45fc80c929b1b6a0f4c6b590c3234e4fdc2ff8d92a5371dfc8ae9083235646941e6929aa58b1e6c3bf87911a9a476489c89b1257a164c481927b221a4dac8c389e526da370494890811a7e27646508a4b1d264fbc2c68fa7148a3ec49628d1b27ee369c9609387148241549c78c4326ba38dc9c090750b12294c83d53f78f261e6c8ae913922e646ac9fb90d2a58b1e6c95e93ef0e12461c4f29291227226c42c9890323e62ee49628717262e47f46b3938918863b7295fc77f0f1244e48b9879b257a197c8fb92bf25be0fdc764876122ba47242818d151e0943868b985930116046c7738ccb21c2073499193169fd74af49cb91210f121e6c2c98ef722624bbc8009173236e16347f5877f0116465c94c81cd1fba4c8e8cd879123ee4b1496f4feb8f364af49cb91210f12163453c9001227226c42c9890324f644349b5918713ca4db46e09291210234fc4ec8ca114963a4c9f78fa71f623844522930b1a6a3fac6d08e271dee45cc8f98bb91f1e4c8c87f914f22ee48348528c43199236249de8ebd26ba4e3c83a93a326b24e04920904915f23c1496f8e1ea6474af47f58f8f0f3646dc9f79323230e27942c9890324f64a448408d112262443489c89b122de3bb48f98bb926ce4c5c6358791160a1cc42e9938918ee310c9ae53ef8b1a28e29cbc79b257a164c93d8d4d200244e44d88903272e4fbc7b991b5280e36d486d92751ad2163451c5275a21a26e469f89a32102266c4cc891d123634347264d698b1a40049cb93ef0f364af48ce8d4d236a501c78a89e51ad24acc6ec87910b261e4c97e91391362240c93d910d26d6276481d8a4524ea18bc1ab8e391e2e04746d3936d149237047d3905116622c148b991f317724edc7b290070f1229e4925929125923ec48808afb1622162482490a51c66310c9ae50a5a14a1e6c4e593890b2e469c3988f9a9ad340049cb93ef0f364af46a691b51ad21af4329865b250249fc3c452818f364af42c9890324f6194c32d937f21024e5c6a691b5280e3c544f292b3233a2c143c8910d227226c48b78eed23e62ee4940917d24fe4c6453d8c771dc135a6800939727de1e6c95e919d0f22164c6a691b5280e4acc3c992fd1e2a279489c89b1120649ec886936b13b240ec522927521b636d48b986930d1a1a846b487230eca45747be91a521064c5c7ee91ab079a15ec8bb94009ad3400489c89b10f364af42c9890324f644349b5939727de35348da94071e2a27949b68a491b823e9c82889d9207629142c48a53207e))))) (q (q (q (ReplayFast.packedGroup 6 0x28e4522903f271e2bf46e08e931c2247cc89c8eb3136232940458ee7276e4c5c3988d46994b44e44d8917314f21e248c389e524f6443494890811c4e4a749b68d3f13b2328452590411f6228e4522903f271e4d646e08e931c2247cc9358fbd217e506c945938914824edc8a080911c4543463cc834514f21e248c389e50f364af42c9890324f6443494890811c4e4a749b68d3f13b23284525858914a641047d88a45207e4e3c9ac8dc11d263844621935d23e62ee4957877f24d642fc945835721a142fe88690811a7e274c85f93871ec62904893912520ea3292868c7990f364a2c9c4811d0e62474c868869d262d35463c491871aa24bbc75990b71bcd471e53c8789230e27943cd92bd0b26240c93d910d25224204713929d26da34fc4ec8ca11496294c8208fb11472291481f938f15fa37047498e11200235345dc87931aa24bbc85b91c70efe0e6494c4d518f12461c4f291f321764b9c8b98d1b282a1bcc79751c7a57a1e4c6388b2f14f21e248c389e50f36164c481927b221a4a448408e27253a4db46e08d3f13b232845258e9314a641047d88e111472291481f938f26b241246a691f3177242dc90391c71aa21dfc9dd8ee70f222c14945908d1ef24c6486b8e33009645548998f949cfb42a453c8789230e27943cd92bd0b26240c93d910d25224204713929d26da370469f89d91942292c749858914a641047d88e1120021e64621935d1a9a46849cd91f31772357c2c68a391a321e4c5978c710c4a4b6c37b8e7d0e4a45cc3bf90bb0116046c8cb929925de435c84883590732481c8e386bb211a3de496886650f221dbc0258f830062439405b8f5b09e2055c8438fc51362266c1388b191c5d346651c87990f12461c3cd83451a32357c96d8e7d22e6379e957877e9a3329e43cd858914a61e2495e8593120649ec88692912102389c94e8d3f13b23284522903f271e1e641a28da7230e27949b68dc114963a4c8208fb11c224004621935d1b3a47cc5dc8b311d4606ac68c926b0116379c910806125324b04776916f1d660e6c9c38a4120f641d49c083591b5a4dca68cca790f12461c4f2879b257a164c481927b221a4a448408e27253a4db469f89d91942292c2c48a5320823ec4522903f271e4d646d38dc11d263844621935d23e62ee47de8d1913624e8c788941b1c6a41b45208f3f20f6441c9cf4d198f121e641a291871a6e4b9ca028de925de1dfc6ec8d189d47294c3c4927b221a4a448408e27253a34fc4ec8ca1148a40fc53c918713ca4db46e08a4b1d2641047d88e111f0a49ac7de917b1d464e9c4d8810f2816458c665931921ae02a47e98eb7270e3ee476953a7a4f63ef4529910d210234fc9d18c6f274e487a751ca5322863e6490f8ea2a2f70d640488e52a1531e6c95e90a90f32310c9ae917b0b1a28e4952d17d0b26240c93d910d26ae26c49b5902d149237042c48a53208241440d48f851a9a4684935877f1cfa2cc43c989d71b4e357c8f98bb9254a0d6490090811a7e4d6c4e98a45207e41347bf9145243e3ef49ce92791f8d46868bf8d8b0e664c5a90fd1dd243e46827bfd17d0b26240c93d910d26ae26c49b5902d14923704820905113ae0d6490090811a7e4d6c522903f209a38444e981a91f0a35348f98bb9010206fc7bf926b1f7a4e74520907b27523f1c7eb921f1e7d4a968be8593120649ec886935713624dac8168a491b821624529904120a206a47c2877f1cfa1e4c1a289d71b4e357c6a691f317723f440489201210234fc9ad89d3148a40fc8268e1120264c5c8bf926b1f7a4a949ce86f9148227947ba50139cde404ca0b92c69eeb197c8bf926b1f7a388a8bdc79b257a42a43cc8c4326ba06a46d38d5f1a9a43fca1e857b1ace3f448bd809124023dd4952858914a53dd63cd92bd01223dd47c2877f20023854817926b07a20f5c8bf8d8b26a647448418da322a616ec803922b0f260b6c73252a5a2fa164c481927b221a4d5c4d8936b205a29246e089d7210234fc9ad8a4520a6414481f904d1c22274c7e88091241a06a47c2877f23e63ef49ce8a4120f64ea47eb8f3f06760e0c0ae92a51d3207fc8c38eb51cbe2794a088e2d1a3647dc9c091f09faf4d648249357136247cc5dc8fd7224a41cc9c08af927a64e546c490691c3e3c644f250a9835245f43cd92bd0b26240c93d910d1a9a47cc3cc935713624dac81689d71f0a42a408e928f276238f4525943b22fe362c9a993ef0b1a16246d187331e0a29145298fdd2482414c714903f1fa237248268091200e4ebc7089201273a3f5c5209127224a4ea4839938127a6310c9ae53d395f24d649ab89b117724f4c9ca8deb13ca41a2a1dd0a9023a042c3cd92bd0b2650ec3cc917b120647cc5dc8d3726fe310c9ae92850e4616248b9854f0a9a3b7a942d17d0b26240c93d910d26ae26c49b5902d13ae4a3c9d88e3d149637040d48f8524d63ef49ce8a4720a641447eb8a4320aa4134708917b23e62ee4387928522e6153c2c48edf83523e143bf8d4d1a6e42ec97790b70f260d14598917d24f644349ab89b126d6275c94793b11c7a49ac7de939d148e3f5c521905513ca3b7c9d48e7b21ae40b45258dc120a641448268e11196a41dc8f28ce102a64dc2942cd9d136247cc5dc871d1bbe16243128791160a294c3c98b3125fa41ec71193a913ca) (ReplayFast.packedGroup 6 0x29248289291210234fc4ec903b148a40fc8268e110af61e648f98bb927824ebc9c38a4120f638b49d4938126b22be4696904923e1454e35187610e3d34cea1e90650b2615ec87f920d22ee3cdc3cc890324f644346a691f3177234cc6d0925d0cb6350c39391530b121e4c52983451d320b6c6c48f0325de42ec9739173230626c494891870eaa4dac84089e524a634fc9d78fa713b2506c7ed903b1482291483d903f1c5a41349d493811c2248bc6fc87611d913c0e2c987990f260d142bd90ff22ee1dfca1e9065241a240c93d910d23e62ee47818d311ee61af4a03862d0f222c143498dd91e2a36d492589e51bd24c844d8923f27664f0493a8fa725224e1c4ec8fdb2102290481d9101275e41ec5228e2d207e4e0482693a9245d39ae7358c4326b939ae735879b257a42a43cc865b0b12294c92e92990efe343c68f9139021e4b9c85e90ac9a3f1e6c95e8d4d21521e6432d858914a639ac94c915316621e4c3bf8d0f27de41942c6925d1b4234cc2c9890324f644348f98bb913624dac68f8f031a623dcc35e94070c5a1a4c78a8db513ca49d47d389d91fb640ec522903f209a384499093b11c5e4ecc9c391dd25222904840907b275e4ea471693592702412457c91f19c3e47c480393b69a3f1e6c95e8593120649ec88689b126d642a43cc8d4d0cb616245298e6b2532454c3c9834516624fbc8328da123e62ee497790bb22e6347c782871f0e464b7c3518b0523a63e2c6c78f451b0235fc4f289cb16363e9c4eb8fdb2076291481f904d1c2238bc947835720261e2453c929121024f8a68fc79b257a164c97790bb22e6240c93d910d13624dac6a690a90f32196c2c48a531cd64a648a98b310f261dfc2c693ef24ba36848f98bb91aca496c260924113464ec46e489b9275e276471e8a451bae38a481f904d1c22347c84285cd1a821e4498b8e6f20c2421c97f8df123814186481927b276244349b589a31372276471e8a45207e37249d790a723ba41849f38fc6a10b1dfc6878da1210a430c7f290ff1e2a39fc1fb920d13ca1e4487b91dd18dd347e91392e91a1e196c92e879b07aa347c8d585030e3e0f7c35190850e8a3e2a8a9c77f1a1e196c92e8d2f0c4a42dc95991530ba61afc97792270d2242ec9739173226a4b6c7e587ff0e1e45c294cd3ef20ca16342c9890324f644348f98bb90116320494c93b70f1229e47ee928f25164a448c38e170e6248fc816908113ca275c5248d3f275e40ec82089d3148a3ec49c3903f1c2229049c7907b15fa4e644d892e7280a4bbc90387929cd71e6c95e90a90f32196c2c4858d27de164c6af8f8f0efe310c0458c8126ba1e248c389e51cd6501427e93e49cd71dfc6408a7914a6240c93d910d0f124a448408e27253a4db469f89d91942292c8208fb1148a40fc9c7935920ca385c7088da71a6647cc5dc89b125824e1c520907b20ea4e0457c939520da3c4482b907f001a39ac9778d31240e38da735cda71abe47cc5dc90bb22e63bb48b792db1cd647c404d85cb25b942a63cd92bd0b26240c93d910d21521e2453c9291230e42044f28e271a7e4a744ec8ca126da292c6e08e931cfa43fca1e857b22ee29148298fb1232a369c3cc8d6f1ace35b4621935d259a49ac93092ef25ce44464d89126a4c345dc9358d370efe461c6a690b70f260d1489389b1227249848888e8aa24f164c93d890325223ef48c389e5221a4204713929d26da370469f89d91942292c7498a4520a63ec470891f317724e8ca0d8e3514823cfc82a9061271e3d8c9ac912720ea4e0457c939520da162478852618efe450c89c810f25ce498485e8ce7015e3a6c7b583f71bca053a966ce110b2615ec87f920d22ee50f493d8d4d120647cc5dc917f1b1616246d18a53207e4e3c9668f031a6245a4a0191670c5e1e443c98b311d6a4bf474c8d89070233448ee8f3f214238bc6ec89b11ba214047d252cd8b26240c93d910d1a7e3534977913121764b9c9668d1b258238dc9c39214a32b42a453c8789230e27943cd92bd0b26240c93d910d25224204713929d26da370469f89d91942292c7498e7d287a29148298fb11c2215ec87f91771a9a47cc5dc91951b1639e49a9934923a63c145299389248240fc9c79359217e310c9ae51958f321e6c95e85931cfa15ec87f91770efe32d493590a90f124e6c53c918713ca240c93d910d25224204713929d26da370469f89d91942292c749943d148a414c7d88e1123e62ee48ca8ca5188638349ae872f2236469c7cb93bd271e4d6485f858914a53e5e8c3879b139627249c48f870a3a474c7cb869f227d469e9cd8f16994b42a43c48a791cfa50f42bd90ff22ee1dfc9cd926b196a465497792e921764b9c6528c4326b932964d8917324d61dfc3c4918713ca4a4453c879b257a164c93d890323e62ee465293a314a6272c8d38fa0a32b461c4f292910f364af42c9927b120647cc5dc919518864bbc9ae90bb25ce45cc4d8941527124e8a73ed0a91a9a1e6c8d08e7d0b1a29e43c4918713ca1e6c95e8593120649ec88692912102389c94e936d1b8234fc4ec8ca114963a4c2c48a5320823ec470890010f32310c9ae939b1a6e35345dc8a39148a40fc9c78afd238e0d146a88d4721764bbc8684d4794f21e248c389e524f6443494890811c4e4a749b68d3f13b2328452590411f62)) (q (ReplayFast.packedGroup 6 0x26c475e907527024e6491793af1a62489c9904f879396272428e8f871db132d62c4879b257a164c8008e6b26fa4d342bd91770efe32d493590fb14f21e248c389e5120649ec88692912102389c94e936d1b8234fc4ec8ca114963a4ca1e8a4520a63ec4708879918864d74a108f5f23e62ee4529903f271e4d6485f89cb139238d428e851f1db2369c6b78d6d1e7e3f4c9c38a4120f641d49c08af9272a41b478889b1021e42f47d284ff07ee4b6c71b534d9cd643ec53c8789230e27943cd92bd0b26240c93d910d25224204713929d26da370469f89d91942292c749900128424df47af8d4d23e62ee43cc85890b1a294c6218a3922ee4834820935d148a1dfc7d8903f1c224e3c9ac934d1a1e4e6c93590bf1396272428e851f1db2369c89389b123623e62687c79b23e645fc8e893171b4249746878f8f23f231ac39885d327124f1c917534d8b26240c93d910d2522420469f8e27253a2764650918713ca4db452590411f6228e4522903f271e4d646e08e931c2245dc3bf8d4d23e62ee479b875523be4d348bf91a1262e34bc7c787311b164e2485f534da30e28e43bf939b24d632d48698dd9217a4d346f4811d222139ae3cd92bd0b26240c93d910d1a9a40048f98bb91cd63cdc3cc8c4326ba34cc2c48a5322023ad4898925d18e2477c8d0879316620d641cc912b1a6e4dfc8c990811c4e34fc94e89d922e618bc31486a90f222c1498b8e8d22b639bc65a926b1f7a38748be9357258e3cf481689b123ba402452489e51f2538763cd92bd1a9a34cc880925d23423ad463885931cd63cdc3cc900123be0e648b9862f0c521e448ad926b0d524c5c39887931d1a44ac2c68b311c3a1624621935d120647cc5dc878914f23a8c68c8755224e42440dd8d8f136213041ec8f76a2e74af488091311a6639ac3cd91731c461ae28b9c79b257a164c481927b221a440492e8d4d1a66468469b937f2102389c94e8d3f13b239ac79b87992002477c895906507320d642c68c710f263ad470e858914a6310c9ae91f31772197c8b991ad0a9e2794957936d207649ac5248a452082414481f904d1c224f0c4d8935714f234649c7928b26b242fa8d6c79b257a40042c98e6b1e6e1e64621935d1a66440492e8c711d6a38748ef858d225645cc3c9865f0f223a346a691a11a6e464c9bf8399166244c42c4927b120647cc5dc871f235a4574952878914f23a8c68c9187212206ec9458f0513ca0f647bb92af248226c49d14f779eee13d486752a58e1e35348d08cb51a6e4dfc2c48593120647cc5dc92a51e7a3c1478a8d9f1dbd45ce3c985930cbe1e44746890324f644346a691a11a6e4dfc8408e27253a34fc4ec858914a62ee48b991391d66406438f89b125823b9c3848e3b1c7a49ac5208a4520aa375c714904d245a4a948a351018b1a1e6c699858920024af47358f370f32310c9ae8d4d1472440485d919d1ee61e448da8625240e4a9c7a9865b0dee42dc8c9877f1d1a32048e351b586ae0e6c1cc835920ca294c2c9890324f644346a691f317721e4c5988e8d236a501c6ec8f151b6a436c4f28de913624dac93a8fa713b23f6c81d8a45207e41347088d95217a33ac08581bb1e7e487c7174d958f2636547768eb323ae36b40de81bf19c63adc9e48f1d21b942ee2c9879922020d5c1cd839906b228e42c48a5325de42ec97391731dda45bc4d891531a521e447c692e901163dec8cd52e98b263cdc3cc92ef217645cc8a98d290f2216245298a3922020d641ab92e713623e343c98e8d22de3bb41cc890324f644346a692e90d7e4c5c73787310e661d743918d7d1b16372469f92c120e627948c3817924921e22839c593120649ec886936b1b9234fc4ec8a3920ca294c7d38fdb270e40ec5208a4520f641549d4904d1c6e48b49c092c720e6429c7884d8ba48249ac6c78f8f1b154ba697790bb22e64b9c91392e91a9a194c32d917f0d5e464c8ec90190e3e4a6c6da90d29f1b164c481927b221a4dac8b990651a9a47cc5dc8deb0c4a3e3468d8fcb13ca1afc947928b1f4e194c32d917f1dce4ec44eb93b51fb64dfc935877f270e40ec53c8a45228d440651c85890b263cdc3cc8d4d177245dc906877f22024bbc85d917323063c848a987551d3234a480986252566447435f501394a6419497389b1120649ec886918713ca3e9c7ed936b2522420469f89d92076291481f904d1c221dfc6a691f30f262cc417382db1b12368c9e1865b1f1e4c5c929873120264e2453c8e1aa2031dfc832858914a6164c79b8799120649ec8868d4d177246747b991b50f222c14a038dd9269a3c546da90db25663a644f28de90f2626c417382db24ea3e9c6c48fdb1b46492c88093c30cb61af4711c75f262d4f0e8868fa726d6276481d8a45207e41348f991a126fe49ac7de8e312786388a699c79b257a39ac79b879918864d746a690ff0af645dc906877f1a664f048ef91b5280e4d349598e990f260b9c16d8d891b46464c78b51df9d6a31c48ef8e98a7831e6c95e8e6b1e6e1e64621935d0af643fc977913125d2489c85d92e722e6460c4d88f211d32454c694874d0b12294c3aa85930af643fc8bb877f241a1e6435f86250c3e1e4c90b93c105ce0b6c4cd8d5b2642421c63f8d791b6a4b748fa8de31f494f06a1e8593120649ec886918713ca3e9c832936b26da) (ReplayFast.packedGroup 6 0x421c57d90a71622420459393af208e38c49ce8a47207e4e3c57b8b0d164640d48358bbf20de4af2735ce6b0f124a448918a792002278c8318dc10f061e6c8f993331bd61e642a787930b2616249f7858d12061e1c5298a4924f6385c82090811f62389c69f8e11253a27646508fc1148a4e0481f938f2162358c398914121123f743c88ca91886483497e8bb9245e4d72858d0b114f21e6c999858914a64fbc3c4929122461e1c80087990b26240c93d90811c4e4a7469f89d91942291481f938f13c61e0c7e093810b1a37ac59887930a9e3fd43bf808b25da3ea48518d5f1aca37742838ff318863f3c7a5923b261e4fb47ee8f430eca4974360523b8d7248ec9ff4fcf995218a47e750a3a0021e6c3c18deb16621e4c2a790a321121e445828ca922ea4af2858ca790f36162452993ef0f124a44891878720021e642c9890324f64204713929d1a7e27646508a45207e4e3c4f187831f824e042c68deb16621e4c2a78c431bfe3fd43bf808b25da3ea480790b10a0e428c8448ca91f9d403e80087830f36405425f8f449bff1e6c80087831ac6474c3519088a6674ccc6ff917f0d3a1aa43c490010f06194c32d879b201e42248e986f90ada4bea999d0010f06198c3c491b7266650cc332865f0f22194c798877f006202dca14879304663afc32d927f215e37648f68799021a04849378fab22fe1624682878723d2421c31782db1d554cce800878324a235342c487869d7f198c32f87910ca61acc75f9333288139ae735929122461e6c800878313c61e642c99357120626c49b589d720764774954858927de16343c38a531f4e2914714927b207e42048268ebd1c22332c346918f22621a7c798877f1b8a43fc663518f999640044f187830f324d5c4d8929122461e6c9f78fa7209a164c48185890f0e49ec840858d035245ec99690fb14a647745dc854f1bd6463c8f58fd11fba39bc3b292c7257a1c8c9b486f90dea50ba8c7c79b0b1a40043c1854f0d463d2c663870921fe463c94693ca999740044f187830f324d5c4d8929122464fbc7d3904d0b2616342c48787035245ec93d90fb14a64774481854f1bd61e4c8e98ff50efe022c7d48dc5199643fc7ee8e6f258e3ca46fd82db1f7a1af476486bf25de3bdc3c89339073232747f680531ef53ef63bf908117721e4c3cd913118861ae49ae93db0c5e4da43c893af1f7a08cc79f907f002a33a2954d1dd177240044f190631cd64a4489187830f324d5c4d8936b13ae40ec5258593120649bc3cd8deb0f26370433286530cbe196c8db92511faa1e4490d94330efe08cc97e90810062389c05b89b913a64e1c523905320a24aa48b5878714a606a49769087207e332c16d904d02423844a1a86a918864d74844925b22564ebc75e9368a86b197c33294351bb2483a954d00113c6418c735929122461e0c3cc935713624dac4eb903b149637042c9890324de196c90d90811c4e26e44e99387148e414c8289251236e50cc332865f0f22194c7ea877f006202dc6f5879325fa45fc8ee8bb90d421a749548efb1a0628e482b8ebd277a16247de904d0f0e294c708908726d24af28eec5890f0e43ec9f687989cd729ec80089e320c637043c1879b23e639ac6f5879316621e649f7858d0b264d5c524890313623a4c2c4878714a643ec0d4927b20824fb48bd910d1f622ee49b58e1113ae40ec522903f242e4af498b8e6f258e429c8ee90811d61485e2c9879b0b121e1c87d93ed1772240c93d858d035245ec529935713624fbc800878323e6278c87f91791fa237146f1877f1e2a310c9ae8f4d242e4ed47d284f313353d363bf8f150a9e3d3478c4e6b9cd616243c34e6b8cc6240c32d865326fe1e6c3cc865f0f2240043c18deb0f264bf47e1908122464d5c4f1912b1d7a41d49c08e2713624dac4eb903b1372274c9c38a47277a4e3c8318dc114963a4c8298fb11c2247cc6a690fb22fe4fb46ce8bb9245e4af6621935ca00340042c48786a00340043cd92bd0b26240c8f98bb91a9a49ec8868e6b26fa43ec3c48a792522461c84089e51c4e34fc94e89d926da32846e08a4b1d264d34a1e857b0f3229148bb8c4320a61dfc9ae8fb11c2232d479b875523be450c4d89421277a4e8c75e938f24d641d49ac917f2702162457c8a53272a41b48928f63221e4ebc6ad92531b16369c34692651c6e189435f54218f3215eca1089cb0b3e38ac6a1872721a64a2c08e90bca2874df479b91df21f61e243aa8a79230e279493d910d25224204713929d26da370469f89d91942292c749943d148a414c7d88e110af645dc3bf920d228650847a8810f1ba23944a0e90bd0122073c529903f271e41244e5859f21a541269ac90490efe44348408d3f1a9a47cc4e990bf270e49045208fb520f63a6483a938115f234b46c48da31c3e362c27e9140996b39ac87d8a790f12461c4f2879b257a164c481927b221a4a448408e27253a4db46e08d3f13b232845258e93269a50f452290531f6238448008c4326ba4df42bd91770efe48347af8d4d23e62ee465a91d10b1236843938a53207e4e3c9ac8f8713a642fc9c392411c2a40bc5208f051db20f5c7c08d610d221a4c6e18b31273241ec9c2810f1636348c6c390d4a73329e469f87891c4e4a744ec8ca126da292c52290531f6240fc9c78afd1b823a4c70891f31772))) (q (q (ReplayFast.packedGroup 6 0x4cae7fe8deb0f26357c3cc92d506b24caa750cd5f0f324b547fe8deb0f263fcc76185931d4202dc84385890f0d3ff66dd918713c650e46f587930a9e30245dc87990b26240c6af92d51ffa1c8c7fb8791160a1dfc97e808b006208cc65e850f18863bbc89583571dce3f742c48e6f0ed235c43c38fbf1cc63e44976910b1b7e371c6ea91a320fa44bc944837d13623a5a773c7991dde0d5c6f587930a9e3ff43c88dbb230e3fdc3bf82330b2600c404592fd0e3a357c96a86651dce46dc3548e61016e3ab491c8cdd198637648f69099021a320c6c6931326823622777cdeb0f26153c7fe87911b76461c7fb877f04661e64018808b0e3a18bc6af92d522f23bbc6df837906f637647639099021a04846c692e3190e16347b84dbb8f1236ec3c88d571a9a16243c34dbb9abe1e6496a8dbb1dee37ac3c9854f0cbe377c8158ff31d49355e6af87891b7637ac3c9879925fa355c2c68589203648c499f501b9abe1e643c4901b1bd61e4c2c487870352328c0b58dbb06fa3c94996854f25aa37cc16d8ccf1ed21c8c967931d2756427466b8e6f27e9355e3cc8deb0f264bf42a7917f1b3a355c7f98f21067e162498ec54f0e46357c3cc878906fa406c6dd92d50f0e37cc0d4931d265a3c949678ccf1c0a0da49d54d57a2fe36743cc8deb0f264bf46af87891b76355c16d85891be5355e7528d5ea46348c47ee504ba096355c3c34ec78b1a3b1a9d2d3a51bdd50e63cc8d5f25aa50e29aec7871f22371a6afc7991abe310c9ae4d5f9abe162452993ef20ca40044f18d7726ae26c42c989030f0e49ec8868fa71fb64dac84490811a7e27649ad8a45207e41349d78e111e31357e6af879b26fe16243c38d7720021e0c2a78deb1c2e39ac4cd89991ab604ec7a28dfd0e461d843ae8ebf262e29ec90b4f198f364dfc2c48a5327de35dc9ab89b10b26240c3c3927b221a4dac84490811a7e27649ad8a45207e40043c18d5f1e3216340d4917b21f647745dc8deb23e6278c718939d148241ec9d493691e1e4b1c9c08e6f245e3f7499f5089a0021e0c3cd8d5f211218b430f8f190f2216346bb85890f0e06a48bd90fb24f6294c8ee8bb927de4d5c4d88deb0f26153c70b8593120647cc4f1891d12364a448538f551a1a032c7a78a7b210e4b1c63f8e1919824c849da8ce31c9a4cbc28182311cfe3ab26afc79b0b12294c9f790652002278c6bb93571362164c481878724f644347d38fdb26d616340d4917b21f647745dc87831bd62cc43c991f31abe358c6cf925b198a268c4eb8c43137240ec9ae89d3148a4e1c81f8a41209a41ec7088e53275e372484092412522022c7d48a7b243e4e12729c79b26fe162452993ef2002278c6bb93571362164c481878724f644349b587831ac6357c66289d72076291481f925b134626e44e99387148241ec9d490651f4e3f6c8268e1118864d742c681a922f643ec8ee8bb91bd6385c8f993691e1e4b1c9c08e6f1fba4cfc7298dc5245e378c7a6537f9aee4d5c4d890010f0637ac3c9859312061e6c8f989e30ca6197c32d937f0f22448c97e936b1f864db48408dc11c4e26e44ec935b14963cdc6af8d6324b633149d7938313a64e748878a471ec6414c5219051209a38442c4878714a643ec83d93ed27522ee46a68c4322fe4d746ce922f0b1a50949c04f37a00239ac3cd8e170f06153c6bb90890d423afc35786a91bd61e4c32f879125fa19942c98f3723d64bc47af87630e464c0c7f98f1520121dfc16d82330062321475652f1a0021e0c3cd90890d521abc8f586a10c5e37ac3c9865f0f224bf4332854f1c2e164c73592f11b0a43647a291371b1e36fc3bf8da71bb247b41198031021a3ab405b90991d56330c6418e76a1b31e6c398870921b14bc63c1879b25e243b478290631e893afe3cd85990b421d549788d8f1e0a418e39890d89aef164c481879b23e639ac80089e30f061e2453c92911aee1d5c4118c4326ba418c329865f0cb63afc928917f0f22486c7ea8bb923aa422435492b71df649fc8978a391a0626c465c51d58f12141c8ea50638f3639ac3c48c4326ba40044f187831aee418c6e0929122461d5453c8deb16621e4c2a78593120647cc9f7858d0b1229243c38a531d26410493d8fb1210238447138d3f253a27646508fc1148a4e049de938f15fa32a46af8d631b3e37747fa8ff30efe022c7d48fcf1e961d747ee930f24d22ee47974ca994f21e6c2c48a532002278c3c187891aee418c9f78a4920823ec4948859312061e1c93d90812246389c94e8d3f13b2328452293bd271e4d647e093811b823a4c708858d18864d746f587930a9e47cc78c90890f2232a497e8bb9245e42fc9068cef1fba1cc47fa4e178f3639ac800878322f212fc70b87890eae422480a900f0a661cc495b8fdc9c2f40043c1932d035216243c34e6b8f3240043c18e6b1aee1e248ee8bb90b1240043c18e6b1aee1e249ab89b10b26240c3cd8deb0f2627244e5850b14f614544f1878714a635340d4927b221a4dac9b68dc11c2e3c64844854f0f222c1430f862d25fa49d44ec935b149641047d88e111c6a369c6628f050e6239546ff91d324b214ac34686a11d8a4c5a71acd770f124d5c4d8859312061e1c93d910d26d627649ad90fb14a61e6c6f58b310f2647cc53d89c91396427471a8e051e7e487c6719155220a) (ReplayFast.packedGroup 5 0x357c96a8ef7217236ec6a68f850f1236847468da323b249fa9dbc62f0f2650e48ce87910f32435c98c8deb0f06357c96a8357023a4edc118920d204202bc0588ead280e376471c90dd21be362463a8ca71f3d46de8db8f16a033357c3cc92d52872164c77b90b91a9a36847468d1b16621e4c6f589e5120649ec886936b26da4a448408e272096276481d8a4b14a641047d88a39148a40fc9c79359233a1e443c18eed1fce3c8485a8c091772406435b871f23fe1aec32d917f1af63efc71f93b91b3a310c761910b1b120dac76890f119da46a49d28ee5164e266c6d39047275e36c268dcdeb0f0650e468d88291ea63c8a746d4391abe1e6496a8ef7233a1e4485c8fe71bd61e0c3bf8e8d01163ea497687931a3620a49038fcb0dee47fc35d865b242638fc8644da1a87246743c88deb0f061e646d08cab195a0d6497e87931a3620a47a990b71df641143bf4f859b7650e46f587830f32357c96a8fe71e423bdc0d48f850efe1624752919d21fe1e448bd92fd25d53a966af8eb51d4943fe6f587830f3206a47c2877f1abe0df496a8ef71e2e43fc79280cb1d52484287fcd5f0f324b54a1c8ef71bd61e0c0d48f850efe3c5c87f837d21723bb47f38f21216a435c8db8e5f240e1adc98b81ff0f2639bc0b49248a1ff37ac3c1879903523e143bf8d5f06fa4b547f38f2121723bdc87f857b1f9a3a247b28f1702ce4a4a6ddc5890f0d37ae3cc85931abe4b546f587931b763ff47f98ec32656461c33286530cbe46dc3c8930d1dee3cc4a19877f006202dc84385890f0d4c366af8f910b121e1a8c3cdbb230e153c3cc8d5f25aa4c349f78e7f007200bc0a4925326aa1dfa73fc799261a4fbc73f8d5f25aa3ff46f587931fe63b0c9958d890df21bd42a78fdd22f2140c91b8def0f0e0dac7684fdd8f324c349f78e7f2656357c96a8ffd1bd61e4c7f98ec30df21bd46dd91870a9e0d5c7ee858927f639bc3c38c7b1da23e4464e8dab18d2484469d85030356372c7318da902794c362c687991abe4c347ee85891cde4d72986d20d26194fbe2c6932b1abe1e6496a8ffd1bd61e4c7f98ec31b7636246d193ef24a649a43bf8f3125de4a52929d32b1abe1e6496a8ffd1bd61e4c7f98ec31fba16249fd8e6f028a3b429f7cd5f26564a24a1c93ef1ffa310c37a86f924a61e6496a8deb0f263fcc7618dbb230e278c6048bb90b26240c4d88d2521fe0d5c7ee91650b1239bc3c38f91258e484476681bd20fa3a84885879127b63efa692cffd1fe637ac3c987991abe4b546928e69197e47ac9779294997f357c3cc92d51ffa37ac3c98ff31d864cac6c48593197e3a84977902b0f21)) (q (ReplayFast.packedGroup 4 0x421c7d893871fd23844520938f0b12294c83d90752702353496592311cde48446c48ed103563634672813924c64eb48858fbf1d020ebc63f90ca9a9b1e646af837b210e0de46a68c0928722ee4332865f22fe1e445828d9d242236240d5836b1a4136862c685891abe1e6496a8ef7217236ec6a68f850f1236846f587831d1a346c3c98eff0f32357c96a8fe720821c8c85a8ef71bd61e0c79090b91dda36ec6a68f850f1236847468d1b136229e480c93b7236e3a346af879925aa50e477b865b1f1e1af49189213250e1dc490881ab219141066af879925aa50e42c98ef7217236ec6a68f850f1236847468d1b166229e46f589e51362240c93d910d26d64db494890811c4e412c4ec903b1496294c8208fb11472291481f938f26b21e0c85a8fe71e423bb480c93b725824e1c520907b20ea4e0496b8b29208e1e4c6e08e931c224674582879118122ee438b8bff236e196c7c786bd24624a3c9459287251248bc9d7910f20fa3d8c892906d1b5e2c9481a906b177e368c6c4924b06d6390c83c91a9272244a47204da38f2637ac3c187991abe4b5477f51b79b763e143c48d5f0f324b5477b90b91a9a36847468d1b0f2637ac3c18eff1b76357c3cc92d51dee3e143c490b91a9a368474691b72462368c6c452318f3248c49064da38f32) (q (ReplayFast.packedGroup 2 0x50e66af94391f2216243c35439936237ac4f28783287230245dc87990b26240c6af92d5216a3bdc7f390b92632435c7908eed1b7649ec886936b26da37047c2878914f24a448408e272096276481d8a4b1d26368475a925d18e2462c7b38c430f262cc4895835906ae16341bc837b1f4e29149dc92c11e7e) (ReplayFast.packedGroup 0 0x1c12357c3cc92d51bd61e0ca1c913927f5)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x11202010200000000120002000000000000010000000000001100000002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x11202010200000000120002000000000000010000000000001100000002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x11202010200000000120002000000000000010000000000001100000002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 56, 60, 112, 169, 185, 188, 225, 232, 241, 249, 252, 256] 0x11202010200000000120002000000000000010000000000001100000002000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 92 ≠ false
    have hv : Q7.OrbitH7.ext p d 92 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 112 ≠ false
    have hv : Q7.OrbitH7.ext p d 112 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 116 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 51) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 51 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 120 ≠ false
    have hv : Q7.OrbitH7.ext p d 120 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 124 ≠ false
    have hv : Q7.OrbitH7.ext p d 124 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 61 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 128 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
